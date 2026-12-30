/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SeqLift
public import ProofLib.Arm64.Concurrent.Lib.SpinLock

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.Decode
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Bounded MPMC Channels (`CaseStudies.MiniThreadRT.Proofs.Runtime.Chan`)

Higher-order Iris-ARM64 (`MtWpUnified`, `wpStop Program.pureMem`) specifications for the `MiniThreadRT`
bounded MPMC channel primitives (`mt_chan_init`, `mt_chan_send`, `mt_chan_recv`, `mt_chan_close`)
together with self-contained specs for `mt_mutex_lock` and `mt_mutex_unlock`.

- **Channel Invariant (`CompiledChanInv`)**:
  - `N_mu` protects `CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost)`, owning the
    ring indices (`head`, `tail`, `count`, `cap`, `closed`, `buf`), all `cap` 24-byte `mt_msg_t`
    slots in FIFO order (`ringSlots`), and the caller-chosen higher-order ghost predicate
    `UserGhost : List MtMsg → Bool → MtIPropFor Extra`.
  - `N_seq` (`N_mu.mask ## N_seq.mask`) protects `∃ v : BitVec 32, ptsTo32 (ch + 24) (.own 1) v`,
    allowing `LDAR`, `LDADDL`, and `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE` on `ch->seq` without
    re-opening `N_mu`.
- **Placement-Generic Code Bridges**: Every instruction word and `.call26` relocation template is
  kernel-checked against `CaseStudies.MiniThreadRT.Generated.MtAtoms` (kept strictly private),
  and exported specs support both direct `codeWords` and placement-generic `ObjLink.LinkPlacement`
  + `ObjLink.codeAtomRealizesSlice` instantiation.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime.Chan

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 0. Private BI & Code-Slice Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, Iris.BI.Entails (BIBase.sep (Φ x) P) Q) :
    Iris.BI.Entails (BIBase.sep (BIBase.exists Φ) P) Q :=
  BI.sep_exists_right.mp.trans (BI.exists_elim h)

private theorem later_exists_inhabited {Extra : Nat → Iris.GFunctor} {α : Type} [Inhabited α]
    (Φ : α → MtIPropFor Extra) :
    Iris.BI.Entails (BIBase.later (BIBase.exists Φ)) (BIBase.exists fun x => BIBase.later (Φ x)) :=
  later_exists.mpr

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

/-! ## 1. Public Channel Data Structures, Ring Buffer, and `CompiledChanInv` -/

/-- Three-word channel message payload (`struct mt_msg_t { uint64_t a, b, c; }`). -/
public abbrev MtMsg := BitVec 64 × BitVec 64 × BitVec 64

/-- Address of ring slot `idx` in a `mt_msg_t` array at `buf` (24 bytes per slot). -/
@[expose] public def slotAddr (buf : BitVec 64) (idx : Nat) : BitVec 64 :=
  buf + BitVec.ofNat 64 (24 * idx)

/-- Byte serialization of a 24-byte `mt_msg_t` (`a`, `b`, `c` in little-endian). -/
@[expose] public def msgBytes (m : MtMsg) : List (BitVec 8) :=
  leBytes64 m.1 ++ leBytes64 m.2.1 ++ leBytes64 m.2.2

public theorem msgBytes_length (m : MtMsg) : (msgBytes m).length = 24 := by
  simp [msgBytes, leBytes64]

/-- Exclusive or fractional ownership of a 24-byte `mt_msg_t` at `addr`. -/
public def ptsToMsg {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (m : MtMsg) : MtIPropFor Extra :=
  iprop(ptsTo64 addr dq m.1 ∗ ptsTo64 (addr + 8#64) dq m.2.1 ∗ ptsTo64 (addr + 16#64) dq m.2.2)

public theorem ptsToMsg_def {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    ptsToMsg (Extra := Extra) addr dq m =
      iprop(ptsTo64 addr dq m.1 ∗ ptsTo64 (addr + 8#64) dq m.2.1 ∗ ptsTo64 (addr + 16#64) dq m.2.2) := by
  unfold ptsToMsg
  rfl

public instance instTimelessPtsToMsg {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    Timeless (ptsToMsg (Extra := Extra) addr dq m) := by
  unfold ptsToMsg
  infer_instance

public theorem ptsToMsg_eq_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    ptsToMsg (Extra := Extra) addr dq m = ptsToBytes addr dq (msgBytes m) := by
  unfold ptsToMsg msgBytes
  have h1 := ptsToBytes_append (Extra := Extra) addr dq (leBytes64 m.1 ++ leBytes64 m.2.1)
    (leBytes64 m.2.2) (by simp [leBytes64])
  have h2 := ptsToBytes_append (Extra := Extra) addr dq (leBytes64 m.1) (leBytes64 m.2.1)
    (by simp [leBytes64])
  have hl1 : (leBytes64 m.1 ++ leBytes64 m.2.1).length = 16 := by simp [leBytes64]
  have hl2 : (leBytes64 m.1).length = 8 := by simp [leBytes64]
  rw [h1, h2, hl1, hl2, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
  ac_rfl

public theorem ptsToMsg_of_ptsToBytes24 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ iprop(∃ m : MtMsg, ptsToMsg addr dq m) := by
  have hsplit1 := ptsToBytes_split_ptsTo64 (Extra := Extra) addr dq bs (by omega) (by omega)
  have hlen1 : (bs.drop 8).length = 16 := by simp [hlen]
  have hsplit2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (addr + 8#64) dq (bs.drop 8)
    (by omega) (by omega)
  have hlen2 : ((bs.drop 8).drop 8).length = 8 := by simp; omega
  have hsplit3 := ptsToBytes_split_ptsTo64 (Extra := Extra) (addr + 8#64 + 8#64) dq
    ((bs.drop 8).drop 8) (by omega) (by omega)
  have hdrop3 : ((bs.drop 8).drop 8).drop 8 = [] := by
    apply List.eq_nil_of_length_eq_zero; simp; omega
  have haddr16 : addr + 8#64 + 8#64 = addr + 16#64 := by bv_omega
  rw [hsplit1, hsplit2, hsplit3, hdrop3, ptsToBytes_nil, haddr16]
  mt_start as ⟨h0, ⟨h1, ⟨h2, _⟩⟩⟩
  mt_exists (word64OfBytesLE bs 0, word64OfBytesLE (bs.drop 8) 0,
    word64OfBytesLE ((bs.drop 8).drop 8) 0)
  unfold ptsToMsg
  mt_frame

/-- Contiguous slice of ring-buffer slots `[i, i + n)` in a `cap`-element ring starting at `head`,
    where physical slot `j` holds `q[(j + cap - head) % cap]` if active and an arbitrary `MtMsg`
    if free. -/
public def ringSlotsRange {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap head : Nat) (q : List MtMsg) : Nat → Nat → MtIPropFor Extra
  | _, 0 => iprop(emp)
  | i, n + 1 =>
    let rel := (i + cap - head) % cap
    iprop((match q[rel]? with
           | some m => ptsToMsg (slotAddr buf i) (.own 1) m
           | none => ∃ m : MtMsg, ptsToMsg (slotAddr buf i) (.own 1) m) ∗
          ringSlotsRange buf cap head q (i + 1) n)

/-- Full `cap`-slot ring buffer at `buf` with FIFO active messages `q` starting at `head`. -/
public def ringSlots {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap head : Nat) (q : List MtMsg) : MtIPropFor Extra :=
  ringSlotsRange buf cap head q 0 cap

private def ringSlotProp {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap head : Nat) (q : List MtMsg) (i : Nat) : MtIPropFor Extra :=
  match q[(i + cap - head) % cap]? with
  | some m => ptsToMsg (slotAddr buf i) (.own 1) m
  | none => iprop(∃ m : MtMsg, ptsToMsg (slotAddr buf i) (.own 1) m)

private theorem ringSlotsRange_succ {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap head : Nat) (q : List MtMsg) (i n : Nat) :
    ringSlotsRange (Extra := Extra) buf cap head q i (n + 1) =
      iprop(ringSlotProp buf cap head q i ∗ ringSlotsRange buf cap head q (i + 1) n) := rfl

private theorem ringSlotsRange_congr {Extra : Nat → Iris.GFunctor}
    {buf : BitVec 64} {cap h1 h2 : Nat} {q1 q2 : List MtMsg} :
    ∀ (i n : Nat),
      (∀ j, i ≤ j → j < i + n →
        ringSlotProp (Extra := Extra) buf cap h1 q1 j = ringSlotProp buf cap h2 q2 j) →
      ringSlotsRange (Extra := Extra) buf cap h1 q1 i n =
        ringSlotsRange buf cap h2 q2 i n
  | _, 0, _ => rfl
  | i, n + 1, h => by
    rw [ringSlotsRange_succ, ringSlotsRange_succ, h i (Nat.le_refl i) (by omega),
      ringSlotsRange_congr (i + 1) n (fun j hj1 hj2 => h j (by omega) (by omega))]

private theorem ringSlotsRange_focus {Extra : Nat → Iris.GFunctor}
    {buf : BitVec 64} {cap h1 h2 : Nat} {q1 q2 : List MtMsg} {k : Nat} :
    ∀ (i n : Nat),
      i ≤ k → k < i + n →
      (∀ j, i ≤ j → j < i + n → j ≠ k →
        ringSlotProp (Extra := Extra) buf cap h1 q1 j = ringSlotProp buf cap h2 q2 j) →
      ringSlotsRange (Extra := Extra) buf cap h1 q1 i n ⊢
        iprop(ringSlotProp buf cap h1 q1 k ∗
              (ringSlotProp buf cap h2 q2 k -∗ ringSlotsRange buf cap h2 q2 i n))
  | _, 0, hk1, hk2, _ => by omega
  | i, n + 1, hk1, hk2, hother => by
    rw [ringSlotsRange_succ]
    by_cases heq : i = k
    · subst heq
      have hrest : ringSlotsRange (Extra := Extra) buf cap h1 q1 (i + 1) n =
          ringSlotsRange buf cap h2 q2 (i + 1) n :=
        ringSlotsRange_congr (i + 1) n (fun j hj1 hj2 => hother j (by omega) (by omega) (by omega))
      rw [hrest]
      mt_start as ⟨hCur, hRest⟩
      mt_splitl [hCur]
      · mt_exact hCur
      · mt_intro hNew
        rw [ringSlotsRange_succ]
        mt_splitl [hNew]
        · mt_exact hNew
        · mt_exact hRest
    · have ih := ringSlotsRange_focus (Extra := Extra) (buf := buf) (cap := cap)
        (h1 := h1) (h2 := h2) (q1 := q1) (q2 := q2) (k := k) (i + 1) n (by omega) (by omega)
        (fun j hj1 hj2 hjk => hother j (by omega) (by omega) hjk)
      have hhd := hother i (Nat.le_refl i) (by omega) heq
      rw [hhd]
      mt_start as ⟨hHd, hRest⟩
      mt_apply (entails_cut ih)
      mt_splitl [hRest]
      · mt_exact hRest
      · mt_intro ⟨hK, hBack⟩
        mt_splitl [hK]
        · mt_exact hK
        · mt_intro hNew
          rw [ringSlotsRange_succ]
          mt_specialize hBack with hNew
          mt_splitl [hHd]
          · mt_exact hHd
          · mt_exact hBack

private theorem ringSlotsRange_of_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap : Nat) :
    ∀ (i n : Nat) (bs : List (BitVec 8)),
      bs.length = 24 * n → 24 * n ≤ 2 ^ 64 →
      ptsToBytes (Extra := Extra) (slotAddr buf i) (.own 1) bs ⊢
        ringSlotsRange buf cap 0 [] i n
  | _, 0, _, _, _ => by
    simp only [ringSlotsRange]
    mt_start; mt_frame
  | i, n + 1, bs, hlen, hbound => by
    have hsplit := ptsToBytes_split_at (Extra := Extra) (slotAddr buf i) (.own 1) bs 24
      (by omega) (by omega)
    have htake_len : (bs.take 24).length = 24 := by simp [List.length_take]; omega
    have hdrop_len : (bs.drop 24).length = 24 * n := by simp [List.length_drop]; omega
    have hnext_addr : slotAddr buf i + 24#64 = slotAddr buf (i + 1) := by
      unfold slotAddr
      have : BitVec.ofNat 64 (24 * i) + 24#64 = BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
      rw [BitVec.add_assoc, this]
    rw [ringSlotsRange_succ, hsplit, hnext_addr]
    refine sep_mono ?_ (ringSlotsRange_of_ptsToBytes buf cap (i + 1) n (bs.drop 24) hdrop_len (by omega))
    unfold ringSlotProp
    simp only [List.getElem?_nil]
    exact ptsToMsg_of_ptsToBytes24 (slotAddr buf i) (.own 1) (bs.take 24) htake_len

/-- Convert a raw `24 * cap`-byte array `ptsToBytes buf (.own 1) bs` into an empty `ringSlots`. -/
public theorem ringSlots_of_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 24 * cap) (hbound : 24 * cap ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) buf (.own 1) bs ⊢ ringSlots buf cap 0 [] := by
  have h0 : slotAddr buf 0 = buf := by simp [slotAddr]
  unfold ringSlots
  have h := ringSlotsRange_of_ptsToBytes (Extra := Extra) buf cap 0 cap bs hlen hbound
  rwa [h0] at h

private theorem ring_rel_tail {cap head len : Nat}
    (_hcap : 0 < cap) (hhead : head < cap) (hlen : len < cap) :
    ((head + len) % cap + cap - head) % cap = len := by
  by_cases h : head + len < cap
  · rw [Nat.mod_eq_of_lt h, show head + len + cap - head = len + cap by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlen]
  · have hlt : head + len - cap < cap := by omega
    have hmod : (head + len) % cap = head + len - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have heq : head + len - cap + cap - head = len := by omega
    rw [heq, Nat.mod_eq_of_lt hlen]

private theorem ring_rel_ne_tail {cap head len j : Nat}
    (_hcap : 0 < cap) (hhead : head < cap) (_hlen : len < cap) (hj : j < cap)
    (hne : j ≠ (head + len) % cap) :
    (j + cap - head) % cap ≠ len := by
  intro heq
  apply hne
  by_cases hjh : head ≤ j
  · have hmod : (j + cap - head) % cap = j - head := by
      rw [show j + cap - head = (j - head) + cap by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at heq
    rw [show head + len = j by omega, Nat.mod_eq_of_lt hj]
  · have hmod : (j + cap - head) % cap = j + cap - head :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at heq
    rw [show head + len = j + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Extract the free tail slot `tail = (head + q.length) % cap` from `ringSlots`, returning a wand
    that writes `msg` into that slot and yields `ringSlots buf cap head (q ++ [msg])`. -/
public theorem ringSlots_push_focus {Extra : Nat → Iris.GFunctor}
    {buf : BitVec 64} {cap head : Nat} {q : List MtMsg} (msg : MtMsg)
    (hcap : 0 < cap) (hhead : head < cap) (hlen : q.length < cap) :
    let tail := (head + q.length) % cap
    ringSlots (Extra := Extra) buf cap head q ⊢
      iprop((∃ old : MtMsg, ptsToMsg (slotAddr buf tail) (.own 1) old) ∗
            (ptsToMsg (slotAddr buf tail) (.own 1) msg -∗
              ringSlots buf cap head (q ++ [msg]))) := by
  intro tail
  have htail_lt : tail < cap := Nat.mod_lt _ hcap
  have hrel_tail : (tail + cap - head) % cap = q.length := ring_rel_tail hcap hhead hlen
  have hfocus := ringSlotsRange_focus (Extra := Extra) (buf := buf) (cap := cap)
    (h1 := head) (h2 := head) (q1 := q) (q2 := q ++ [msg]) (k := tail) 0 cap (Nat.zero_le _)
    (by omega) fun j _ hj hne => by
      unfold ringSlotProp
      have hrel_ne : (j + cap - head) % cap ≠ q.length :=
        ring_rel_ne_tail hcap hhead hlen (by omega) hne
      have hget : (q ++ [msg])[(j + cap - head) % cap]? = q[(j + cap - head) % cap]? := by
        by_cases hlt : (j + cap - head) % cap < q.length
        · rw [List.getElem?_append_left hlt]
        · have hge : q.length + 1 ≤ (j + cap - head) % cap := by omega
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      rw [hget]
  have hold : ringSlotProp (Extra := Extra) buf cap head q tail =
      iprop(∃ old : MtMsg, ptsToMsg (slotAddr buf tail) (.own 1) old) := by
    unfold ringSlotProp
    simp only [hrel_tail, List.getElem?_eq_none (Nat.le_refl _)]
  have hnew : ringSlotProp (Extra := Extra) buf cap head (q ++ [msg]) tail =
      ptsToMsg (slotAddr buf tail) (.own 1) msg := by
    unfold ringSlotProp
    have hget : (q ++ [msg])[q.length]? = some msg := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    simp only [hrel_tail, hget]
  unfold ringSlots
  rw [hold, hnew] at hfocus
  exact hfocus

private theorem ring_rel_pop_head {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) :
    (head + cap - (head + 1) % cap) % cap = cap - 1 := by
  by_cases h : head + 1 < cap
  · rw [Nat.mod_eq_of_lt h, show head + cap - (head + 1) = cap - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  · have heq : head + 1 = cap := by omega
    rw [heq, Nat.mod_self, show head + cap - 0 = (cap - 1) + cap by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem ring_rel_pop_other {cap head j : Nat}
    (_hcap : 0 < cap) (hhead : head < cap) (hj : j < cap) (hne : j ≠ head) :
    (j + cap - (head + 1) % cap) % cap + 1 = (j + cap - head) % cap := by
  by_cases h : head + 1 < cap
  · rw [Nat.mod_eq_of_lt h]
    by_cases hjh : head < j
    · have h1 : (j + cap - (head + 1)) % cap = j - head - 1 := by
        rw [show j + cap - (head + 1) = (j - head - 1) + cap by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (j + cap - head) % cap = j - head := by
        rw [show j + cap - head = (j - head) + cap by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have h1 : (j + cap - (head + 1)) % cap = j + cap - head - 1 :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (j + cap - head) % cap = j + cap - head :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
  · have heq : head + 1 = cap := by omega
    rw [heq, Nat.mod_self]
    have h1 : (j + cap - 0) % cap = j := by
      rw [show j + cap - 0 = j + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h2 : (j + cap - head) % cap = j + 1 := by
      rw [show j + cap - head = j + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]

/-- Extract the head message slot from a non-empty `ringSlots buf cap head (m :: q')`, returning a
    wand that puts the slot back as free and advances the head index to `(head + 1) % cap`. -/
public theorem ringSlots_pop_focus {Extra : Nat → Iris.GFunctor}
    {buf : BitVec 64} {cap head : Nat} {m : MtMsg} {q' : List MtMsg}
    (hcap : 0 < cap) (hhead : head < cap) (hlen : (m :: q').length ≤ cap) :
    ringSlots (Extra := Extra) buf cap head (m :: q') ⊢
      iprop(ptsToMsg (slotAddr buf head) (.own 1) m ∗
            (ptsToMsg (slotAddr buf head) (.own 1) m -∗
              ringSlots buf cap ((head + 1) % cap) q')) := by
  have hfocus := ringSlotsRange_focus (Extra := Extra) (buf := buf) (cap := cap)
    (h1 := head) (h2 := (head + 1) % cap) (q1 := m :: q') (q2 := q') (k := head) 0 cap
    (Nat.zero_le _) (by omega) fun j _ hj hne => by
      unfold ringSlotProp
      have hrel := ring_rel_pop_other hcap hhead (by omega) hne
      rw [← hrel]
      simp only [List.getElem?_cons_succ]
  have hold : ringSlotProp (Extra := Extra) buf cap head (m :: q') head =
      ptsToMsg (slotAddr buf head) (.own 1) m := by
    unfold ringSlotProp
    have h0 : (head + cap - head) % cap = 0 := by
      rw [show head + cap - head = cap by omega, Nat.mod_self]
    simp only [h0, List.getElem?_cons_zero]
  have hnew : ringSlotProp (Extra := Extra) buf cap ((head + 1) % cap) q' head =
      iprop(∃ x : MtMsg, ptsToMsg (slotAddr buf head) (.own 1) x) := by
    unfold ringSlotProp
    have hrel := ring_rel_pop_head hcap hhead
    have hnone : q'[cap - 1]? = none := List.getElem?_eq_none (by simp at hlen; omega)
    simp only [hrel, hnone]
  unfold ringSlots
  rw [hold, hnew] at hfocus
  mt_start as hR
  mt_apply (entails_cut hfocus)
  mt_splitl [hR]
  · mt_exact hR
  · mt_intro ⟨hSlot, hBack⟩
    mt_splitl [hSlot]
    · mt_exact hSlot
    · mt_intro hSlot'
      mt_apply hBack
      mt_exists m
      mt_exact hSlot'

/-- Resource protected by the channel's internal spinlock `N_mu`: owns all ring metadata fields
    (`head`, `tail`, `count`, `cap`, `closed`, `buf`), all `cap` slots in `ringSlots`, and the
    caller's higher-order ghost invariant `UserGhost q closed`. -/
public def chanLockBody {Extra : Nat → Iris.GFunctor}
    (ch buf : BitVec 64) (cap : Nat) (UserGhost : List MtMsg → Bool → MtIPropFor Extra) :
    MtIPropFor Extra :=
  iprop(∃ (head tail : Nat) (q : List MtMsg) (closed : Bool),
    ⌜0 < cap ∧ cap < 2 ^ 31 ∧ head < cap ∧ tail < cap ∧ q.length ≤ cap ∧
      tail = (head + q.length) % cap⌝ ∗
    ptsTo32 (ch + 4#64) (.own 1) (BitVec.ofNat 32 head) ∗
    ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 tail) ∗
    ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 q.length) ∗
    ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
    ptsTo32 (ch + 20#64) (.own 1) (if closed then 1#32 else 0#32) ∗
    ptsTo64 (ch + 32#64) (.own 1) buf ∗
    ringSlots buf cap head q ∗
    UserGhost q closed)

/-- Separate invariant `N_seq` owning the futex sequence word `ch->seq` at `ch + 24`, allowing
    atomic `LDAR`, `LDADDL`, and `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE` without re-opening
    the channel spinlock invariant `N_mu`. -/
public def chanSeqInv {Extra : Nat → Iris.GFunctor}
    (N_seq : AtomSep.MtIris.Namespace) (ch : BitVec 64) : MtIPropFor Extra :=
  iprop(⌜(ch + 24#64).toNat % 4 = 0 ∧ (ch + 24#64).toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
        inv N_seq.mask (∃ v : BitVec 32, ptsTo32 (ch + 24#64) (.own 1) v))

public instance instPersistentChanSeqInv {Extra : Nat → Iris.GFunctor}
    (N_seq : AtomSep.MtIris.Namespace) (ch : BitVec 64) :
    Persistent (chanSeqInv (Extra := Extra) N_seq ch) := by
  unfold chanSeqInv
  infer_instance

/-- Higher-order Iris invariant for a compiled `mt_chan_t` bounded MPMC channel at `ch` backed by
    a `cap`-slot `mt_msg_t` ring buffer at `buf`. -/
public def CompiledChanInv {Extra : Nat → Iris.GFunctor}
    (N_mu N_seq : AtomSep.MtIris.Namespace) (ch buf : BitVec 64) (cap : Nat)
    (UserGhost : List MtMsg → Bool → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜N_mu.mask ## N_seq.mask⌝ ∗
        CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost) ∗
        chanSeqInv N_seq ch)

public instance instPersistentCompiledChanInv {Extra : Nat → Iris.GFunctor}
    (N_mu N_seq : AtomSep.MtIris.Namespace) (ch buf : BitVec 64) (cap : Nat)
    (UserGhost : List MtMsg → Bool → MtIPropFor Extra) :
    Persistent (CompiledChanInv (Extra := Extra) N_mu N_seq ch buf cap UserGhost) := by
  unfold CompiledChanInv
  infer_instance

/-- Allocate `CompiledChanInv N_mu N_seq ch buf cap UserGhost` from an initialized `mt_chan_t`
    (as produced by `mt_chan_init_spec`), an empty `ringSlots buf cap 0 []`, and the initial
    `UserGhost [] false`. -/
public theorem compiledChan_alloc {Extra : Nat → Iris.GFunctor}
    (N_mu N_seq : AtomSep.MtIris.Namespace) (E : CoPset) {ch buf : BitVec 64} {cap : Nat}
    (UserGhost : List MtMsg → Bool → MtIPropFor Extra)
    (hdisj : N_mu.mask ## N_seq.mask)
    (hch_align : ch.toNat % 4 = 0)
    (hseq_va : (ch + 24#64).toNat + 4 ≤ USER_VA_LIMIT)
    (hcap_pos : 0 < cap) (hcap_lt : cap < 2 ^ 31) :
    Iris.BI.Entails
      iprop(ptsTo32 (Extra := Extra) ch (.own 1) 0#32 ∗
            ptsTo32 (ch + 4#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
            ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 24#64) (.own 1) 0#32 ∗
            ptsTo64 (ch + 32#64) (.own 1) buf ∗
            ringSlots buf cap 0 [] ∗
            UserGhost [] false)
      (Iris.fupd E E (CompiledChanInv N_mu N_seq ch buf cap UserGhost)) := by
  have hseq_align : (ch + 24#64).toNat % 4 = 0 := mod4_add hch_align (by decide)
  have hbody : iprop(ptsTo32 (Extra := Extra) (ch + 4#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
        ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
        ptsTo64 (ch + 32#64) (.own 1) buf ∗
        ringSlots buf cap 0 [] ∗
        UserGhost [] false) ⊢ chanLockBody ch buf cap UserGhost := by
    unfold chanLockBody
    mt_start as ⟨h4, ⟨h8, ⟨h12, ⟨h16, ⟨h20, ⟨h32, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩
    mt_exists 0, 0, ([] : List MtMsg), false
    mt_splitl []
    · mt_pure; exact ⟨hcap_pos, hcap_lt, hcap_pos, hcap_pos, Nat.zero_le _, by simp⟩
    · mt_frame
  have hlock : Iris.BI.Entails
      iprop(ptsTo32 (Extra := Extra) ch (.own 1) 0#32 ∗
            ptsTo32 (ch + 4#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
            ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
            ptsTo64 (ch + 32#64) (.own 1) buf ∗
            ringSlots buf cap 0 [] ∗
            UserGhost [] false)
      (Iris.fupd E E (CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost))) :=
    (sep_mono .rfl hbody).trans
      (compiledSpinLock_alloc N_mu E (chanLockBody ch buf cap UserGhost) hch_align)
  have hseq : Iris.BI.Entails (ptsTo32 (Extra := Extra) (ch + 24#64) (.own 1) 0#32)
      (Iris.fupd E E (chanSeqInv N_seq ch)) := by
    have h1 : Iris.BI.Entails (ptsTo32 (Extra := Extra) (ch + 24#64) (.own 1) 0#32)
        (BIBase.later iprop(∃ v : BitVec 32, ptsTo32 (ch + 24#64) (.own 1) v)) := by
      mt_start as hPt; mt_modintro; mt_exists (0#32 : BitVec 32); mt_exact hPt
    refine (h1.trans (inv_alloc_ns N_seq E _)).trans (AtomSep.MtIris.fupd_mono ?_)
    unfold chanSeqInv
    exact pure_intro_sep_l ⟨hseq_align, hseq_va⟩
  mt_start as ⟨h0, ⟨h4, ⟨h8, ⟨h12, ⟨h16, ⟨h20, ⟨h24, ⟨h32, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hlock)
  mt_splitl [h0, h4, h8, h12, h16, h20, h32, hRing, hUG]
  · mt_frame
  · mt_intro hLockFupd
    mt_mod hLockFupd as hLockInv
    mt_apply (entails_cut hseq)
    mt_splitl [h24]
    · mt_exact h24
    · mt_intro hSeqFupd
      mt_mod hSeqFupd as hSeqInv
      mt_modintro
      unfold CompiledChanInv
      mt_splitl []
      · mt_pure; exact hdisj
      · mt_frame

/-! ## 2. Machine-Code Word Templates & `MtAtoms` Kernel Match -/

/-- Exact machine words of `mt_mutex_lock` (4 instructions, relocation-free). -/
@[expose] public def mtMutexLockWords : List (BitVec 32) :=
  [ 0x52800028#32, 0xb8a88009#32, 0x35ffffe9#32, 0xd65f03c0#32 ]

/-- Exact machine words of `mt_mutex_unlock` (2 instructions, relocation-free). -/
@[expose] public def mtMutexUnlockWords : List (BitVec 32) :=
  [ 0x889ffc1f#32, 0xd65f03c0#32 ]

/-- Exact machine words of `mt_chan_init` (5 instructions, relocation-free). -/
@[expose] public def mtChanInitWords : List (BitVec 32) :=
  [ 0xa9007c1f#32, 0xb9001002#32, 0xf801401f#32, 0xf9001001#32, 0xd65f03c0#32 ]

/-- Parameterized machine words of `mt_chan_send` with call words `(b1, b2, b3, b4)`. -/
@[expose] public def mtChanSendWordsWith (b1 b2 b3 b4 : BitVec 32) : List (BitVec 32) :=
  [ 0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
    0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32,
    b1,
    0x2941a668#32, 0x6b09011f#32, 0x54000203#32, 0x91006278#32,
    0x88dfff17#32, 0xaa1303e0#32,
    b2,
    0x91006260#32, 0x52801001#32, 0xaa1703e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32, 0xaa1303e0#32,
    b3,
    0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32, 0xb9400a6a#32,
    0x5280030b#32, 0xf940126c#32, 0x11000508#32, 0xaa1303e0#32,
    0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32, 0x1a8a07e9#32,
    0xa9005576#32, 0xf9000974#32, 0x91006274#32, 0x29012269#32,
    0x52800028#32, 0xb8680288#32,
    b4,
    0xaa1403e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32,
    0xf84407fe#32, 0xd65f03c0#32 ]

/-- Exact linked machine words of `mt_chan_send` at `sendPc` calling `lockPc` and `unlockPc`. -/
@[expose] public def mtChanSendWords (sendPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  mtChanSendWordsWith
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x20#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x3c#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x5c#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0xa8#64) unlockPc)

/-- Parameterized machine words of `mt_chan_recv` with call words `(b1, b2, b3, b4)`. -/
@[expose] public def mtChanRecvWordsWith (b1 b2 b3 b4 : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32,
    b1,
    0xb9400e68#32, 0x350001e8#32, 0xb9401668#32, 0x35000548#32,
    0x91006268#32, 0xaa1303e0#32, 0x88dffd15#32,
    b2,
    0x91006260#32, 0x52801001#32, 0xaa1503e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32, 0xaa1303e0#32, 0x17fffff0#32,
    0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
    0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
    0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
    0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
    0x1a8907e9#32, 0xb9000669#32, 0xb87402a8#32,
    b3,
    0xaa1503e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32,
    0xd65f03c0#32, 0xaa1303e0#32,
    b4,
    0x2a1f03f4#32, 0x17fffff9#32 ]

/-- Exact linked machine words of `mt_chan_recv` at `recvPc` calling `lockPc` and `unlockPc`. -/
@[expose] public def mtChanRecvWords (recvPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  mtChanRecvWordsWith
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x10#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x30#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xa0#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xcc#64) unlockPc)

/-- Parameterized machine words of `mt_chan_close` with call words `(b1, b2)`. -/
@[expose] public def mtChanCloseWordsWith (b1 b2 : BitVec 32) : List (BitVec 32) :=
  [ 0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32,
    b1,
    0x52800028#32, 0x91006274#32, 0xaa1303e0#32, 0xb9001668#32,
    0xb8680288#32,
    b2,
    0xaa1403e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32 ]

/-- Exact linked machine words of `mt_chan_close` at `closePc` calling `lockPc` and `unlockPc`. -/
@[expose] public def mtChanCloseWords (closePc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  mtChanCloseWordsWith
    (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x0c#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x24#64) unlockPc)

-- Kernel-checked consistency against the generated `MtAtoms` (private import).
private theorem mt_mutex_lock_match :
    Mt.mt_mutex_lockAtom.bytes = wordsToBytes mtMutexLockWords ∧
    Mt.mt_mutex_lockAtom.relocs = [] := by decide

private theorem mt_mutex_unlock_match :
    Mt.mt_mutex_unlockAtom.bytes = wordsToBytes mtMutexUnlockWords ∧
    Mt.mt_mutex_unlockAtom.relocs = [] := by decide

private theorem mt_chan_init_match :
    Mt.mt_chan_initAtom.bytes = wordsToBytes mtChanInitWords ∧
    Mt.mt_chan_initAtom.relocs = [] := by decide

private theorem mt_chan_send_match :
    Mt.mt_chan_sendAtom.bytes =
      wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32) ∧
    Mt.mt_chan_sendAtom.relocs =
      [ { offset := 0x20, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 }
      , { offset := 0x3c, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 }
      , { offset := 0x5c, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 }
      , { offset := 0xa8, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ] := by
  decide

private theorem mt_chan_recv_match :
    Mt.mt_chan_recvAtom.bytes =
      wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32) ∧
    Mt.mt_chan_recvAtom.relocs =
      [ { offset := 0x10, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 }
      , { offset := 0x30, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 }
      , { offset := 0xa0, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 }
      , { offset := 0xcc, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ] := by
  decide

private theorem mt_chan_close_match :
    Mt.mt_chan_closeAtom.bytes =
      wordsToBytes (mtChanCloseWordsWith 0x94000000#32 0x94000000#32) ∧
    Mt.mt_chan_closeAtom.relocs =
      [ { offset := 0x0c, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 }
      , { offset := 0x24, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ] := by
  decide

/-! ## 3. Shared Step Helpers (`BL`, `chanSeqInv`, `mt_mutex_lock/unlock`, `mt_chan_init`) -/

private theorem wpStop_bl_branchWord {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc dest : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc dest) :
    iprop(codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E pc := by
  have hdec : Arm64.decode (Arm64.Obj.branchWord 0x94000000#32 pc dest) =
      some (.bl (dest - pc)) :=
    AtomSep.decode_branchWord_bl (w := 0x94000000#32) (by decide) hrange
  have heval : evalPureWord? pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) rb =
      some (dest, { rb with x30 := pc + 4#64 }) := by
    have hpc : pc + (dest - pc) = dest := by bv_omega
    dsimp only [evalPureWord?]
    rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
      wpStop prog stop tid E dest))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR
  mt_exact hK

private theorem wpStop_chanSeq_ldar {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {word : BitVec 32} {rn rt : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ch + 24#64)
    (hsub : N_seq.mask ⊆ E) :
    iprop(chanSeqInv (Extra := Extra) N_seq ch ∗ codeWord pc word ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  unfold chanSeqInv
  refine sep_assoc.mp.trans (wand_elim (pure_elim' fun hseq => wand_intro (sep_elim_right.trans ?_)))
  conv => rhs; rw [← wpModeStop_div]
  refine wpModeStop_step_inv (m := .div)
    (I := iprop(∃ v : BitVec 32, ptsTo32 (ch + 24#64) (.own 1) v))
    (R := iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
        wpStop prog stop tid E (pc + 4#64))))
    hsub (by mt_start as ⟨#hInv, ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩; mt_frame) ?_
  refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
  refine wpOneStepModeStop_timeless_step (A := ptsTo32 (ch + 24#64) (.own 1) v)
    (R := iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
        wpStop prog stop tid E (pc + 4#64)))) .rfl ?_
  refine wpOneStepModeStop_div_run_of_tot
    (wpOneStep_ldar32 (Extra := Extra) (dq := .own 1) (v := v) halign hdec hrn hea hseq.1)
    (R := iprop(∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨hPt, ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩; mt_frame) ?_
  rw [threadContOf_runnable, wpModeStop_div]
  refine Entails.trans ?_ Iris.fupd_intro
  mt_start as ⟨hLc, ⟨⟨hR, hPt⟩, hK⟩⟩
  mt_splitl [hPt]
  · mt_modintro; mt_exists v; mt_exact hPt
  · mt_specialize hK with %v hLc hR; mt_exact hK

private theorem wpStop_chanSeq_ldaddl {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {word : BitVec 32} {rs rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .ADD .W32 false true rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ch + 24#64)
    (hsub : N_seq.mask ⊆ E) :
    iprop(mtCpuLse ∗ chanSeqInv (Extra := Extra) N_seq ch ∗ codeWord pc word ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗ exclMonAt tid none -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  unfold chanSeqInv
  mt_start as ⟨#hLse, ⟨⟨%hseq, #hInv⟩, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hK⟩⟩⟩⟩⟩⟩
  conv => rhs; rw [← wpModeStop_div]
  mt_apply (wpModeStop_step_inv (m := .div)
    (I := iprop(∃ v : BitVec 32, ptsTo32 (ch + 24#64) (.own 1) v))
    (R := iprop(mtCpuLse ∗ codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗ exclMonAt tid none -∗
        wpStop prog stop tid E (pc + 4#64))))
    hsub .rfl ?_)
  · mt_frame
  · refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 (ch + 24#64) (.own 1) v)
      (R := iprop(mtCpuLse ∗ codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
          regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗ exclMonAt tid none -∗
          wpStop prog stop tid E (pc + 4#64)))) .rfl ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_atomicRmw32 (Extra := Extra) (old := v) (r := r) halign hdec hrn hea hseq.1)
      (R := iprop(∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗ exclMonAt tid none -∗
        wpStop prog stop tid E (pc + 4#64)))
      (by mt_start as ⟨hPt, ⟨#hLse, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
    rw [threadContOf_runnable, wpModeStop_div]
    refine Entails.trans ?_ Iris.fupd_intro
    mt_start as ⟨hLc, ⟨⟨hR, ⟨hPt, hEx⟩⟩, hK⟩⟩
    mt_splitl [hPt]
    · mt_modintro
      mt_exists ((evalAtomicOp .ADD .W32 (v.zeroExtend 64) (rb.readReg64 rs)).truncate 32)
      mt_exact hPt
    · mt_specialize hK with %v hLc hR hEx; mt_exact hK

private theorem wpStop_chanSeq_futex_wait {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = ch + 24#64)
    (hsub : N_seq.mask ⊆ E) :
    iprop(chanSeqInv (Extra := Extra) N_seq ch ∗ (£ 1 : MtIPropFor Extra) ∗
          codeWord pc svc0WordU ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F ∗
          (∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x0 := ret } -∗ F -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  unfold chanSeqInv
  refine sep_assoc.mp.trans (wand_elim (pure_elim' fun hseq => wand_intro (sep_elim_right.trans ?_)))
  refine wpStop_futex_wait_inv_lc (dq := .own 1)
    (I := iprop(∃ v : BitVec 32, ptsTo32 (ch + 24#64) (.own 1) v))
    (R := iprop(F ∗ (∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid { rb with x0 := ret } -∗ F -∗ wpStop prog stop tid E (pc + 4#64))))
    hthreads halign hnr hop htimeout huaddr hseq.1 hseq.2 hsub
    (by mt_start as ⟨#hInv, ⟨hLc, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hF, hK⟩⟩⟩⟩⟩⟩; mt_frame)
    (by mt_start as hI; mt_cases hI as ⟨%v, hPt⟩; mt_exists v; mt_splitl [hPt]
        · mt_exact hPt
        · mt_intro hPt'; mt_exists v; mt_exact hPt')
    (fun ret _ => by
      mt_start as ⟨hLc, ⟨hR, ⟨hF, hK⟩⟩⟩
      mt_specialize hK with %ret hLc hR hF; mt_exact hK)

private theorem wpStop_chanSeq_futex_wake {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = ch + 24#64) :
    iprop(chanSeqInv (Extra := Extra) N_seq ch ∗
          codeWord pc svc0WordU ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F ∗
          (∀ n : Nat, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } -∗ F -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  unfold chanSeqInv
  refine sep_assoc.mp.trans (wand_elim (pure_elim' fun hseq => wand_intro (sep_elim_right.trans ?_)))
  refine wpStop_futex_wake_private_lc hthreads halign hnr hop huaddr hseq.1 hseq.2
    (F := iprop(F ∗ (∀ n : Nat, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } -∗ F -∗
      wpStop prog stop tid E (pc + 4#64))))
    (by mt_start as ⟨_, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hF, hK⟩⟩⟩⟩⟩; mt_frame)
    (fun n _ => by
      mt_start as ⟨hLc, ⟨hR, ⟨hF, hK⟩⟩⟩
      mt_specialize hK with %n hLc hR hF; mt_exact hK)

/-- Symbolic `CBNZ W9, #-4` (`0x35ffffe9#32`) for `mt_mutex_lock`. -/
private theorem wpStop_cbnz_w9_m4 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x9.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc 0x35ffffe9#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc 0x35ffffe9#32 rb = some (pc - 4#64, rb) := by
    have hneq : ((rb.x9.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    have hpc : pc + 0xfffffffffffffffc#64 = pc - 4#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x35ffffe9#32 = some (.cbz .W32 true .x9 0xfffffffffffffffc#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x9) == 0#64) != true) = true then
      pc + 0xfffffffffffffffc#64 else pc + 4#64, rb) = some (pc - 4#64, rb)
    simp only [hneq, hpc]; rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩; mt_specialize hK with hLc hR; mt_exact hK

/-- Self-contained specification for `mt_mutex_lock(l)` against `CompiledSpinLockInv N l R`
    (arbitrary non-timeless `R`, requires zero input `£ 1`, returns fresh `£ 1` + `R`). -/
public theorem mt_mutex_lock_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {lockPc l : BitVec 64}
    {R F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : lockPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) lockPc mtMutexLockWords ∗
          CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E lockPc := by
  have halign4 : (lockPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have halign8 : (lockPc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have halign12 : (lockPc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw0 : codeWords (Extra := Extra) lockPc mtMutexLockWords ⊢
      codeWord lockPc 0x52800028#32 := codeWords_lookup 0 rfl (by bv_omega)
  have hcw1 : codeWords (Extra := Extra) lockPc mtMutexLockWords ⊢
      codeWord (lockPc + 4#64) 0xb8a88009#32 := codeWords_lookup 1 rfl (by bv_omega)
  have hcw2 : codeWords (Extra := Extra) lockPc mtMutexLockWords ⊢
      codeWord (lockPc + 8#64) 0x35ffffe9#32 := codeWords_lookup 2 rfl (by bv_omega)
  have hcw3 : codeWords (Extra := Extra) lockPc mtMutexLockWords ⊢
      codeWord (lockPc + 12#64) 0xd65f03c0#32 := codeWords_lookup 3 rfl (by bv_omega)
  have hloop : ∀ (rbL : MachineRegs) (rL : ExclRes),
      PreservesCalleeRegs rb rbL → rbL.x0 = l → rbL.x8 = 1#64 →
      iprop(mtCpuLse ∗ codeWords (Extra := Extra) lockPc mtMutexLockWords ∗
            CompiledSpinLockInv N l R ∗ erasedTrace ∗
            (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbL ∗ exclMonAt tid rL ∗ F ∗
            (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
              (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E (lockPc + 4#64) := by
    let P : (MachineRegs × ExclRes) → MtIPropFor Extra := fun p =>
      iprop(⌜PreservesCalleeRegs rb p.1 ∧ p.1.x0 = l ∧ p.1.x8 = 1#64⌝ ∗
            mtCpuLse ∗ codeWords lockPc mtMutexLockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
            (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid p.1 ∗ exclMonAt tid p.2 ∗ F ∗
            (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
              (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
              wpStop prog stop tid E rb.x30))
    have hall : (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(∀ p : MachineRegs × ExclRes, P p -∗ wpStop prog stop tid E (lockPc + 4#64)) := by
      apply mtU_loeb
      mt_start as IH
      mt_intro %p
      mt_intro hP
      dsimp only [P]
      mt_cases hP as ⟨%hcond, ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hLc, ⟨hR, ⟨hEx, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
      rcases hcond with ⟨hpres, hlx0, hlx8⟩
      mt_apply (compiledSpinLock_swpa_step_lc_later (N := N) (l := l) (word := 0xb8a88009#32)
        (acq := true) (rel := false) (rs := .x8) (rn := .x0) (rt := .x9)
        (rb := p.1) (r := p.2) (R := R)
        (P := iprop(mtCpuLse ∗ CompiledSpinLockInv N l R ∗ (£ 1 : MtIPropFor Extra) ∗
          codeWords lockPc mtMutexLockWords ∗ regsOwnAt tid p.1 ∗ exclMonAt tid p.2 ∗ erasedTrace ∗
          BIBase.later iprop(∀ p : MachineRegs × ExclRes, P p -∗ wpStop prog stop tid E (lockPc + 4#64)) ∗
          F ∗ (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
            wpStop prog stop tid E rb.x30)))
        (L := iprop(∀ p : MachineRegs × ExclRes, P p -∗ wpStop prog stop tid E (lockPc + 4#64)))
        (F := iprop(mtCpuLse ∗ codeWords lockPc mtMutexLockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
          F ∗ (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
            wpStop prog stop tid E rb.x30)))
        halign4 (by decide) (by decide)
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hlx0])
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hlx8]) hsub
        (by mt_start as ⟨#hLse, ⟨#hInv, ⟨hLc, ⟨#hCode, ⟨hR, ⟨hEx, ⟨#hEr, ⟨hIH, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
            mt_splitl []
            · mt_exact hLse
            · mt_splitl []
              · mt_exact hInv
              · mt_splitl [hLc]
                · mt_exact hLc
                · mt_splitl []
                  · mt_apply hcw1; mt_exact hCode
                  · mt_frame)
        (fun old => ?_))
      · mt_frame
      have hpc8 : lockPc + 4#64 + 4#64 = lockPc + 8#64 := by bv_omega
      rw [hpc8]
      have hwr : p.1.writeReg .W32 .x9 (old.zeroExtend 64) =
          { p.1 with x9 := old.zeroExtend 64 } := by
        simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
      rw [hwr]
      by_cases hold : old = 0#32
      · subst hold
        simp only [↓reduceIte]
        have heval_cbnz : evalPureWord? (lockPc + 8#64) 0x35ffffe9#32
            { p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 } =
            some (lockPc + 12#64, { p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 }) := by
          have h12 : lockPc + 8#64 + 4#64 = lockPc + 12#64 := by bv_omega
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x35ffffe9#32 = some (.cbz .W32 true .x9 0xfffffffffffffffc#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, h12]
        refine wpStop_step_run_lc (wpOneStep_evalPureWord halign8 heval_cbnz)
          (R := iprop(codeWords lockPc mtMutexLockWords ∗ erasedTrace ∗ exclMonAt tid none ∗
            R ∗ F ∗ (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
              (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
              wpStop prog stop tid E rb.x30)))
          (by mt_start as ⟨_, ⟨hR, ⟨hEx, ⟨hLockR, ⟨_, ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              mt_splitl [hR]
              · mt_splitl []
                · mt_apply hcw2; mt_exact hCode
                · mt_frame
              · mt_frame) ?_
        have hx30 : p.1.x30 = rb.x30 := hpres.x30_eq
        have heval_ret : evalPureWord? (lockPc + 12#64) 0xd65f03c0#32
            { p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 } =
            some (rb.x30, { p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 }) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx30]
        refine wpStop_step_run_lc (wpOneStep_evalPureWord halign12 heval_ret)
          (R := iprop(exclMonAt tid none ∗ R ∗ F ∗
            (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
              (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
              wpStop prog stop tid E rb.x30)))
          (by mt_start as ⟨_, ⟨hR, ⟨#hCode, ⟨#hEr, ⟨hEx, ⟨hLockR, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩
              mt_splitl [hR]
              · mt_splitl []
                · mt_apply hcw3; mt_exact hCode
                · mt_frame
              · mt_frame) ?_
        mt_start as ⟨hLc, ⟨hR, ⟨hEx, ⟨hLockR, ⟨hF, hK⟩⟩⟩⟩⟩
        have hpres' : PreservesCalleeRegs rb { p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 } :=
          hpres.trans (by simp [PreservesCalleeRegs])
        mt_specialize hK with %{ p.1 with x9 := (0#32 : BitVec 32).zeroExtend 64 } %hpres' hLc hR hEx hLockR hF
        mt_exact hK
      · simp only [hold, ↓reduceIte]
        mt_start as ⟨_, ⟨hR, ⟨hEx, ⟨_, ⟨IH, ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        have hnz : ({ p.1 with x9 := old.zeroExtend 64 } : MachineRegs).x9.truncate 32 ≠ 0#32 := by
          simpa using hold
        have hback : (lockPc + 8#64) - 4#64 = lockPc + 4#64 := by bv_omega
        mt_apply (wpStop_cbnz_w9_m4 halign8 hnz)
        mt_splitl []
        · mt_apply hcw2; mt_exact hCode
        · mt_splitl []
          · mt_exact hEr
          · mt_splitl [hR]
            · mt_exact hR
            · mt_intro hLc hR
              rw [hback]
              let p' : MachineRegs × ExclRes := ({ p.1 with x9 := old.zeroExtend 64 }, none)
              mt_specialize IH with %p'
              mt_apply IH
              dsimp only [P, p']
              have hpres' : PreservesCalleeRegs rb { p.1 with x9 := old.zeroExtend 64 } :=
                hpres.trans (by simp [PreservesCalleeRegs])
              mt_splitl []
              · mt_pure; exact ⟨hpres', hlx0, hlx8⟩
              · mt_frame
    intro rbL rL hpres hlx0 hlx8
    have h2 : iprop(mtCpuLse ∗ codeWords (Extra := Extra) lockPc mtMutexLockWords ∗
          CompiledSpinLockInv N l R ∗ erasedTrace ∗
          (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbL ∗ exclMonAt tid rL ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
            wpStop prog stop tid E rb.x30)) ⊢ P (rbL, rL) := by
      dsimp only [P]
      exact pure_intro_sep_l ⟨hpres, hlx0, hlx8⟩
    exact h2.trans (emp_sep.mpr.trans ((sep_mono (hall.trans (forall_elim (rbL, rL))) .rfl).trans
      (wand_elim .rfl)))
  have heval0 : evalPureWord? lockPc 0x52800028#32 rb = some (lockPc + 4#64, { rb with x8 := 1#64 }) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800028#32 = some (.moveWide .W32 .MOVZ .x8 1#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval0)
    (R := iprop(mtCpuLse ∗ codeWords lockPc mtMutexLockWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
      exclMonAt tid r ∗ F ∗
      (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
        (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗ F -∗
        wpStop prog stop tid E rb.x30)))
    (by mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩
        mt_splitl [hR]
        · mt_splitl []
          · mt_apply hcw0; mt_exact hCode
          · mt_frame
        · mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hEx, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (hloop { rb with x8 := 1#64 } r (by simp [PreservesCalleeRegs]) hx0 rfl)
  mt_frame

/-- Self-contained specification for `mt_mutex_unlock(l)` against `CompiledSpinLockInv N l R`
    (arbitrary non-timeless `R`, requires zero `£ 1`). -/
public theorem mt_mutex_unlock_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {unlockPc l : BitVec 64}
    {R F : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : unlockPc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = l) :
    iprop(codeWords (Extra := Extra) unlockPc mtMutexUnlockWords ∗
          CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗ F ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗ F -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E unlockPc := by
  have halign4 : (unlockPc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hcw0 : codeWords (Extra := Extra) unlockPc mtMutexUnlockWords ⊢
      codeWord unlockPc 0x889ffc1f#32 :=
    codeWords_lookup 0 rfl (by bv_omega)
  have hcw1 : codeWords (Extra := Extra) unlockPc mtMutexUnlockWords ⊢
      codeWord (unlockPc + 4#64) 0xd65f03c0#32 :=
    codeWords_lookup 1 rfl (by bv_omega)
  refine compiledSpinLock_stlr_release_step_div (N := N) (l := l) (word := 0x889ffc1f#32)
    (rn := .x0) (rt := .xzr) (rb := rb) (r := r) (R := R) halign (by decide) (by decide)
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0])
    (by simp [MachineRegs.readReg64]) hsub
    (F := iprop(codeWords unlockPc mtMutexUnlockWords ∗ erasedTrace ∗ F ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗ F -∗
        wpStop prog stop tid E rb.x30)))
    (by mt_start as ⟨#hCode, ⟨#hInv, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hLockR, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩
        mt_splitl []
        · mt_exact hInv
        · mt_splitl []
          · mt_apply hcw0; mt_exact hCode
          · mt_frame) ?_
  have heval1 : evalPureWord? (unlockPc + 4#64) 0xd65f03c0#32 rb = some (rb.x30, rb) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xd65f03c0#32 = some (.ret .x30) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign4 heval1)
    (R := iprop(exclMonAt tid none ∗ F ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ exclMonAt tid none -∗ F -∗
        wpStop prog stop tid E rb.x30)))
    (by mt_start as ⟨hR, ⟨hEx, ⟨#hCode, ⟨#hEr, ⟨hF, hK⟩⟩⟩⟩⟩
        mt_splitl [hR]
        · mt_splitl []
          · mt_apply hcw1; mt_exact hCode
          · mt_splitl [hR]
            · mt_exact hR
            · mt_exact hEr
        · mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, ⟨hEx, ⟨hF, hK⟩⟩⟩⟩
  mt_specialize hK with hLc hR hEx hF
  mt_exact hK

/-! ### Pure-Sequential Code-Slice Lift Helpers & `mt_chan_init_spec` -/

private theorem mtCodeBytes_of_codeWords {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (ws : List (BitVec 32)) (hlen : 4 * ws.length ≤ 2 ^ 64) :
    codeWords (Extra := Extra) pc ws ⊢ mtCodeBytes pc (wordsToBytes ws) := by
  induction ws generalizing pc with
  | nil =>
    simp only [codeWords_nil, wordsToBytes, List.flatMap_nil, mtCodeBytes]
    have h1 : atTid mainTid (AtomSep.fragCodeAt pc []) = {} := by
      apply MtMachineFrag.ext
      · funext t
        change (if t == mainTid then AtomSep.MtIris.toThreadCpu (AtomSep.fragCodeAt pc []) else {}) = {}
        split <;> rfl
      · apply AtomSep.LinuxMemFrag.ext
        · funext a; rfl
        · funext a; simp [AtomSep.MtIris.atTid, AtomSep.fragCodeAt]; rfl
        · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    rw [h1, ownMtFrag_unit]
  | cons w ws ih =>
    simp only [codeWords_cons, wordsToBytes, List.flatMap_cons, mtCodeBytes]
    have hlen_ws : 4 * ws.length ≤ 2 ^ 64 := by simp at hlen; omega
    have hlen_tot : (leBytes32 w).length + (ws.flatMap leBytes32).length ≤ 2 ^ 64 := by
      have : (ws.flatMap leBytes32).length = 4 * ws.length := wordsToBytes_length ws
      rw [leBytes32_length, this]; simp at hlen; omega
    rw [AtomSep.fragCodeAt_append hlen_tot, leBytes32_length, atTid_op, ownMtFrag_op, ← codeWord_eq]
    exact sep_mono .rfl (ih (pc + 4#64) hlen_ws)

private def mkFixedPl (pc : BitVec 64) : LinkPlacement :=
  { atomAddr := fun _ => pc, symAddr := fun _ => 0#64, gotSlot := fun _ => 0#64 }

private theorem codeAtomRealizesWords_self_noReloc (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hrel : atom.relocs = []) :
    ∀ (n off : Nat) (bs : List (BitVec 8)),
      codeAtomRealizesWords atom pl base n off bs bs = true
  | 0, _, _ => rfl
  | 1, _, _ => by
    simp [codeAtomRealizesWords, relocSiteAt, hrel]
  | k' + 2, off, bs => by
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt,
      relaxableTlsIePairAt, relocSiteAt, hrel, List.find?_nil, beq_self_eq_true, Bool.true_and]
    exact codeAtomRealizesWords_self_noReloc atom pl base hrel (k' + 1) (off + 4) (bs.drop 4)

private theorem codeAtomRealizesSlice_self_noReloc (atom : CodeAtom) (pc : BitVec 64)
    (hrel : atom.relocs = []) (halign_atom : atom.align = 4)
    (hlen4 : atom.bytes.length % 4 = 0)
    (hpc_align : pc.toNat % 4 = 0)
    (hpc_bound : pc.toNat + atom.bytes.length ≤ 2 ^ 48) :
    codeAtomRealizesSlice atom (mkFixedPl pc) atom.bytes = true := by
  unfold codeAtomRealizesSlice
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    mkFixedPl, halign_atom, Nat.max_self, hrel, List.not_mem_nil, false_implies, implies_true]
  exact ⟨hlen4, trivial, hpc_align, decide_eq_true hpc_bound,
    ⟨trivial, codeAtomRealizesWords_self_noReloc atom (mkFixedPl pc) pc hrel (atom.bytes.length / 4) 0 atom.bytes⟩⟩

private def chanInitSubAtom : CodeAtom :=
  { id := ⟨"mt_chan_init_sub", 0⟩, bytes := wordsToBytes mtChanInitWords, align := 4, relocs := [] }

private theorem codeWords_subslice {Extra : Nat → Iris.GFunctor}
    {pc : BitVec 64} {ws : List (BitVec 32)} (startIdx len : Nat)
    (hfit : startIdx + len ≤ ws.length) :
    codeWords (Extra := Extra) pc ws ⊢
      codeWords (pc + BitVec.ofNat 64 (4 * startIdx)) ((ws.drop startIdx).take len) := by
  have hsplit : ws = ws.take startIdx ++ (ws.drop startIdx).take len ++ ws.drop (startIdx + len) := by
    rw [List.append_assoc]
    have hmid : (ws.drop startIdx).take len ++ ws.drop (startIdx + len) = ws.drop startIdx := by
      rw [show ws.drop (startIdx + len) = (ws.drop startIdx).drop len by
        rw [List.drop_drop, Nat.add_comm], List.take_append_drop]
    rw [hmid, List.take_append_drop]
  have hl1 : (ws.take startIdx).length = startIdx := by simp [List.length_take]; omega
  conv => lhs; rw [hsplit]
  rw [codeWords_append, codeWords_append, hl1]
  mt_start as ⟨⟨_, hMid⟩, _⟩
  mt_exact hMid

/-- Specification for `mt_chan_init(ch, buf, cap)` initializing a 40-byte `mt_chan_t` struct into
    the 7 32-bit fields (`mu`, `head`, `tail`, `count`, `cap`, `closed`, `seq`) and 64-bit `buf`
    pointer ready for `compiledChan_alloc`. -/
public theorem mt_chan_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {initPc ch buf : BitVec 64} {cap : Nat}
    {bs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor Extra}
    (halign : initPc.toNat % 4 = 0)
    (hbound : initPc.toNat + 20 ≤ 2 ^ 48)
    (hx0 : rb.x0 = ch) (hx1 : rb.x1 = buf) (hx2 : rb.x2.truncate 32 = BitVec.ofNat 32 cap)
    (hbs : bs.length = 40) :
    iprop(codeWords (Extra := Extra) initPc mtChanInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ch (.own 1) bs ∗ F ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo32 ch (.own 1) 0#32 -∗
            ptsTo32 (ch + 4#64) (.own 1) 0#32 -∗
            ptsTo32 (ch + 8#64) (.own 1) 0#32 -∗
            ptsTo32 (ch + 12#64) (.own 1) 0#32 -∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
            ptsTo32 (ch + 20#64) (.own 1) 0#32 -∗
            ptsTo32 (ch + 24#64) (.own 1) 0#32 -∗
            ptsTo64 (ch + 32#64) (.own 1) buf -∗
            F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E initPc := by
  let pl := mkFixedPl initPc
  have hreal : codeAtomRealizesSlice chanInitSubAtom pl chanInitSubAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanInitSubAtom initPc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanInitSubAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom chanInitSubAtom pl chanInitSubAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes ch bs (by omega)
  let K : MtIPropFor Extra := iprop(F ∗
    (regsOwnAt tid rb -∗ exclMonAt tid none -∗
      ptsTo32 ch (.own 1) 0#32 -∗
      ptsTo32 (ch + 4#64) (.own 1) 0#32 -∗
      ptsTo32 (ch + 8#64) (.own 1) 0#32 -∗
      ptsTo32 (ch + 12#64) (.own 1) 0#32 -∗
      ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
      ptsTo32 (ch + 20#64) (.own 1) 0#32 -∗
      ptsTo32 (ch + 24#64) (.own 1) 0#32 -∗
      ptsTo64 (ch + 32#64) (.own 1) buf -∗
      F -∗ wpStop Program.pureMem stop tid E rb.x30))
  let pad := (bs.drop 28).take 4
  let expBytes : List (BitVec 8) :=
    leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
    (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
    (pad ++ leBytes64 buf)))))))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanInitSubAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanInitSubAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo ch .full bs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = rb.x30 ∧ rb' = rb))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo ch .full expBytes))) := by
    have hsplit : AtomSep.Entails (AtomSep.ptsTo ch .full bs)
        (AtomSep.sepConj (AtomSep.ptsTo ch .full (bs.take 16))
          (AtomSep.sepConj (AtomSep.ptsTo (ch + 16#64) .full ((bs.drop 16).take 4))
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 20#64) .full ((bs.drop 20).take 8))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 28#64) .full pad)
                (AtomSep.ptsTo (ch + 32#64) .full (bs.drop 32)))))) := by
      have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 4 ++ ((bs.drop 20).take 8 ++
          (pad ++ bs.drop 32))) := by
        have h4 : pad ++ bs.drop 32 = bs.drop 28 := by
          dsimp only [pad]
          rw [show bs.drop 32 = (bs.drop 28).drop 4 by rw [List.drop_drop], List.take_append_drop]
        have h3 : (bs.drop 20).take 8 ++ bs.drop 28 = bs.drop 20 := by
          rw [show bs.drop 28 = (bs.drop 20).drop 8 by rw [List.drop_drop], List.take_append_drop]
        have h2 : (bs.drop 16).take 4 ++ bs.drop 20 = bs.drop 16 := by
          rw [show bs.drop 20 = (bs.drop 16).drop 4 by rw [List.drop_drop], List.take_append_drop]
        rw [h4, h3, h2, List.take_append_drop]
      conv => lhs; rw [hcat]
      have hl1 : (bs.take 16).length = 16 := by simp [hbs]
      have hl2 : ((bs.drop 16).take 4).length = 4 := by simp [hbs]
      have hl3 : ((bs.drop 20).take 8).length = 8 := by simp [hbs]
      have hl4 : pad.length = 4 := by simp [pad, hbs]
      have hl5 : (bs.drop 32).length = 8 := by simp [hbs]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2, hl3, hl4, hl5]), hl1,
          AtomSep.ptsTo_append (by simp [hl2, hl3, hl4, hl5]), hl2,
          AtomSep.ptsTo_append (by simp [hl3, hl4, hl5]), hl3,
          AtomSep.ptsTo_append (by simp [hl4, hl5]), hl4]
      have ha1 : ch + 16#64 + 4#64 = ch + 20#64 := by bv_omega
      have ha2 : ch + 20#64 + 8#64 = ch + 28#64 := by bv_omega
      have ha3 : ch + 28#64 + 4#64 = ch + 32#64 := by bv_omega
      rw [ha1, ha2, ha3]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo ch .full (leBytes64 0#64 ++ leBytes64 0#64))
          (AtomSep.sepConj (AtomSep.ptsTo (ch + 16#64) .full (leBytes32 (BitVec.ofNat 32 cap)))
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 20#64) .full (leBytes64 0#64))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 28#64) .full pad)
                (AtomSep.ptsTo (ch + 32#64) .full (leBytes64 buf))))))
        (AtomSep.ptsTo ch .full expBytes) := by
      have h0 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
      have hpad_len : pad.length = 4 := by simp [pad, hbs]
      dsimp only [expBytes]
      have hcat2 : leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
          (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
          (pad ++ leBytes64 buf))))))) =
          (leBytes64 0#64 ++ leBytes64 0#64) ++ (leBytes32 (BitVec.ofNat 32 cap) ++
          (leBytes64 0#64 ++ (pad ++ leBytes64 buf))) := by
        rw [h0]; simp [List.append_assoc]
      have hj1 := AtomSep.ptsTo_append (addr := ch) (dq := .full)
        (bs1 := leBytes64 0#64 ++ leBytes64 0#64)
        (bs2 := leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes64 0#64 ++ (pad ++ leBytes64 buf)))
        (by simp [leBytes64, leBytes32, hpad_len])
      have hj2 := AtomSep.ptsTo_append (addr := ch + 16#64) (dq := .full)
        (bs1 := leBytes32 (BitVec.ofNat 32 cap))
        (bs2 := leBytes64 0#64 ++ (pad ++ leBytes64 buf))
        (by simp [leBytes64, leBytes32, hpad_len])
      have hj3 := AtomSep.ptsTo_append (addr := ch + 20#64) (dq := .full)
        (bs1 := leBytes64 0#64)
        (bs2 := pad ++ leBytes64 buf)
        (by simp [leBytes64, hpad_len])
      have hj4 := AtomSep.ptsTo_append (addr := ch + 28#64) (dq := .full)
        (bs1 := pad) (bs2 := leBytes64 buf) (by simp [leBytes64, hpad_len])
      have hl16 : (leBytes64 0#64 ++ leBytes64 0#64).length = 16 := by decide
      have hl64 : (leBytes64 0#64).length = 8 := by decide
      have hl32 : (leBytes32 (BitVec.ofNat 32 cap)).length = 4 := leBytes32_length _
      have ha2 : ch + 16#64 + 4#64 = ch + 20#64 := by bv_omega
      have ha3 : ch + 20#64 + 8#64 = ch + 28#64 := by bv_omega
      have ha4 : ch + 28#64 + 4#64 = ch + 32#64 := by bv_omega
      rw [hl16] at hj1; rw [hl32, ha2] at hj2; rw [hl64, ha3] at hj3; rw [hpad_len, ha4] at hj4
      conv => rhs; rw [hcat2, hj1, hj2, hj3, hj4]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rb) _) _
    rw [hx1, hx2]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := initPc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanInitSubAtom pl)
    (P_pre := AtomSep.ptsTo ch .full bs)
    (P_reg := fun pc' rb' => pc' = rb.x30 ∧ rb' = rb)
    (R_post := fun _ _ => AtomSep.ptsTo ch .full expBytes) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hpad_len : pad.length = 4 := by simp [pad, hbs]
      have hexp_len : expBytes.length = 40 := by simp [expBytes, leBytes32, leBytes64, hpad_len]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo ch .full expBytes) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hexp_len] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hbs, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      have hsplit_out : ptsToBytes (Extra := Extra) ch (.own 1) expBytes ⊢
          iprop(ptsTo32 ch (.own 1) 0#32 ∗
                ptsTo32 (ch + 4#64) (.own 1) 0#32 ∗
                ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗
                ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
                ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
                ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
                ptsTo32 (ch + 24#64) (.own 1) 0#32 ∗
                ptsTo64 (ch + 32#64) (.own 1) buf) := by
        dsimp only [expBytes]
        have hs1 := ptsToBytes_append (Extra := Extra) ch (.own 1) (leBytes32 0#32)
          (leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (pad ++ leBytes64 buf))))))) (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs1, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs2 := ptsToBytes_append (Extra := Extra) (ch + 4#64) (.own 1) (leBytes32 0#32)
          (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (pad ++ leBytes64 buf)))))) (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs2, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs3 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64) (.own 1) (leBytes32 0#32)
          (leBytes32 0#32 ++
            (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (pad ++ leBytes64 buf))))) (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs3, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs4 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64 + 4#64) (.own 1) (leBytes32 0#32)
          (leBytes32 (BitVec.ofNat 32 cap) ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++
            (pad ++ leBytes64 buf)))) (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs4, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs5 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64 + 4#64 + 4#64) (.own 1)
          (leBytes32 (BitVec.ofNat 32 cap))
          (leBytes32 0#32 ++ (leBytes32 0#32 ++ (pad ++ leBytes64 buf)))
          (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs5, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs6 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (.own 1)
          (leBytes32 0#32) (leBytes32 0#32 ++ (pad ++ leBytes64 buf))
          (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs6, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs7 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (.own 1)
          (leBytes32 0#32) (pad ++ leBytes64 buf) (by simp [leBytes32, leBytes64, hpad_len])
        rw [hs7, leBytes32_length, ptsToBytes_leBytes32_eq]
        have hs8 := ptsToBytes_append (Extra := Extra) (ch + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (.own 1)
          pad (leBytes64 buf) (by simp [leBytes64, hpad_len])
        rw [hs8, hpad_len, ptsToBytes_leBytes64_eq]
        have ha8 : ch + 4#64 + 4#64 = ch + 8#64 := by bv_omega
        have ha12 : ch + 8#64 + 4#64 = ch + 12#64 := by bv_omega
        have ha16 : ch + 12#64 + 4#64 = ch + 16#64 := by bv_omega
        have ha20 : ch + 16#64 + 4#64 = ch + 20#64 := by bv_omega
        have ha24 : ch + 20#64 + 4#64 = ch + 24#64 := by bv_omega
        have ha28 : ch + 24#64 + 4#64 = ch + 28#64 := by bv_omega
        have ha32 : ch + 28#64 + 4#64 = ch + 32#64 := by bv_omega
        rw [ha8, ha12, ha16, ha20, ha24, ha28, ha32]
        mt_start as ⟨h0, ⟨h4, ⟨h8, ⟨h12, ⟨h16, ⟨h20, ⟨h24, ⟨_, h32⟩⟩⟩⟩⟩⟩⟩⟩
        mt_frame
      mt_start as ⟨⟨hF, hK⟩, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_apply (entails_cut hsplit_out)
      mt_splitl [hMem]
      · mt_exact hMem
      · mt_intro ⟨h0, ⟨h4, ⟨h8, ⟨h12, ⟨h16, ⟨h20, ⟨h24, h32⟩⟩⟩⟩⟩⟩⟩
        mt_specialize hK with hR hEx h0 h4 h8 h12 h16 h20 h24 h32 hF
        mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, chanInitSubAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords initPc mtChanInitWords (by decide))
  mt_exact hCode

/-! ## 4. Shared Call, Futex-Sequence, & Pure-Step Helpers for Channel Operations -/

private theorem wpStop_pure_step_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (by mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR; mt_exact hK

private theorem wpStop_bl_mutex_lock {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu : AtomSep.MtIris.Namespace} {E : CoPset} {pc lockPc ch : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hlockAlign : lockPc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc lockPc)
    (hsub : N_mu.mask ⊆ E)
    (hx0 : rb.x0 = ch) :
    iprop(mtCpuLse ∗ codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x94000000#32 pc lockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          CompiledSpinLockInv N_mu ch R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs { rb with x30 := pc + 4#64 } rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hLse, ⟨#hBl, ⟨#hLockCode, ⟨#hInv, ⟨#hEr, ⟨hR, ⟨hEx, hK⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_bl_branchWord (rb := rb) halign hrange)
  mt_splitl []
  · mt_exact hBl
  · mt_splitl []
    · mt_exact hEr
    · mt_splitl [hR]
      · mt_exact hR
      · mt_intro _ hR
        mt_apply (mt_mutex_lock_spec (rb := { rb with x30 := pc + 4#64 }) (r := r) (R := R)
          (F := iprop(∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs { rb with x30 := pc + 4#64 } rb'),
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗
            wpStop prog stop tid E (pc + 4#64)))
          hlockAlign hsub hx0)
        mt_splitl []; · mt_exact hLse
        mt_splitl []; · mt_exact hLockCode
        mt_splitl []; · mt_exact hInv
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hK]; · mt_exact hK
        mt_intro %rb' %hpres hLc hR hEx hLockR hK
        mt_specialize hK with %rb' %hpres hLc hR hEx hLockR
        mt_exact hK

private theorem wpStop_bl_mutex_unlock {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu : AtomSep.MtIris.Namespace} {E : CoPset} {pc unlockPc ch : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hunlockAlign : unlockPc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc unlockPc)
    (hsub : N_mu.mask ⊆ E)
    (hx0 : rb.x0 = ch) :
    iprop(codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x94000000#32 pc unlockPc) ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledSpinLockInv N_mu ch R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
            exclMonAt tid none -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hBl, ⟨#hUnlockCode, ⟨#hInv, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hLockR, hK⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_bl_branchWord (rb := rb) halign hrange)
  mt_splitl []
  · mt_exact hBl
  · mt_splitl []
    · mt_exact hEr
    · mt_splitl [hR]
      · mt_exact hR
      · mt_intro _ hR
        mt_apply (mt_mutex_unlock_spec (rb := { rb with x30 := pc + 4#64 }) (r := r) (R := R)
          (F := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
            exclMonAt tid none -∗ wpStop prog stop tid E (pc + 4#64)))
          hunlockAlign hsub hx0)
        mt_splitl []; · mt_exact hUnlockCode
        mt_splitl []; · mt_exact hInv
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hLockR]; · mt_exact hLockR
        mt_splitl [hK]; · mt_exact hK
        mt_intro hLc hR hEx hK
        mt_specialize hK with hLc hR hEx
        mt_exact hK

private abbrev futexWakeRegs (rb : MachineRegs) (n : Nat) : MachineRegs :=
  { rb with x0 := BitVec.ofNat 64 n, x1 := 0x81#64, x2 := 0x7fffffff#64, x8 := 0x62#64 }

/-- Step the 5-instruction `FUTEX_WAKE_PRIVATE(ch + 24, 0x7fffffff)` sequence:
    `mov x0, <src>; mov w1, #0x81; mov w2, #0x7fffffff; mov w8, #0x62; svc #0`. -/
private theorem wpStop_futex_wake_seq {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {movX0Word : BitVec 32} {srcReg : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hmov : Arm64.decode movX0Word = some (.logicalShift .W64 .ORR .x0 .xzr srcReg .LSL 0))
    (hsrc : rb.readReg64 srcReg = ch + 24#64) :
    iprop(codeWord (Extra := Extra) pc movX0Word ∗
          codeWord (pc + 4#64) 0x52801021#32 ∗
          codeWord (pc + 8#64) 0x12b00002#32 ∗
          codeWord (pc + 12#64) 0x52800c48#32 ∗
          codeWord (pc + 16#64) 0xd4000001#32 ∗
          chanSeqInv N_seq ch ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ n : Nat, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (futexWakeRegs rb n) -∗
            wpStop Program.pureMem stop tid E (pc + 20#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let rb1 : MachineRegs := { rb with x0 := ch + 24#64 }
  let rb2 : MachineRegs := { rb1 with x1 := 0x81#64 }
  let rb3 : MachineRegs := { rb2 with x2 := 0x7fffffff#64 }
  let rb4 : MachineRegs := { rb3 with x8 := 0x62#64 }
  have he0 : evalPureWord? pc movX0Word rb = some (pc + 4#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [hmov]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      hsrc, rb1]
    simp [MachineRegs.readReg64]
  have he1 : evalPureWord? (pc + 4#64) 0x52801021#32 rb1 = some (pc + 8#64, rb2) := by
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52801021#32 = some (.moveWide .W32 .MOVZ .x1 0x81#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h8, rb2]
  have he2 : evalPureWord? (pc + 8#64) 0x12b00002#32 rb2 = some (pc + 12#64, rb3) := by
    have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x12b00002#32 = some (.moveWide .W32 .MOVN .x2 0x8000#16 16) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h12, rb3]
  have he3 : evalPureWord? (pc + 12#64) 0x52800c48#32 rb3 = some (pc + 16#64, rb4) := by
    have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h16, rb4]
  mt_start as ⟨#hW0, ⟨#hW1, ⟨#hW2, ⟨#hW3, ⟨#hW4, ⟨#hSeq, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_pure_step_lc halign he0)
  mt_splitl []; · mt_exact hW0
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha4 he1)
  mt_splitl []; · mt_exact hW1
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha8 he2)
  mt_splitl []; · mt_exact hW2
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha12 he3)
  mt_splitl []; · mt_exact hW3
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  have h20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_omega
  mt_apply (wpStop_chanSeq_futex_wake (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
    (rb := rb4) (F := iprop(∀ n : Nat, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid (futexWakeRegs rb n) -∗ wpStop Program.pureMem stop tid E (pc + 20#64)))
    rfl ha16 (by rfl) (by simp [rb4, rb3, rb2, FUTEX_WAKE_PRIVATE]) (by rfl))
  mt_splitl []; · mt_exact hSeq
  mt_splitl []; · mt_exact hW4
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hK]; · mt_exact hK
  mt_intro %n hLc hR hK
  rw [h20]
  mt_specialize hK with %n hLc hR
  mt_exact hK

private abbrev futexWaitRegs (rb : MachineRegs) (srcReg : Reg) (ret : BitVec 64) : MachineRegs :=
  { rb with x0 := ret, x1 := 0x80#64, x2 := rb.readReg64 srcReg, x3 := 0#64, x8 := 0x62#64 }

/-- Step the 6-instruction `FUTEX_WAIT_PRIVATE(ch + 24, wSrc, 0)` sequence:
    `add x0, x19, #0x18; mov w1, #0x80; mov x2, <src>; mov x3, xzr; mov w8, #0x62; svc #0`. -/
private theorem wpStop_futex_wait_seq {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_seq : AtomSep.MtIris.Namespace} {E : CoPset} {pc ch : BitVec 64}
    {movX2Word : BitVec 32} {srcReg : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hsub : N_seq.mask ⊆ E)
    (hx19 : rb.x19 = ch)
    (hmov : Arm64.decode movX2Word = some (.logicalShift .W64 .ORR .x2 .xzr srcReg .LSL 0))
    (hsrc_eq : ({ { rb with x0 := ch + 24#64 } with x1 := 0x80#64 } : MachineRegs).readReg64 srcReg =
      rb.readReg64 srcReg) :
    iprop(codeWord (Extra := Extra) pc 0x91006260#32 ∗
          codeWord (pc + 4#64) 0x52801001#32 ∗
          codeWord (pc + 8#64) movX2Word ∗
          codeWord (pc + 12#64) 0xaa1f03e3#32 ∗
          codeWord (pc + 16#64) 0x52800c48#32 ∗
          codeWord (pc + 20#64) 0xd4000001#32 ∗
          chanSeqInv N_seq ch ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (futexWaitRegs rb srcReg ret) -∗
            wpStop Program.pureMem stop tid E (pc + 24#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (pc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let rb1 : MachineRegs := { rb with x0 := ch + 24#64 }
  let rb2 : MachineRegs := { rb1 with x1 := 0x80#64 }
  let rb3 : MachineRegs := { rb2 with x2 := rb2.readReg64 srcReg }
  let rb4 : MachineRegs := { rb3 with x3 := 0#64 }
  let rb5 : MachineRegs := { rb4 with x8 := 0x62#64 }
  have he0 : evalPureWord? pc 0x91006260#32 rb = some (pc + 4#64, rb1) := by
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x91006260#32 = some (.addSubImm .W64 .ADD .x0 .x19 0x18#12 false) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19, rb1]
  have he1 : evalPureWord? (pc + 4#64) 0x52801001#32 rb1 = some (pc + 8#64, rb2) := by
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52801001#32 = some (.moveWide .W32 .MOVZ .x1 0x80#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h8, rb2]
  have he2 : evalPureWord? (pc + 8#64) movX2Word rb2 = some (pc + 12#64, rb3) := by
    have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [hmov]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      h12, rb3]
  have he3 : evalPureWord? (pc + 12#64) 0xaa1f03e3#32 rb3 = some (pc + 16#64, rb4) := by
    have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1f03e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .xzr .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      h16, rb4]
  have he4 : evalPureWord? (pc + 16#64) 0x52800c48#32 rb4 = some (pc + 20#64, rb5) := by
    have h20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800c48#32 = some (.moveWide .W32 .MOVZ .x8 0x62#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h20, rb5]
  mt_start as ⟨#hW0, ⟨#hW1, ⟨#hW2, ⟨#hW3, ⟨#hW4, ⟨#hW5, ⟨#hSeq, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (wpStop_pure_step_lc halign he0)
  mt_splitl []; · mt_exact hW0
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha4 he1)
  mt_splitl []; · mt_exact hW1
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha8 he2)
  mt_splitl []; · mt_exact hW2
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha12 he3)
  mt_splitl []; · mt_exact hW3
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha16 he4)
  mt_splitl []; · mt_exact hW4
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hLc hR
  have h24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_omega
  mt_apply (wpStop_chanSeq_futex_wait (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
    (rb := rb5) (F := iprop(∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid (futexWaitRegs rb srcReg ret) -∗ wpStop Program.pureMem stop tid E (pc + 24#64)))
    rfl ha20 (by rfl) (by simp [rb5, rb4, rb3, rb2, FUTEX_WAIT]) (by rfl) (by rfl) hsub)
  mt_splitl []; · mt_exact hSeq
  mt_splitl [hLc]; · mt_exact hLc
  mt_splitl []; · mt_exact hW5
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hK]; · mt_exact hK
  mt_intro %ret hLc hR hK
  rw [h24]
  have hrb5_eq : ({ rb5 with x0 := ret } : MachineRegs) = futexWaitRegs rb srcReg ret := by
    simp [futexWaitRegs, rb5, rb4, rb3, rb2, rb1, hsrc_eq]
  rw [hrb5_eq]
  mt_specialize hK with %ret hLc hR
  mt_exact hK

/-! ## 5. `mt_chan_close` Specification -/

private def chanCloseProlAtom : CodeAtom :=
  { id := ⟨"mt_chan_close_prol", 0⟩
    bytes := wordsToBytes [0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32]
    align := 4, relocs := [] }

private def chanCloseEpilAtom : CodeAtom :=
  { id := ⟨"mt_chan_close_epil", 0⟩
    bytes := wordsToBytes [0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32]
    align := 4, relocs := [] }

private abbrev chanCloseSavedStk (x30_0 x20_0 x19_0 : BitVec 64) (pad : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 x30_0 ++ pad ++ leBytes64 x20_0 ++ leBytes64 x19_0

private theorem wpStop_chanClose_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {stkBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 32) :
    iprop(codeWords (Extra := Extra) pc [0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          (regsOwnAt tid { rb with sp := rb.sp - 32#64, x19 := rb.x0 } -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1)
              (chanCloseSavedStk rb.x30 rb.x20 rb.x19 ((stkBs.drop 8).take 8)) -∗
            wpStop Program.pureMem stop tid E (pc + 12#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := chanCloseSavedStk rb.x30 rb.x20 rb.x19 ((stkBs.drop 8).take 8)
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanCloseProlAtom pl chanCloseProlAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanCloseProlAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanCloseProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom chanCloseProlAtom pl chanCloseProlAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes (rb.sp - 32#64) stkBs (by omega)
  let pad := (stkBs.drop 8).take 8
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid { rb with sp := rb.sp - 32#64, x19 := rb.x0 } -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 12#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanCloseProlAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanCloseProlAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 12#64 ∧ rb' = { rb with sp := rb.sp - 32#64, x19 := rb.x0 }))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk))) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (stkBs.take 8))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64 + 8#64) .full pad)
            (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (stkBs.drop 16)))) := by
      have hcat : stkBs = stkBs.take 8 ++ (pad ++ stkBs.drop 16) := by
        have h1 : pad ++ stkBs.drop 16 = stkBs.drop 8 := by
          dsimp only [pad]
          rw [show stkBs.drop 16 = (stkBs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
        rw [h1, List.take_append_drop]
      conv => lhs; rw [hcat]
      have hl1 : (stkBs.take 8).length = 8 := by simp [hstk]
      have hl2 : pad.length = 8 := by simp [pad, hstk]
      have hl3 : (stkBs.drop 16).length = 16 := by simp [hstk]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2, hl3]), hl1,
          AtomSep.ptsTo_append (by simp [hl2, hl3]), hl2]
      have ha : rb.sp - 32#64 + 8#64 + 8#64 = rb.sp - 32#64 + 16#64 := by bv_omega
      rw [ha]; exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with sp := rb.sp - 32#64, x19 := rb.x0 })
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hpad_len : pad.length = 8 := by simp [pad, hstk]
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x30))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64 + 8#64) .full pad)
            (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))))
        (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) := by
      have hcat2 : savedStk = leBytes64 rb.x30 ++ (pad ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19)) := by
        dsimp only [savedStk, pad]; simp [List.append_assoc]
      have hj1 := AtomSep.ptsTo_append (addr := rb.sp - 32#64) (dq := .full)
        (bs1 := leBytes64 rb.x30) (bs2 := pad ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19))
        (by simp [leBytes64, hpad_len])
      have hj2 := AtomSep.ptsTo_append (addr := rb.sp - 32#64 + 8#64) (dq := .full)
        (bs1 := pad) (bs2 := leBytes64 rb.x20 ++ leBytes64 rb.x19)
        (by simp [leBytes64, hpad_len])
      have hl8 : (leBytes64 rb.x30).length = 8 := by simp [leBytes64]
      have ha : rb.sp - 32#64 + 8#64 + 8#64 = rb.sp - 32#64 + 16#64 := by bv_omega
      rw [hl8] at hj1; rw [hpad_len, ha] at hj2
      conv => rhs; rw [hcat2, hj1, hj2]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn { rb with sp := rb.sp - 32#64, x19 := rb.x0 }) _) _
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanCloseProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
    (P_reg := fun pc' rb' => pc' = pc + 12#64 ∧ rb' = { rb with sp := rb.sp - 32#64, x19 := rb.x0 })
    (R_post := fun _ _ => AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_sv : savedStk.length = 32 := by simp [savedStk, leBytes64, hstk]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_sv] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hstk, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hMem; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, chanCloseProlAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc [0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32] (by decide))
  mt_exact hCode

private theorem wpStop_chanClose_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc sp0 x30_0 x20_0 x19_0 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes} {pad : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hsp0 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 32#64) (hpad : pad.length = 8) :
    iprop(codeWords (Extra := Extra) pc [0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (sp0 - 32#64) (.own 1) (chanCloseSavedStk x30_0 x20_0 x19_0 pad) ∗
          (regsOwnAt tid { rb with x20 := x20_0, x19 := x19_0, x30 := x30_0, sp := sp0 } -∗
            exclMonAt tid none -∗
            ptsToBytes (sp0 - 32#64) (.own 1) (chanCloseSavedStk x30_0 x20_0 x19_0 pad) -∗
            wpStop Program.pureMem stop tid E x30_0)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := chanCloseSavedStk x30_0 x20_0 x19_0 pad
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanCloseEpilAtom pl chanCloseEpilAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanCloseEpilAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanCloseEpilAtom = true := by decide
  have hlen_sv : savedStk.length = 32 := by simp [savedStk, leBytes64, hpad]
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanCloseEpilAtom pl chanCloseEpilAtom.bytes hreal hpure
  let roStk : MtRoFrame := MtRoFrame.ptsToBytes (sp0 - 32#64) (.own 1) savedStk (by omega)
  let ro : MtRoFrame := roCode.sep roStk
  let rbOut : MachineRegs := { rb with x20 := x20_0, x19 := x19_0, x30 := x30_0, sp := sp0 }
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗ ptsToBytes (sp0 - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E x30_0)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanCloseEpilAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanCloseEpilAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = x30_0 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsp_sub16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
    have hsp_add32 : rb.sp + 32#64 = sp0 := by rw [hsp]; bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
        (AtomSep.sepConj (AtomSep.ptsTo rb.sp .discarded (leBytes64 x30_0))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 8#64) .discarded pad)
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 16#64) .discarded (leBytes64 x20_0))
              (AtomSep.ptsTo (rb.sp + 24#64) .discarded (leBytes64 x19_0))))) := by
      rw [← hsp]
      have hcat : savedStk = leBytes64 x30_0 ++ (pad ++ (leBytes64 x20_0 ++ leBytes64 x19_0)) := by
        dsimp only [savedStk]; simp [List.append_assoc]
      have hs1 := AtomSep.ptsTo_append (addr := rb.sp) (dq := .discarded)
        (bs1 := leBytes64 x30_0) (bs2 := pad ++ (leBytes64 x20_0 ++ leBytes64 x19_0))
        (by simp [leBytes64, hpad])
      have hs2 := AtomSep.ptsTo_append (addr := rb.sp + 8#64) (dq := .discarded)
        (bs1 := pad) (bs2 := leBytes64 x20_0 ++ leBytes64 x19_0) (by simp [leBytes64, hpad])
      have hs3 := AtomSep.ptsTo_append (addr := rb.sp + 16#64) (dq := .discarded)
        (bs1 := leBytes64 x20_0) (bs2 := leBytes64 x19_0) (by simp [leBytes64])
      have hl8 : (leBytes64 x30_0).length = 8 := by simp [leBytes64]
      have hl8' : (leBytes64 x20_0).length = 8 := by simp [leBytes64]
      have ha16 : rb.sp + 8#64 + 8#64 = rb.sp + 16#64 := by bv_omega
      have ha24 : rb.sp + 16#64 + 8#64 = rb.sp + 24#64 := by bv_omega
      rw [hl8] at hs1; rw [hpad, ha16] at hs2; rw [hl8', ha24] at hs3
      conv => lhs; rw [hcat, hs1, hs2, hs3]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hsp_add32]
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanCloseEpilAtom pl)
    (P_pre := AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
    (P_reg := fun pc' rb' => pc' = x30_0 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roStk, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roStk, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, hStk⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roStk, K, pl, mkFixedPl, chanCloseEpilAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_splitl []
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32] (by decide))
    mt_exact hCode

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d) : a + b + c = a + d := by
  rw [BitVec.add_assoc, h]

/-- Higher-order specification for `mt_chan_close(ch)`: sets `ch->closed = 1`, increments `ch->seq`,
    wakes all waiters via `FUTEX_WAKE_PRIVATE`, applies the caller's view-shift `hClose`, and
    returns preserving `PreservesCalleeRegs` and the 32-byte stack slice. -/
public theorem mt_chan_close_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
    {closePc lockPc unlockPc ch buf : BitVec 64} {cap : Nat}
    {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
    {P_in P_out F : MtIPropFor Extra}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : closePc.toNat % 4 = 0)
    (hbound : closePc.toNat + 72 ≤ 2 ^ 48)
    (hlockAlign : lockPc.toNat % 4 = 0)
    (hunlockAlign : unlockPc.toNat % 4 = 0)
    (hbr1 : Arm64.Obj.BranchInRange (closePc + 0x0c#64) lockPc)
    (hbr2 : Arm64.Obj.BranchInRange (closePc + 0x24#64) unlockPc)
    (hsub_mu : N_mu.mask ⊆ E)
    (hsub_seq : N_seq.mask ⊆ E)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = ch)
    (hstk : stkBs.length = 32)
    (hClose : ∀ q closed,
      Iris.BI.Entails iprop(P_in ∗ UserGhost q closed)
        (Iris.fupd E E iprop(UserGhost q true ∗ P_out))) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledChanInv N_mu N_seq ch buf cap UserGhost ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ P_in ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 32),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ P_out -∗ F -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E closePc := by
  have ha0c : (closePc + 0x0c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha10 : (closePc + 0x10#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha14 : (closePc + 0x14#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha18 : (closePc + 0x18#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha1c : (closePc + 0x1c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (closePc + 0x20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (closePc + 0x24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha28 : (closePc + 0x28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha3c : (closePc + 0x3c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hbound_epil : (closePc + 0x3c#64).toNat + 12 ≤ 2 ^ 48 := by
    have : (closePc + 0x3c#64).toNat = closePc.toNat + 60 := by
      rw [BitVec.toNat_add]; change (closePc.toNat + 60) % 2 ^ 64 = closePc.toNat + 60
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hprol_cw : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWords closePc [0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := closePc)
      (ws := mtChanCloseWords closePc lockPc unlockPc) 0 3 (by simp only [mtChanCloseWords, mtChanCloseWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanCloseWords closePc lockPc unlockPc).drop 0).take 3 =
        [0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32] from rfl,
      show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hepil_cw : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWords (closePc + 0x3c#64) [0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := closePc)
      (ws := mtChanCloseWords closePc lockPc unlockPc) 15 3 (by simp only [mtChanCloseWords, mtChanCloseWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanCloseWords closePc lockPc unlockPc).drop 15).take 3 =
        [0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32] from rfl,
      show BitVec.ofNat 64 (4 * 15) = 0x3c#64 from rfl] at h
    exact h
  have hcw3 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x0c#64) (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x0c#64) lockPc) :=
    codeWords_lookup 3 rfl rfl
  have hcw4 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x10#64) 0x52800028#32 := codeWords_lookup 4 rfl rfl
  have hcw5 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x14#64) 0x91006274#32 := codeWords_lookup 5 rfl rfl
  have hcw6 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x18#64) 0xaa1303e0#32 := codeWords_lookup 6 rfl rfl
  have hcw7 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x1c#64) 0xb9001668#32 := codeWords_lookup 7 rfl rfl
  have hcw8 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x20#64) 0xb8680288#32 := codeWords_lookup 8 rfl rfl
  have hcw9 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x24#64) (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x24#64) unlockPc) :=
    codeWords_lookup 9 rfl rfl
  have hcw10 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x28#64) 0xaa1403e0#32 := codeWords_lookup 10 rfl rfl
  have hcw11 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x28#64 + 4#64) 0x52801021#32 :=
    codeWords_lookup 11 rfl (bv64_add_add closePc 0x28#64 4#64 (BitVec.ofNat 64 (4 * 11)) rfl)
  have hcw12 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x28#64 + 8#64) 0x12b00002#32 :=
    codeWords_lookup 12 rfl (bv64_add_add closePc 0x28#64 8#64 (BitVec.ofNat 64 (4 * 12)) rfl)
  have hcw13 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x28#64 + 12#64) 0x52800c48#32 :=
    codeWords_lookup 13 rfl (bv64_add_add closePc 0x28#64 12#64 (BitVec.ofNat 64 (4 * 13)) rfl)
  have hcw14 : codeWords (Extra := Extra) closePc (mtChanCloseWords closePc lockPc unlockPc) ⊢
      codeWord (closePc + 0x28#64 + 16#64) 0xd4000001#32 :=
    codeWords_lookup 14 rfl (bv64_add_add closePc 0x28#64 16#64 (BitVec.ofNat 64 (4 * 14)) rfl)
  unfold CompiledChanInv
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLockCode, ⟨#hUnlockCode, ⟨⟨%_hdisj, ⟨#hLockInv, #hSeqInv⟩⟩,
    ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 1. Prologue (+0x00..+0x0c)
  mt_apply (wpStop_chanClose_prologue (r := r) halign (by omega) hsp16 hstk)
  mt_splitl []; · mt_apply hprol_cw; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro hR hEx hStk
  -- 2. bl mt_mutex_lock (+0x0c)
  mt_apply (wpStop_bl_mutex_lock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
    (rb := { rb with sp := rb.sp - 32#64, x19 := rb.x0 }) (r := none)
    ha0c hlockAlign hbr1 hsub_mu hx0)
  mt_splitl []; · mt_exact hLse
  mt_splitl []; · mt_apply hcw3; mt_exact hCode
  mt_splitl []; · mt_exact hLockCode
  mt_splitl []; · mt_exact hLockInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb2 %hpres2 _ hR hEx hBody
  have hpc10 : closePc + 0x0c#64 + 4#64 = closePc + 0x10#64 := bv64_add_add _ _ _ _ rfl
  rw [hpc10]
  have hrb2_x19 : rb2.x19 = ch := hpres2.x19_eq.trans hx0
  have hrb2_sp : rb2.sp = rb.sp - 32#64 := hpres2.sp_eq
  -- Unpack chanLockBody
  unfold chanLockBody
  mt_cases hBody as ⟨%head, ⟨%tail, ⟨%q, ⟨%closed, ⟨%hinv, ⟨hHead, ⟨hTail, ⟨hCount, ⟨hCap, ⟨hClosed, ⟨hBuf, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 3. mov w8, #1 (+0x10); add x20, x19, #0x18 (+0x14); mov x0, x19 (+0x18)
  let rb3 : MachineRegs := { rb2 with x8 := 1#64 }
  let rb4 : MachineRegs := { rb3 with x20 := ch + 24#64 }
  let rb5 : MachineRegs := { rb4 with x0 := ch }
  have he4 : evalPureWord? (closePc + 0x10#64) 0x52800028#32 rb2 = some (closePc + 0x14#64, rb3) := by
    have h14 : closePc + 0x10#64 + 4#64 = closePc + 0x14#64 := bv64_add_add _ _ _ _ rfl
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x52800028#32 = some (.moveWide .W32 .MOVZ .x8 1#16 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, h14, rb3]
  have he5 : evalPureWord? (closePc + 0x14#64) 0x91006274#32 rb3 = some (closePc + 0x18#64, rb4) := by
    have h18 : closePc + 0x14#64 + 4#64 = closePc + 0x18#64 := bv64_add_add _ _ _ _ rfl
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x91006274#32 = some (.addSubImm .W64 .ADD .x20 .x19 0x18#12 false) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb2_x19, h18, rb4, rb3]
  have he6 : evalPureWord? (closePc + 0x18#64) 0xaa1303e0#32 rb4 = some (closePc + 0x1c#64, rb5) := by
    have h1c : closePc + 0x18#64 + 4#64 = closePc + 0x1c#64 := bv64_add_add _ _ _ _ rfl
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
      AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      hrb2_x19, h1c, rb5, rb4, rb3]
  mt_apply (wpStop_pure_step_lc ha10 he4)
  mt_splitl []; · mt_apply hcw4; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha14 he5)
  mt_splitl []; · mt_apply hcw5; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  mt_apply (wpStop_pure_step_lc ha18 he6)
  mt_splitl []; · mt_apply hcw6; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro _ hR
  -- 4. str w8, [x19, #0x14] (+0x1c)
  have hstr_step := wpOneStep_str32 (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := E)
    (pc := closePc + 0x1c#64) (ea := ch + 20#64) (off := 0x14#64) (word := 0xb9001668#32)
    (old := if closed then 1#32 else 0#32) (rn := .x19) (rt := .x8) (rb := rb5) (r := none)
    ha1c (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb5, rb4, rb3, hrb2_x19])
  have hstr_wp : iprop(codeWord (Extra := Extra) (closePc + 0x1c#64) 0xb9001668#32 ∗ erasedTrace ∗
      regsOwnAt tid rb5 ∗ exclMonAt tid none ∗ ptsTo32 (ch + 20#64) (.own 1) (if closed then 1#32 else 0#32) ∗
      (regsOwnAt tid rb5 -∗ exclMonAt tid none -∗ ptsTo32 (ch + 20#64) (.own 1) 1#32 -∗
        wpStop Program.pureMem stop tid E (closePc + 0x20#64))) ⊢
      wpStop Program.pureMem stop tid E (closePc + 0x1c#64) := by
    refine wpStop_step_run_lc hstr_step
      (R := iprop(regsOwnAt tid rb5 -∗ exclMonAt tid none -∗ ptsTo32 (ch + 20#64) (.own 1) 1#32 -∗
        wpStop Program.pureMem stop tid E (closePc + 0x20#64)))
      (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
    have h20 : closePc + 0x1c#64 + 4#64 = closePc + 0x20#64 := bv64_add_add _ _ _ _ rfl
    have hv1 : (rb5.readReg64 .x8).truncate 32 = 1#32 := by
      simp [MachineRegs.readReg64, MachineRegs.readGpr, rb5, rb4, rb3]
    rw [h20, hv1]
    mt_start as ⟨_, ⟨⟨hR, ⟨hPt, hEx⟩⟩, hK⟩⟩
    mt_specialize hK with hR hEx hPt; mt_exact hK
  mt_apply hstr_wp
  mt_splitl []; · mt_apply hcw7; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hClosed]; · mt_exact hClosed
  mt_intro hR hEx hClosed
  -- 5. ldaddl w8, w8, [x20] (+0x20)
  mt_apply (wpStop_chanSeq_ldaddl (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
    (word := 0xb8680288#32) (rs := .x8) (rn := .x20) (rt := .x8) (rb := rb5) (r := none)
    ha20 (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb5, rb4]) hsub_seq)
  mt_splitl []; · mt_exact hLse
  mt_splitl []; · mt_exact hSeqInv
  mt_splitl []; · mt_apply hcw8; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %seqOld _ hR hEx
  have h24 : closePc + 0x20#64 + 4#64 = closePc + 0x24#64 := bv64_add_add _ _ _ _ rfl
  rw [h24]
  -- 6. Apply caller view-shift `hClose q closed`
  mt_apply (entails_cut (hClose q closed))
  mt_splitl [hPin, hUG]
  · mt_frame
  · mt_intro hFupd
    mt_mod hFupd as hPair
    mt_cases hPair as ⟨hUG', hPout⟩
    -- 7. bl mt_mutex_unlock (+0x24)
    let rb6 : MachineRegs := { rb5 with x8 := seqOld.zeroExtend 64 }
    have hrb6_eq : rb5.writeReg .W32 .x8 (seqOld.zeroExtend 64) = rb6 := by
      simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rb6]
    rw [hrb6_eq]
    have hrb6_x0 : rb6.x0 = ch := rfl
    mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
      (r := none) ha24 hunlockAlign hbr2 hsub_mu hrb6_x0)
    mt_splitl []; · mt_apply hcw9; mt_exact hCode
    mt_splitl []; · mt_exact hUnlockCode
    mt_splitl []; · mt_exact hLockInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRing, hUG']
    · unfold chanLockBody
      mt_exists head, tail, q, true
      mt_splitl []
      · mt_pure; exact hinv
      · simp only [↓reduceIte]; mt_frame
    · mt_intro _ hR hEx
      have h28 : closePc + 0x24#64 + 4#64 = closePc + 0x28#64 := bv64_add_add _ _ _ _ rfl
      rw [h28]
      -- 8. FUTEX_WAKE_PRIVATE (+0x28..+0x3c)
      mt_apply (wpStop_futex_wake_seq (N_seq := N_seq) (ch := ch) (movX0Word := 0xaa1403e0#32)
        (srcReg := .x20) (rb := { rb6 with x30 := closePc + 0x28#64 }) ha28 (by decide)
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rb6, rb5, rb4]))
      mt_splitl []; · mt_apply hcw10; mt_exact hCode
      mt_splitl []; · mt_apply hcw11; mt_exact hCode
      mt_splitl []; · mt_apply hcw12; mt_exact hCode
      mt_splitl []; · mt_apply hcw13; mt_exact hCode
      mt_splitl []; · mt_apply hcw14; mt_exact hCode
      mt_splitl []; · mt_exact hSeqInv
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro %n _ hR
      have h3c : closePc + 0x28#64 + 20#64 = closePc + 0x3c#64 := bv64_add_add _ _ _ _ rfl
      rw [h3c]
      -- 9. Epilogue (+0x3c..+0x48)
      have hpad8 : ((stkBs.drop 8).take 8).length = 8 := by simp [hstk]
      have hsp_epil : (futexWakeRegs { rb6 with x30 := closePc + 0x28#64 } n).sp = rb.sp - 32#64 := by
        simpa [futexWakeRegs, rb6, rb5, rb4, rb3] using hrb2_sp
      mt_apply (wpStop_chanClose_epilogue (sp0 := rb.sp) (x30_0 := rb.x30) (x20_0 := rb.x20)
        (x19_0 := rb.x19) (r := none) (pad := (stkBs.drop 8).take 8) ha3c hbound_epil hsp16 hsp_epil hpad8)
      mt_splitl []; · mt_apply hepil_cw; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hStk]; · mt_exact hStk
      mt_intro hR hEx hStk
      let rbFinal : MachineRegs :=
        { futexWakeRegs { rb6 with x30 := closePc + 0x28#64 } n with
          x20 := rb.x20, x19 := rb.x19, x30 := rb.x30, sp := rb.sp }
      have hpres_final : PreservesCalleeRegs rb rbFinal := by
        rcases hpres2 with ⟨_, _, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, _⟩
        exact ⟨rfl, rfl, h21, h22, h23, h24, h25, h26, h27, h28, h29, rfl, rfl⟩
      let stkBs' := chanCloseSavedStk rb.x30 rb.x20 rb.x19 ((stkBs.drop 8).take 8)
      have hstk_len' : stkBs'.length = 32 := by
        simp [stkBs', leBytes64, hstk]
      mt_specialize hK with %rbFinal %hpres_final %stkBs' %hstk_len' hR hEx hStk hPout hF
      mt_exact hK

/-! ## 6. `mt_chan_send` Specification -/

private def chanSendProlAtom : CodeAtom :=
  { id := ⟨"mt_chan_send_prol", 0⟩
    bytes := wordsToBytes
      [ 0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
        0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32 ]
    align := 4, relocs := [] }

private def chanSendCheckLoAtom : CodeAtom :=
  { id := ⟨"mt_chan_send_check_lo", 0⟩
    bytes := wordsToBytes [0x2941a668#32, 0x6b09011f#32, 0x54000203#32]
    align := 4, relocs := [] }

private def chanSendCheckHsAtom : CodeAtom :=
  { id := ⟨"mt_chan_send_check_hs", 0⟩
    bytes := wordsToBytes [0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32]
    align := 4, relocs := [] }

private def chanSendPushAtom : CodeAtom :=
  { id := ⟨"mt_chan_send_push", 0⟩
    bytes := wordsToBytes
      [ 0xb9400a6a#32, 0x5280030b#32, 0xf940126c#32, 0x11000508#32,
        0xaa1303e0#32, 0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32,
        0x1a8a07e9#32, 0xa9005576#32, 0xf9000974#32, 0x91006274#32,
        0x29012269#32, 0x52800028#32 ]
    align := 4, relocs := [] }

private def chanSendEpilAtom : CodeAtom :=
  { id := ⟨"mt_chan_send_epil", 0⟩
    bytes := wordsToBytes
      [ 0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0xd65f03c0#32 ]
    align := 4, relocs := [] }

private abbrev chanSendSavedStk (x30_0 x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 : BitVec 64)
    (pad : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 x30_0 ++ pad ++ leBytes64 x24_0 ++ leBytes64 x23_0 ++
    leBytes64 x22_0 ++ leBytes64 x21_0 ++ leBytes64 x20_0 ++ leBytes64 x19_0

private abbrev chanSendProlRegs (rb : MachineRegs) : MachineRegs :=
  { rb with sp := rb.sp - 64#64, x19 := rb.x0, x20 := rb.x3, x21 := rb.x2, x22 := rb.x1 }

private abbrev chanSendEpilRegs (rb : MachineRegs)
    (x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 x30_0 sp0 : BitVec 64) : MachineRegs :=
  { rb with x20 := x20_0, x19 := x19_0, x22 := x22_0, x21 := x21_0,
            x24 := x24_0, x23 := x23_0, x30 := x30_0, sp := sp0 }

private theorem wpStop_chanSend_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {stkBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 32 ≤ 2 ^ 48)
    (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 64) :
    iprop(codeWords (Extra := Extra) pc
            [0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
             0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 64#64) (.own 1) stkBs ∗
          (regsOwnAt tid (chanSendProlRegs rb) -∗
            exclMonAt tid none -∗
            ptsToBytes (rb.sp - 64#64) (.own 1)
              (chanSendSavedStk rb.x30 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 ((stkBs.drop 8).take 8)) -∗
            wpStop Program.pureMem stop tid E (pc + 32#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pad := (stkBs.drop 8).take 8
  let savedStk := chanSendSavedStk rb.x30 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 pad
  let rbOut : MachineRegs := chanSendProlRegs rb
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanSendProlAtom pl chanSendProlAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanSendProlAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanSendProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom chanSendProlAtom pl chanSendProlAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes (rb.sp - 64#64) stkBs (by omega)
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 64#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 32#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanSendProlAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanSendProlAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (rb.sp - 64#64) .full stkBs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 32#64 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo (rb.sp - 64#64) .full savedStk))) := by
    have hsp_sub16 : (rb.sp - 64#64).toNat % 16 = 0 := by bv_omega
    let b0 := stkBs.take 8
    let b2 := (stkBs.drop 16).take 16
    let b3 := (stkBs.drop 32).take 16
    let b4 := stkBs.drop 48
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (rb.sp - 64#64) .full stkBs)
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64) .full b0)
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 8#64) .full pad)
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 16#64) .full b2)
              (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 32#64) .full b3)
                (AtomSep.ptsTo (rb.sp - 64#64 + 48#64) .full b4))))) := by
      have hcat : stkBs = b0 ++ (pad ++ (b2 ++ (b3 ++ b4))) := by
        have h34 : b3 ++ b4 = stkBs.drop 32 := by
          dsimp only [b3, b4]
          rw [show stkBs.drop 48 = (stkBs.drop 32).drop 16 by rw [List.drop_drop], List.take_append_drop]
        have h234 : b2 ++ (b3 ++ b4) = stkBs.drop 16 := by
          rw [h34]; dsimp only [b2]
          rw [show stkBs.drop 32 = (stkBs.drop 16).drop 16 by rw [List.drop_drop], List.take_append_drop]
        have h1234 : pad ++ (b2 ++ (b3 ++ b4)) = stkBs.drop 8 := by
          rw [h234]; dsimp only [pad]
          rw [show stkBs.drop 16 = (stkBs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
        rw [h1234]; dsimp only [b0]; rw [List.take_append_drop]
      have hl0 : b0.length = 8 := by simp [b0, hstk]
      have hl1 : pad.length = 8 := by simp [pad, hstk]
      have hl2 : b2.length = 16 := by simp [b2, hstk]
      have hl3 : b3.length = 16 := by simp [b3, hstk]
      have hl4 : b4.length = 16 := by simp [b4, hstk]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hl0, hl1, hl2, hl3, hl4]), hl0,
          AtomSep.ptsTo_append (by simp [hl1, hl2, hl3, hl4]), hl1,
          bv64_add_add _ 8#64 8#64 16#64 rfl,
          AtomSep.ptsTo_append (by simp [hl2, hl3, hl4]), hl2,
          bv64_add_add _ 16#64 16#64 32#64 rfl,
          AtomSep.ptsTo_append (by simp [hl3, hl4]), hl3,
          bv64_add_add _ 32#64 16#64 48#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hpad_len : pad.length = 8 := by simp [pad, hstk]
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x30))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 8#64) .full pad)
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23))
              (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21))
                (AtomSep.ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19))))))
        (AtomSep.ptsTo (rb.sp - 64#64) .full savedStk) := by
      have hcat2 : savedStk = leBytes64 rb.x30 ++ (pad ++ ((leBytes64 rb.x24 ++ leBytes64 rb.x23) ++
          ((leBytes64 rb.x22 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19)))) := by
        dsimp only [savedStk, chanSendSavedStk]; simp [List.append_assoc]
      have hl8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => by simp [leBytes64]
      have hj1 := AtomSep.ptsTo_append (addr := rb.sp - 64#64) (dq := .full)
        (bs1 := leBytes64 rb.x30)
        (bs2 := pad ++ ((leBytes64 rb.x24 ++ leBytes64 rb.x23) ++
          ((leBytes64 rb.x22 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19))))
        (by simp [hl8, hpad_len])
      have hj2 := AtomSep.ptsTo_append (addr := rb.sp - 64#64 + 8#64) (dq := .full)
        (bs1 := pad)
        (bs2 := (leBytes64 rb.x24 ++ leBytes64 rb.x23) ++
          ((leBytes64 rb.x22 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
        (by simp [hl8, hpad_len])
      have hj3 := AtomSep.ptsTo_append (addr := rb.sp - 64#64 + 16#64) (dq := .full)
        (bs1 := leBytes64 rb.x24 ++ leBytes64 rb.x23)
        (bs2 := (leBytes64 rb.x22 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19))
        (by simp [hl8])
      have hj4 := AtomSep.ptsTo_append (addr := rb.sp - 64#64 + 32#64) (dq := .full)
        (bs1 := leBytes64 rb.x22 ++ leBytes64 rb.x21)
        (bs2 := leBytes64 rb.x20 ++ leBytes64 rb.x19)
        (by simp [hl8])
      rw [hl8] at hj1
      rw [hpad_len, bv64_add_add _ 8#64 8#64 16#64 rfl] at hj2
      rw [List.length_append, hl8, hl8, bv64_add_add _ 16#64 16#64 32#64 rfl] at hj3
      rw [List.length_append, hl8, hl8, bv64_add_add _ 32#64 16#64 48#64 rfl] at hj4
      conv => rhs; rw [hcat2, hj1, hj2, hj3, hj4]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanSendProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 64#64) .full stkBs)
    (P_reg := fun pc' rb' => pc' = pc + 32#64 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.ptsTo (rb.sp - 64#64) .full savedStk) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_sv : savedStk.length = 64 := by simp [savedStk, pad, leBytes64, hstk]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 64#64) .full savedStk) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_sv] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hstk, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hMem; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, chanSendProlAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc
    [0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
     0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32] (by decide))
  mt_exact hCode

private theorem wpStop_chanSend_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc sp0 x30_0 x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes} {pad : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 20 ≤ 2 ^ 48)
    (hsp0 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 64#64) (hpad : pad.length = 8) :
    iprop(codeWords (Extra := Extra) pc
            [0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0xd65f03c0#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (sp0 - 64#64) (.own 1)
            (chanSendSavedStk x30_0 x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 pad) ∗
          (regsOwnAt tid (chanSendEpilRegs rb x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 x30_0 sp0) -∗
            exclMonAt tid none -∗
            ptsToBytes (sp0 - 64#64) (.own 1)
              (chanSendSavedStk x30_0 x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 pad) -∗
            wpStop Program.pureMem stop tid E x30_0)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := chanSendSavedStk x30_0 x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 pad
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanSendEpilAtom pl chanSendEpilAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanSendEpilAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanSendEpilAtom = true := by decide
  have hlen_sv : savedStk.length = 64 := by simp [savedStk, leBytes64, hpad]
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanSendEpilAtom pl chanSendEpilAtom.bytes hreal hpure
  let roStk : MtRoFrame := MtRoFrame.ptsToBytes (sp0 - 64#64) (.own 1) savedStk (by omega)
  let ro : MtRoFrame := roCode.sep roStk
  let rbOut : MachineRegs := chanSendEpilRegs rb x24_0 x23_0 x22_0 x21_0 x20_0 x19_0 x30_0 sp0
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗ ptsToBytes (sp0 - 64#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E x30_0)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanSendEpilAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanSendEpilAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (sp0 - 64#64) .discarded savedStk)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = x30_0 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsp_sub16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
    have hsp_add64 : rb.sp + 64#64 = sp0 := by rw [hsp]; bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (sp0 - 64#64) .discarded savedStk)
        (AtomSep.sepConj (AtomSep.ptsTo rb.sp .discarded (leBytes64 x30_0))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 8#64) .discarded pad)
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 16#64) .discarded (leBytes64 x24_0))
              (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 24#64) .discarded (leBytes64 x23_0))
                (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 32#64) .discarded (leBytes64 x22_0))
                  (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 40#64) .discarded (leBytes64 x21_0))
                    (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 48#64) .discarded (leBytes64 x20_0))
                      (AtomSep.ptsTo (rb.sp + 56#64) .discarded (leBytes64 x19_0))))))))) := by
      rw [← hsp]
      have hl8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => by simp [leBytes64]
      have hcat : savedStk = leBytes64 x30_0 ++ (pad ++ (leBytes64 x24_0 ++ (leBytes64 x23_0 ++
          (leBytes64 x22_0 ++ (leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0)))))) := by
        dsimp only [savedStk, chanSendSavedStk]; simp [List.append_assoc]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hl8, hpad]), hl8,
          AtomSep.ptsTo_append (by simp [hl8, hpad]), hpad, bv64_add_add _ 8#64 8#64 16#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 16#64 8#64 24#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 24#64 8#64 32#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 32#64 8#64 40#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 40#64 8#64 48#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 48#64 8#64 56#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hsp_add64]
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanSendEpilAtom pl)
    (P_pre := AtomSep.ptsTo (sp0 - 64#64) .discarded savedStk)
    (P_reg := fun pc' rb' => pc' = x30_0 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roStk, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roStk, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, hStk⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roStk, K, pl, mkFixedPl, chanSendEpilAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_splitl []
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc
      [0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0xd65f03c0#32] (by decide))
    mt_exact hCode

private theorem word32_pair_lo (a b : BitVec 32) :
    Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a := by
  have h1 : AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := by
    simp [AtomSep.Pure.readSlice, leBytes32]
  rw [h1]
  exact AtomSep.word32OfBytesLE_append_leBytes32_zero a (leBytes32 b)

private theorem word32_pair_hi (a b : BitVec 32) :
    Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b := by
  have h1 : AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := by
    simp [AtomSep.Pure.readSlice, leBytes32]
  rw [h1, AtomSep.word32OfBytesLE_append_leBytes32_four]
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 b

private theorem word32_pair_lo4 (a b : BitVec 32) :
    Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 4) 0 = a := by
  have h1 : AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 4 = leBytes32 a := by
    simp [AtomSep.Pure.readSlice, leBytes32]
  rw [h1]
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 a

private theorem wpStop_chanSend_checkLo {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ch : BitVec 64} {count cap : Nat}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hx19 : rb.x19 = ch) (hcap : cap < 2 ^ 31) (hle : count ≤ cap) :
    iprop(codeWords (Extra := Extra) pc [0x2941a668#32, 0x6b09011f#32, 0x54000203#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) ∗
          ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
          (∀ ps : PState,
            regsOwnAt tid { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps } -∗
            exclMonAt tid none -∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) -∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
            wpStop Program.pureMem stop tid E (if count < cap then pc + 0x48#64 else pc + 12#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanSendCheckLoAtom pl chanSendCheckLoAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanSendCheckLoAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanSendCheckLoAtom = true := by decide
  let buf8 := leBytes32 (BitVec.ofNat 32 count) ++ leBytes32 (BitVec.ofNat 32 cap)
  have hlen8 : buf8.length = 8 := by simp [buf8, leBytes32]
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanSendCheckLoAtom pl chanSendCheckLoAtom.bytes hreal hpure
  let roMem : MtRoFrame := MtRoFrame.ptsToBytes (ch + 12#64) (.own 1) buf8 (by omega)
  let ro : MtRoFrame := roCode.sep roMem
  let pcTarget : BitVec 64 := if count < cap then pc + 0x48#64 else pc + 12#64
  let K : MtIPropFor Extra := iprop(
    ∀ ps : PState,
      regsOwnAt tid { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps } -∗
      exclMonAt tid none -∗
      ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) -∗
      ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
      wpStop Program.pureMem stop tid E pcTarget)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanSendCheckLoAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanSendCheckLoAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (ch + 12#64) .discarded buf8)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pcTarget ∧ ∃ ps,
            rb' = { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps }))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (ch + 12#64) .discarded buf8)
        (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .discarded (leBytes32 (BitVec.ofNat 32 count)))
          (AtomSep.ptsTo (ch + 16#64) .discarded (leBytes32 (BitVec.ofNat 32 cap)))) := by
      dsimp only [buf8]
      rw [AtomSep.ptsTo_append (by simp [leBytes32]), leBytes32_length, bv64_add_add _ 12#64 4#64 16#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    have hz1 : (BitVec.ofNat 32 count).zeroExtend 64 = BitVec.ofNat 64 count := by bv_omega
    have hz2 : (BitVec.ofNat 32 cap).zeroExtend 64 = BitVec.ofNat 64 cap := by bv_omega
    have hlo := word32_pair_lo (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap)
    have hhi := word32_pair_hi (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap)
    sym_steps
    sym_branch
    · rw [hlo, hhi] at hbr ⊢
      have hlt : count < cap := by
        simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hbr
        have h1 : count % 2 ^ 32 = count := Nat.mod_eq_of_lt (by omega)
        have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
        omega
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with
        x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap,
        pstate := AtomSep.subPState (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap) })
      refine AtomSep.pure_sepConj_intro_left ⟨by simp [pcTarget, hlt, pl, mkFixedPl],
        ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hz1, hz2]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
    · rw [hlo, hhi] at hbr ⊢
      have hlt : ¬ count < cap := by
        simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat] at hbr
        have h1 : count % 2 ^ 32 = count := Nat.mod_eq_of_lt (by omega)
        have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
        omega
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with
        x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap,
        pstate := AtomSep.subPState (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap) })
      refine AtomSep.pure_sepConj_intro_left ⟨by simp [pcTarget, hlt, pl, mkFixedPl],
        ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hz1, hz2]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hjoin8 : ptsToBytes (Extra := Extra) (ch + 12#64) (.own 1) buf8 =
      iprop(ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) ∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap)) := by
    dsimp only [buf8]
    rw [ptsToBytes_append (Extra := Extra) (ch + 12#64) (.own 1)
          (leBytes32 (BitVec.ofNat 32 count)) (leBytes32 (BitVec.ofNat 32 cap)) (by simp [leBytes32]),
        leBytes32_length, bv64_add_add _ 12#64 4#64 16#64 rfl,
        ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq]
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanSendCheckLoAtom pl)
    (P_pre := AtomSep.ptsTo (ch + 12#64) .discarded buf8)
    (P_reg := fun pc' rb' => pc' = pcTarget ∧ ∃ ps,
        rb' = { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps })
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roMem, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', ps, hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roMem, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, hjoin8]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, ⟨hCount, hCap⟩⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with %ps hR hEx hCount hCap; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hCount, ⟨hCap, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roMem, K, pl, mkFixedPl, chanSendCheckLoAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq, hjoin8]
  mt_frame
  mt_splitl [hCount, hCap]
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0x2941a668#32, 0x6b09011f#32, 0x54000203#32] (by decide))
    mt_exact hCode

private theorem wpStop_chanSend_checkHs {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ch : BitVec 64} {count cap : Nat}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hx19 : rb.x19 = ch) (hcap : cap < 2 ^ 31) (hle : count ≤ cap) :
    iprop(codeWords (Extra := Extra) pc [0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) ∗
          ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
          (∀ ps : PState,
            regsOwnAt tid { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps } -∗
            exclMonAt tid none -∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) -∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
            wpStop Program.pureMem stop tid E (if count < cap then pc + 12#64 else pc - 0x2c#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanSendCheckHsAtom pl chanSendCheckHsAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanSendCheckHsAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanSendCheckHsAtom = true := by decide
  let buf8 := leBytes32 (BitVec.ofNat 32 count) ++ leBytes32 (BitVec.ofNat 32 cap)
  have hlen8 : buf8.length = 8 := by simp [buf8, leBytes32]
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanSendCheckHsAtom pl chanSendCheckHsAtom.bytes hreal hpure
  let roMem : MtRoFrame := MtRoFrame.ptsToBytes (ch + 12#64) (.own 1) buf8 (by omega)
  let ro : MtRoFrame := roCode.sep roMem
  let pcTarget : BitVec 64 := if count < cap then pc + 12#64 else pc - 0x2c#64
  let K : MtIPropFor Extra := iprop(
    ∀ ps : PState,
      regsOwnAt tid { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps } -∗
      exclMonAt tid none -∗
      ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) -∗
      ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
      wpStop Program.pureMem stop tid E pcTarget)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanSendCheckHsAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanSendCheckHsAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (ch + 12#64) .discarded buf8)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pcTarget ∧ ∃ ps,
            rb' = { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps }))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (ch + 12#64) .discarded buf8)
        (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .discarded (leBytes32 (BitVec.ofNat 32 count)))
          (AtomSep.ptsTo (ch + 16#64) .discarded (leBytes32 (BitVec.ofNat 32 cap)))) := by
      dsimp only [buf8]
      rw [AtomSep.ptsTo_append (by simp [leBytes32]), leBytes32_length, bv64_add_add _ 12#64 4#64 16#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    have hz1 : (BitVec.ofNat 32 count).zeroExtend 64 = BitVec.ofNat 64 count := by bv_omega
    have hz2 : (BitVec.ofNat 32 cap).zeroExtend 64 = BitVec.ofNat 64 cap := by bv_omega
    have hlo := word32_pair_lo (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap)
    have hhi := word32_pair_hi (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap)
    sym_steps
    sym_branch
    · rw [hlo, hhi] at hbr ⊢
      have hlt : ¬ count < cap := by
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hbr
        have h1 : count % 2 ^ 32 = count := Nat.mod_eq_of_lt (by omega)
        have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
        omega
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with
        x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap,
        pstate := AtomSep.subPState (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap) })
      refine AtomSep.pure_sepConj_intro_left ⟨by simp [pcTarget, hlt, pl, mkFixedPl],
        ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hz1, hz2]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
    · rw [hlo, hhi] at hbr ⊢
      have hlt : count < cap := by
        simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hbr
        have h1 : count % 2 ^ 32 = count := Nat.mod_eq_of_lt (by omega)
        have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
        omega
      refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ { rb with
        x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap,
        pstate := AtomSep.subPState (BitVec.ofNat 32 count) (BitVec.ofNat 32 cap) })
      refine AtomSep.pure_sepConj_intro_left ⟨by simp [pcTarget, hlt, pl, mkFixedPl],
        ⟨_, rfl⟩⟩ ?_
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      rw [hz1, hz2]
      exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hjoin8 : ptsToBytes (Extra := Extra) (ch + 12#64) (.own 1) buf8 =
      iprop(ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) ∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap)) := by
    dsimp only [buf8]
    rw [ptsToBytes_append (Extra := Extra) (ch + 12#64) (.own 1)
          (leBytes32 (BitVec.ofNat 32 count)) (leBytes32 (BitVec.ofNat 32 cap)) (by simp [leBytes32]),
        leBytes32_length, bv64_add_add _ 12#64 4#64 16#64 rfl,
        ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq]
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanSendCheckHsAtom pl)
    (P_pre := AtomSep.ptsTo (ch + 12#64) .discarded buf8)
    (P_reg := fun pc' rb' => pc' = pcTarget ∧ ∃ ps,
        rb' = { rb with x8 := BitVec.ofNat 64 count, x9 := BitVec.ofNat 64 cap, pstate := ps })
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roMem, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', ps, hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roMem, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, hjoin8]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, ⟨hCount, hCap⟩⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with %ps hR hEx hCount hCap; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hCount, ⟨hCap, hK⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roMem, K, pl, mkFixedPl, chanSendCheckHsAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq, hjoin8]
  mt_frame
  mt_splitl [hCount, hCap]
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32] (by decide))
    mt_exact hCode

private theorem wpStop_chanSend_push {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ch buf : BitVec 64} {tail count cap : Nat}
    {oldMsg msg : MtMsg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 56 ≤ 2 ^ 48)
    (hx19 : rb.x19 = ch) (hx8 : rb.x8 = BitVec.ofNat 64 count) (hx9 : rb.x9 = BitVec.ofNat 64 cap)
    (hx22 : rb.x22 = msg.1) (hx21 : rb.x21 = msg.2.1) (hx20 : rb.x20 = msg.2.2)
    (hcap : cap < 2 ^ 31) (htail : tail < cap) (hcount : count < cap) :
    iprop(codeWords (Extra := Extra) pc
            [0xb9400a6a#32, 0x5280030b#32, 0xf940126c#32, 0x11000508#32,
             0xaa1303e0#32, 0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32,
             0x1a8a07e9#32, 0xa9005576#32, 0xf9000974#32, 0x91006274#32,
             0x29012269#32, 0x52800028#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count) ∗
          ptsTo64 (ch + 32#64) (.own 1) buf ∗
          ptsToMsg (slotAddr buf tail) (.own 1) oldMsg ∗
          (∀ rb' : MachineRegs,
            ∀ (_ : rb'.x0 = ch ∧ rb'.x8 = 1#64 ∧ rb'.x20 = ch + 24#64 ∧
             rb'.x19 = rb.x19 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
             rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
             rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
             rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp),
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 ((tail + 1) % cap)) -∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 (count + 1)) -∗
            ptsTo64 (ch + 32#64) (.own 1) buf -∗
            ptsToMsg (slotAddr buf tail) (.own 1) msg -∗
            wpStop Program.pureMem stop tid E (pc + 56#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanSendPushAtom pl chanSendPushAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanSendPushAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanSendPushAtom = true := by decide
  let hdrPre := leBytes32 (BitVec.ofNat 32 tail) ++ leBytes32 (BitVec.ofNat 32 count)
  let hdrPost := leBytes32 (BitVec.ofNat 32 ((tail + 1) % cap)) ++ leBytes32 (BitVec.ofNat 32 (count + 1))
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanSendPushAtom pl chanSendPushAtom.bytes hreal hpure
  let roBuf : MtRoFrame := MtRoFrame.ptsToBytes (ch + 32#64) (.own 1) (leBytes64 buf) (by simp [leBytes64])
  let ro : MtRoFrame := roCode.sep roBuf
  let rwHdr : MtRwFrame Extra := MtRwFrame.ptsToBytes (ch + 8#64) hdrPre (by simp [hdrPre, leBytes32])
  let rwSlot : MtRwFrame Extra := MtRwFrame.ptsToBytes (slotAddr buf tail) (msgBytes oldMsg) (by simp [msgBytes_length])
  let rwFrame : MtRwFrame Extra := rwHdr.sep rwSlot
  let RegOk (rb' : MachineRegs) : Prop :=
    rb'.x0 = ch ∧ rb'.x8 = 1#64 ∧ rb'.x20 = ch + 24#64 ∧
    rb'.x19 = rb.x19 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
    rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
    rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
    rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp
  let K : MtIPropFor Extra := iprop(
    ∀ rb' : MachineRegs, ∀ (_ : RegOk rb'),
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 ((tail + 1) % cap)) -∗
      ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 (count + 1)) -∗
      ptsTo64 (ch + 32#64) (.own 1) buf -∗
      ptsToMsg (slotAddr buf tail) (.own 1) msg -∗
      wpStop Program.pureMem stop tid E (pc + 56#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanSendPushAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanSendPushAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb)
          (AtomSep.sepConj
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 8#64) .full hdrPre)
              (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes oldMsg)))
            (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf)))))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 56#64 ∧ RegOk rb'))
          (AtomSep.sepConj (AtomSep.regsOwn rb')
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 8#64) .full hdrPost)
              (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes msg))))) := by
    have hsplit_slot : AtomSep.Entails (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes oldMsg))
        (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf tail) .full (leBytes64 oldMsg.1 ++ leBytes64 oldMsg.2.1))
          (AtomSep.ptsTo (slotAddr buf tail + 16#64) .full (leBytes64 oldMsg.2.2))) := by
      have hcat : msgBytes oldMsg = (leBytes64 oldMsg.1 ++ leBytes64 oldMsg.2.1) ++ leBytes64 oldMsg.2.2 := by
        simp [msgBytes, List.append_assoc]
      have hl16 : (leBytes64 oldMsg.1 ++ leBytes64 oldMsg.2.1).length = 16 := by simp [leBytes64]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [leBytes64]), hl16]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl
        (AtomSep.sepConj_mono (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit_slot)
          AtomSep.Entails.rfl))) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    -- Normalize umaddl address `x11` to `slotAddr buf tail` before `stp`/`str`
    have hslot_eq : buf + BitVec.zeroExtend 64 (BitVec.ofNat 32 tail) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = slotAddr buf tail := by
      unfold slotAddr
      have h24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 := rfl
      have hz : (BitVec.ofNat 32 tail).zeroExtend 64 = BitVec.ofNat 64 tail := by bv_omega
      rw [h24, hz]
      have hm : BitVec.ofNat 64 tail * 24#64 = BitVec.ofNat 64 (24 * tail) := by
        rw [BitVec.mul_comm]
        exact (BitVec.ofNat_mul 24 tail).symm
      rw [hm]
    have hcount_inc : BitVec.truncate 32 rb.x8 + BitVec.truncate 32 1#64 = BitVec.ofNat 32 (count + 1) := by
      rw [hx8]; bv_omega
    have htail_next :
        BitVec.truncate 32
          (if (BitVec.ofNat 32 tail + BitVec.truncate 32 1#64 == BitVec.truncate 32 rb.x9) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.ofNat 32 tail) + 1#64) =
        BitVec.ofNat 32 ((tail + 1) % cap) := by
      have hcap32 : BitVec.truncate 32 rb.x9 = BitVec.ofNat 32 cap := by rw [hx9]; bv_omega
      have h1_32 : BitVec.truncate 32 1#64 = 1#32 := rfl
      rw [hcap32, h1_32]
      by_cases heq : tail + 1 = cap
      · have hb : (BitVec.ofNat 32 tail + 1#32 == BitVec.ofNat 32 cap) = true := by
          simp only [beq_iff_eq]; bv_omega
        rw [hb]; simp only [↓reduceIte, heq, Nat.mod_self]; rfl
      · have hb : (BitVec.ofNat 32 tail + 1#32 == BitVec.ofNat 32 cap) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; apply heq
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : tail % 2 ^ 32 = tail := Nat.mod_eq_of_lt (by omega)
          have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
          omega
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; bv_omega
    have htail_rd : Arm64.word32OfBytesLE (AtomSep.Pure.readSlice hdrPre 0 4) 0 = BitVec.ofNat 32 tail :=
      word32_pair_lo4 (BitVec.ofNat 32 tail) (BitVec.ofNat 32 count)
    rw [htail_rd, hslot_eq, hcount_inc, htail_next]
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    let rbPost : MachineRegs :=
      { rb with
        x0 := rb.x19,
        x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64),
        x9 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ((tail + 1) % cap)),
        x10 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tail),
        x11 := slotAddr buf tail,
        x12 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tail + BitVec.truncate 32 1#64),
        x20 := rb.x19 + 24#64,
        pstate := AtomSep.subPState (BitVec.ofNat 32 tail + BitVec.truncate 32 1#64) (BitVec.truncate 32 rb.x9) }
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbPost)
    refine AtomSep.pure_sepConj_intro_left ⟨by simp [pl, mkFixedPl],
      ⟨hx19, rfl, by simp [rbPost, hx19], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ?_
    have hjoin_slot : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf tail) .full (leBytes64 msg.1 ++ leBytes64 msg.2.1))
          (AtomSep.ptsTo (slotAddr buf tail + 16#64) .full (leBytes64 msg.2.2)))
        (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes msg)) := by
      have hcat : msgBytes msg = (leBytes64 msg.1 ++ leBytes64 msg.2.1) ++ leBytes64 msg.2.2 := by
        simp [msgBytes, List.append_assoc]
      have hl16 : (leBytes64 msg.1 ++ leBytes64 msg.2.1).length = 16 := by simp [leBytes64]
      have hj := AtomSep.ptsTo_append (addr := slotAddr buf tail) (dq := .full)
        (bs1 := leBytes64 msg.1 ++ leBytes64 msg.2.1) (bs2 := leBytes64 msg.2.2) (by simp [leBytes64])
      rw [hl16] at hj
      conv => rhs; rw [hcat, hj]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbPost) _) _
    rw [hx22, hx21, hx20]
    refine AtomSep.Entails.trans (by sep_perm : AtomSep.Entails _
      (AtomSep.sepConj
        (AtomSep.sepConj (AtomSep.regsOwn rbPost)
          (AtomSep.sepConj (AtomSep.ptsTo (ch + 8#64) .full hdrPost)
            (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf tail) .full (leBytes64 msg.1 ++ leBytes64 msg.2.1))
              (AtomSep.ptsTo (slotAddr buf tail + 16#64) .full (leBytes64 msg.2.2)))))
        (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf)))) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin_slot)
  have hjoin_hdrPre : ptsToBytes (Extra := Extra) (ch + 8#64) (.own 1) hdrPre =
      iprop(ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 tail) ∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count)) := by
    dsimp only [hdrPre]
    rw [ptsToBytes_append (Extra := Extra) (ch + 8#64) (.own 1)
          (leBytes32 (BitVec.ofNat 32 tail)) (leBytes32 (BitVec.ofNat 32 count)) (by simp [leBytes32]),
        leBytes32_length, bv64_add_add _ 8#64 4#64 12#64 rfl,
        ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq]
  have hjoin_hdrPost : ptsToBytes (Extra := Extra) (ch + 8#64) (.own 1) hdrPost =
      iprop(ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 ((tail + 1) % cap)) ∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 (count + 1))) := by
    dsimp only [hdrPost]
    rw [ptsToBytes_append (Extra := Extra) (ch + 8#64) (.own 1)
          (leBytes32 (BitVec.ofNat 32 ((tail + 1) % cap))) (leBytes32 (BitVec.ofNat 32 (count + 1)))
          (by simp [leBytes32]),
        leBytes32_length, bv64_add_add _ 8#64 4#64 12#64 rfl,
        ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq]
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanSendPushAtom pl)
    (P_pre := AtomSep.sepConj
      (AtomSep.sepConj (AtomSep.ptsTo (ch + 8#64) .full hdrPre)
        (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes oldMsg)))
      (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf)))
    (P_reg := fun pc' rb' => pc' = pc + 56#64 ∧ RegOk rb')
    (R_post := fun _ _ => AtomSep.sepConj (AtomSep.ptsTo (ch + 8#64) .full hdrPost)
      (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes msg))) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem hmr hmo =>
      AtomSep.Entails.trans
        (AtomSep.sepConj_mono
          (MtRwFrame.memPool_sep hmr (fun h => MtRwFrame.memPool_ptsTo_full h)
            (fun h => MtRwFrame.memPool_ptsTo_full h))
          (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
              simp only [ro, roBuf, MtRoFrame.sep_roDom, ha, Bool.or_true])
            (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
        (AtomSep.bupd_sepConj _ _))
    hreaches
    (fun sf h_post _ ⟨hpc', hreg⟩ _ hholds => by
      have hread_hdr : sf.mem.readBytes (ch + 8#64) 8 = hdrPost := by
        have hlen8 : hdrPost.length = 8 := by simp [hdrPost, leBytes32]
        have h := groundHoldsAt_ptsTo_full_readBytes hholds
        rwa [hlen8] at h
      have hread_slot : sf.mem.readBytes (slotAddr buf tail) 24 = msgBytes msg := by
        have hholds2 : AtomSep.GroundHoldsAt sf h_post
            (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf tail) .full (msgBytes msg))
              (AtomSep.ptsTo (ch + 8#64) .full hdrPost)) := by
          rwa [AtomSep.sepConj_comm]
        have h := groundHoldsAt_ptsTo_full_readBytes hholds2
        rwa [msgBytes_length] at h
      have hlen_hdrPre : hdrPre.length = 8 := by simp [hdrPre, leBytes32]
      rw [hpc']
      simp only [rwFrame, rwHdr, rwSlot, ro, roCode, roBuf,
        MtRwFrame.postProp_sep, MtRwFrame.postProp_ptsToBytes,
        MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes,
        hlen_hdrPre, msgBytes_length, hread_hdr, hread_slot]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
          hjoin_hdrPost, ptsToBytes_leBytes64_eq, ← ptsToMsg_eq_ptsToBytes]
      mt_start as ⟨hK, ⟨hR, ⟨⟨⟨hTail, hCount⟩, hSlot⟩, ⟨⟨_, hBuf⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with %(MachineRegs.ofState sf) %hreg hR hEx hTail hCount hBuf hSlot
      mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hTail, ⟨hCount, ⟨hBuf, ⟨hSlot, hK⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, rwHdr, rwSlot, ro, roCode, roBuf, K, pl, mkFixedPl, chanSendPushAtom,
    MtRwFrame.preProp_sep, MtRwFrame.preProp_ptsToBytes,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
      hjoin_hdrPre, ptsToBytes_leBytes64_eq, ← ptsToMsg_eq_ptsToBytes]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc
    [0xb9400a6a#32, 0x5280030b#32, 0xf940126c#32, 0x11000508#32,
     0xaa1303e0#32, 0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32,
     0x1a8a07e9#32, 0xa9005576#32, 0xf9000974#32, 0x91006274#32,
     0x29012269#32, 0x52800028#32] (by decide))
  mt_exact hCode

/-- Shared tail of `mt_chan_send` starting at `sendPc + 0x6c`: writes `msg` into `buf[tail]`,
    advances `tail` and `count`, increments `seq`, applies the caller's view shift `hUpd`,
    unlocks `mu`, wakes futex waiters, restores callee-saved registers, and returns. -/
private theorem wpStop_chanSend_push_exit {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
    {sendPc lockPc unlockPc ch buf : BitVec 64} {cap head tail : Nat}
    {q : List MtMsg} {closed : Bool} {msg : MtMsg}
    {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
    {P_in P_out F : MtIPropFor Extra}
    {rb rbP : MachineRegs} {pad : List (BitVec 8)}
    (halign : sendPc.toNat % 4 = 0)
    (hbound : sendPc.toNat + 212 ≤ 2 ^ 48)
    (hunlockAlign : unlockPc.toNat % 4 = 0)
    (hbr4 : Arm64.Obj.BranchInRange (sendPc + 0xa8#64) unlockPc)
    (hsub_mu : N_mu.mask ⊆ E) (hsub_seq : N_seq.mask ⊆ E)
    (hsp16 : rb.sp.toNat % 16 = 0) (hpad : pad.length = 8)
    (hinv : 0 < cap ∧ cap < 2 ^ 31 ∧ head < cap ∧ tail < cap ∧
      q.length ≤ cap ∧ tail = (head + q.length) % cap)
    (hlt : q.length < cap)
    (hregP : rbP.x19 = ch ∧ rbP.x8 = BitVec.ofNat 64 q.length ∧ rbP.x9 = BitVec.ofNat 64 cap ∧
      rbP.x22 = msg.1 ∧ rbP.x21 = msg.2.1 ∧ rbP.x20 = msg.2.2 ∧
      rbP.sp = rb.sp - 64#64 ∧ rbP.x25 = rb.x25 ∧ rbP.x26 = rb.x26 ∧
      rbP.x27 = rb.x27 ∧ rbP.x28 = rb.x28 ∧ rbP.x29 = rb.x29)
    (hUpd : ∀ q closed, q.length < cap →
      Iris.BI.Entails iprop(P_in ∗ UserGhost q closed)
        (Iris.fupd E E iprop(UserGhost (q ++ [msg]) closed ∗ P_out))) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost) ∗
          chanSeqInv N_seq ch ∗ erasedTrace ∗
          regsOwnAt tid rbP ∗ exclMonAt tid none ∗
          ptsTo32 (ch + 4#64) (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 (ch + 8#64) (.own 1) (BitVec.ofNat 32 tail) ∗
          ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 q.length) ∗
          ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
          ptsTo32 (ch + 20#64) (.own 1) (if closed then 1#32 else 0#32) ∗
          ptsTo64 (ch + 32#64) (.own 1) buf ∗
          ringSlots buf cap head q ∗ UserGhost q closed ∗
          ptsToBytes (rb.sp - 64#64) (.own 1)
            (chanSendSavedStk rb.x30 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 pad) ∗
          P_in ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 64),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 64#64) (.own 1) stkBs' -∗ P_out -∗ F -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E (sendPc + 0x6c#64) := by
  have ha6c : (sendPc + 0x6c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have haa4 : (sendPc + 0xa4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have haa8 : (sendPc + 0xa8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have haac : (sendPc + 0xac#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hac0 : (sendPc + 0xc0#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hbound_push : (sendPc + 0x6c#64).toNat + 56 ≤ 2 ^ 48 := by
    have : (sendPc + 0x6c#64).toNat = sendPc.toNat + 0x6c := by
      rw [BitVec.toNat_add]; change (sendPc.toNat + 0x6c) % 2 ^ 64 = sendPc.toNat + 0x6c
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hbound_epil : (sendPc + 0xc0#64).toNat + 20 ≤ 2 ^ 48 := by
    have : (sendPc + 0xc0#64).toNat = sendPc.toNat + 0xc0 := by
      rw [BitVec.toNat_add]; change (sendPc.toNat + 0xc0) % 2 ^ 64 = sendPc.toNat + 0xc0
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hpush_cw : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWords (sendPc + 0x6c#64)
        [0xb9400a6a#32, 0x5280030b#32, 0xf940126c#32, 0x11000508#32,
         0xaa1303e0#32, 0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32,
         0x1a8a07e9#32, 0xa9005576#32, 0xf9000974#32, 0x91006274#32,
         0x29012269#32, 0x52800028#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := sendPc)
      (ws := mtChanSendWords sendPc lockPc unlockPc) 27 14
      (by simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanSendWords sendPc lockPc unlockPc).drop 27).take 14 =
        [0xb9400a6a#32, 0x5280030b#32, 0xf940126c#32, 0x11000508#32,
         0xaa1303e0#32, 0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32,
         0x1a8a07e9#32, 0xa9005576#32, 0xf9000974#32, 0x91006274#32,
         0x29012269#32, 0x52800028#32] from rfl,
      show BitVec.ofNat 64 (4 * 27) = 0x6c#64 from rfl] at h
    exact h
  have hepil_cw : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWords (sendPc + 0xc0#64)
        [0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0xd65f03c0#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := sendPc)
      (ws := mtChanSendWords sendPc lockPc unlockPc) 48 5
      (by simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanSendWords sendPc lockPc unlockPc).drop 48).take 5 =
        [0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32, 0xd65f03c0#32] from rfl,
      show BitVec.ofNat 64 (4 * 48) = 0xc0#64 from rfl] at h
    exact h
  have hcw41 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xa4#64) 0xb8680288#32 := codeWords_lookup 41 rfl rfl
  have hcw42 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xa8#64) (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0xa8#64) unlockPc) :=
    codeWords_lookup 42 rfl rfl
  have hcw43 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xac#64) 0xaa1403e0#32 := codeWords_lookup 43 rfl rfl
  have hcw44 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xac#64 + 4#64) 0x52801021#32 :=
    codeWords_lookup 44 rfl (bv64_add_add sendPc 0xac#64 4#64 (BitVec.ofNat 64 (4 * 44)) rfl)
  have hcw45 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xac#64 + 8#64) 0x12b00002#32 :=
    codeWords_lookup 45 rfl (bv64_add_add sendPc 0xac#64 8#64 (BitVec.ofNat 64 (4 * 45)) rfl)
  have hcw46 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xac#64 + 12#64) 0x52800c48#32 :=
    codeWords_lookup 46 rfl (bv64_add_add sendPc 0xac#64 12#64 (BitVec.ofNat 64 (4 * 46)) rfl)
  have hcw47 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0xac#64 + 16#64) 0xd4000001#32 :=
    codeWords_lookup 47 rfl (bv64_add_add sendPc 0xac#64 16#64 (BitVec.ofNat 64 (4 * 47)) rfl)
  rcases hinv with ⟨hcap0, hcap31, hhead, htail_lt, _, htail_eq⟩
  rcases hregP with ⟨hx19, hx8, hx9, hx22, hx21, hx20, hspP, hx25, hx26, hx27, hx28, hx29⟩
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hUnlockCode, ⟨#hLockInv, ⟨#hSeqInv, ⟨#hEr,
    ⟨hR, ⟨hEx, ⟨hHead, ⟨hTail, ⟨hCount, ⟨hCap, ⟨hClosed, ⟨hBuf, ⟨hRing, ⟨hUG,
    ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 1. Focus tail slot from `ringSlots`
  have hfocus := ringSlots_push_focus (Extra := Extra) (buf := buf) (msg := msg) hcap0 hhead hlt
  dsimp only at hfocus
  rw [← htail_eq] at hfocus
  mt_apply (entails_cut hfocus)
  mt_splitl [hRing]; · mt_exact hRing
  mt_intro ⟨⟨%oldMsg, hSlot⟩, hRingBack⟩
  -- 2. Execute 14-instruction push block (+0x6c..+0xa4)
  mt_apply (wpStop_chanSend_push (buf := buf) (oldMsg := oldMsg) (msg := msg) (r := none)
    ha6c hbound_push hx19 hx8 hx9 hx22 hx21 hx20 hcap31 htail_lt hlt)
  mt_splitl []; · mt_apply hpush_cw; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTail]; · mt_exact hTail
  mt_splitl [hCount]; · mt_exact hCount
  mt_splitl [hBuf]; · mt_exact hBuf
  mt_splitl [hSlot]; · mt_exact hSlot
  mt_intro %rbQ %hregQ hR hEx hTail hCount hBuf hSlot
  rw [bv64_add_add sendPc 0x6c#64 56#64 0xa4#64 rfl]
  rcases hregQ with ⟨hq0, hq8, hq20, _, _, _, _, _, hq25, hq26, hq27, hq28, hq29, _, hqsp⟩
  -- Put updated slot back into `ringSlots`
  mt_specialize hRingBack with hSlot
  -- 3. ldaddl w8, w8, [x20] (+0xa4)
  mt_apply (wpStop_chanSeq_ldaddl (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
    (word := 0xb8680288#32) (rs := .x8) (rn := .x20) (rt := .x8) (rb := rbQ) (r := none)
    haa4 (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hq20]) hsub_seq)
  mt_splitl []; · mt_exact hLse
  mt_splitl []; · mt_exact hSeqInv
  mt_splitl []; · mt_apply hcw41; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %seqOld _ hR hEx
  rw [bv64_add_add sendPc 0xa4#64 4#64 0xa8#64 rfl]
  -- 4. Apply caller view-shift `hUpd q closed hlt`
  mt_apply (entails_cut (hUpd q closed hlt))
  mt_splitl [hPin, hUG]; · mt_frame
  mt_intro hFupd
  mt_mod hFupd as hPair
  mt_cases hPair as ⟨hUG', hPout⟩
  -- 5. bl mt_mutex_unlock (+0xa8)
  let rbR : MachineRegs := { rbQ with x8 := seqOld.zeroExtend 64 }
  have hrbR_eq : rbQ.writeReg .W32 .x8 (seqOld.zeroExtend 64) = rbR := by
    simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbR]
  rw [hrbR_eq]
  have hrbR_x0 : rbR.x0 = ch := hq0
  have htail_next_eq : (tail + 1) % cap = (head + (q ++ [msg]).length) % cap := by
    simp only [List.length_append, List.length_singleton]
    rw [htail_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
    (rb := rbR) (r := none) haa8 hunlockAlign hbr4 hsub_mu hrbR_x0)
  mt_splitl []; · mt_apply hcw42; mt_exact hCode
  mt_splitl []; · mt_exact hUnlockCode
  mt_splitl []; · mt_exact hLockInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRingBack, hUG']
  · unfold chanLockBody
    mt_exists head, ((tail + 1) % cap), (q ++ [msg]), closed
    mt_splitl []
    · mt_pure
      refine ⟨hcap0, hcap31, hhead, Nat.mod_lt _ hcap0, by simp; omega, htail_next_eq⟩
    · simp only [List.length_append, List.length_singleton]; mt_frame
  · mt_intro _ hR hEx
    rw [bv64_add_add sendPc 0xa8#64 4#64 0xac#64 rfl]
    -- 6. FUTEX_WAKE_PRIVATE (+0xac..+0xc0)
    mt_apply (wpStop_futex_wake_seq (N_seq := N_seq) (ch := ch) (movX0Word := 0xaa1403e0#32)
      (srcReg := .x20) (rb := { rbR with x30 := sendPc + 0xac#64 }) haac (by decide)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rbR, hq20]))
    mt_splitl []; · mt_apply hcw43; mt_exact hCode
    mt_splitl []; · mt_apply hcw44; mt_exact hCode
    mt_splitl []; · mt_apply hcw45; mt_exact hCode
    mt_splitl []; · mt_apply hcw46; mt_exact hCode
    mt_splitl []; · mt_apply hcw47; mt_exact hCode
    mt_splitl []; · mt_exact hSeqInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro %n _ hR
    rw [bv64_add_add sendPc 0xac#64 20#64 0xc0#64 rfl]
    -- 7. Epilogue (+0xc0..+0xd4)
    have hsp_epil : (futexWakeRegs { rbR with x30 := sendPc + 0xac#64 } n).sp = rb.sp - 64#64 := by
      simpa [futexWakeRegs, rbR, hqsp] using hspP
    mt_apply (wpStop_chanSend_epilogue (sp0 := rb.sp) (x30_0 := rb.x30)
      (x24_0 := rb.x24) (x23_0 := rb.x23) (x22_0 := rb.x22) (x21_0 := rb.x21)
      (x20_0 := rb.x20) (x19_0 := rb.x19) (r := none) (pad := pad)
      hac0 hbound_epil hsp16 hsp_epil hpad)
    mt_splitl []; · mt_apply hepil_cw; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hStk]; · mt_exact hStk
    mt_intro hR hEx hStk
    let rbFinal : MachineRegs :=
      chanSendEpilRegs (futexWakeRegs { rbR with x30 := sendPc + 0xac#64 } n)
        rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 rb.x30 rb.sp
    have hpres_final : PreservesCalleeRegs rb rbFinal :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hq25.trans hx25, hq26.trans hx26,
       hq27.trans hx27, hq28.trans hx28, hq29.trans hx29, rfl, rfl⟩
    let stkBs' := chanSendSavedStk rb.x30 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 pad
    have hstk_len' : stkBs'.length = 64 := by simp [stkBs', leBytes64, hpad]
    mt_specialize hK with %rbFinal %hpres_final %stkBs' %hstk_len' hR hEx hStk hPout hF
    mt_exact hK

/-- Higher-order specification for `mt_chan_send(ch, a, b, c)`: acquires `ch->mu`, waits via
    `FUTEX_WAIT_PRIVATE` on `ch->seq` while `count == cap`, writes `msg = (a, b, c)` into the
    ring buffer, applies the caller's view shift `hUpd`, increments `ch->seq`, unlocks `ch->mu`,
    wakes waiters via `FUTEX_WAKE_PRIVATE`, and returns preserving `PreservesCalleeRegs` and
    the 64-byte stack slice. -/
public theorem mt_chan_send_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
    {sendPc lockPc unlockPc ch buf : BitVec 64} {cap : Nat}
    {msg : MtMsg}
    {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
    {P_in P_out F : MtIPropFor Extra}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : sendPc.toNat % 4 = 0)
    (hbound : sendPc.toNat + 212 ≤ 2 ^ 48)
    (hlockAlign : lockPc.toNat % 4 = 0)
    (hunlockAlign : unlockPc.toNat % 4 = 0)
    (hbr1 : Arm64.Obj.BranchInRange (sendPc + 0x20#64) lockPc)
    (hbr2 : Arm64.Obj.BranchInRange (sendPc + 0x3c#64) unlockPc)
    (hbr3 : Arm64.Obj.BranchInRange (sendPc + 0x5c#64) lockPc)
    (hbr4 : Arm64.Obj.BranchInRange (sendPc + 0xa8#64) unlockPc)
    (hsub_mu : N_mu.mask ⊆ E)
    (hsub_seq : N_seq.mask ⊆ E)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = ch)
    (hx1 : rb.x1 = msg.1)
    (hx2 : rb.x2 = msg.2.1)
    (hx3 : rb.x3 = msg.2.2)
    (hstk : stkBs.length = 64)
    (hUpd : ∀ q closed, q.length < cap →
      Iris.BI.Entails iprop(P_in ∗ UserGhost q closed)
        (Iris.fupd E E iprop(UserGhost (q ++ [msg]) closed ∗ P_out))) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledChanInv N_mu N_seq ch buf cap UserGhost ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 64#64) (.own 1) stkBs ∗ P_in ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 64),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 64#64) (.own 1) stkBs' -∗ P_out -∗ F -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E sendPc := by
  have ha20 : (sendPc + 0x20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (sendPc + 0x24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha30 : (sendPc + 0x30#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha34 : (sendPc + 0x34#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha38 : (sendPc + 0x38#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha3c : (sendPc + 0x3c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha40 : (sendPc + 0x40#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha58 : (sendPc + 0x58#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha5c : (sendPc + 0x5c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha60 : (sendPc + 0x60#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hbound_lo : (sendPc + 0x24#64).toNat + 12 ≤ 2 ^ 48 := by
    have : (sendPc + 0x24#64).toNat = sendPc.toNat + 0x24 := by
      rw [BitVec.toNat_add]; change (sendPc.toNat + 0x24) % 2 ^ 64 = sendPc.toNat + 0x24
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hbound_hs : (sendPc + 0x60#64).toNat + 12 ≤ 2 ^ 48 := by
    have : (sendPc + 0x60#64).toNat = sendPc.toNat + 0x60 := by
      rw [BitVec.toNat_add]; change (sendPc.toNat + 0x60) % 2 ^ 64 = sendPc.toNat + 0x60
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hprol_cw : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWords sendPc
        [0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
         0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := sendPc)
      (ws := mtChanSendWords sendPc lockPc unlockPc) 0 8
      (by simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanSendWords sendPc lockPc unlockPc).drop 0).take 8 =
        [0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
         0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32] from rfl,
      show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hchklo_cw : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWords (sendPc + 0x24#64) [0x2941a668#32, 0x6b09011f#32, 0x54000203#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := sendPc)
      (ws := mtChanSendWords sendPc lockPc unlockPc) 9 3
      (by simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanSendWords sendPc lockPc unlockPc).drop 9).take 3 =
        [0x2941a668#32, 0x6b09011f#32, 0x54000203#32] from rfl,
      show BitVec.ofNat 64 (4 * 9) = 0x24#64 from rfl] at h
    exact h
  have hchkhs_cw : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWords (sendPc + 0x60#64) [0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := sendPc)
      (ws := mtChanSendWords sendPc lockPc unlockPc) 24 3
      (by simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanSendWords sendPc lockPc unlockPc).drop 24).take 3 =
        [0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32] from rfl,
      show BitVec.ofNat 64 (4 * 24) = 0x60#64 from rfl] at h
    exact h
  have hcw8 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x20#64) (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x20#64) lockPc) :=
    codeWords_lookup 8 rfl rfl
  have hcw12 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x30#64) 0x91006278#32 := codeWords_lookup 12 rfl rfl
  have hcw13 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x34#64) 0x88dfff17#32 := codeWords_lookup 13 rfl rfl
  have hcw14 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x38#64) 0xaa1303e0#32 := codeWords_lookup 14 rfl rfl
  have hcw15 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x3c#64) (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x3c#64) unlockPc) :=
    codeWords_lookup 15 rfl rfl
  have hcw16 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64) 0x91006260#32 := codeWords_lookup 16 rfl rfl
  have hcw17 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64 + 4#64) 0x52801001#32 :=
    codeWords_lookup 17 rfl (bv64_add_add sendPc 0x40#64 4#64 (BitVec.ofNat 64 (4 * 17)) rfl)
  have hcw18 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64 + 8#64) 0xaa1703e2#32 :=
    codeWords_lookup 18 rfl (bv64_add_add sendPc 0x40#64 8#64 (BitVec.ofNat 64 (4 * 18)) rfl)
  have hcw19 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64 + 12#64) 0xaa1f03e3#32 :=
    codeWords_lookup 19 rfl (bv64_add_add sendPc 0x40#64 12#64 (BitVec.ofNat 64 (4 * 19)) rfl)
  have hcw20 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64 + 16#64) 0x52800c48#32 :=
    codeWords_lookup 20 rfl (bv64_add_add sendPc 0x40#64 16#64 (BitVec.ofNat 64 (4 * 20)) rfl)
  have hcw21 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x40#64 + 20#64) 0xd4000001#32 :=
    codeWords_lookup 21 rfl (bv64_add_add sendPc 0x40#64 20#64 (BitVec.ofNat 64 (4 * 21)) rfl)
  have hcw22 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x58#64) 0xaa1303e0#32 := codeWords_lookup 22 rfl rfl
  have hcw23 : codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ⊢
      codeWord (sendPc + 0x5c#64) (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x5c#64) lockPc) :=
    codeWords_lookup 23 rfl rfl
  let pad := (stkBs.drop 8).take 8
  have hpad : pad.length = 8 := by simp [pad, hstk]
  let savedStk := chanSendSavedStk rb.x30 rb.x24 rb.x23 rb.x22 rb.x21 rb.x20 rb.x19 pad
  let Kret : MtIPropFor Extra := iprop(
    ∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
      ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 64),
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗
        ptsToBytes (rb.sp - 64#64) (.own 1) stkBs' -∗ P_out -∗ F -∗
        wpStop Program.pureMem stop tid E rb.x30)
  let LoopRegsOk (rbL : MachineRegs) : Prop :=
    rbL.x19 = ch ∧ rbL.x20 = msg.2.2 ∧ rbL.x21 = msg.2.1 ∧ rbL.x22 = msg.1 ∧
    rbL.x24 = ch + 24#64 ∧ rbL.sp = rb.sp - 64#64 ∧
    rbL.x25 = rb.x25 ∧ rbL.x26 = rb.x26 ∧ rbL.x27 = rb.x27 ∧ rbL.x28 = rb.x28 ∧ rbL.x29 = rb.x29
  let LoopPre (rbL : MachineRegs) : MtIPropFor Extra :=
    iprop(⌜LoopRegsOk rbL⌝ ∗
          mtCpuLse ∗
          codeWords (Extra := Extra) sendPc (mtChanSendWords sendPc lockPc unlockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost) ∗
          chanSeqInv N_seq ch ∗ erasedTrace ∗
          regsOwnAt tid rbL ∗ exclMonAt tid none ∗
          chanLockBody ch buf cap UserGhost ∗
          ptsToBytes (rb.sp - 64#64) (.own 1) savedStk ∗ P_in ∗ F ∗ Kret)
  -- Löb loop at `sendPc + 0x34` (while count == cap: ldar seq, unlock, futex_wait, lock, recheck)
  have hloop :
      (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(∀ rbL : MachineRegs, LoopPre rbL -∗
          wpStop Program.pureMem stop tid E (sendPc + 0x34#64)) := by
    apply mtU_loeb
    mt_start as IH
    mt_intro %rbL hP
    dsimp only [LoopPre]
    mt_cases hP as ⟨%hlok, ⟨#hLse, ⟨#hCode, ⟨#hLockCode, ⟨#hUnlockCode, ⟨#hLockInv, ⟨#hSeqInv, ⟨#hEr,
      ⟨hR, ⟨hEx, ⟨hBody, ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rcases hlok with ⟨hl19, hl20, hl21, hl22, hl24, hlsp, hl25, hl26, hl27, hl28, hl29⟩
    -- ldar w23, [x24] (+0x34)
    mt_apply (wpStop_chanSeq_ldar (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
      (word := 0x88dfff17#32) (rn := .x24) (rt := .x23) (rb := rbL)
      ha34 (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hl24]) hsub_seq)
    mt_splitl []; · mt_exact hSeqInv
    mt_splitl []; · mt_apply hcw13; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro %seqVal hLc hR
    rw [bv64_add_add sendPc 0x34#64 4#64 0x38#64 rfl]
    -- Strip `▷` from IH using `hLc`
    mt_mod IH using hLc as IH
    -- mov x0, x19 (+0x38)
    let rbL1 : MachineRegs := { rbL with x23 := seqVal.zeroExtend 64 }
    have hrbL1_eq : rbL.writeReg .W32 .x23 (seqVal.zeroExtend 64) = rbL1 := by
      simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbL1]
    rw [hrbL1_eq]
    let rbL2 : MachineRegs := { rbL1 with x0 := ch }
    have he14 : evalPureWord? (sendPc + 0x38#64) 0xaa1303e0#32 rbL1 = some (sendPc + 0x3c#64, rbL2) := by
      have h3c : sendPc + 0x38#64 + 4#64 = sendPc + 0x3c#64 := bv64_add_add _ _ _ _ rfl
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        rbL1, hl19, h3c, rbL2]
    mt_apply (wpStop_pure_step_lc ha38 he14)
    mt_splitl []; · mt_apply hcw14; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro _ hR
    -- bl mt_mutex_unlock (+0x3c)
    mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
      (rb := rbL2) (r := none) ha3c hunlockAlign hbr2 hsub_mu rfl)
    mt_splitl []; · mt_apply hcw15; mt_exact hCode
    mt_splitl []; · mt_exact hUnlockCode
    mt_splitl []; · mt_exact hLockInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hBody]; · mt_exact hBody
    mt_intro _ hR hEx
    rw [bv64_add_add sendPc 0x3c#64 4#64 0x40#64 rfl]
    -- FUTEX_WAIT_PRIVATE (+0x40..+0x58)
    let rbL3 : MachineRegs := { rbL2 with x30 := sendPc + 0x40#64 }
    mt_apply (wpStop_futex_wait_seq (N_seq := N_seq) (ch := ch)
      (movX2Word := 0xaa1703e2#32) (srcReg := .x23) (rb := rbL3)
      ha40 hsub_seq (by simp [rbL3, rbL2, rbL1, hl19]) (by decide) rfl)
    mt_splitl []; · mt_apply hcw16; mt_exact hCode
    mt_splitl []; · mt_apply hcw17; mt_exact hCode
    mt_splitl []; · mt_apply hcw18; mt_exact hCode
    mt_splitl []; · mt_apply hcw19; mt_exact hCode
    mt_splitl []; · mt_apply hcw20; mt_exact hCode
    mt_splitl []; · mt_apply hcw21; mt_exact hCode
    mt_splitl []; · mt_exact hSeqInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro %ret _ hR
    rw [bv64_add_add sendPc 0x40#64 24#64 0x58#64 rfl]
    -- mov x0, x19 (+0x58)
    let rbL4 : MachineRegs := futexWaitRegs rbL3 .x23 ret
    let rbL5 : MachineRegs := { rbL4 with x0 := ch }
    have he22 : evalPureWord? (sendPc + 0x58#64) 0xaa1303e0#32 rbL4 = some (sendPc + 0x5c#64, rbL5) := by
      have h5c : sendPc + 0x58#64 + 4#64 = sendPc + 0x5c#64 := bv64_add_add _ _ _ _ rfl
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
        AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
        MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        rbL4, rbL3, rbL2, rbL1, hl19, h5c, rbL5]
    mt_apply (wpStop_pure_step_lc ha58 he22)
    mt_splitl []; · mt_apply hcw22; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro _ hR
    -- bl mt_mutex_lock (+0x5c)
    mt_apply (wpStop_bl_mutex_lock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
      (rb := rbL5) (r := none) ha5c hlockAlign hbr3 hsub_mu rfl)
    mt_splitl []; · mt_exact hLse
    mt_splitl []; · mt_apply hcw23; mt_exact hCode
    mt_splitl []; · mt_exact hLockCode
    mt_splitl []; · mt_exact hLockInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_intro %rbM %hpresM _ hR hEx hBody
    rw [bv64_add_add sendPc 0x5c#64 4#64 0x60#64 rfl]
    -- Unpack `chanLockBody` and run `checkHs` (+0x60..+0x6c)
    unfold chanLockBody
    mt_cases hBody as ⟨%head, ⟨%tail, ⟨%q, ⟨%closed, ⟨%hinv, ⟨hHead, ⟨hTail, ⟨hCount, ⟨hCap, ⟨hClosed, ⟨hBuf, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rcases hpresM with ⟨hm19', hm20', hm21', hm22', _, hm24', hm25', hm26', hm27', hm28', hm29', _, hmsp'⟩
    have hm19 : rbM.x19 = ch := hm19'.trans hl19
    mt_apply (wpStop_chanSend_checkHs (ch := ch) (count := q.length) (cap := cap)
      (rb := rbM) (r := none) ha60 hbound_hs hm19 hinv.2.1 hinv.2.2.2.2.1)
    mt_splitl []; · mt_apply hchkhs_cw; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hCount]; · mt_exact hCount
    mt_splitl [hCap]; · mt_exact hCap
    mt_intro %ps hR hEx hCount hCap
    by_cases hlt : q.length < cap
    · simp only [hlt, ↓reduceIte, bv64_add_add sendPc 0x60#64 12#64 0x6c#64 rfl]
      mt_apply (wpStop_chanSend_push_exit (sendPc := sendPc) (lockPc := lockPc) (unlockPc := unlockPc)
        (ch := ch) (buf := buf) (cap := cap) (head := head) (tail := tail) (q := q) (closed := closed)
        (msg := msg) (UserGhost := UserGhost) (P_in := P_in) (P_out := P_out) (F := F)
        (rb := rb) (rbP := { rbM with x8 := BitVec.ofNat 64 q.length, x9 := BitVec.ofNat 64 cap, pstate := ps })
        (pad := pad) halign hbound hunlockAlign hbr4 hsub_mu hsub_seq hsp16 hpad hinv hlt
        ⟨hm19, rfl, rfl, hm22'.trans hl22, hm21'.trans hl21, hm20'.trans hl20,
         hmsp'.trans hlsp, hm25'.trans hl25, hm26'.trans hl26,
         hm27'.trans hl27, hm28'.trans hl28, hm29'.trans hl29⟩ hUpd)
      mt_frame
    · simp only [hlt, ↓reduceIte]
      have hback : sendPc + 0x60#64 - 0x2c#64 = sendPc + 0x34#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      rw [hback]
      let rbNext : MachineRegs :=
        { rbM with x8 := BitVec.ofNat 64 q.length, x9 := BitVec.ofNat 64 cap, pstate := ps }
      have hnext_ok : LoopRegsOk rbNext :=
        ⟨hm19, hm20'.trans hl20, hm21'.trans hl21, hm22'.trans hl22,
         hm24'.trans hl24, hmsp'.trans hlsp, hm25'.trans hl25,
         hm26'.trans hl26, hm27'.trans hl27, hm28'.trans hl28,
         hm29'.trans hl29⟩
      mt_specialize IH with %rbNext
      mt_apply IH
      mt_splitl []; · mt_pure; exact hnext_ok
      mt_splitl []; · mt_exact hLse
      mt_splitl []; · mt_exact hCode
      mt_splitl []; · mt_exact hLockCode
      mt_splitl []; · mt_exact hUnlockCode
      mt_splitl []; · mt_exact hLockInv
      mt_splitl []; · mt_exact hSeqInv
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRing, hUG]
      · mt_exists head, tail, q, closed
        mt_splitl []
        · mt_pure; exact hinv
        · mt_frame
      · mt_splitl [hStk]; · mt_exact hStk
        mt_splitl [hPin]; · mt_exact hPin
        mt_splitl [hF]; · mt_exact hF
        mt_exact hK
  -- Main entry of `mt_chan_send`
  unfold CompiledChanInv
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLockCode, ⟨#hUnlockCode, ⟨⟨%_hdisj, ⟨#hLockInv, #hSeqInv⟩⟩,
    ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 1. Prologue (+0x00..+0x20)
  mt_apply (wpStop_chanSend_prologue (r := r) halign (by omega) hsp16 hstk)
  mt_splitl []; · mt_apply hprol_cw; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro hR hEx hStk
  -- 2. bl mt_mutex_lock (+0x20)
  mt_apply (wpStop_bl_mutex_lock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
    (rb := chanSendProlRegs rb) (r := none) ha20 hlockAlign hbr1 hsub_mu hx0)
  mt_splitl []; · mt_exact hLse
  mt_splitl []; · mt_apply hcw8; mt_exact hCode
  mt_splitl []; · mt_exact hLockCode
  mt_splitl []; · mt_exact hLockInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_intro %rb2 %hpres2 _ hR hEx hBody
  rw [bv64_add_add sendPc 0x20#64 4#64 0x24#64 rfl]
  -- 3. Unpack `chanLockBody` and run `checkLo` (+0x24..+0x30)
  unfold chanLockBody
  mt_cases hBody as ⟨%head, ⟨%tail, ⟨%q, ⟨%closed, ⟨%hinv, ⟨hHead, ⟨hTail, ⟨hCount, ⟨hCap, ⟨hClosed, ⟨hBuf, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rcases hpres2 with ⟨h2_19', h2_20', h2_21', h2_22', _, _, h2_25', h2_26', h2_27', h2_28', h2_29', _, h2_sp'⟩
  have h2_19 : rb2.x19 = ch := h2_19'.trans hx0
  mt_apply (wpStop_chanSend_checkLo (ch := ch) (count := q.length) (cap := cap)
    (rb := rb2) (r := none) ha24 hbound_lo h2_19 hinv.2.1 hinv.2.2.2.2.1)
  mt_splitl []; · mt_apply hchklo_cw; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hCount]; · mt_exact hCount
  mt_splitl [hCap]; · mt_exact hCap
  mt_intro %ps hR hEx hCount hCap
  by_cases hlt : q.length < cap
  · -- Fast path: jump straight to `sendPc + 0x6c`
    simp only [hlt, ↓reduceIte, bv64_add_add sendPc 0x24#64 0x48#64 0x6c#64 rfl]
    mt_apply (wpStop_chanSend_push_exit (sendPc := sendPc) (lockPc := lockPc) (unlockPc := unlockPc)
      (ch := ch) (buf := buf) (cap := cap) (head := head) (tail := tail) (q := q) (closed := closed)
      (msg := msg) (UserGhost := UserGhost) (P_in := P_in) (P_out := P_out) (F := F)
      (rb := rb) (rbP := { rb2 with x8 := BitVec.ofNat 64 q.length, x9 := BitVec.ofNat 64 cap, pstate := ps })
      (pad := pad) halign hbound hunlockAlign hbr4 hsub_mu hsub_seq hsp16 hpad hinv hlt
      ⟨h2_19, rfl, rfl, h2_22'.trans hx1, h2_21'.trans hx2, h2_20'.trans hx3,
       h2_sp', h2_25', h2_26', h2_27', h2_28', h2_29'⟩ hUpd)
    mt_frame
  · -- Slow path: `add x24, x19, #0x18` (+0x30) then enter Löb loop at `+0x34`
    simp only [hlt, ↓reduceIte, bv64_add_add sendPc 0x24#64 12#64 0x30#64 rfl]
    let rb2' : MachineRegs :=
      { rb2 with x8 := BitVec.ofNat 64 q.length, x9 := BitVec.ofNat 64 cap, pstate := ps }
    let rb3 : MachineRegs := { rb2' with x24 := ch + 24#64 }
    have he12 : evalPureWord? (sendPc + 0x30#64) 0x91006278#32 rb2' = some (sendPc + 0x34#64, rb3) := by
      have h34 : sendPc + 0x30#64 + 4#64 = sendPc + 0x34#64 := bv64_add_add _ _ _ _ rfl
      dsimp only [evalPureWord?]
      rw [show Arm64.decode 0x91006278#32 = some (.addSubImm .W64 .ADD .x24 .x19 0x18#12 false) by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
        AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        rb2', h2_19, h34, rb3]
    mt_apply (wpStop_pure_step_lc ha30 he12)
    mt_splitl []; · mt_apply hcw12; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro _ hR
    have hok3 : LoopRegsOk rb3 :=
      ⟨h2_19, h2_20'.trans hx3, h2_21'.trans hx2, h2_22'.trans hx1,
       rfl, h2_sp', h2_25', h2_26', h2_27', h2_28', h2_29'⟩
    mt_apply (entails_cut hloop)
    mt_splitl []; · mt_frame
    mt_intro hL
    mt_specialize hL with %rb3
    mt_apply hL
    dsimp only [LoopPre]
    mt_splitl []; · mt_pure; exact hok3
    mt_splitl []; · mt_exact hLse
    mt_splitl []; · mt_exact hCode
    mt_splitl []; · mt_exact hLockCode
    mt_splitl []; · mt_exact hUnlockCode
    mt_splitl []; · mt_exact hLockInv
    mt_splitl []; · mt_exact hSeqInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRing, hUG]
    · unfold chanLockBody
      mt_exists head, tail, q, closed
      mt_splitl []
      · mt_pure; exact hinv
      · mt_frame
    · mt_splitl [hStk]; · mt_exact hStk
      mt_splitl [hPin]; · mt_exact hPin
      mt_splitl [hF]; · mt_exact hF
      mt_exact hK

/-! ## 7. `mt_chan_recv` Specification -/

private def chanRecvProlAtom : CodeAtom :=
  { id := ⟨"mt_chan_recv_prol", 0⟩
    bytes := wordsToBytes [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32]
    align := 4, relocs := [] }

private def chanRecvPopAtom : CodeAtom :=
  { id := ⟨"mt_chan_recv_pop", 0⟩
    bytes := wordsToBytes
      [ 0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
        0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
        0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
        0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
        0x1a8907e9#32, 0xb9000669#32 ]
    align := 4, relocs := [] }

private def chanRecvEpilAtom : CodeAtom :=
  { id := ⟨"mt_chan_recv_epil", 0⟩
    bytes := wordsToBytes [0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32]
    align := 4, relocs := [] }

private abbrev chanRecvSavedStk (x30_0 x21_0 x20_0 x19_0 : BitVec 64) : List (BitVec 8) :=
  leBytes64 x30_0 ++ leBytes64 x21_0 ++ leBytes64 x20_0 ++ leBytes64 x19_0

private abbrev chanRecvProlRegs (rb : MachineRegs) : MachineRegs :=
  { rb with sp := rb.sp - 32#64, x19 := rb.x0, x20 := rb.x1 }

private abbrev chanRecvEpilRegs (rb : MachineRegs) (retVal x21_0 x20_0 x19_0 x30_0 sp0 : BitVec 64) :
    MachineRegs :=
  { rb with x0 := retVal, x19 := x19_0, x20 := x20_0, x21 := x21_0, x30 := x30_0, sp := sp0 }

private theorem wpStop_chanRecv_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {stkBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 32) :
    iprop(codeWords (Extra := Extra) pc
            [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          (regsOwnAt tid (chanRecvProlRegs rb) -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) (chanRecvSavedStk rb.x30 rb.x21 rb.x20 rb.x19) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := chanRecvSavedStk rb.x30 rb.x21 rb.x20 rb.x19
  let rbOut : MachineRegs := chanRecvProlRegs rb
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanRecvProlAtom pl chanRecvProlAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanRecvProlAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanRecvProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom chanRecvProlAtom pl chanRecvProlAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes (rb.sp - 32#64) stkBs (by omega)
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 16#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanRecvProlAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanRecvProlAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 16#64 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk))) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (stkBs.take 16))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (stkBs.drop 16))) := by
      have hcat : stkBs = stkBs.take 16 ++ stkBs.drop 16 := (List.take_append_drop 16 stkBs).symm
      have hl1 : (stkBs.take 16).length = 16 := by simp [hstk]
      have hl2 : (stkBs.drop 16).length = 16 := by simp [hstk]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2]), hl1]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x30 ++ leBytes64 rb.x21))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
        (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) := by
      have hcat2 : savedStk = (leBytes64 rb.x30 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19) := by
        dsimp only [savedStk, chanRecvSavedStk]; simp [List.append_assoc]
      have hl16 : (leBytes64 rb.x30 ++ leBytes64 rb.x21).length = 16 := by simp [leBytes64]
      have hj := AtomSep.ptsTo_append (addr := rb.sp - 32#64) (dq := .full)
        (bs1 := leBytes64 rb.x30 ++ leBytes64 rb.x21) (bs2 := leBytes64 rb.x20 ++ leBytes64 rb.x19)
        (by simp [leBytes64])
      rw [hl16] at hj
      conv => rhs; rw [hcat2, hj]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanRecvProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
    (P_reg := fun pc' rb' => pc' = pc + 16#64 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_sv : savedStk.length = 32 := by simp [savedStk, leBytes64]
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_sv] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hstk, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hMem, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hMem; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hMem, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, chanRecvProlAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32] (by decide))
  mt_exact hCode

private theorem wpStop_chanRecv_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc sp0 retVal x30_0 x21_0 x20_0 x19_0 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hsp0 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 32#64)
    (hx20 : (rb.x20.truncate 32).zeroExtend 64 = retVal) :
    iprop(codeWords (Extra := Extra) pc
            [0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (sp0 - 32#64) (.own 1) (chanRecvSavedStk x30_0 x21_0 x20_0 x19_0) ∗
          (regsOwnAt tid (chanRecvEpilRegs rb retVal x21_0 x20_0 x19_0 x30_0 sp0) -∗
            exclMonAt tid none -∗
            ptsToBytes (sp0 - 32#64) (.own 1) (chanRecvSavedStk x30_0 x21_0 x20_0 x19_0) -∗
            wpStop Program.pureMem stop tid E x30_0)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := chanRecvSavedStk x30_0 x21_0 x20_0 x19_0
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanRecvEpilAtom pl chanRecvEpilAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanRecvEpilAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanRecvEpilAtom = true := by decide
  have hlen_sv : savedStk.length = 32 := by simp [savedStk, leBytes64]
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanRecvEpilAtom pl chanRecvEpilAtom.bytes hreal hpure
  let roStk : MtRoFrame := MtRoFrame.ptsToBytes (sp0 - 32#64) (.own 1) savedStk (by omega)
  let ro : MtRoFrame := roCode.sep roStk
  let rbOut : MachineRegs := chanRecvEpilRegs rb retVal x21_0 x20_0 x19_0 x30_0 sp0
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗ ptsToBytes (sp0 - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E x30_0)
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanRecvEpilAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanRecvEpilAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = x30_0 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsp_sub16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
    have hsp_add32 : rb.sp + 32#64 = sp0 := by rw [hsp]; bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
        (AtomSep.sepConj (AtomSep.ptsTo rb.sp .discarded (leBytes64 x30_0))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 8#64) .discarded (leBytes64 x21_0))
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 16#64) .discarded (leBytes64 x20_0))
              (AtomSep.ptsTo (rb.sp + 24#64) .discarded (leBytes64 x19_0))))) := by
      rw [← hsp]
      have hl8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => by simp [leBytes64]
      have hcat : savedStk = leBytes64 x30_0 ++ (leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0)) := by
        dsimp only [savedStk, chanRecvSavedStk]; simp [List.append_assoc]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hl8]), hl8,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 8#64 8#64 16#64 rfl,
          AtomSep.ptsTo_append (by simp [hl8]), hl8, bv64_add_add _ 16#64 8#64 24#64 rfl]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hsp_add32]
    have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
    have hx0_eq : BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x20))) =
        retVal := by
      rw [h0, BitVec.zero_or, ← hx20]; bv_omega
    rw [hx0_eq]
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanRecvEpilAtom pl)
    (P_pre := AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
    (P_reg := fun pc' rb' => pc' = x30_0 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roStk, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roStk, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, hStk⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roStk, K, pl, mkFixedPl, chanRecvEpilAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_splitl []
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] (by decide))
    mt_exact hCode

private theorem wpStop_chanRecv_pop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ch buf out : BitVec 64} {head count' cap : Nat}
    {m oldOut : MtMsg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 72 ≤ 2 ^ 48)
    (hx19 : rb.x19 = ch) (hx20 : rb.x20 = out) (hx8 : rb.x8 = BitVec.ofNat 64 (count' + 1))
    (hcap : cap < 2 ^ 31) (hhead : head < cap) (hcount : count' + 1 ≤ cap) :
    iprop(codeWords (Extra := Extra) pc
            [0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
             0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
             0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
             0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
             0x1a8907e9#32, 0xb9000669#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 (ch + 4#64) (.own 1) (BitVec.ofNat 32 head) ∗
          ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 (count' + 1)) ∗
          ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
          ptsTo64 (ch + 32#64) (.own 1) buf ∗
          ptsToMsg (slotAddr buf head) (.own 1) m ∗
          ptsToMsg out (.own 1) oldOut ∗
          (∀ rb' : MachineRegs,
            ∀ (_ : rb'.x0 = ch ∧ rb'.x20 = 1#64 ∧ rb'.x21 = ch + 24#64 ∧
             rb'.x19 = rb.x19 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
             rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
             rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
             rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp),
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsTo32 (ch + 4#64) (.own 1) (BitVec.ofNat 32 ((head + 1) % cap)) -∗
            ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count') -∗
            ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
            ptsTo64 (ch + 32#64) (.own 1) buf -∗
            ptsToMsg (slotAddr buf head) (.own 1) m -∗
            ptsToMsg out (.own 1) m -∗
            wpStop Program.pureMem stop tid E (pc + 72#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice chanRecvPopAtom pl chanRecvPopAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc chanRecvPopAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq chanRecvPopAtom = true := by decide
  let roCode : MtRoFrame := MtRoFrame.codeAtom chanRecvPopAtom pl chanRecvPopAtom.bytes hreal hpure
  let roCap : MtRoFrame := MtRoFrame.ptsToBytes (ch + 16#64) (.own 1) (leBytes32 (BitVec.ofNat 32 cap)) (by simp [leBytes32])
  let roBuf : MtRoFrame := MtRoFrame.ptsToBytes (ch + 32#64) (.own 1) (leBytes64 buf) (by simp [leBytes64])
  let roSlot : MtRoFrame := MtRoFrame.ptsToBytes (slotAddr buf head) (.own 1) (msgBytes m) (by simp [msgBytes_length])
  let ro : MtRoFrame := roCode.sep (roCap.sep (roBuf.sep roSlot))
  let rwHead : MtRwFrame Extra := MtRwFrame.ptsToBytes (ch + 4#64) (leBytes32 (BitVec.ofNat 32 head)) (by simp [leBytes32])
  let rwCount : MtRwFrame Extra := MtRwFrame.ptsToBytes (ch + 12#64) (leBytes32 (BitVec.ofNat 32 (count' + 1))) (by simp [leBytes32])
  let rwOut : MtRwFrame Extra := MtRwFrame.ptsToBytes out (msgBytes oldOut) (by simp [msgBytes_length])
  let rwFrame : MtRwFrame Extra := rwHead.sep (rwCount.sep rwOut)
  let RegOk (rb' : MachineRegs) : Prop :=
    rb'.x0 = ch ∧ rb'.x20 = 1#64 ∧ rb'.x21 = ch + 24#64 ∧
    rb'.x19 = rb.x19 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
    rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
    rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧
    rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp
  let K : MtIPropFor Extra := iprop(
    ∀ rb' : MachineRegs, ∀ (_ : RegOk rb'),
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      ptsTo32 (ch + 4#64) (.own 1) (BitVec.ofNat 32 ((head + 1) % cap)) -∗
      ptsTo32 (ch + 12#64) (.own 1) (BitVec.ofNat 32 count') -∗
      ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) -∗
      ptsTo64 (ch + 32#64) (.own 1) buf -∗
      ptsToMsg (slotAddr buf head) (.own 1) m -∗
      ptsToMsg out (.own 1) m -∗
      wpStop Program.pureMem stop tid E (pc + 72#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr chanRecvPopAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded chanRecvPopAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb)
          (AtomSep.sepConj
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 head)))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 (count' + 1))))
                (AtomSep.ptsTo out .full (msgBytes oldOut))))
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 16#64) .discarded (leBytes32 (BitVec.ofNat 32 cap)))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf))
                (AtomSep.ptsTo (slotAddr buf head) .discarded (msgBytes m)))))))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 72#64 ∧ RegOk rb'))
          (AtomSep.sepConj (AtomSep.regsOwn rb')
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 ((head + 1) % cap))))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 count')))
                (AtomSep.ptsTo out .full (msgBytes m)))))) := by
    have hsplit_out : AtomSep.Entails (AtomSep.ptsTo out .full (msgBytes oldOut))
        (AtomSep.sepConj (AtomSep.ptsTo out .full (leBytes64 oldOut.1 ++ leBytes64 oldOut.2.1))
          (AtomSep.ptsTo (out + 16#64) .full (leBytes64 oldOut.2.2))) := by
      have hcat : msgBytes oldOut = (leBytes64 oldOut.1 ++ leBytes64 oldOut.2.1) ++ leBytes64 oldOut.2.2 := by
        simp [msgBytes, List.append_assoc]
      have hl16 : (leBytes64 oldOut.1 ++ leBytes64 oldOut.2.1).length = 16 := by simp [leBytes64]
      have hs := AtomSep.ptsTo_append (addr := out) (dq := .full)
        (bs1 := leBytes64 oldOut.1 ++ leBytes64 oldOut.2.1) (bs2 := leBytes64 oldOut.2.2) (by simp [leBytes64])
      rw [hl16] at hs
      conv => lhs; rw [hcat, hs]
      exact AtomSep.Entails.rfl
    have hsplit_slot : AtomSep.Entails (AtomSep.ptsTo (slotAddr buf head) .discarded (msgBytes m))
        (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf head) .discarded (leBytes64 m.1 ++ leBytes64 m.2.1))
          (AtomSep.ptsTo (slotAddr buf head + 16#64) .discarded (leBytes64 m.2.2))) := by
      have hcat : msgBytes m = (leBytes64 m.1 ++ leBytes64 m.2.1) ++ leBytes64 m.2.2 := by
        simp [msgBytes, List.append_assoc]
      have hl16 : (leBytes64 m.1 ++ leBytes64 m.2.1).length = 16 := by simp [leBytes64]
      have hs := AtomSep.ptsTo_append (addr := slotAddr buf head) (dq := .discarded)
        (bs1 := leBytes64 m.1 ++ leBytes64 m.2.1) (bs2 := leBytes64 m.2.2) (by simp [leBytes64])
      rw [hl16] at hs
      conv => lhs; rw [hcat, hs]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl
        (AtomSep.sepConj_mono
          (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit_out))
          (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit_slot)))))
      (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    -- Normalize umaddl address `x10` to `slotAddr buf head` before `ldr q0`
    have hslot_eq : buf + BitVec.zeroExtend 64 (BitVec.ofNat 32 head) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = slotAddr buf head := by
      unfold slotAddr
      have h24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 := rfl
      have hz : (BitVec.ofNat 32 head).zeroExtend 64 = BitVec.ofNat 64 head := by bv_omega
      rw [h24, hz]
      have hm : BitVec.ofNat 64 head * 24#64 = BitVec.ofNat 64 (24 * head) := by
        rw [BitVec.mul_comm]
        exact (BitVec.ofNat_mul 24 head).symm
      rw [hm]
    have hcount_dec : BitVec.truncate 32 rb.x8 - BitVec.truncate 32 1#64 = BitVec.ofNat 32 count' := by
      rw [hx8]; bv_omega
    rw [hslot_eq, hcount_dec]
    sym_steps
    have hhead_next :
        BitVec.truncate 32
          (if (BitVec.ofNat 32 head + BitVec.truncate 32 1#64 == BitVec.ofNat 32 cap) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.ofNat 32 head) + 1#64) =
        BitVec.ofNat 32 ((head + 1) % cap) := by
      have h1_32 : BitVec.truncate 32 1#64 = 1#32 := rfl
      rw [h1_32]
      by_cases heq : head + 1 = cap
      · have hb : (BitVec.ofNat 32 head + 1#32 == BitVec.ofNat 32 cap) = true := by
          simp only [beq_iff_eq]; bv_omega
        rw [hb]; simp only [↓reduceIte, heq, Nat.mod_self]; rfl
      · have hb : (BitVec.ofNat 32 head + 1#32 == BitVec.ofNat 32 cap) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; apply heq
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          have h1 : head % 2 ^ 32 = head := Nat.mod_eq_of_lt (by omega)
          have h2 : cap % 2 ^ 32 = cap := Nat.mod_eq_of_lt (by omega)
          omega
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; bv_omega
    have hle16_roundtrip :
        Arm64.leBytes128 (m.2.1 ++ m.1) = leBytes64 m.1 ++ leBytes64 m.2.1 := by
      have hlo : BitVec.extractLsb' 0 64 (m.2.1 ++ m.1) = m.1 := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append, ← BitVec.getLsbD_eq_getElem]
        simp [hi]
      have hhi : BitVec.extractLsb' 64 64 (m.2.1 ++ m.1) = m.2.1 := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append, ← BitVec.getLsbD_eq_getElem]
        simp [show ¬ (64 + i < 64) by omega]
      simp [Arm64.leBytes128, hlo, hhi]
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    let rbPost : MachineRegs :=
      { rb with
        x0 := rb.x19,
        x8 := BitVec.zeroExtend 64 (BitVec.ofNat 32 count'),
        x9 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ((head + 1) % cap)),
        x10 := m.2.2,
        x11 := BitVec.zeroExtend 64 (BitVec.ofNat 32 cap),
        x12 := BitVec.zeroExtend 64 (BitVec.ofNat 32 head + BitVec.truncate 32 1#64),
        x20 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64),
        x21 := rb.x19 + 24#64,
        pstate := AtomSep.subPState (BitVec.ofNat 32 head + BitVec.truncate 32 1#64) (BitVec.ofNat 32 cap),
        simd := { rb.simd with v0 := m.2.1 ++ m.1 } }
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbPost)
    refine AtomSep.pure_sepConj_intro_left ⟨by simp [pl, mkFixedPl],
      ⟨hx19, rfl, by simp [rbPost, hx19], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ?_
    have hjoin_out : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo out .full (leBytes64 m.1 ++ leBytes64 m.2.1))
          (AtomSep.ptsTo (out + 16#64) .full (leBytes64 m.2.2)))
        (AtomSep.ptsTo out .full (msgBytes m)) := by
      have hcat : msgBytes m = (leBytes64 m.1 ++ leBytes64 m.2.1) ++ leBytes64 m.2.2 := by
        simp [msgBytes, List.append_assoc]
      have hl16 : (leBytes64 m.1 ++ leBytes64 m.2.1).length = 16 := by simp [leBytes64]
      have hj := AtomSep.ptsTo_append (addr := out) (dq := .full)
        (bs1 := leBytes64 m.1 ++ leBytes64 m.2.1) (bs2 := leBytes64 m.2.2) (by simp [leBytes64])
      rw [hl16] at hj
      conv => rhs; rw [hcat, hj]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hhead_next, hle16_roundtrip]
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbPost) _) _
    refine AtomSep.Entails.trans (by sep_perm : AtomSep.Entails _
      (AtomSep.sepConj
        (AtomSep.sepConj (AtomSep.regsOwn rbPost)
          (AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 ((head + 1) % cap))))
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 count')))
              (AtomSep.sepConj (AtomSep.ptsTo out .full (leBytes64 m.1 ++ leBytes64 m.2.1))
                (AtomSep.ptsTo (out + 16#64) .full (leBytes64 m.2.2))))))
        (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf head + 16#64) .discarded (leBytes64 m.2.2))
          (AtomSep.sepConj (AtomSep.ptsTo (ch + 16#64) .discarded (leBytes32 (BitVec.ofNat 32 cap)))
            (AtomSep.sepConj (AtomSep.ptsTo (slotAddr buf head) .discarded (leBytes64 m.1 ++ leBytes64 m.2.1))
              (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf))))))) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin_out))
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded chanRecvPopAtom pl)
    (P_pre := AtomSep.sepConj
      (AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 head)))
        (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 (count' + 1))))
          (AtomSep.ptsTo out .full (msgBytes oldOut))))
      (AtomSep.sepConj (AtomSep.ptsTo (ch + 16#64) .discarded (leBytes32 (BitVec.ofNat 32 cap)))
        (AtomSep.sepConj (AtomSep.ptsTo (ch + 32#64) .discarded (leBytes64 buf))
          (AtomSep.ptsTo (slotAddr buf head) .discarded (msgBytes m)))))
    (P_reg := fun pc' rb' => pc' = pc + 72#64 ∧ RegOk rb')
    (R_post := fun _ _ =>
      AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 ((head + 1) % cap))))
        (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 count')))
          (AtomSep.ptsTo out .full (msgBytes m)))) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem hmr hmo =>
      AtomSep.Entails.trans
        (AtomSep.sepConj_mono
          (MtRwFrame.memPool_sep hmr (fun h => MtRwFrame.memPool_ptsTo_full h)
            (fun h => MtRwFrame.memPool_sep h (fun h1 => MtRwFrame.memPool_ptsTo_full h1)
              (fun h2 => MtRwFrame.memPool_ptsTo_full h2)))
          (AtomSep.Entails.trans
            (AtomSep.memPool_sub mem fun a ha => by
              simp only [ro, MtRoFrame.sep_roDom, ha, Bool.or_true])
            (MtRoFrame.memPool_sep hmo.sep_right
              (fun h => MtRoFrame.memPool_ptsTo_discarded h)
              (fun h => MtRoFrame.memPool_sep h
                (fun h1 => MtRoFrame.memPool_ptsTo_discarded h1)
                (fun h2 => MtRoFrame.memPool_ptsTo_discarded h2)))))
        (AtomSep.bupd_sepConj _ _))
    hreaches
    (fun sf h_post _ ⟨hpc', hreg⟩ _ hholds => by
      have hread_head : sf.mem.readBytes (ch + 4#64) 4 = leBytes32 (BitVec.ofNat 32 ((head + 1) % cap)) := by
        have h := groundHoldsAt_ptsTo_full_readBytes hholds
        rwa [leBytes32_length] at h
      have hread_count : sf.mem.readBytes (ch + 12#64) 4 = leBytes32 (BitVec.ofNat 32 count') := by
        have hholds2 : AtomSep.GroundHoldsAt sf h_post
            (AtomSep.sepConj (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 count')))
              (AtomSep.sepConj (AtomSep.ptsTo out .full (msgBytes m))
                (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 ((head + 1) % cap)))))) := by
          rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc] at hholds
          exact hholds
        have h := groundHoldsAt_ptsTo_full_readBytes hholds2
        rwa [leBytes32_length] at h
      have hread_out : sf.mem.readBytes out 24 = msgBytes m := by
        have hholds3 : AtomSep.GroundHoldsAt sf h_post
            (AtomSep.sepConj (AtomSep.ptsTo out .full (msgBytes m))
              (AtomSep.sepConj (AtomSep.ptsTo (ch + 4#64) .full (leBytes32 (BitVec.ofNat 32 ((head + 1) % cap))))
                (AtomSep.ptsTo (ch + 12#64) .full (leBytes32 (BitVec.ofNat 32 count'))))) := by
          rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc, AtomSep.sepConj_comm, AtomSep.sepConj_assoc] at hholds
          exact hholds
        have h := groundHoldsAt_ptsTo_full_readBytes hholds3
        rwa [msgBytes_length] at h
      rw [hpc']
      simp only [rwFrame, rwHead, rwCount, rwOut, ro, roCode, roCap, roBuf, roSlot,
        MtRwFrame.postProp_sep, MtRwFrame.postProp_ptsToBytes,
        MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes,
        leBytes32_length, msgBytes_length, hread_head, hread_count, hread_out]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
          ← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
          ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq,
          ptsToBytes_leBytes64_eq, ← ptsToMsg_eq_ptsToBytes, ← ptsToMsg_eq_ptsToBytes]
      mt_start as ⟨hK, ⟨hR, ⟨⟨hHead, ⟨hCount, hOut⟩⟩, ⟨⟨_, ⟨hCap, ⟨hBuf, hSlot⟩⟩⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with %(MachineRegs.ofState sf) %hreg hR hEx hHead hCount hCap hBuf hSlot hOut
      mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hHead, ⟨hCount, ⟨hCap, ⟨hBuf, ⟨hSlot, ⟨hOut, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, rwHead, rwCount, rwOut, ro, roCode, roCap, roBuf, roSlot,
    K, pl, mkFixedPl, chanRecvPopAtom,
    MtRwFrame.preProp_sep, MtRwFrame.preProp_ptsToBytes,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
      ← ptsToBytes_eq, ← ptsToBytes_eq, ← ptsToBytes_eq,
      ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq, ptsToBytes_leBytes32_eq,
      ptsToBytes_leBytes64_eq, ← ptsToMsg_eq_ptsToBytes, ← ptsToMsg_eq_ptsToBytes]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc
    [0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
     0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
     0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
     0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
     0x1a8907e9#32, 0xb9000669#32] (by decide))
  mt_exact hCode

private theorem wpStop_ldr32_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗
          ((£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
            ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldr32 (prog := prog) (stop := stop) (W := wpStop prog stop)
      (v := v) (dq := dq) halign hdec hrn hea)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) -∗
      ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hEr, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨⟨hR, hPt⟩, hK⟩⟩
  mt_specialize hK with hLc hR hPt; mt_exact hK

/-- Higher-order specification for `mt_chan_recv(ch, out)`: acquires `ch->mu`, loops waiting via
    `FUTEX_WAIT_PRIVATE` on `ch->seq` while `count == 0 && !closed`, and either:
    - pops the head message `m`, copies it into `out`, updates `head`/`count`/`seq`, applies
      `hSome`, unlocks `ch->mu`, wakes waiters via `FUTEX_WAKE_PRIVATE`, and returns `x0 = 1#64`
      with `∃ m, ptsToMsg out (.own 1) m ∗ Q_some m`, OR
    - observes `q = [] ∧ closed = true`, applies `hClosed`, unlocks `ch->mu`, and returns
      `x0 = 0#64` with `ptsToMsg out (.own 1) oldOut ∗ Q_none`. -/
public theorem mt_chan_recv_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
    {recvPc lockPc unlockPc ch buf out : BitVec 64} {cap : Nat}
    {oldOut : MtMsg}
    {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
    {P_in : MtIPropFor Extra}
    {Q_some : MtMsg → MtIPropFor Extra}
    {Q_none F : MtIPropFor Extra}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : recvPc.toNat % 4 = 0)
    (hbound : recvPc.toNat + 216 ≤ 2 ^ 48)
    (hlockAlign : lockPc.toNat % 4 = 0)
    (hunlockAlign : unlockPc.toNat % 4 = 0)
    (hbr1 : Arm64.Obj.BranchInRange (recvPc + 0x10#64) lockPc)
    (hbr2 : Arm64.Obj.BranchInRange (recvPc + 0x30#64) unlockPc)
    (hbr3 : Arm64.Obj.BranchInRange (recvPc + 0xa0#64) unlockPc)
    (hbr4 : Arm64.Obj.BranchInRange (recvPc + 0xcc#64) unlockPc)
    (hsub_mu : N_mu.mask ⊆ E)
    (hsub_seq : N_seq.mask ⊆ E)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = ch)
    (hx1 : rb.x1 = out)
    (hstk : stkBs.length = 32)
    (hSome : ∀ m q' closed,
      Iris.BI.Entails iprop(P_in ∗ UserGhost (m :: q') closed)
        (Iris.fupd E E iprop(UserGhost q' closed ∗ Q_some m)))
    (hClosed :
      Iris.BI.Entails iprop(P_in ∗ UserGhost [] true)
        (Iris.fupd E E iprop(UserGhost [] true ∗ Q_none))) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledChanInv N_mu N_seq ch buf cap UserGhost ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          ptsToMsg out (.own 1) oldOut ∗ P_in ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 32),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
              ((⌜rb'.x0 = 1#64⌝ ∗ ∃ m : MtMsg, ptsToMsg out (.own 1) m ∗ Q_some m) ∨
               (⌜rb'.x0 = 0#64⌝ ∗ ptsToMsg out (.own 1) oldOut ∗ Q_none)) -∗
              F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E recvPc := by
  have ha10 : (recvPc + 0x10#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha14 : (recvPc + 0x14#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha18 : (recvPc + 0x18#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha1c : (recvPc + 0x1c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (recvPc + 0x20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (recvPc + 0x24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha28 : (recvPc + 0x28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha2c : (recvPc + 0x2c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha30 : (recvPc + 0x30#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha34 : (recvPc + 0x34#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha4c : (recvPc + 0x4c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha50 : (recvPc + 0x50#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha54 : (recvPc + 0x54#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha9c : (recvPc + 0x9c#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have haa0 : (recvPc + 0xa0#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have haa4 : (recvPc + 0xa4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hab8 : (recvPc + 0xb8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hac8 : (recvPc + 0xc8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hacc : (recvPc + 0xcc#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have had0 : (recvPc + 0xd0#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have had4 : (recvPc + 0xd4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hbound_pop : (recvPc + 0x54#64).toNat + 72 ≤ 2 ^ 48 := by
    have : (recvPc + 0x54#64).toNat = recvPc.toNat + 0x54 := by
      rw [BitVec.toNat_add]; change (recvPc.toNat + 0x54) % 2 ^ 64 = recvPc.toNat + 0x54
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hbound_epil : (recvPc + 0xb8#64).toNat + 16 ≤ 2 ^ 48 := by
    have : (recvPc + 0xb8#64).toNat = recvPc.toNat + 0xb8 := by
      rw [BitVec.toNat_add]; change (recvPc.toNat + 0xb8) % 2 ^ 64 = recvPc.toNat + 0xb8
      exact Nat.mod_eq_of_lt (by omega)
    omega
  have hprol_cw : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWords recvPc [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := recvPc)
      (ws := mtChanRecvWords recvPc lockPc unlockPc) 0 4
      (by simp only [mtChanRecvWords, mtChanRecvWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanRecvWords recvPc lockPc unlockPc).drop 0).take 4 =
        [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32] from rfl,
      show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have hpop_cw : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWords (recvPc + 0x54#64)
        [0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
         0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
         0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
         0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
         0x1a8907e9#32, 0xb9000669#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := recvPc)
      (ws := mtChanRecvWords recvPc lockPc unlockPc) 21 18
      (by simp only [mtChanRecvWords, mtChanRecvWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanRecvWords recvPc lockPc unlockPc).drop 21).take 18 =
        [0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
         0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
         0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
         0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
         0x1a8907e9#32, 0xb9000669#32] from rfl,
      show BitVec.ofNat 64 (4 * 21) = 0x54#64 from rfl] at h
    exact h
  have hepil_cw : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWords (recvPc + 0xb8#64)
        [0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] := by
    have h := codeWords_subslice (Extra := Extra) (pc := recvPc)
      (ws := mtChanRecvWords recvPc lockPc unlockPc) 46 4
      (by simp only [mtChanRecvWords, mtChanRecvWordsWith, List.length_cons, List.length_nil]; decide)
    rw [show ((mtChanRecvWords recvPc lockPc unlockPc).drop 46).take 4 =
        [0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32] from rfl,
      show BitVec.ofNat 64 (4 * 46) = 0xb8#64 from rfl] at h
    exact h
  have hcw4 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x10#64) (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x10#64) lockPc) :=
    codeWords_lookup 4 rfl rfl
  have hcw5 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x14#64) 0xb9400e68#32 := codeWords_lookup 5 rfl rfl
  have hcw6 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x18#64) 0x350001e8#32 := codeWords_lookup 6 rfl rfl
  have hcw7 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x1c#64) 0xb9401668#32 := codeWords_lookup 7 rfl rfl
  have hcw8 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x20#64) 0x35000548#32 := codeWords_lookup 8 rfl rfl
  have hcw9 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x24#64) 0x91006268#32 := codeWords_lookup 9 rfl rfl
  have hcw10 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x28#64) 0xaa1303e0#32 := codeWords_lookup 10 rfl rfl
  have hcw11 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x2c#64) 0x88dffd15#32 := codeWords_lookup 11 rfl rfl
  have hcw12 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x30#64) (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x30#64) unlockPc) :=
    codeWords_lookup 12 rfl rfl
  have hcw13 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64) 0x91006260#32 := codeWords_lookup 13 rfl rfl
  have hcw14 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64 + 4#64) 0x52801001#32 :=
    codeWords_lookup 14 rfl (bv64_add_add recvPc 0x34#64 4#64 (BitVec.ofNat 64 (4 * 14)) rfl)
  have hcw15 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64 + 8#64) 0xaa1503e2#32 :=
    codeWords_lookup 15 rfl (bv64_add_add recvPc 0x34#64 8#64 (BitVec.ofNat 64 (4 * 15)) rfl)
  have hcw16 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64 + 12#64) 0xaa1f03e3#32 :=
    codeWords_lookup 16 rfl (bv64_add_add recvPc 0x34#64 12#64 (BitVec.ofNat 64 (4 * 16)) rfl)
  have hcw17 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64 + 16#64) 0x52800c48#32 :=
    codeWords_lookup 17 rfl (bv64_add_add recvPc 0x34#64 16#64 (BitVec.ofNat 64 (4 * 17)) rfl)
  have hcw18 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x34#64 + 20#64) 0xd4000001#32 :=
    codeWords_lookup 18 rfl (bv64_add_add recvPc 0x34#64 20#64 (BitVec.ofNat 64 (4 * 18)) rfl)
  have hcw19 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x4c#64) 0xaa1303e0#32 := codeWords_lookup 19 rfl rfl
  have hcw20 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x50#64) 0x17fffff0#32 := codeWords_lookup 20 rfl rfl
  have hcw39 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0x9c#64) 0xb87402a8#32 := codeWords_lookup 39 rfl rfl
  have hcw40 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa0#64) (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xa0#64) unlockPc) :=
    codeWords_lookup 40 rfl rfl
  have hcw41 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa4#64) 0xaa1503e0#32 := codeWords_lookup 41 rfl rfl
  have hcw42 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa4#64 + 4#64) 0x52801021#32 :=
    codeWords_lookup 42 rfl (bv64_add_add recvPc 0xa4#64 4#64 (BitVec.ofNat 64 (4 * 42)) rfl)
  have hcw43 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa4#64 + 8#64) 0x12b00002#32 :=
    codeWords_lookup 43 rfl (bv64_add_add recvPc 0xa4#64 8#64 (BitVec.ofNat 64 (4 * 43)) rfl)
  have hcw44 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa4#64 + 12#64) 0x52800c48#32 :=
    codeWords_lookup 44 rfl (bv64_add_add recvPc 0xa4#64 12#64 (BitVec.ofNat 64 (4 * 44)) rfl)
  have hcw45 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xa4#64 + 16#64) 0xd4000001#32 :=
    codeWords_lookup 45 rfl (bv64_add_add recvPc 0xa4#64 16#64 (BitVec.ofNat 64 (4 * 45)) rfl)
  have hcw50 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xc8#64) 0xaa1303e0#32 := codeWords_lookup 50 rfl rfl
  have hcw51 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xcc#64) (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xcc#64) unlockPc) :=
    codeWords_lookup 51 rfl rfl
  have hcw52 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xd0#64) 0x2a1f03f4#32 := codeWords_lookup 52 rfl rfl
  have hcw53 : codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ⊢
      codeWord (recvPc + 0xd4#64) 0x17fffff9#32 := codeWords_lookup 53 rfl rfl
  let savedStk := chanRecvSavedStk rb.x30 rb.x21 rb.x20 rb.x19
  have hsaved_len : savedStk.length = 32 := by simp [savedStk, leBytes64]
  let LoopRegsOk (rbL : MachineRegs) : Prop :=
    rbL.x0 = ch ∧ rbL.x19 = ch ∧ rbL.x20 = out ∧ rbL.sp = rb.sp - 32#64 ∧
    rbL.x22 = rb.x22 ∧ rbL.x23 = rb.x23 ∧ rbL.x24 = rb.x24 ∧ rbL.x25 = rb.x25 ∧
    rbL.x26 = rb.x26 ∧ rbL.x27 = rb.x27 ∧ rbL.x28 = rb.x28 ∧ rbL.x29 = rb.x29
  let LoopPre (rbL : MachineRegs) : MtIPropFor Extra :=
    iprop(⌜LoopRegsOk rbL⌝ ∗
          mtCpuLse ∗
          codeWords (Extra := Extra) recvPc (mtChanRecvWords recvPc lockPc unlockPc) ∗
          codeWords lockPc mtMutexLockWords ∗
          codeWords unlockPc mtMutexUnlockWords ∗
          CompiledSpinLockInv N_mu ch (chanLockBody ch buf cap UserGhost) ∗
          chanSeqInv N_seq ch ∗ erasedTrace ∗
          regsOwnAt tid rbL ∗ exclMonAt tid none ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) savedStk ∗
          ptsToMsg out (.own 1) oldOut ∗ P_in ∗ F ∗
          (∀ rb' : MachineRegs, ∀ (_ : PreservesCalleeRegs rb rb'),
            ∀ stkBs' : List (BitVec 8), ∀ (_ : stkBs'.length = 32),
              regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
              ((⌜rb'.x0 = 1#64⌝ ∗ ∃ m : MtMsg, ptsToMsg out (.own 1) m ∗ Q_some m) ∨
               (⌜rb'.x0 = 0#64⌝ ∗ ptsToMsg out (.own 1) oldOut ∗ Q_none)) -∗
              F -∗ wpStop Program.pureMem stop tid E rb.x30))
  -- Löb loop at `recvPc + 0x10`
  have hloop :
      (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(∀ rbL : MachineRegs, LoopPre rbL -∗
          wpStop Program.pureMem stop tid E (recvPc + 0x10#64)) := by
    apply mtU_loeb
    mt_start as IH
    mt_intro %rbL hP
    dsimp only [LoopPre]
    mt_cases hP as ⟨%hlok, ⟨#hLse, ⟨#hCode, ⟨#hLockCode, ⟨#hUnlockCode, ⟨#hLockInv, ⟨#hSeqInv, ⟨#hEr,
      ⟨hR, ⟨hEx, ⟨hStk, ⟨hOut, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rcases hlok with ⟨hl0, hl19, hl20, hlsp, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29⟩
    -- 1. bl mt_mutex_lock (+0x10)
    mt_apply (wpStop_bl_mutex_lock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
      (rb := rbL) (r := none) ha10 hlockAlign hbr1 hsub_mu hl0)
    mt_splitl []; · mt_exact hLse
    mt_splitl []; · mt_apply hcw4; mt_exact hCode
    mt_splitl []; · mt_exact hLockCode
    mt_splitl []; · mt_exact hLockInv
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hEx]; · mt_exact hEx
    mt_intro %rbM %hpresM hLc1 hR hEx hBody
    rw [bv64_add_add recvPc 0x10#64 4#64 0x14#64 rfl]
    -- Immediately strip `▷` from IH using the later credit from `mt_mutex_lock`!
    mt_mod IH using hLc1 as IH
    rcases hpresM with ⟨hm19', hm20', _, hm22', hm23', hm24', hm25', hm26', hm27', hm28', hm29', _, hmsp'⟩
    have hm19 : rbM.x19 = ch := hm19'.trans hl19
    have hm20 : rbM.x20 = out := hm20'.trans hl20
    have hmsp : rbM.sp = rb.sp - 32#64 := hmsp'.trans hlsp
    -- Unpack `chanLockBody`
    unfold chanLockBody
    mt_cases hBody as ⟨%head, ⟨%tail, ⟨%q, ⟨%closed, ⟨%hinv, ⟨hHead, ⟨hTail, ⟨hCount, ⟨hCap, ⟨hClosed, ⟨hBuf, ⟨hRing, hUG⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rcases hinv with ⟨hcap0, hcap31, hhead, htail_lt, hqlen, htail_eq⟩
    -- 2. ldr w8, [x19, #0xc] (+0x14)
    mt_apply (wpStop_ldr32_step (ea := ch + 12#64) (off := 0xc#64) (word := 0xb9400e68#32)
      (v := BitVec.ofNat 32 q.length) (rn := .x19) (rt := .x8) (dq := .own 1) (rb := rbM)
      ha14 (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hm19]))
    mt_splitl []; · mt_apply hcw5; mt_exact hCode
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_splitl [hCount]; · mt_exact hCount
    mt_intro _ hR hCount
    rw [bv64_add_add recvPc 0x14#64 4#64 0x18#64 rfl]
    let rbM1 : MachineRegs := { rbM with x8 := BitVec.ofNat 64 q.length }
    have hrbM1_eq : rbM.writeReg .W32 .x8 ((BitVec.ofNat 32 q.length).zeroExtend 64) = rbM1 := by
      have hz : (BitVec.ofNat 32 q.length).zeroExtend 64 = BitVec.ofNat 64 q.length := by bv_omega
      simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hz, rbM1]
    rw [hrbM1_eq]
    -- 3. cbnz w8, +0x3c (+0x18 -> +0x54 if q = m :: q', else +0x1c)
    cases q with
    | cons m q' =>
      have he6 : evalPureWord? (recvPc + 0x18#64) 0x350001e8#32 rbM1 = some (recvPc + 0x54#64, rbM1) := by
        have h54 : recvPc + 0x18#64 + 0x3c#64 = recvPc + 0x54#64 := bv64_add_add _ _ _ _ rfl
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x350001e8#32 = some (.cbz .W32 true .x8 0x3c#64) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
          MachineRegs.readReg64, MachineRegs.readGpr, rbM1, h54]
        simp only [List.length_cons] at hqlen; bv_omega
      mt_apply (wpStop_pure_step_lc ha18 he6)
      mt_splitl []; · mt_apply hcw6; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro _ hR
      -- Focus head slot from `ringSlots`
      mt_apply (entails_cut (ringSlots_pop_focus (buf := buf) hcap0 hhead hqlen))
      mt_splitl [hRing]; · mt_exact hRing
      mt_intro ⟨hSlot, hRingBack⟩
      -- 4. 18-instruction pop block (+0x54..+0x9c)
      mt_apply (wpStop_chanRecv_pop (buf := buf) (out := out) (head := head) (count' := q'.length)
        (cap := cap) (m := m) (oldOut := oldOut) (rb := rbM1) (r := none)
        ha54 hbound_pop hm19 hm20 rfl hcap31 hhead hqlen)
      mt_splitl []; · mt_apply hpop_cw; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hHead]; · mt_exact hHead
      mt_splitl [hCount]; · mt_exact hCount
      mt_splitl [hCap]; · mt_exact hCap
      mt_splitl [hBuf]; · mt_exact hBuf
      mt_splitl [hSlot]; · mt_exact hSlot
      mt_splitl [hOut]; · mt_exact hOut
      mt_intro %rbQ %hregQ hR hEx hHead hCount hCap hBuf hSlot hOut
      rw [bv64_add_add recvPc 0x54#64 72#64 0x9c#64 rfl]
      rcases hregQ with ⟨hq0, hq20, hq21, _, hq22, hq23, hq24, hq25, hq26, hq27, hq28, hq29, _, hqsp⟩
      mt_specialize hRingBack with hSlot
      -- 5. ldaddl w20, w8, [x21] (+0x9c)
      mt_apply (wpStop_chanSeq_ldaddl (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
        (word := 0xb87402a8#32) (rs := .x20) (rn := .x21) (rt := .x8) (rb := rbQ) (r := none)
        ha9c (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hq21]) hsub_seq)
      mt_splitl []; · mt_exact hLse
      mt_splitl []; · mt_exact hSeqInv
      mt_splitl []; · mt_apply hcw39; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_intro %seqOld _ hR hEx
      rw [bv64_add_add recvPc 0x9c#64 4#64 0xa0#64 rfl]
      -- 6. Apply caller view-shift `hSome m q' closed`
      mt_apply (entails_cut (hSome m q' closed))
      mt_splitl [hPin, hUG]; · mt_frame
      mt_intro hFupd
      mt_mod hFupd as hPair
      mt_cases hPair as ⟨hUG', hQsome⟩
      -- 7. bl mt_mutex_unlock (+0xa0)
      let rbR : MachineRegs := { rbQ with x8 := seqOld.zeroExtend 64 }
      have hrbR_eq : rbQ.writeReg .W32 .x8 (seqOld.zeroExtend 64) = rbR := by
        simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbR]
      rw [hrbR_eq]
      have htail_pop_eq : tail = ((head + 1) % cap + q'.length) % cap := by
        rw [htail_eq]; simp only [List.length_cons]
        rw [Nat.add_mod ((head + 1) % cap) q'.length cap, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
        (rb := rbR) (r := none) haa0 hunlockAlign hbr3 hsub_mu hq0)
      mt_splitl []; · mt_apply hcw40; mt_exact hCode
      mt_splitl []; · mt_exact hUnlockCode
      mt_splitl []; · mt_exact hLockInv
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hEx]; · mt_exact hEx
      mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRingBack, hUG']
      · unfold chanLockBody
        mt_exists ((head + 1) % cap), tail, q', closed
        mt_splitl []
        · mt_pure
          refine ⟨hcap0, hcap31, Nat.mod_lt _ hcap0, htail_lt, by simp at hqlen; omega, htail_pop_eq⟩
        · mt_frame
      · mt_intro _ hR hEx
        rw [bv64_add_add recvPc 0xa0#64 4#64 0xa4#64 rfl]
        -- 8. FUTEX_WAKE_PRIVATE (+0xa4..+0xb8)
        mt_apply (wpStop_futex_wake_seq (N_seq := N_seq) (ch := ch) (movX0Word := 0xaa1503e0#32)
          (srcReg := .x21) (rb := { rbR with x30 := recvPc + 0xa4#64 }) haa4 (by decide)
          (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rbR, hq21]))
        mt_splitl []; · mt_apply hcw41; mt_exact hCode
        mt_splitl []; · mt_apply hcw42; mt_exact hCode
        mt_splitl []; · mt_apply hcw43; mt_exact hCode
        mt_splitl []; · mt_apply hcw44; mt_exact hCode
        mt_splitl []; · mt_apply hcw45; mt_exact hCode
        mt_splitl []; · mt_exact hSeqInv
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro %n _ hR
        rw [bv64_add_add recvPc 0xa4#64 20#64 0xb8#64 rfl]
        -- 9. Epilogue (+0xb8..+0xc8) returning `x0 = 1#64`
        let rbPreEpil := futexWakeRegs { rbR with x30 := recvPc + 0xa4#64 } n
        have hsp_epil : rbPreEpil.sp = rb.sp - 32#64 := by simpa [rbPreEpil, futexWakeRegs, rbR, hqsp] using hmsp
        have hx20_epil : (rbPreEpil.x20.truncate 32).zeroExtend 64 = 1#64 := by
          simp [rbPreEpil, rbR, hq20]
        mt_apply (wpStop_chanRecv_epilogue (sp0 := rb.sp) (retVal := 1#64)
          (x30_0 := rb.x30) (x21_0 := rb.x21) (x20_0 := rb.x20) (x19_0 := rb.x19)
          (rb := rbPreEpil) (r := none) hab8 hbound_epil hsp16 hsp_epil hx20_epil)
        mt_splitl []; · mt_apply hepil_cw; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hStk]; · mt_exact hStk
        mt_intro hR hEx hStk
        let rbFinal := chanRecvEpilRegs rbPreEpil 1#64 rb.x21 rb.x20 rb.x19 rb.x30 rb.sp
        have hpres_final : PreservesCalleeRegs rb rbFinal :=
          ⟨rfl, rfl, rfl, hq22.trans (hm22'.trans hl22), hq23.trans (hm23'.trans hl23),
           hq24.trans (hm24'.trans hl24), hq25.trans (hm25'.trans hl25),
           hq26.trans (hm26'.trans hl26), hq27.trans (hm27'.trans hl27),
           hq28.trans (hm28'.trans hl28), hq29.trans (hm29'.trans hl29), rfl, rfl⟩
        mt_apply (entails_cut (or_intro_l
          (P := iprop(⌜rbFinal.x0 = 1#64⌝ ∗ ∃ m : MtMsg, ptsToMsg out (.own 1) m ∗ Q_some m))
          (Q := iprop(⌜rbFinal.x0 = 0#64⌝ ∗ ptsToMsg out (.own 1) oldOut ∗ Q_none))))
        mt_splitl [hOut, hQsome]
        · mt_splitl []; · mt_pure; rfl
          mt_exists m; mt_frame
        · mt_intro hRes
          mt_specialize hK with %rbFinal %hpres_final %savedStk %hsaved_len hR hEx hStk hRes hF
          mt_exact hK
    | nil =>
      -- count == 0: fall through to `+0x1c`
      have he6 : evalPureWord? (recvPc + 0x18#64) 0x350001e8#32 rbM1 = some (recvPc + 0x1c#64, rbM1) := by
        have h1c : recvPc + 0x18#64 + 4#64 = recvPc + 0x1c#64 := bv64_add_add _ _ _ _ rfl
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0x350001e8#32 = some (.cbz .W32 true .x8 0x3c#64) by decide]
        simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
          MachineRegs.readReg64, MachineRegs.readGpr, rbM1, h1c]
      mt_apply (wpStop_pure_step_lc ha18 he6)
      mt_splitl []; · mt_apply hcw6; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_intro _ hR
      -- ldr w8, [x19, #0x14] (+0x1c)
      mt_apply (wpStop_ldr32_step (ea := ch + 20#64) (off := 0x14#64) (word := 0xb9401668#32)
        (v := if closed then 1#32 else 0#32) (rn := .x19) (rt := .x8) (dq := .own 1) (rb := rbM1)
        ha1c (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rbM1, hm19]))
      mt_splitl []; · mt_apply hcw7; mt_exact hCode
      mt_splitl []; · mt_exact hEr
      mt_splitl [hR]; · mt_exact hR
      mt_splitl [hClosed]; · mt_exact hClosed
      mt_intro _ hR hClosed
      rw [bv64_add_add recvPc 0x1c#64 4#64 0x20#64 rfl]
      cases closed with
      | true =>
        -- Closed & empty: `cbnz w8, +0xa8` (+0x20 -> +0xc8)
        let rbC1 : MachineRegs := { rbM1 with x8 := 1#64 }
        have hrbC1_eq : rbM1.writeReg .W32 .x8 ((1#32 : BitVec 32).zeroExtend 64) = rbC1 := by
          simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbC1]
        simp only [↓reduceIte]
        rw [hrbC1_eq]
        have he8 : evalPureWord? (recvPc + 0x20#64) 0x35000548#32 rbC1 = some (recvPc + 0xc8#64, rbC1) := by
          have hc8 : recvPc + 0x20#64 + 0xa8#64 = recvPc + 0xc8#64 := bv64_add_add _ _ _ _ rfl
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x35000548#32 = some (.cbz .W32 true .x8 0xa8#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, rbC1, hc8]
        mt_apply (wpStop_pure_step_lc ha20 he8)
        mt_splitl []; · mt_apply hcw8; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro _ hR
        -- Apply caller view-shift `hClosed`
        mt_apply (entails_cut hClosed)
        mt_splitl [hPin, hUG]; · mt_frame
        mt_intro hFupd
        mt_mod hFupd as hPair
        mt_cases hPair as ⟨hUG', hQnone⟩
        -- mov x0, x19 (+0xc8)
        let rbC2 : MachineRegs := { rbC1 with x0 := ch }
        have he50 : evalPureWord? (recvPc + 0xc8#64) 0xaa1303e0#32 rbC1 = some (recvPc + 0xcc#64, rbC2) := by
          have hcc : recvPc + 0xc8#64 + 4#64 = recvPc + 0xcc#64 := bv64_add_add _ _ _ _ rfl
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
            AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
            rbC1, rbM1, hm19, hcc, rbC2]
        mt_apply (wpStop_pure_step_lc hac8 he50)
        mt_splitl []; · mt_apply hcw50; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro _ hR
        -- bl mt_mutex_unlock (+0xcc)
        mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
          (rb := rbC2) (r := none) hacc hunlockAlign hbr4 hsub_mu rfl)
        mt_splitl []; · mt_apply hcw51; mt_exact hCode
        mt_splitl []; · mt_exact hUnlockCode
        mt_splitl []; · mt_exact hLockInv
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRing, hUG']
        · unfold chanLockBody
          mt_exists head, tail, ([] : List MtMsg), true
          mt_splitl []
          · mt_pure; exact ⟨hcap0, hcap31, hhead, htail_lt, hqlen, htail_eq⟩
          · simp only [↓reduceIte]; mt_frame
        · mt_intro _ hR hEx
          rw [bv64_add_add recvPc 0xcc#64 4#64 0xd0#64 rfl]
          -- mov w20, wzr (+0xd0)
          let rbC3 : MachineRegs := { rbC2 with x30 := recvPc + 0xd0#64 }
          let rbC4 : MachineRegs := { rbC3 with x20 := 0#64 }
          have he52 : evalPureWord? (recvPc + 0xd0#64) 0x2a1f03f4#32 rbC3 = some (recvPc + 0xd4#64, rbC4) := by
            have hd4 : recvPc + 0xd0#64 + 4#64 = recvPc + 0xd4#64 := bv64_add_add _ _ _ _ rfl
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0x2a1f03f4#32 = some (.logicalShift .W32 .ORR .x20 .xzr .xzr .LSL 0) by decide]
            simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
              AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
              MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
              MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
              hd4, rbC4]
          mt_apply (wpStop_pure_step_lc had0 he52)
          mt_splitl []; · mt_apply hcw52; mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_intro _ hR
          -- b -0x1c (+0xd4 -> +0xb8)
          have he53 : evalPureWord? (recvPc + 0xd4#64) 0x17fffff9#32 rbC4 = some (recvPc + 0xb8#64, rbC4) := by
            have hb8 : recvPc + 0xd4#64 + 0xffffffffffffffe4#64 = recvPc + 0xb8#64 := bv64_add_add _ _ _ _ rfl
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0x17fffff9#32 = some (.b 0xffffffffffffffe4#64) by decide]
            simp [isPureRegInstr, AtomSep.evalPureInstr?, hb8]
          mt_apply (wpStop_pure_step_lc had4 he53)
          mt_splitl []; · mt_apply hcw53; mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_intro _ hR
          -- Epilogue (+0xb8..+0xc8) returning `x0 = 0#64`
          have hsp_epil : rbC4.sp = rb.sp - 32#64 := by simpa [rbC4, rbC3, rbC2, rbC1, rbM1] using hmsp
          mt_apply (wpStop_chanRecv_epilogue (sp0 := rb.sp) (retVal := 0#64)
            (x30_0 := rb.x30) (x21_0 := rb.x21) (x20_0 := rb.x20) (x19_0 := rb.x19)
            (rb := rbC4) (r := none) hab8 hbound_epil hsp16 hsp_epil rfl)
          mt_splitl []; · mt_apply hepil_cw; mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_splitl [hStk]; · mt_exact hStk
          mt_intro hR hEx hStk
          let rbFinal := chanRecvEpilRegs rbC4 0#64 rb.x21 rb.x20 rb.x19 rb.x30 rb.sp
          have hpres_final : PreservesCalleeRegs rb rbFinal :=
            ⟨rfl, rfl, rfl, hm22'.trans hl22, hm23'.trans hl23, hm24'.trans hl24,
             hm25'.trans hl25, hm26'.trans hl26, hm27'.trans hl27,
             hm28'.trans hl28, hm29'.trans hl29, rfl, rfl⟩
          mt_apply (entails_cut (or_intro_r
            (P := iprop(⌜rbFinal.x0 = 1#64⌝ ∗ ∃ m : MtMsg, ptsToMsg out (.own 1) m ∗ Q_some m))
            (Q := iprop(⌜rbFinal.x0 = 0#64⌝ ∗ ptsToMsg out (.own 1) oldOut ∗ Q_none))))
          mt_splitl [hOut, hQnone]
          · mt_splitl []; · mt_pure; rfl
            mt_frame
          · mt_intro hRes
            mt_specialize hK with %rbFinal %hpres_final %savedStk %hsaved_len hR hEx hStk hRes hF
            mt_exact hK
      | false =>
        -- Open & empty: fall through to wait path (`+0x24..+0x54` -> `b +0x10`)
        let rbW0 : MachineRegs := { rbM1 with x8 := 0#64 }
        have hrbW0_eq : rbM1.writeReg .W32 .x8 ((0#32 : BitVec 32).zeroExtend 64) = rbW0 := by
          simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbW0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hrbW0_eq]
        have he8 : evalPureWord? (recvPc + 0x20#64) 0x35000548#32 rbW0 = some (recvPc + 0x24#64, rbW0) := by
          have h24 : recvPc + 0x20#64 + 4#64 = recvPc + 0x24#64 := bv64_add_add _ _ _ _ rfl
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x35000548#32 = some (.cbz .W32 true .x8 0xa8#64) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
            MachineRegs.readReg64, MachineRegs.readGpr, rbW0, h24]
        mt_apply (wpStop_pure_step_lc ha20 he8)
        mt_splitl []; · mt_apply hcw8; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro _ hR
        -- add x8, x19, #0x18 (+0x24); mov x0, x19 (+0x28)
        let rbW1 : MachineRegs := { rbW0 with x8 := ch + 24#64 }
        let rbW2 : MachineRegs := { rbW1 with x0 := ch }
        have he9 : evalPureWord? (recvPc + 0x24#64) 0x91006268#32 rbW0 = some (recvPc + 0x28#64, rbW1) := by
          have h28 : recvPc + 0x24#64 + 4#64 = recvPc + 0x28#64 := bv64_add_add _ _ _ _ rfl
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x91006268#32 = some (.addSubImm .W64 .ADD .x8 .x19 0x18#12 false) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
            AtomSep.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
            rbW0, rbM1, hm19, h28, rbW1]
        have he10 : evalPureWord? (recvPc + 0x28#64) 0xaa1303e0#32 rbW1 = some (recvPc + 0x2c#64, rbW2) := by
          have h2c : recvPc + 0x28#64 + 4#64 = recvPc + 0x2c#64 := bv64_add_add _ _ _ _ rfl
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
          simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
            AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
            MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
            rbW1, rbW0, rbM1, hm19, h2c, rbW2]
        mt_apply (wpStop_pure_step_lc ha24 he9)
        mt_splitl []; · mt_apply hcw9; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro _ hR
        mt_apply (wpStop_pure_step_lc ha28 he10)
        mt_splitl []; · mt_apply hcw10; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro _ hR
        -- ldar w21, [x8] (+0x2c)
        mt_apply (wpStop_chanSeq_ldar (prog := Program.pureMem) (N_seq := N_seq) (ch := ch)
          (word := 0x88dffd15#32) (rn := .x8) (rt := .x21) (rb := rbW2)
          ha2c (by decide) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, rbW2, rbW1]) hsub_seq)
        mt_splitl []; · mt_exact hSeqInv
        mt_splitl []; · mt_apply hcw11; mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_intro %seqVal _ hR
        rw [bv64_add_add recvPc 0x2c#64 4#64 0x30#64 rfl]
        -- bl mt_mutex_unlock (+0x30)
        let rbW3 : MachineRegs := { rbW2 with x21 := seqVal.zeroExtend 64 }
        have hrbW3_eq : rbW2.writeReg .W32 .x21 (seqVal.zeroExtend 64) = rbW3 := by
          simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, rbW3]
        rw [hrbW3_eq]
        mt_apply (wpStop_bl_mutex_unlock (N_mu := N_mu) (ch := ch) (R := chanLockBody ch buf cap UserGhost)
          (rb := rbW3) (r := none) ha30 hunlockAlign hbr2 hsub_mu rfl)
        mt_splitl []; · mt_apply hcw12; mt_exact hCode
        mt_splitl []; · mt_exact hUnlockCode
        mt_splitl []; · mt_exact hLockInv
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hHead, hTail, hCount, hCap, hClosed, hBuf, hRing, hUG]
        · unfold chanLockBody
          mt_exists head, tail, ([] : List MtMsg), false
          mt_splitl []
          · mt_pure; exact ⟨hcap0, hcap31, hhead, htail_lt, hqlen, htail_eq⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; mt_frame
        · mt_intro _ hR hEx
          rw [bv64_add_add recvPc 0x30#64 4#64 0x34#64 rfl]
          -- FUTEX_WAIT_PRIVATE (+0x34..+0x4c)
          let rbW4 : MachineRegs := { rbW3 with x30 := recvPc + 0x34#64 }
          mt_apply (wpStop_futex_wait_seq (N_seq := N_seq) (ch := ch)
            (movX2Word := 0xaa1503e2#32) (srcReg := .x21) (rb := rbW4)
            ha34 hsub_seq (by simp [rbW4, rbW3, rbW2, rbW1, rbW0, rbM1, hm19]) (by decide) rfl)
          mt_splitl []; · mt_apply hcw13; mt_exact hCode
          mt_splitl []; · mt_apply hcw14; mt_exact hCode
          mt_splitl []; · mt_apply hcw15; mt_exact hCode
          mt_splitl []; · mt_apply hcw16; mt_exact hCode
          mt_splitl []; · mt_apply hcw17; mt_exact hCode
          mt_splitl []; · mt_apply hcw18; mt_exact hCode
          mt_splitl []; · mt_exact hSeqInv
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_intro %ret _ hR
          rw [bv64_add_add recvPc 0x34#64 24#64 0x4c#64 rfl]
          -- mov x0, x19 (+0x4c); b -0x40 (+0x50 -> +0x10)
          let rbW5 : MachineRegs := futexWaitRegs rbW4 .x21 ret
          let rbW6 : MachineRegs := { rbW5 with x0 := ch }
          have he19 : evalPureWord? (recvPc + 0x4c#64) 0xaa1303e0#32 rbW5 = some (recvPc + 0x50#64, rbW6) := by
            have h50 : recvPc + 0x4c#64 + 4#64 = recvPc + 0x50#64 := bv64_add_add _ _ _ _ rfl
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
            simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
              AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal,
              MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
              MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
              rbW5, rbW4, rbW3, rbW2, rbW1, rbW0, rbM1, hm19, h50, rbW6]
          have he20 : evalPureWord? (recvPc + 0x50#64) 0x17fffff0#32 rbW6 = some (recvPc + 0x10#64, rbW6) := by
            have h10 : recvPc + 0x50#64 + 0xffffffffffffffc0#64 = recvPc + 0x10#64 := bv64_add_add _ _ _ _ rfl
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0x17fffff0#32 = some (.b 0xffffffffffffffc0#64) by decide]
            simp [isPureRegInstr, AtomSep.evalPureInstr?, h10]
          mt_apply (wpStop_pure_step_lc ha4c he19)
          mt_splitl []; · mt_apply hcw19; mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_intro _ hR
          mt_apply (wpStop_pure_step_lc ha50 he20)
          mt_splitl []; · mt_apply hcw20; mt_exact hCode
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_intro _ hR
          -- Loop back via stripped Löb IH!
          have hok_next : LoopRegsOk rbW6 :=
            ⟨rfl, hm19, hm20, hmsp, hm22'.trans hl22, hm23'.trans hl23, hm24'.trans hl24,
             hm25'.trans hl25, hm26'.trans hl26, hm27'.trans hl27, hm28'.trans hl28, hm29'.trans hl29⟩
          mt_specialize IH with %rbW6
          mt_apply IH
          mt_splitl []; · mt_pure; exact hok_next
          mt_splitl []; · mt_exact hLse
          mt_splitl []; · mt_exact hCode
          mt_splitl []; · mt_exact hLockCode
          mt_splitl []; · mt_exact hUnlockCode
          mt_splitl []; · mt_exact hLockInv
          mt_splitl []; · mt_exact hSeqInv
          mt_splitl []; · mt_exact hEr
          mt_splitl [hR]; · mt_exact hR
          mt_splitl [hEx]; · mt_exact hEx
          mt_splitl [hStk]; · mt_exact hStk
          mt_splitl [hOut]; · mt_exact hOut
          mt_splitl [hPin]; · mt_exact hPin
          mt_splitl [hF]; · mt_exact hF
          mt_exact hK
  -- Main entry of `mt_chan_recv`
  unfold CompiledChanInv
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLockCode, ⟨#hUnlockCode, ⟨⟨%_hdisj, ⟨#hLockInv, #hSeqInv⟩⟩,
    ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hOut, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 1. Prologue (+0x00..+0x10)
  mt_apply (wpStop_chanRecv_prologue (r := r) halign (by omega) hsp16 hstk)
  mt_splitl []; · mt_apply hprol_cw; mt_exact hCode
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_intro hR hEx hStk
  -- 2. Enter Löb loop at `+0x10`
  have hok0 : LoopRegsOk (chanRecvProlRegs rb) :=
    ⟨hx0, hx0, hx1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mt_apply (entails_cut hloop)
  mt_splitl []; · mt_frame
  mt_intro hL
  mt_specialize hL with %(chanRecvProlRegs rb)
  mt_apply hL
  dsimp only [LoopPre]
  mt_splitl []; · mt_pure; exact hok0
  mt_splitl []; · mt_exact hLse
  mt_splitl []; · mt_exact hCode
  mt_splitl []; · mt_exact hLockCode
  mt_splitl []; · mt_exact hUnlockCode
  mt_splitl []; · mt_exact hLockInv
  mt_splitl []; · mt_exact hSeqInv
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hOut]; · mt_exact hOut
  mt_splitl [hPin]; · mt_exact hPin
  mt_splitl [hF]; · mt_exact hF
  mt_exact hK

/-! ## 8. Placement-Generic `CodeAtom` / `ObjLink.LinkPlacement` Bridges -/

private theorem bytesToWords32_getElem (bs : List (BitVec 8)) (i : Nat)
    (hi : i < (bytesToWords32 bs).length) :
    (bytesToWords32 bs)[i]'hi = Arm64.word32OfBytesLE bs (4 * i) := by
  match bs with
  | [] => simp [bytesToWords32] at hi
  | [_] => simp [bytesToWords32] at hi
  | [_, _] => simp [bytesToWords32] at hi
  | [_, _, _] => simp [bytesToWords32] at hi
  | b0 :: b1 :: b2 :: b3 :: tail =>
    cases i with
    | zero =>
      simp [bytesToWords32, Arm64.word32OfBytesLE]
    | succ j =>
      simp only [bytesToWords32, List.getElem_cons_succ]
      have hj : j < (bytesToWords32 tail).length := by
        simp only [bytesToWords32, List.length_cons] at hi; omega
      rw [bytesToWords32_getElem tail j hj]
      simp [Arm64.word32OfBytesLE, show 4 * (j + 1) = 4 * j + 4 by omega, Nat.add_assoc]

private theorem word32OfBytesLE_wordsToBytes (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    Arm64.word32OfBytesLE (wordsToBytes ws) (4 * i) = ws[i]'hi := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [wordsToBytes, List.flatMap_cons, List.getElem_cons_zero]
      exact AtomSep.word32OfBytesLE_append_leBytes32_zero w (wordsToBytes rest)
    | succ j =>
      simp only [wordsToBytes, List.flatMap_cons, List.getElem_cons_succ]
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hstep : Arm64.word32OfBytesLE (leBytes32 w ++ wordsToBytes rest) (4 * (j + 1)) =
          Arm64.word32OfBytesLE (wordsToBytes rest) (4 * j) := by
        simp [leBytes32, Arm64.word32OfBytesLE, show 4 * (j + 1) = 4 * j + 4 by omega, Nat.add_assoc]
      change Arm64.word32OfBytesLE (leBytes32 w ++ wordsToBytes rest) (4 * (j + 1)) = rest[j]'hj
      rw [hstep]
      exact ih j hj

private theorem align4_of_max_mod {n a : Nat} (ha : a % 4 = 0) (hm : n % Nat.max a 4 = 0) :
    n % 4 = 0 := by
  have h4 : 4 ∣ Nat.max a 4 := by
    simp only [Nat.max_def]
    split
    · exact Nat.dvd_refl 4
    · exact Nat.dvd_iff_mod_eq_zero.mpr ha
  exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h4 (Nat.dvd_iff_mod_eq_zero.mpr hm))

private theorem list_getElem_of_eq {α : Type} {xs ys : List α} (h : xs = ys) (i : Nat)
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by
  subst h; rfl

private theorem not_inRelaxablePair_of_all_call26 {atom : CodeAtom} {off : Nat}
    (hall : ∀ r ∈ atom.relocs, r.kind = .call26) :
    isInRelaxablePair atom off = false := by
  have hadrp : ∀ o, relaxableAdrpAddAt atom o = none := fun o => by
    unfold relaxableAdrpAddAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  have hgot : ∀ o, relaxableGotPairAt atom o = none := fun o => by
    unfold relaxableGotPairAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  have htls : ∀ o, relaxableTlsIePairAt atom o = none := fun o => by
    unfold relaxableTlsIePairAt
    cases h : relocSiteAt atom.relocs o with
    | none => rfl
    | some r => have hk := hall r (relocSiteAt_some h).1; simp [hk]
  unfold isInRelaxablePair isRelaxableSecondWord
  simp [hadrp, hgot, htls]

private theorem call26_reloc_extract {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnot_pair : isInRelaxablePair atom off = false)
    (hnoven : pl.veneerAt atom.id off = none) :
    let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
    Arm64.Obj.BranchInRange pc (pl.symAddr sym) ∧
    Arm64.word32OfBytesLE slice off =
      Arm64.Obj.branchWord (Arm64.word32OfBytesLE atom.bytes off) pc (pl.symAddr sym) := by
  obtain ⟨_, _, hsr, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnot_pair
  unfold singleRelocRealizesWord at hsr
  have hz0 : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [LinkPlacement.isUndefWeakTarget, Bool.false_eq_true, ↓reduceIte, hnoven, Option.getD_none,
    LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz0, BitVec.add_zero,
    Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  exact hsr

/-- Placement-generic `CodeAtom` bridge for `mt_mutex_lock`. -/
public theorem mtMutexLock_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes mtMutexLockWords)
    (hrelocs : atom.relocs = [])
    (halign_atom : atom.align % 4 = 0)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    (pl.atomAddr atom.id).toNat % 4 = 0 ∧
    bytesToWords32 slice = mtMutexLockWords := by
  obtain ⟨_, hlen_eq, hal, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  refine ⟨align4_of_max_mod halign_atom hal, ?_⟩
  have hlen : (bytesToWords32 slice).length = mtMutexLockWords.length := by
    rw [bytesToWords32_length, hlen_eq, hbytes]; decide
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega)
    (by rw [hbytes]; simp [mtMutexLockWords, wordsToBytes, leBytes32] at *; omega)
    (by rw [hrelocs]; rfl)
  rw [hno, hbytes, word32OfBytesLE_wordsToBytes mtMutexLockWords i hi2]

/-- Placement-generic `CodeAtom` bridge for `mt_mutex_unlock`. -/
public theorem mtMutexUnlock_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes mtMutexUnlockWords)
    (hrelocs : atom.relocs = [])
    (halign_atom : atom.align % 4 = 0)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    (pl.atomAddr atom.id).toNat % 4 = 0 ∧
    bytesToWords32 slice = mtMutexUnlockWords := by
  obtain ⟨_, hlen_eq, hal, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  refine ⟨align4_of_max_mod halign_atom hal, ?_⟩
  have hlen : (bytesToWords32 slice).length = mtMutexUnlockWords.length := by
    rw [bytesToWords32_length, hlen_eq, hbytes]; decide
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega)
    (by rw [hbytes]; simp [mtMutexUnlockWords, wordsToBytes, leBytes32] at *; omega)
    (by rw [hrelocs]; rfl)
  rw [hno, hbytes, word32OfBytesLE_wordsToBytes mtMutexUnlockWords i hi2]

/-- Placement-generic `CodeAtom` bridge for `mt_chan_init`. -/
public theorem mtChanInit_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes mtChanInitWords)
    (hrelocs : atom.relocs = [])
    (halign_atom : atom.align % 4 = 0)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    (pl.atomAddr atom.id).toNat % 4 = 0 ∧
    (pl.atomAddr atom.id).toNat + 20 ≤ 2 ^ 48 ∧
    bytesToWords32 slice = mtChanInitWords := by
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 20 := by rw [hbytes]; decide
  refine ⟨align4_of_max_mod halign_atom hal, by omega, ?_⟩
  have hlen : (bytesToWords32 slice).length = mtChanInitWords.length := by
    rw [bytesToWords32_length, hlen_eq, hblen]; decide
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega)
    (by rw [hblen]; simp [mtChanInitWords] at hi2; omega)
    (by rw [hrelocs]; rfl)
  rw [hno, hbytes, word32OfBytesLE_wordsToBytes mtChanInitWords i hi2]

/-- Placement-generic `CodeAtom` bridge for `mt_chan_close`. -/
public theorem mtChanClose_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes (mtChanCloseWordsWith 0x94000000#32 0x94000000#32))
    (hrelocs : atom.relocs =
      [ { offset := 12, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 36, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halign_atom : atom.align % 4 = 0)
    (hven1 : pl.veneerAt atom.id 12 = none)
    (hven2 : pl.veneerAt atom.id 36 = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    let pc := pl.atomAddr atom.id
    let lockPc := pl.symAddr "mt_mutex_lock"
    let unlockPc := pl.symAddr "mt_mutex_unlock"
    pc.toNat % 4 = 0 ∧
    pc.toNat + 72 ≤ 2 ^ 48 ∧
    Arm64.Obj.BranchInRange (pc + 0x0c#64) lockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x24#64) unlockPc ∧
    bytesToWords32 slice = mtChanCloseWords pc lockPc unlockPc := by
  dsimp only
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 72 := by rw [hbytes]; decide
  have hnot_pair : ∀ off, isInRelaxablePair atom off = false := fun _ =>
    not_inRelaxablePair_of_all_call26 fun r hr => by rw [hrelocs] at hr; simp at hr; rcases hr with rfl | rfl <;> rfl
  obtain ⟨hbr1, hw1⟩ := call26_reloc_extract (off := 12) (sym := "mt_mutex_lock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 12) hven1
  obtain ⟨hbr2, hw2⟩ := call26_reloc_extract (off := 36) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 36) hven2
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanCloseWordsWith 0x94000000#32 0x94000000#32)) 12 = 0x94000000#32 by decide] at hw1
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanCloseWordsWith 0x94000000#32 0x94000000#32)) 36 = 0x94000000#32 by decide] at hw2
  refine ⟨align4_of_max_mod halign_atom hal, by omega, hbr1, hbr2, ?_⟩
  have hset : mtChanCloseWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock") =
      ((mtChanCloseWordsWith 0x94000000#32 0x94000000#32).set 3
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x0c#64) (pl.symAddr "mt_mutex_lock"))).set 9
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x24#64) (pl.symAddr "mt_mutex_unlock")) := rfl
  have hlen : (bytesToWords32 slice).length =
      (mtChanCloseWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock")).length := by
    rw [bytesToWords32_length, hlen_eq, hblen]
    simp only [mtChanCloseWords, mtChanCloseWordsWith, List.length_cons, List.length_nil]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hi18 : i < 18 := by
    simp only [mtChanCloseWords, mtChanCloseWordsWith, List.length_cons, List.length_nil] at hi2; omega
  by_cases h3 : i = 3
  · subst h3; simpa [mtChanCloseWords, mtChanCloseWordsWith] using hw1
  · by_cases h9 : i = 9
    · subst h9; simpa [mtChanCloseWords, mtChanCloseWordsWith] using hw2
    · have hnone : relocSiteAt atom.relocs (4 * i) = none := by
        rw [hrelocs]; simp [relocSiteAt]; omega
      have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega) (by omega) hnone
      rw [hno, hbytes, word32OfBytesLE_wordsToBytes _ i (by simp [mtChanCloseWordsWith]; omega),
          list_getElem_of_eq hset i hi2 (by rw [← hset]; exact hi2)]
      simp only [List.getElem_set_ne (Ne.symm h9), List.getElem_set_ne (Ne.symm h3)]

/-- Placement-generic `CodeAtom` bridge for `mt_chan_send`. -/
public theorem mtChanSend_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelocs : atom.relocs =
      [ { offset := 32, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 60, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 92, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 168, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halign_atom : atom.align % 4 = 0)
    (hven1 : pl.veneerAt atom.id 32 = none)
    (hven2 : pl.veneerAt atom.id 60 = none)
    (hven3 : pl.veneerAt atom.id 92 = none)
    (hven4 : pl.veneerAt atom.id 168 = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    let pc := pl.atomAddr atom.id
    let lockPc := pl.symAddr "mt_mutex_lock"
    let unlockPc := pl.symAddr "mt_mutex_unlock"
    pc.toNat % 4 = 0 ∧
    pc.toNat + 212 ≤ 2 ^ 48 ∧
    Arm64.Obj.BranchInRange (pc + 0x20#64) lockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x3c#64) unlockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x5c#64) lockPc ∧
    Arm64.Obj.BranchInRange (pc + 0xa8#64) unlockPc ∧
    bytesToWords32 slice = mtChanSendWords pc lockPc unlockPc := by
  dsimp only
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 212 := by rw [hbytes]; decide
  have hnot_pair : ∀ off, isInRelaxablePair atom off = false := fun _ =>
    not_inRelaxablePair_of_all_call26 fun r hr => by
      rw [hrelocs] at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨hbr1, hw1⟩ := call26_reloc_extract (off := 32) (sym := "mt_mutex_lock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 32) hven1
  obtain ⟨hbr2, hw2⟩ := call26_reloc_extract (off := 60) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 60) hven2
  obtain ⟨hbr3, hw3⟩ := call26_reloc_extract (off := 92) (sym := "mt_mutex_lock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 92) hven3
  obtain ⟨hbr4, hw4⟩ := call26_reloc_extract (off := 168) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 168) hven4
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 32 = 0x94000000#32 by decide] at hw1
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 60 = 0x94000000#32 by decide] at hw2
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 92 = 0x94000000#32 by decide] at hw3
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 168 = 0x94000000#32 by decide] at hw4
  refine ⟨align4_of_max_mod halign_atom hal, by omega, hbr1, hbr2, hbr3, hbr4, ?_⟩
  have hset : mtChanSendWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock") =
      ((((mtChanSendWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32).set 8
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x20#64) (pl.symAddr "mt_mutex_lock"))).set 15
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x3c#64) (pl.symAddr "mt_mutex_unlock"))).set 23
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x5c#64) (pl.symAddr "mt_mutex_lock"))).set 42
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0xa8#64) (pl.symAddr "mt_mutex_unlock")) := rfl
  have hlen : (bytesToWords32 slice).length =
      (mtChanSendWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock")).length := by
    rw [bytesToWords32_length, hlen_eq, hblen]
    simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hi53 : i < 53 := by
    simp only [mtChanSendWords, mtChanSendWordsWith, List.length_cons, List.length_nil] at hi2; omega
  by_cases h8 : i = 8
  · subst h8; simpa [mtChanSendWords, mtChanSendWordsWith] using hw1
  · by_cases h15 : i = 15
    · subst h15; simpa [mtChanSendWords, mtChanSendWordsWith] using hw2
    · by_cases h23 : i = 23
      · subst h23; simpa [mtChanSendWords, mtChanSendWordsWith] using hw3
      · by_cases h42 : i = 42
        · subst h42; simpa [mtChanSendWords, mtChanSendWordsWith] using hw4
        · have hnone : relocSiteAt atom.relocs (4 * i) = none := by
            rw [hrelocs]; simp [relocSiteAt]; omega
          have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega) (by omega) hnone
          rw [hno, hbytes, word32OfBytesLE_wordsToBytes _ i (by simp [mtChanSendWordsWith]; exact hi53),
              list_getElem_of_eq hset i hi2 (by rw [← hset]; exact hi2)]
          simp only [List.getElem_set_ne (Ne.symm h42), List.getElem_set_ne (Ne.symm h23),
            List.getElem_set_ne (Ne.symm h15), List.getElem_set_ne (Ne.symm h8)]

/-- Placement-generic `CodeAtom` bridge for `mt_chan_recv`. -/
public theorem mtChanRecv_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hbytes : atom.bytes = wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelocs : atom.relocs =
      [ { offset := 16, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 48, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 160, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 204, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halign_atom : atom.align % 4 = 0)
    (hven1 : pl.veneerAt atom.id 16 = none)
    (hven2 : pl.veneerAt atom.id 48 = none)
    (hven3 : pl.veneerAt atom.id 160 = none)
    (hven4 : pl.veneerAt atom.id 204 = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    let pc := pl.atomAddr atom.id
    let lockPc := pl.symAddr "mt_mutex_lock"
    let unlockPc := pl.symAddr "mt_mutex_unlock"
    pc.toNat % 4 = 0 ∧
    pc.toNat + 216 ≤ 2 ^ 48 ∧
    Arm64.Obj.BranchInRange (pc + 0x10#64) lockPc ∧
    Arm64.Obj.BranchInRange (pc + 0x30#64) unlockPc ∧
    Arm64.Obj.BranchInRange (pc + 0xa0#64) unlockPc ∧
    Arm64.Obj.BranchInRange (pc + 0xcc#64) unlockPc ∧
    bytesToWords32 slice = mtChanRecvWords pc lockPc unlockPc := by
  dsimp only
  obtain ⟨_, hlen_eq, hal, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hblen : atom.bytes.length = 216 := by rw [hbytes]; decide
  have hnot_pair : ∀ off, isInRelaxablePair atom off = false := fun _ =>
    not_inRelaxablePair_of_all_call26 fun r hr => by
      rw [hrelocs] at hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨hbr1, hw1⟩ := call26_reloc_extract (off := 16) (sym := "mt_mutex_lock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 16) hven1
  obtain ⟨hbr2, hw2⟩ := call26_reloc_extract (off := 48) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 48) hven2
  obtain ⟨hbr3, hw3⟩ := call26_reloc_extract (off := 160) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 160) hven3
  obtain ⟨hbr4, hw4⟩ := call26_reloc_extract (off := 204) (sym := "mt_mutex_unlock") hreal
    (by rw [hrelocs]; rfl) (hnot_pair 204) hven4
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 16 = 0x94000000#32 by decide] at hw1
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 48 = 0x94000000#32 by decide] at hw2
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 160 = 0x94000000#32 by decide] at hw3
  rw [hbytes, show Arm64.word32OfBytesLE (wordsToBytes (mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32)) 204 = 0x94000000#32 by decide] at hw4
  refine ⟨align4_of_max_mod halign_atom hal, by omega, hbr1, hbr2, hbr3, hbr4, ?_⟩
  have hset : mtChanRecvWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock") =
      ((((mtChanRecvWordsWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32).set 4
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x10#64) (pl.symAddr "mt_mutex_lock"))).set 12
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0x30#64) (pl.symAddr "mt_mutex_unlock"))).set 40
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0xa0#64) (pl.symAddr "mt_mutex_unlock"))).set 51
        (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr atom.id + 0xcc#64) (pl.symAddr "mt_mutex_unlock")) := rfl
  have hlen : (bytesToWords32 slice).length =
      (mtChanRecvWords (pl.atomAddr atom.id) (pl.symAddr "mt_mutex_lock") (pl.symAddr "mt_mutex_unlock")).length := by
    rw [bytesToWords32_length, hlen_eq, hblen]
    simp only [mtChanRecvWords, mtChanRecvWordsWith, List.length_cons, List.length_nil]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  rw [bytesToWords32_getElem slice i hi1]
  have hi54 : i < 54 := by
    simp only [mtChanRecvWords, mtChanRecvWordsWith, List.length_cons, List.length_nil] at hi2; omega
  by_cases h4 : i = 4
  · subst h4; simpa [mtChanRecvWords, mtChanRecvWordsWith] using hw1
  · by_cases h12 : i = 12
    · subst h12; simpa [mtChanRecvWords, mtChanRecvWordsWith] using hw2
    · by_cases h40 : i = 40
      · subst h40; simpa [mtChanRecvWords, mtChanRecvWordsWith] using hw3
      · by_cases h51 : i = 51
        · subst h51; simpa [mtChanRecvWords, mtChanRecvWordsWith] using hw4
        · have hnone : relocSiteAt atom.relocs (4 * i) = none := by
            rw [hrelocs]; simp [relocSiteAt]; omega
          have hno := codeAtomRealizesSlice_noReloc hreal (off := 4 * i) (by omega) (by omega) hnone
          rw [hno, hbytes, word32OfBytesLE_wordsToBytes _ i (by simp [mtChanRecvWordsWith]; exact hi54),
              list_getElem_of_eq hset i hi2 (by rw [← hset]; exact hi2)]
          simp only [List.getElem_set_ne (Ne.symm h51), List.getElem_set_ne (Ne.symm h40),
            List.getElem_set_ne (Ne.symm h12), List.getElem_set_ne (Ne.symm h4)]

end CaseStudies.MiniThreadRT.Proofs.Runtime.Chan
