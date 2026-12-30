/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
public import ProofLib.Core.Sep.StackFrameCore

/-!
# x86-64 Stack Frame, Return Slot, & Callee-Saved Save Areas (`ProofLib.X86.Logic.StackFrame`)

- **Layer / Role**: Untrusted x86-64 separation-logic infrastructure (`ProofLib.X86:Proof`,
  zero `Iris` and zero `Arm64` imports).
- **Purpose**: Reuses `ProofLib.Sep.StackFrameCore` (`AtomSep.CalleeSavedBytes`, stack-slot
  address arithmetic) and provides first-class x86-64 stack-frame predicates and combinators over
  `X86.SepProp`:
  1. `stackBytes rsp cap`: uninitialized stack region `[rsp - cap, rsp)` strictly below `rsp`;
  2. `retSlot rsp retAddr`: 8-byte little-endian return-address slot `[rsp, rsp + 8)` pushed by
     `call` and popped by `ret`;
  3. `rspAligned16` (pre-`call` 16-byte alignment, `rsp % 16 = 0`) and `rspAlignedEntry`
     (callee-entry alignment after `call`, `rsp % 16 = 8`);
  4. `calleeSavedRegs`, `calleeSavedAt`, and `calleeSavedSlots` for System V AMD64 prologue/epilogue
     save areas (`rbx, rbp, r12..r15`).
-/

set_option autoImplicit false

public section

namespace X86

open AtomSep
open scoped X86.SepNotation

/-! ## 1. Stack Alignment Predicates (`rspAligned16`, `rspAlignedEntry`) -/

/-- System V AMD64 pre-`call` stack alignment (`rsp % 16 = 0`). -/
@[expose] def rspAligned16 (rsp : BitVec 64) : Prop :=
  rsp.toNat % 16 = 0

/-- System V AMD64 callee-entry stack alignment immediately after `call` pushes the 8-byte return
    address (`rsp % 16 = 8`). -/
@[expose] def rspAlignedEntry (rsp : BitVec 64) : Prop :=
  rsp.toNat % 16 = 8

theorem rspAligned16_sub8_entry {rsp : BitVec 64}
    (halign : rspAligned16 rsp) (hge : 8 ≤ rsp.toNat) :
    rspAlignedEntry (rsp - 8#64) := by
  unfold rspAligned16 at halign
  unfold rspAlignedEntry
  have hlt := rsp.isLt
  have hsub : (rsp - 8#64).toNat = rsp.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp; omega
  omega

theorem rspAlignedEntry_add8_16 {rsp : BitVec 64}
    (halign : rspAlignedEntry rsp) (hlt : rsp.toNat + 8 < 2 ^ 64) :
    rspAligned16 (rsp + 8#64) := by
  unfold rspAlignedEntry at halign
  unfold rspAligned16
  have hadd : (rsp + 8#64).toNat = rsp.toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  omega

theorem rspAligned16_sub_frame {rsp : BitVec 64} {frame : Nat}
    (halign : rspAligned16 rsp) (hframe : frame % 16 = 0) (hge : frame ≤ rsp.toNat) :
    rspAligned16 (rsp - BitVec.ofNat 64 frame) := by
  unfold rspAligned16 at halign ⊢
  have hlt := rsp.isLt
  have hsub : (rsp - BitVec.ofNat 64 frame).toNat = rsp.toNat - frame := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hf : frame % 2 ^ 64 = frame := Nat.mod_eq_of_lt (by omega)
    rw [hf]; omega
  omega

theorem rspAlignedEntry_sub_frame {rsp : BitVec 64} {frame : Nat}
    (halign : rspAlignedEntry rsp) (hframe : frame % 16 = 8) (hge : frame ≤ rsp.toNat) :
    rspAligned16 (rsp - BitVec.ofNat 64 frame) := by
  unfold rspAlignedEntry at halign
  unfold rspAligned16
  have hlt := rsp.isLt
  have hsub : (rsp - BitVec.ofNat 64 frame).toNat = rsp.toNat - frame := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hf : frame % 2 ^ 64 = frame := Nat.mod_eq_of_lt (by omega)
    rw [hf]; omega
  omega

/-! ## 2. Scratch Stack Region (`stackBytes`) & Return-Address Slot (`retSlot`) -/

/-- Exclusive ownership of `cap` uninitialized stack bytes `[rsp - cap, rsp)` strictly below `rsp`. -/
@[expose] def stackBytes (rsp : BitVec 64) (cap : Nat) : SepProp :=
  ptsToUninit (rsp - BitVec.ofNat 64 cap) cap

/-- Exclusive ownership of the 8-byte little-endian return-address slot `[rsp, rsp + 8)`. -/
@[expose] def retSlot (rsp retAddr : BitVec 64) : SepProp :=
  ptsToU64 rsp .full retAddr

@[simp] theorem stackBytes_zero (rsp : BitVec 64) : stackBytes rsp 0 = emp := by
  unfold stackBytes; exact ptsToUninit_zero _

theorem stackBytes_length_le (rsp : BitVec 64) (cap : Nat) :
    stackBytes rsp cap ⊢ ⌜cap ≤ 2 ^ 64⌝ :=
  ptsToUninit_length_le _ cap

theorem stackBytes_va_bound {rsp : BitVec 64} {cap : Nat} (hpos : 0 < cap) :
    stackBytes rsp cap ⊢ ⌜(rsp - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ :=
  ptsToUninit_va_bound hpos

/-- Split `stackBytes rsp cap` (`frame ≤ cap`, `cap ≤ 2 ^ 64`) into the lower `cap - frame` bytes
    below `rsp - frame` and the top `frame`-byte local frame `[rsp - frame, rsp)`. -/
theorem stackBytes_split_eq {rsp : BitVec 64} {cap frame : Nat}
    (hle : frame ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    stackBytes rsp cap =
      (stackBytes (rsp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToUninit (rsp - BitVec.ofNat 64 frame) frame) := by
  unfold stackBytes
  have hsum : (cap - frame) + frame = cap := Nat.sub_add_cancel hle
  have hbound : (cap - frame) + frame ≤ 2 ^ 64 := by omega
  have haddr1 : (rsp - BitVec.ofNat 64 frame) - BitVec.ofNat 64 (cap - frame) =
      rsp - BitVec.ofNat 64 cap := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm, hsum]
  have haddr2 : (rsp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - frame) =
      rsp - BitVec.ofNat 64 frame := by
    exact AtomSep.stackFrame_addr_sub_add_cancel (Nat.sub_le cap frame) (by omega)
  conv => lhs; arg 2; rw [← hsum]
  rw [ptsToUninit_add hbound, haddr1, haddr2]

/-- Split `stackBytes rsp cap` without an explicit `cap ≤ 2 ^ 64` side condition. -/
theorem stackBytes_split {rsp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap) :
    stackBytes rsp cap ⊢
      (stackBytes (rsp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToUninit (rsp - BitVec.ofNat 64 frame) frame) := by
  refine Entails.trans (extract_pers (stackBytes_length_le rsp cap)) ?_
  refine pure_sepConj_elim_left fun h264 => ?_
  rw [stackBytes_split_eq hle h264]
  exact Entails.rfl

/-- Recombine a lower stack region and top `frame`-byte local frame back into `stackBytes rsp cap`. -/
theorem stackBytes_join {rsp : BitVec 64} {cap frame : Nat}
    (hle : frame ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (stackBytes (rsp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToUninit (rsp - BitVec.ofNat 64 frame) frame) =
      stackBytes rsp cap :=
  (stackBytes_split_eq hle h264).symm

/-- Recombine a lower stack region and top `frame` bytes without an explicit `cap ≤ 2 ^ 64` bound
    (extracts the bound from `ptsToUninit` VA ownership when `0 < frame` or `cap - frame = 0`). -/
theorem stackBytes_join_entails {rsp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap)
    (h264 : cap ≤ 2 ^ 64) :
    (stackBytes (rsp - BitVec.ofNat 64 frame) (cap - frame) ∗
      ptsToUninit (rsp - BitVec.ofNat 64 frame) frame) ⊢
      stackBytes rsp cap :=
  Entails.of_eq (stackBytes_join hle h264)

theorem retSlot_eq_ptsTo (rsp retAddr : BitVec 64) :
    retSlot rsp retAddr = ptsTo rsp .full (AsmCore.leBytes64 retAddr) := rfl

/-- Release an 8-byte return-address slot back to `ptsToUninit rsp 8` via a basic update. -/
theorem retSlot_to_uninit (rsp retAddr : BitVec 64) :
    retSlot rsp retAddr ⊢ |==> ptsToUninit rsp 8 := by
  unfold retSlot ptsToU64
  have h8 : (AsmCore.leBytes64 retAddr).length = 8 := AtomSep.Pure.leBytes64_length retAddr
  rw [← h8]
  exact ptsTo_to_uninit rsp (AsmCore.leBytes64 retAddr)

/-- Carve the 8-byte `call` return slot `[rsp - 8, rsp)` from `stackBytes rsp cap` (`8 ≤ cap`). -/
theorem retSlot_push_split {rsp : BitVec 64} {cap : Nat} (h8 : 8 ≤ cap) :
    stackBytes rsp cap ⊢
      (stackBytes (rsp - 8#64) (cap - 8) ∗ ptsToUninit (rsp - 8#64) 8) :=
  stackBytes_split h8

/-- Rejoin a reclaimed 8-byte return slot at `rspEntry = rsp - 8` with `stackBytes rspEntry (cap - 8)`
    back into `stackBytes rsp cap` after `ret`. -/
theorem retSlot_pop_join {rsp retAddr : BitVec 64} {cap : Nat} (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (stackBytes (rsp - 8#64) (cap - 8) ∗ retSlot (rsp - 8#64) retAddr) ⊢
      |==> stackBytes rsp cap := by
  refine Entails.trans (sepConj_mono_right _ (retSlot_to_uninit (rsp - 8#64) retAddr)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [stackBytes_join h8 h264]
  exact Entails.rfl

/-- Split the leading `sz`-byte slot off `ptsToUninit base cap` (`sz ≤ cap`). -/
theorem stackFrame_split_step {base nextAddr : BitVec 64} {sz cap rem : Nat}
    (hle : sz ≤ cap) (hrem : cap - sz = rem) (hnext : base + BitVec.ofNat 64 sz = nextAddr) :
    ptsToUninit base cap ⊢ (ptsToUninit base sz ∗ ptsToUninit nextAddr rem) := by
  subst hrem; subst hnext
  refine Entails.trans (extract_pers (ptsToUninit_length_le base cap)) ?_
  refine pure_sepConj_elim_left fun h264 => ?_
  have hadd : sz + (cap - sz) = cap := Nat.add_sub_of_le hle
  have hbound : sz + (cap - sz) ≤ 2 ^ 64 := by omega
  conv => lhs; rw [← hadd]
  rw [ptsToUninit_add hbound]
  exact Entails.rfl

/-- Join two adjacent uninitialized stack slots `[base, base + m)` and `[base + m, base + m + n)`. -/
theorem stackFrame_join_uninit_pair {base addr2 : BitVec 64} {m n outSz : Nat}
    (haddr : addr2 = base + BitVec.ofNat 64 m) (hout : m + n = outSz) (h264 : outSz ≤ 2 ^ 64) :
    (ptsToUninit base m ∗ ptsToUninit addr2 n) = ptsToUninit base outSz := by
  subst haddr; subst hout
  exact (ptsToUninit_add h264).symm

/-! ## 3. System V AMD64 Callee-Saved Register Save Areas -/

/-- System V AMD64 callee-saved general-purpose registers (`rbx, rbp, r12..r15`). -/
@[expose] def calleeSavedRegs : List Reg64 :=
  [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Exclusive stack ownership of contiguous 64-bit callee-saved register slots starting at `base`. -/
@[expose] def calleeSavedAt (base : BitVec 64) (vals : List (BitVec 64)) : SepProp :=
  ptsTo base .full (AtomSep.CalleeSavedBytes vals)

/-- Per-slot `ptsToU64` view of a callee-saved register save area starting at `base`. -/
@[expose] def calleeSavedSlots (base : BitVec 64) : List (BitVec 64) → SepProp
  | [] => emp
  | v :: vs => ptsToU64 base .full v ∗ calleeSavedSlots (base + 8#64) vs

@[simp] theorem calleeSavedAt_nil (base : BitVec 64) :
    calleeSavedAt base [] = emp := by
  unfold calleeSavedAt AtomSep.CalleeSavedBytes
  exact ptsTo_nil base .full

theorem calleeSavedAt_singleton (base v : BitVec 64) :
    calleeSavedAt base [v] = ptsToU64 base .full v := rfl

theorem calleeSavedAt_cons {base v : BitVec 64} {vs : List (BitVec 64)}
    (h264 : 8 * (vs.length + 1) ≤ 2 ^ 64) :
    calleeSavedAt base (v :: vs) = (ptsToU64 base .full v ∗ calleeSavedAt (base + 8#64) vs) := by
  unfold calleeSavedAt ptsToU64
  rw [AtomSep.CalleeSavedBytes_cons]
  have hlen : (AsmCore.leBytes64 v).length + (AtomSep.CalleeSavedBytes vs).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length, AtomSep.CalleeSavedBytes_length]; omega
  rw [ptsTo_append hlen, AtomSep.Pure.leBytes64_length]

theorem calleeSavedAt_append {base : BitVec 64} {xs ys : List (BitVec 64)}
    (h264 : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    calleeSavedAt base (xs ++ ys) =
      (calleeSavedAt base xs ∗ calleeSavedAt (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  unfold calleeSavedAt
  rw [AtomSep.CalleeSavedBytes_append]
  have hlen : (AtomSep.CalleeSavedBytes xs).length + (AtomSep.CalleeSavedBytes ys).length ≤ 2 ^ 64 := by
    rw [AtomSep.CalleeSavedBytes_length, AtomSep.CalleeSavedBytes_length]; omega
  rw [ptsTo_append hlen, AtomSep.CalleeSavedBytes_length]

theorem calleeSavedAt_eq_slots {base : BitVec 64} {vals : List (BitVec 64)}
    (h264 : 8 * vals.length ≤ 2 ^ 64) :
    calleeSavedAt base vals = calleeSavedSlots base vals := by
  induction vals generalizing base with
  | nil => simp [calleeSavedSlots]
  | cons v vs ih =>
      simp only [List.length_cons] at h264
      rw [calleeSavedAt_cons h264, calleeSavedSlots, ih (by omega)]

theorem calleeSavedAt_entails_slots (base : BitVec 64) (vals : List (BitVec 64)) :
    calleeSavedAt base vals ⊢ calleeSavedSlots base vals := by
  unfold calleeSavedAt
  refine Entails.trans (extract_pers (ptsTo_length_le base .full (AtomSep.CalleeSavedBytes vals))) ?_
  refine pure_sepConj_elim_left fun h264 => ?_
  rw [AtomSep.CalleeSavedBytes_length] at h264
  exact Entails.of_eq (calleeSavedAt_eq_slots h264)

theorem calleeSavedAt_to_uninit (base : BitVec 64) (vals : List (BitVec 64)) :
    calleeSavedAt base vals ⊢ |==> ptsToUninit base (8 * vals.length) := by
  unfold calleeSavedAt
  rw [← AtomSep.CalleeSavedBytes_length vals]
  exact ptsTo_to_uninit base (AtomSep.CalleeSavedBytes vals)

end X86

end
