/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fL1
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fU1

/-!
# Multi-Block `136`-Byte Absorption Loop for `keccak2<136, 0x1f>` (`KeccakNeon136_1fLoop`)

Proves the symbolic `k`-block absorption loop (`+0x00a4 .. +0x0434`) of `keccak2_136_1fAtom`,
together with `dualEvenSlots` (`12 × 32` B + `1 × 16` B) state-slot decomposition helpers reused
by `KeccakNeon136_1fPost` and `KeccakNeon136_1f` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Reaches MachineRegs
  regsOwn StackBelow ptsTo ptsToUninit ptsTo_append
  ptsToUninit_merge_step
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom keccak2_136_1fAtom keccakRcAtom KeccakNeonPlacement
  keccakXorBlock dualLane dualLane_zero packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakAbsorbPrefix keccakAbsorbPrefix_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze (
  load_block_136_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post (
  ptsTo16_merge32 ptsTo32_split16 ptsTo_to_uninit_len len_leBytes128_pair
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fL1 (
  permute136_1f_L1Simd permute136_1f_L1Regs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fU1 (
  permute136_1f_L1UninitStack permute136_1f_L1_full_uninit
)

/-! ## 1. `dualEvenSlots` (`12 × 32 + 16 = 400` B) & `136`-Byte Input-Slice Helpers -/

/-- `12 × 32`-byte lane pairs `(0,1)..(22,23)` + `1 × 16`-byte lane `24` (`400` B total). -/
@[expose] def dualEvenSlots (base : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo base .full (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (base + 0x20#64) .full (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (base + 0x40#64) .full (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 0x60#64) .full (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 0x80#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 0xa0#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (base + 0xc0#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (base + 0xe0#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (base + 0x100#64) .full (leBytes128 (dualLane s0 s1 16) ++ leBytes128 (dualLane s0 s1 17)) ∗
  ptsTo (base + 0x120#64) .full (leBytes128 (dualLane s0 s1 18) ++ leBytes128 (dualLane s0 s1 19)) ∗
  ptsTo (base + 0x140#64) .full (leBytes128 (dualLane s0 s1 20) ++ leBytes128 (dualLane s0 s1 21)) ∗
  ptsTo (base + 0x160#64) .full (leBytes128 (dualLane s0 s1 22) ++ leBytes128 (dualLane s0 s1 23)) ∗
  ptsTo (base + 0x180#64) .full (leBytes128 (dualLane s0 s1 24))

private theorem ptsTo_split_at (base : BitVec 64) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base .full (xs ++ ys) =
      (ptsTo base .full xs ∗ ptsTo (base + BitVec.ofNat 64 off) .full ys) := by
  rw [ptsTo_append (by omega), hxs]

theorem ptsTo_packDualState_eq_dualEvenSlots (base : BitVec 64) (s0 s1 : KeccakState) :
    ptsTo base .full (packDualState s0 s1) = dualEvenSlots base s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := Carbon.length_leBytes128
  have h32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by
    intro a b; simp [h16]
  have hexpand :
      packDualState s0 s1 =
        (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ++
        ((leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ++
        ((leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ++
        ((leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ++
        ((leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ++
        ((leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ++
        ((leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ++
        ((leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ++
        ((leBytes128 (dualLane s0 s1 16) ++ leBytes128 (dualLane s0 s1 17)) ++
        ((leBytes128 (dualLane s0 s1 18) ++ leBytes128 (dualLane s0 s1 19)) ++
        ((leBytes128 (dualLane s0 s1 20) ++ leBytes128 (dualLane s0 s1 21)) ++
        ((leBytes128 (dualLane s0 s1 22) ++ leBytes128 (dualLane s0 s1 23)) ++
         leBytes128 (dualLane s0 s1 24)))))))))))) := by
    unfold packDualState
    rw [show List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] from rfl]
    simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hexpand]
  unfold dualEvenSlots
  rw [ptsTo_split_at base _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide)]
  rw [ptsTo_split_at (base + 0x20#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x20#64) + 32#64 = base + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x40#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x40#64) + 32#64 = base + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x60#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x60#64) + 32#64 = base + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x80#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x80#64) + 32#64 = base + 0xa0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xa0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xa0#64) + 32#64 = base + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xc0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xc0#64) + 32#64 = base + 0xe0#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0xe0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xe0#64) + 32#64 = base + 0x100#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x100#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x100#64) + 32#64 = base + 0x120#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x120#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x120#64) + 32#64 = base + 0x140#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x140#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x140#64) + 32#64 = base + 0x160#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x160#64) _ _ 32 (h32 _ _) (by simp only [h16]; decide),
    show (base + 0x160#64) + 32#64 = base + 0x180#64 by rw [BitVec.add_assoc]; rfl]

theorem ptsTo_zero_eq_packDualState (base : BitVec 64) :
    (ptsTo base .full (leBytes128 0#128) ∗
      ptsTo (base + 0x10#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x90#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0xb0#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0xd0#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0xf0#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x110#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x130#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x150#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x170#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) =
    ptsTo base .full (packDualState keccakZeroState keccakZeroState) := by
  rw [ptsTo_packDualState_eq_dualEvenSlots base keccakZeroState keccakZeroState]
  unfold dualEvenSlots
  simp only [dualLane_zero]
  rw [ptsTo32_split16 (base + 0x10#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x30#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x50#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x70#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x90#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xb0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xd0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xf0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x110#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x130#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x150#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x170#64) 0#128 0#128]
  rw [ptsTo32_split16 base 0#128 0#128,
    ptsTo32_split16 (base + 0x20#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x40#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x60#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x80#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xa0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xc0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0xe0#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x100#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x120#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x140#64) 0#128 0#128,
    ptsTo32_split16 (base + 0x160#64) 0#128 0#128]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd, Carbon.sepConj_assoc]

theorem ptsTo48_16_32_eq_32_16 (base : BitVec 64) (a b c : BitVec 128) :
    (ptsTo base .full (leBytes128 a) ∗
      ptsTo (base + 0x10#64) .full (leBytes128 b ++ leBytes128 c)) =
    (ptsTo base .full (leBytes128 a ++ leBytes128 b) ∗
      ptsTo (base + 0x20#64) .full (leBytes128 c)) := by
  rw [ptsTo32_split16 (base + 0x10#64) b c, ← Carbon.sepConj_assoc,
    ptsTo16_merge32 base a b,
    show (base + 0x10#64) + 16#64 = base + 0x20#64 by rw [BitVec.add_assoc]; rfl]

theorem uninit_merge_48 (base : BitVec 64) :
    (ptsToUninit base 32 ∗ ptsToUninit (base + 0x20#64) 16) =
      ptsToUninit base 48 :=
  ptsToUninit_merge_step (m := 32) (n := 16) (by decide)

theorem ptsTo_slice_136 (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8))
    {k : Nat} (hk : (k + 1) * 136 ≤ msg.length) (hbnd : p.toNat + msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take (k * 136)) ∗
        ptsTo (p + BitVec.ofNat 64 (k * 136)) dq ((msg.drop (k * 136)).take 136) ∗
        ptsTo ((p + BitVec.ofNat 64 (k * 136)) + 136#64) dq (msg.drop ((k + 1) * 136))) := by
  have heq : msg = msg.take (k * 136) ++ ((msg.drop (k * 136)).take 136 ++ msg.drop ((k + 1) * 136)) := by
    have h2 : (msg.drop (k * 136)).take 136 ++ msg.drop ((k + 1) * 136) = msg.drop (k * 136) := by
      rw [show (k + 1) * 136 = k * 136 + 136 by omega, ← List.drop_drop, List.take_append_drop]
    rw [h2, List.take_append_drop]
  have hlen1 : (msg.take (k * 136)).length = k * 136 := List.length_take_of_le (by omega)
  have hlen2 : ((msg.drop (k * 136)).take 136).length = 136 := by simp; omega
  have hlen3 : (msg.drop ((k + 1) * 136)).length = msg.length - (k + 1) * 136 := List.length_drop
  conv => lhs; rw [heq]
  rw [ptsTo_append (by simp only [List.length_append, hlen1, hlen2, hlen3]; omega), hlen1,
    ptsTo_append (by simp only [hlen2, hlen3]; omega), hlen2]

theorem absorbPrefix17_succ (msg : List (BitVec 8)) (k : Nat) :
    keccakAbsorbPrefix 17 msg (k + 1) =
      keccakF1600 (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg k)
        ((msg.drop (k * 136)).take 136)) :=
  keccakAbsorbPrefix_succ 17 msg k

theorem bv64_succ_eq_add_one (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [← BitVec.ofNat_add]

theorem bne_succ_iff {k q : Nat} (hle : k + 1 ≤ q) (hq : q < 2 ^ 32) :
    (BitVec.ofNat 64 (k + 1) != BitVec.ofNat 64 q) = decide (k + 1 < q) := by
  have hk_lt : k + 1 < 2 ^ 64 := by omega
  have hq_lt : q < 2 ^ 64 := by omega
  by_cases hlt : k + 1 < q
  · simp only [hlt, decide_true, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hq_lt] at this
    omega
  · have heq : k + 1 = q := by omega
    subst heq
    simp

/-! ## 2. One-Block Step & `k`-Block Loop Induction (`+0x00a4 .. +0x0434`) -/

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_block_step {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 outLenBv : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (k : Nat) (r_loop : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hk : k < msg0.length / 136)
    (hsp : r_loop.sp = sp0)
    (hx29 : r_loop.x29 = sp0 + 0x3b0#64)
    (hx27 : r_loop.x27 = pl.atomAddr keccakRcAtom.id)
    (hx26 : r_loop.x26 = BitVec.ofNat 64 k)
    (hx25 : r_loop.x25 = BitVec.ofNat 64 (msg0.length / 136))
    (hx24 : r_loop.x24 = desc)
    (hx23 : r_loop.x23 = BitVec.ofNat 64 msg0.length)
    (hx22 : r_loop.x22 = out0)
    (hx21 : r_loop.x21 = out1)
    (hx20 : r_loop.x20 = outLenBv)
    (hnext : ∀ r_next : MachineRegs,
      r_next.sp = sp0 →
      r_next.x29 = sp0 + 0x3b0#64 →
      r_next.x27 = pl.atomAddr keccakRcAtom.id →
      r_next.x26 = BitVec.ofNat 64 (k + 1) →
      r_next.x25 = BitVec.ofNat 64 (msg0.length / 136) →
      r_next.x24 = desc →
      r_next.x23 = BitVec.ofNat 64 msg0.length →
      r_next.x22 = out0 →
      r_next.x21 = out1 →
      r_next.x20 = outLenBv →
      Reaches onExit
        (if k + 1 < msg0.length / 136 then pl.atomAddr keccak2_136_1fAtom.id + 0xa4#64
         else pl.atomAddr keccak2_136_1fAtom.id + 0x434#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_next ∗
          StackBelow sp0 96 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 (k + 1)) (keccakAbsorbPrefix 17 msg1 (k + 1))) ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0xa4#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded loadBlock136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_loop ∗
        StackBelow sp0 96 ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗ R)
      post := by
  have hven_ld := hpl.ven_k88_1f_load
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hk0 : (k + 1) * 136 ≤ msg0.length := by omega
  have hk1 : (k + 1) * 136 ≤ msg1.length := by omega
  have hlt32_1 : msg1.length < 2 ^ 32 := hlen_eq ▸ hlt32
  set blk0 := (msg0.drop (k * 136)).take 136
  set blk1 := (msg1.drop (k * 136)).take 136
  have _hblk0_len : blk0.length = 136 := by simp [blk0]; omega
  have _hblk1_len : blk1.length = 136 := by simp [blk1]; omega
  have _hoff0 : k * 136 + 136 ≤ msg0.length := by omega
  have _hoff1 : k * 136 + 136 ≤ msg1.length := by omega
  have _hp0_off : p0.toNat + k * 136 + 136 ≤ 2 ^ 64 := by omega
  have _hp1_off : p1.toNat + k * 136 + 136 ≤ 2 ^ 64 := by omega
  cases r_loop with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 r_x20 r_x21 r_x22 r_x23 r_x24 r_x25 r_x26 r_x27 x28 r_x29 x30 r_sp pst fpsr simd =>
  dsimp only at hsp hx29 hx27 hx26 hx25 hx24 hx23 hx22 hx21 hx20
  subst r_sp r_x29 r_x27 r_x26 r_x25 r_x24 r_x23 r_x22 r_x21 r_x20
  mlkem_chunk_steps (latch := false) to 0xb4
  have hx2_mul : ((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3) = BitVec.ofNat 64 (k * 136) := by
    rw [add_lsl4_lsl3_eq_mul136 k, Nat.mul_comm]
  simp only [hx2_mul]
  sep_rw [ptsTo_slice_136 p0 dq0 msg0 hk0 hp0_bnd,
    ptsTo_slice_136 p1 dq1 msg1 hk1 hp1_bnd]
  have hcall_ld : Carbon.AbiCallOk onExit (pl.atomAddr loadBlock136Atom.id)
      (CodeAtomLoaded loadBlock136Atom pl) _ :=
    load_block_136_atom_ok onExit pl dqDesc dq0 dq1 p0 msg0.length p1 msg1.length (k * 136)
      (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k) blk0 blk1
  sym_call hcall_ld
  sep_rw [← ptsTo_slice_136 p0 dq0 msg0 hk0 hp0_bnd,
    ← ptsTo_slice_136 p1 dq1 msg1 hk1 hp1_bnd]
  set sx0 := keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 k) blk0
  set sx1 := keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 k) blk1
  sep_rw [ptsTo_packDualState_eq_dualEvenSlots (sp0 + 0xc0#64) sx0 sx1]
  unfold dualEvenSlots
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  generalize hl0 : dualLane sx0 sx1 0 = vl0
  generalize hl1 : dualLane sx0 sx1 1 = vl1
  generalize hl2 : dualLane sx0 sx1 2 = vl2
  generalize hl3 : dualLane sx0 sx1 3 = vl3
  generalize hl4 : dualLane sx0 sx1 4 = vl4
  generalize hl5 : dualLane sx0 sx1 5 = vl5
  generalize hl6 : dualLane sx0 sx1 6 = vl6
  generalize hl7 : dualLane sx0 sx1 7 = vl7
  generalize hl8 : dualLane sx0 sx1 8 = vl8
  generalize hl9 : dualLane sx0 sx1 9 = vl9
  generalize hl10 : dualLane sx0 sx1 10 = vl10
  generalize hl11 : dualLane sx0 sx1 11 = vl11
  generalize hl12 : dualLane sx0 sx1 12 = vl12
  generalize hl13 : dualLane sx0 sx1 13 = vl13
  generalize hl14 : dualLane sx0 sx1 14 = vl14
  generalize hl15 : dualLane sx0 sx1 15 = vl15
  generalize hl16 : dualLane sx0 sx1 16 = vl16
  generalize hl17 : dualLane sx0 sx1 17 = vl17
  generalize hl18 : dualLane sx0 sx1 18 = vl18
  generalize hl19 : dualLane sx0 sx1 19 = vl19
  generalize hl20 : dualLane sx0 sx1 20 = vl20
  generalize hl21 : dualLane sx0 sx1 21 = vl21
  generalize hl22 : dualLane sx0 sx1 22 = vl22
  generalize hl23 : dualLane sx0 sx1 23 = vl23
  generalize hl24 : dualLane sx0 sx1 24 = vl24
  stack_frame split (sp0 + 0x90#64) [16, 32]
  mlkem_chunk_steps (latch := false) to 0xf8
  sep_rw [ptsTo48_16_32_eq_32_16 (sp0 + 0x90#64) vl7 vl8 vl14]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  have hfold_ust :
      (ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsTo (sp0 + 0x90#64) .full (leBytes128 vl7 ++ leBytes128 vl8) ∗
        ptsTo (sp0 + 0xb0#64) .full (leBytes128 vl14)) =
      permute136_1f_L1UninitStack sp0 sx0 sx1 := by
    subst hl7 hl8 hl14; rfl
  have hfront_perm : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        permute136_1f_L1UninitStack sp0 sx0 sx1) =
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        permute136_1f_L1UninitStack sp0 sx0 sx1) := fun _ => rfl
  sep_rw [hfold_ust, hfront_perm]
  have hrun_perm : ∀ (r_cur : MachineRegs) (R_perm : SepProp),
      r_cur.sp = sp0 → r_cur.x8 = 0#64 → r_cur.x27 = pl.atomAddr keccakRcAtom.id →
      r_cur.simd.v9 = vl0 → r_cur.simd.v6 = vl1 → r_cur.simd.v24 = vl2 →
      r_cur.simd.v16 = vl3 → r_cur.simd.v19 = vl4 → r_cur.simd.v30 = vl5 →
      r_cur.simd.v7 = vl6 → r_cur.simd.v11 = vl9 → r_cur.simd.v5 = vl10 →
      r_cur.simd.v22 = vl11 → r_cur.simd.v18 = vl12 → r_cur.simd.v15 = vl13 →
      r_cur.simd.v29 = vl15 → r_cur.simd.v23 = vl16 → r_cur.simd.v27 = vl17 →
      r_cur.simd.v12 = vl18 → r_cur.simd.v3 = vl19 → r_cur.simd.v8 = vl20 →
      r_cur.simd.v28 = vl21 → r_cur.simd.v17 = vl22 → r_cur.simd.v4 = vl23 →
      r_cur.simd.v2 = vl24 →
      (∀ (x9' : BitVec 64) (pst' : Arm64.PState)
         (d0' d1' d10' d13' d14' d20' d21' d25' d26' d31' : BitVec 128),
        Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x3ec#64)
          (CodeAtomLoaded keccak2_136_1fAtom pl ∗
            RODataAtomLoaded keccakRcAtom pl ∗
            regsOwn (permute136_1f_L1Regs pl r_cur 24 x9' pst' (keccakF1600 sx0) (keccakF1600 sx1)
              d0' d1' d10' d13' d14' d20' d21' d25' d26' d31') ∗
            permute136_1f_L1UninitStack r_cur.sp (keccakF1600 sx0) (keccakF1600 sx1) ∗ R_perm)
          post) →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0xf8#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          permute136_1f_L1UninitStack sp0 sx0 sx1 ∗ R_perm)
        post := by
    intro r R_perm hrsp hx8 hx27' hv9 hv6 hv24 hv16 hv19 hv30 hv7 hv11 hv5 hv22 hv18 hv15 hv29 hv23 hv27 hv12 hv3 hv8 hv28 hv17 hv4 hv2 hk_perm
    have hr : r = permute136_1f_L1Regs pl r 0 r.x9 r.pstate sx0 sx1
        r.simd.v0 r.simd.v1 r.simd.v10 r.simd.v13 r.simd.v14
        r.simd.v20 r.simd.v21 r.simd.v25 r.simd.v26 r.simd.v31 := by
      cases r with | mk _ _ _ _ _ _ _ _ r_x8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x27 _ _ _ r_sp _ _ r_simd =>
      cases r_simd
      dsimp only [permute136_1f_L1Regs, permute136_1f_L1Simd] at *
      subst hx8 hx27' hrsp hv9 hv6 hv24 hv16 hv19 hv30 hv7 hv11 hv5 hv22 hv18 hv15 hv29 hv23 hv27 hv12 hv3 hv8 hv28 hv17 hv4 hv2
        hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl9 hl10 hl11 hl12 hl13 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23 hl24
      simp only [Nat.mul_zero]
    rw [← hrsp]
    conv => arg 3; arg 2; arg 2; arg 1; rw [hr]
    exact permute136_1f_L1_full_uninit r r.x9 r.pstate sx0 sx1
      r.simd.v0 r.simd.v1 r.simd.v10 r.simd.v13 r.simd.v14
      r.simd.v20 r.simd.v21 r.simd.v25 r.simd.v26 r.simd.v31
      R_perm (hrsp ▸ hsp0_align) hk_perm
  refine hrun_perm _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro x9' pst' d0' d1' d10' d13' d14' d20' d21' d25' d26' d31'
  have hsn0_eq : keccakF1600 sx0 = keccakAbsorbPrefix 17 msg0 (k + 1) :=
    (absorbPrefix17_succ msg0 k).symm
  have hsn1_eq : keccakF1600 sx1 = keccakAbsorbPrefix 17 msg1 (k + 1) :=
    (absorbPrefix17_succ msg1 k).symm
  rw [hsn0_eq, hsn1_eq]
  generalize hsn0 : keccakAbsorbPrefix 17 msg0 (k + 1) = sn0
  generalize hsn1 : keccakAbsorbPrefix 17 msg1 (k + 1) = sn1
  unfold permute136_1f_L1Regs permute136_1f_L1Simd permute136_1f_L1UninitStack
  generalize hfl0 : dualLane sn0 sn1 0 = fl0
  generalize hfl1 : dualLane sn0 sn1 1 = fl1
  generalize hfl2 : dualLane sn0 sn1 2 = fl2
  generalize hfl3 : dualLane sn0 sn1 3 = fl3
  generalize hfl4 : dualLane sn0 sn1 4 = fl4
  generalize hfl5 : dualLane sn0 sn1 5 = fl5
  generalize hfl6 : dualLane sn0 sn1 6 = fl6
  generalize hfl7 : dualLane sn0 sn1 7 = fl7
  generalize hfl8 : dualLane sn0 sn1 8 = fl8
  generalize hfl9 : dualLane sn0 sn1 9 = fl9
  generalize hfl10 : dualLane sn0 sn1 10 = fl10
  generalize hfl11 : dualLane sn0 sn1 11 = fl11
  generalize hfl12 : dualLane sn0 sn1 12 = fl12
  generalize hfl13 : dualLane sn0 sn1 13 = fl13
  generalize hfl14 : dualLane sn0 sn1 14 = fl14
  generalize hfl15 : dualLane sn0 sn1 15 = fl15
  generalize hfl16 : dualLane sn0 sn1 16 = fl16
  generalize hfl17 : dualLane sn0 sn1 17 = fl17
  generalize hfl18 : dualLane sn0 sn1 18 = fl18
  generalize hfl19 : dualLane sn0 sn1 19 = fl19
  generalize hfl20 : dualLane sn0 sn1 20 = fl20
  generalize hfl21 : dualLane sn0 sn1 21 = fl21
  generalize hfl22 : dualLane sn0 sn1 22 = fl22
  generalize hfl23 : dualLane sn0 sn1 23 = fl23
  generalize hfl24 : dualLane sn0 sn1 24 = fl24
  mlkem_chunk_steps (latch := false) to 0x430
  simp only [bv64_succ_eq_add_one]
  have hfold_st_out :
      (ptsTo (sp0 + 0xc0#64) .full (leBytes128 fl0 ++ leBytes128 fl1) ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes128 fl2 ++ leBytes128 fl3) ∗
        ptsTo (sp0 + 0x100#64) .full (leBytes128 fl4 ++ leBytes128 fl5) ∗
        ptsTo (sp0 + 0x120#64) .full (leBytes128 fl6 ++ leBytes128 fl7) ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 fl8 ++ leBytes128 fl9) ∗
        ptsTo (sp0 + 0x160#64) .full (leBytes128 fl10 ++ leBytes128 fl11) ∗
        ptsTo (sp0 + 0x180#64) .full (leBytes128 fl12 ++ leBytes128 fl13) ∗
        ptsTo (sp0 + 0x1a0#64) .full (leBytes128 fl14 ++ leBytes128 fl15) ∗
        ptsTo (sp0 + 0x1c0#64) .full (leBytes128 fl16 ++ leBytes128 fl17) ∗
        ptsTo (sp0 + 0x1e0#64) .full (leBytes128 fl18 ++ leBytes128 fl19) ∗
        ptsTo (sp0 + 0x200#64) .full (leBytes128 fl20 ++ leBytes128 fl21) ∗
        ptsTo (sp0 + 0x220#64) .full (leBytes128 fl22 ++ leBytes128 fl23) ∗
        ptsTo (sp0 + 0x240#64) .full (leBytes128 fl24)) =
      ptsTo (sp0 + 0xc0#64) .full
        (packDualState (keccakAbsorbPrefix 17 msg0 (k + 1)) (keccakAbsorbPrefix 17 msg1 (k + 1))) := by
    subst hfl0 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfl7 hfl8 hfl9 hfl10 hfl11 hfl12
      hfl13 hfl14 hfl15 hfl16 hfl17 hfl18 hfl19 hfl20 hfl21 hfl22 hfl23 hfl24 hsn0 hsn1
    rw [ptsTo_packDualState_eq_dualEvenSlots (sp0 + 0xc0#64)]
    unfold dualEvenSlots
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  sep_rw [hfold_st_out,
    ptsTo_to_uninit_len (sp0 + 0x90#64) (len_leBytes128_pair fl7 fl8),
    ptsTo_to_uninit_len (sp0 + 0xb0#64) (Carbon.length_leBytes128 fl14)]
  sep_rw [uninit_merge_48 (sp0 + 0x90#64)]
  have hq_lt : msg0.length / 136 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt32
  suffices hlat : Reaches onExit
      (if k + 1 < msg0.length / 136 then pl.atomAddr keccak2_136_1fAtom.id + 0xa4#64
       else pl.atomAddr keccak2_136_1fAtom.id + 0x434#64) _ post by
    sym_branch hbr
    · have hlt_next : k + 1 < msg0.length / 136 := by
        have hb := bne_succ_iff (Nat.succ_le_of_lt hk) hq_lt
        rw [hb] at hbr
        exact of_decide_eq_true hbr
      simpa only [hlt_next, ↓reduceIte] using hlat
    · have hnlt_next : ¬ (k + 1 < msg0.length / 136) := by
        have hb := bne_succ_iff (Nat.succ_le_of_lt hk) hq_lt
        rw [hb] at hbr
        exact of_decide_eq_false hbr
      simpa only [hnlt_next, ↓reduceIte] using hlat
  let r_out : MachineRegs :=
    { x0 := rb_ret.x0, x1 := rb_ret.x1, x2 := rb_ret.x2, x3 := rb_ret.x3,
      x4 := rb_ret.x4, x5 := rb_ret.x5, x6 := rb_ret.x6, x7 := rb_ret.x7,
      x8 := BitVec.ofNat 64 (8 * 24), x9 := x9', x10 := rb_ret.x10, x11 := rb_ret.x11,
      x12 := rb_ret.x12, x13 := rb_ret.x13, x14 := rb_ret.x14, x15 := rb_ret.x15,
      x16 := rb_ret.x16, x17 := rb_ret.x17, x18 := rb_ret.x18, x19 := x19,
      x20 := outLenBv, x21 := out1, x22 := out0, x23 := BitVec.ofNat 64 msg0.length,
      x24 := desc, x25 := BitVec.ofNat 64 (msg0.length / 136), x26 := BitVec.ofNat 64 (k + 1),
      x27 := pl.atomAddr keccakRcAtom.id, x28 := x28,
      x29 := sp0 + 0x3b0#64, x30 := rb_ret.x30, sp := sp0,
      pstate := Carbon.subPState (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 (msg0.length / 136)),
      fpsr := rb_ret.fpsr,
      simd :=
        { v0 := fl14, v1 := fl7, v2 := fl24, v3 := fl19, v4 := fl23, v5 := fl10,
          v6 := fl1, v7 := fl6, v8 := fl20, v9 := fl0, v10 := d10', v11 := fl9,
          v12 := fl18, v13 := d13', v14 := d14', v15 := fl13, v16 := fl3, v17 := fl22,
          v18 := fl12, v19 := fl4, v20 := d20', v21 := d21', v22 := fl11, v23 := fl16,
          v24 := fl2, v25 := d25', v26 := d26', v27 := fl17, v28 := fl21, v29 := fl15,
          v30 := fl5, v31 := d31' } }
  refine Reaches.mono_pre ?_ (hnext r_out rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  sep_cancel

theorem keccak2_136_1f_block_loop {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (sp0 desc p0 p1 out0 out1 outLenBv : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (k : Nat) (hk : k < msg0.length / 136)
    (r_loop : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlen_eq : msg0.length = msg1.length)
    (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hsp : r_loop.sp = sp0)
    (hx29 : r_loop.x29 = sp0 + 0x3b0#64)
    (hx27 : r_loop.x27 = pl.atomAddr keccakRcAtom.id)
    (hx26 : r_loop.x26 = BitVec.ofNat 64 k)
    (hx25 : r_loop.x25 = BitVec.ofNat 64 (msg0.length / 136))
    (hx24 : r_loop.x24 = desc)
    (hx23 : r_loop.x23 = BitVec.ofNat 64 msg0.length)
    (hx22 : r_loop.x22 = out0)
    (hx21 : r_loop.x21 = out1)
    (hx20 : r_loop.x20 = outLenBv)
    (hdash : ∀ r_end : MachineRegs,
      r_end.sp = sp0 →
      r_end.x29 = sp0 + 0x3b0#64 →
      r_end.x27 = pl.atomAddr keccakRcAtom.id →
      r_end.x25 = BitVec.ofNat 64 (msg0.length / 136) →
      r_end.x24 = desc →
      r_end.x23 = BitVec.ofNat 64 msg0.length →
      r_end.x22 = out0 →
      r_end.x21 = out1 →
      r_end.x20 = outLenBv →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x434#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_end ∗
          StackBelow sp0 96 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
              (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0xa4#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded loadBlock136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_loop ∗
        StackBelow sp0 96 ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗
        ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
        ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗ R)
      post := by
  suffices hrem : ∀ (rem k : Nat) (r_cur : MachineRegs),
      msg0.length / 136 - k = rem →
      k < msg0.length / 136 →
      r_cur.sp = sp0 →
      r_cur.x29 = sp0 + 0x3b0#64 →
      r_cur.x27 = pl.atomAddr keccakRcAtom.id →
      r_cur.x26 = BitVec.ofNat 64 k →
      r_cur.x25 = BitVec.ofNat 64 (msg0.length / 136) →
      r_cur.x24 = desc →
      r_cur.x23 = BitVec.ofNat 64 msg0.length →
      r_cur.x22 = out0 →
      r_cur.x21 = out1 →
      r_cur.x20 = outLenBv →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0xa4#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗
          CodeAtomLoaded loadBlock136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          StackBelow sp0 96 ∗
          ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsTo (sp0 + 0xc0#64) .full
            (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
          ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
          ptsTo p0 dq0 msg0 ∗
          ptsTo p1 dq1 msg1 ∗ R)
        post by
    exact hrem (msg0.length / 136 - k) k r_loop rfl hk hsp hx29 hx27 hx26 hx25 hx24 hx23 hx22 hx21 hx20
  intro rem
  induction rem with
  | zero =>
    intro k' _ hsub hk'
    omega
  | succ rem' ih =>
    intro k' r_cur hsub hk' hr_sp hr_x29 hr_x27 hr_x26 hr_x25 hr_x24 hr_x23 hr_x22 hr_x21 hr_x20
    apply keccak2_136_1f_block_step hpl onExit dqDesc dq0 dq1 sp0 desc p0 p1 out0 out1 outLenBv
      msg0 msg1 k' r_cur R post hsp0_align hlen_eq hlt32 hp0_bnd hp1_bnd hk'
      hr_sp hr_x29 hr_x27 hr_x26 hr_x25 hr_x24 hr_x23 hr_x22 hr_x21 hr_x20
    intro r_next hn_sp hn_x29 hn_x27 hn_x26 hn_x25 hn_x24 hn_x23 hn_x22 hn_x21 hn_x20
    by_cases hlt_next : k' + 1 < msg0.length / 136
    · simp only [hlt_next, ↓reduceIte]
      exact ih (k' + 1) r_next (by omega) hlt_next
        hn_sp hn_x29 hn_x27 hn_x26 hn_x25 hn_x24 hn_x23 hn_x22 hn_x21 hn_x20
    · have heq_q : k' + 1 = msg0.length / 136 := by omega
      simp only [hlt_next, ↓reduceIte]
      rw [heq_q]
      exact hdash r_next hn_sp hn_x29 hn_x27 hn_x25 hn_x24 hn_x23 hn_x22 hn_x21 hn_x20

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop
