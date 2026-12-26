/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base
public import ProofLib.Core.V5.MidProg.Rules

import ProofLib.X86.Sep.Tactics

/-!
# Shared x86-64 SSE2 & SwissTable16 Bridge Lemmas (`CaseStudies.Hashbrown.Proofs.X86.Simd`)

Connects x86-64 `.isaRaw` SSE2 operations (`movd`, `punpcklbw`, `pshuflw`, `pshufd`, `pcmpeqb`,
`pcmpgtb`, `por`, `pmovmskb`) and 16-bit bitmask iteration (`bvCtz`, `blsr`) directly to
`SwissTable16` (`groupLaneByte16`, `mirrorCtrlBytes16`, `probeGroupPos16`, `TableBucketsOwn`),
plus generic `MidProg` `.isaRaw` stepping rules.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 1. Generic `MidProg` `.isaRaw` Stepping Rule -/

/-- Step any deterministic 1-output `.isaRaw` op under `.erased` in `MidProg`. -/
theorem wpOps_isaRaw_det_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rid : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {args : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P : Prop_} {out : Val}
    (hTab : A.rawTable rid = some (eff, timing, [retTy]))
    (hRelUniq : ∀ outs, A.rawRel cfg rid (envGetList env args) outs → outs.length = 1 → outs = [out])
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (out :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.isaRaw rid args :: rest) env k) := by
  dsimp only [wpOps]
  rw [wpOp_isaRaw_erased_eq A envCtx cfg ab onExit rid eff timing [retTy] args env _ hTab]
  refine A.logic.sepForallT_intro fun outs => ?_
  refine A.logic.sepImp_intro ?_
  have hImp : A.logic.Entails
      (A.logic.pure (A.rawRel cfg rid (envGetList env args) outs ∧ outs.length = [retTy].length))
      (A.logic.sepImp P (wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k)) := by
    refine A.logic.pure_elim fun h => ?_
    have hEq : outs = [out] := hRelUniq outs h.1 h.2
    subst hEq
    refine A.logic.sepImp_intro ?_
    rw [A.logic.emp_sepConj]
    simpa using hCont
  rw [A.logic.sepConj_comm]
  exact A.logic.sepImp_elim hImp

/-! ## 2. `packLanes`, `broadcastByte16`, & SSE2 Broadcast Sequence -/

/-- 128-bit vector with byte `b` broadcast across all 16 byte lanes. -/
@[expose] def broadcastByte16 (b : BitVec 8) : BitVec 128 :=
  _root_.X86.packLanes 8 (fun _ => b) 16 0#128

private theorem packLanes8_aux_getLsbD (f : Nat → BitVec 8) :
    ∀ (n : Nat) (acc : BitVec 128) (i : Nat), n ≤ 16 → i < 128 →
      (_root_.X86.packLanes 8 f n acc).getLsbD i =
        if i / 8 < n then (f (i / 8)).getLsbD (i % 8) || acc.getLsbD i
        else acc.getLsbD i
  | 0, acc, i, _, _ => by simp [_root_.X86.packLanes]
  | n + 1, acc, i, hle, hi => by
    simp only [_root_.X86.packLanes]
    rw [packLanes8_aux_getLsbD f n _ i (by omega) hi]
    have hLane : (((f n).zeroExtend 128) <<< (n * 8)).getLsbD i =
        if i / 8 = n then (f n).getLsbD (i % 8) else false := by
      rw [BitVec.getLsbD_shiftLeft]
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
      by_cases heq : i / 8 = n
      · rw [ite_eq_left heq]
        have hlt128 : i - n * 8 < 128 := by omega
        have hsub : i - n * 8 = i % 8 := by omega
        have hnotlt : ¬ (i < n * 8) := by omega
        simp [hnotlt, hsub, show i % 8 < 128 by omega]
      · rw [ite_eq_right heq]
        by_cases hlt : i < n * 8
        · simp [hlt]
        · have hge8 : 8 ≤ i - n * 8 := by omega
          simp [hlt, BitVec.getLsbD_of_ge _ _ hge8]
    simp only [BitVec.getLsbD_or, hLane]
    by_cases hlt : i / 8 < n
    · have hlt' : i / 8 < n + 1 := by omega
      have hne : i / 8 ≠ n := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : i / 8 = n
      · have hlt' : i / 8 < n + 1 := by omega
        simp [heq, Bool.or_comm]
      · have hnlt' : ¬ (i / 8 < n + 1) := by omega
        simp [hlt, hnlt', heq]

theorem packLanes8_getLsbD (f : Nat → BitVec 8) {i : Nat} (hi : i < 128) :
    (_root_.X86.packLanes 8 f 16 0#128).getLsbD i = (f (i / 8)).getLsbD (i % 8) := by
  rw [packLanes8_aux_getLsbD f 16 0#128 i (Nat.le_refl _) hi]
  have hlt : i / 8 < 16 := by omega
  simp [hlt]

theorem xmmLane_packLanes8 (f : Nat → BitVec 8) {lane : Nat} (hl : lane < 16) :
    _root_.X86.xmmLane (_root_.X86.packLanes 8 f 16 0#128) 8 lane = f lane := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [packLanes8_getLsbD f (by omega)]
  have hdiv : (lane * 8 + b) / 8 = lane := by omega
  have hmod : (lane * 8 + b) % 8 = b := by omega
  rw [hdiv, hmod]

theorem broadcastByte16_getLsbD (b : BitVec 8) {i : Nat} (hi : i < 128) :
    (broadcastByte16 b).getLsbD i = b.getLsbD (i % 8) :=
  packLanes8_getLsbD (fun _ => b) hi

theorem xmmLane_broadcastByte16 (b : BitVec 8) {lane : Nat} (hl : lane < 16) :
    _root_.X86.xmmLane (broadcastByte16 b) 8 lane = b :=
  xmmLane_packLanes8 (fun _ => b) hl

/-- `~~~0#128` equals `broadcastByte16 TAG_EMPTY`. -/
theorem not_zero_128_eq_broadcast_empty :
    ~~~0#128 = broadcastByte16 Pure.TAG_EMPTY := by
  decide

/-- `pcmpeqd xmm, xmm` produces `broadcastByte16 TAG_EMPTY = ~~~0#128`. -/
theorem pcmpeqd_self_eq (v : BitVec 128) :
    _root_.X86.computePackedInt (.pcmpeq .d32) v v = broadcastByte16 Pure.TAG_EMPTY := by
  have hConst : _root_.X86.packLanes 32 (fun _ => ~~~(BitVec.ofNat 32 0)) 4 0#128 =
      broadcastByte16 Pure.TAG_EMPTY := by
    decide
  rw [← hConst]
  dsimp only [_root_.X86.computePackedInt, _root_.X86.SseElemSize.bits, _root_.X86.SseElemSize.lanes]
  congr 1
  funext i
  change (if (_root_.X86.xmmLane v 32 i == _root_.X86.xmmLane v 32 i) = true then ~~~0#32 else 0#32) = ~~~0#32
  simp

/-- The 4-instruction SSE2 byte-broadcast sequence (`movd` + `punpcklbw` + `pshuflw 0` + `pshufd 0x44`)
    broadcasts `x.truncate 8` to all 16 byte lanes. -/
theorem sse2_broadcast_seq_eq (x : BitVec 64) :
    let v0 := x.zeroExtend 128
    let v1 := _root_.X86.computePackedInt (.punpckl .b8) v0 v0
    let v2 := _root_.X86.computeSseShuffle .pshuflw v1 0#8
    let v3 := _root_.X86.computeSseShuffle .pshufd v2 0x44#8
    v3 = broadcastByte16 (x.truncate 8) := by
  intro v0 v1 v2 v3
  have h0 : _root_.X86.xmmLane v0 8 0 = x.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [v0, _root_.X86.xmmLane, 
      hb, show b < 128 by omega]
  have h1_0 : _root_.X86.xmmLane v1 8 0 = x.truncate 8 := by
    dsimp only [v1, _root_.X86.computePackedInt, _root_.X86.SseElemSize.bits, _root_.X86.SseElemSize.lanes]
    rw [xmmLane_packLanes8 _ (by omega)]; simpa using h0
  have h1_1 : _root_.X86.xmmLane v1 8 1 = x.truncate 8 := by
    dsimp only [v1, _root_.X86.computePackedInt, _root_.X86.SseElemSize.bits, _root_.X86.SseElemSize.lanes]
    rw [xmmLane_packLanes8 _ (by omega)]; simpa using h0
  have h1w0 : _root_.X86.xmmLane v1 16 0 = (x.truncate 8) ++ (x.truncate 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_mul, Nat.zero_add, hb, decide_true, Bool.true_and]
    by_cases hb8 : b < 8
    · have := congrArg (fun u : BitVec 8 => u.getLsbD b) h1_0
      simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', Nat.zero_mul, Nat.zero_add,
        hb8, decide_true, Bool.true_and] at this
      simp [hb8, this]
    · have hb' : b - 8 < 8 := by omega
      have := congrArg (fun u : BitVec 8 => u.getLsbD (b - 8)) h1_1
      simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', hb', decide_true, Bool.true_and,
        show 1 * 8 + (b - 8) = b by omega] at this
      simp [hb8, this]
  have hMaskLow : ∀ k : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD k.val = true := by
    decide
  have hv2_low : ∀ j : Nat, j < 64 → v2.getLsbD j = (x.truncate 8).getLsbD (j % 8) := by
    intro j hj
    dsimp only [v2, _root_.X86.computeSseShuffle]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      hMaskLow ⟨j, hj⟩, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
    have hsel : ∀ i : Nat, (((0#8 : BitVec 8) >>> (2 * i)) &&& 3#8).toNat = 0 := by
      intro i; simp
    simp only [hsel, h1w0, _root_.X86.packLanes]
    have h128 : j < 128 := by omega
    have hShift16 : ∀ (s : Nat),
        ((((x.truncate 8 ++ x.truncate 8).zeroExtend 128) <<< s).getLsbD j) =
          if s ≤ j ∧ j - s < 16 then (x.truncate 8).getLsbD ((j - s) % 8) else false := by
      intro s
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h128, decide_true, Bool.true_and]
      by_cases h1 : s ≤ j
      · have hnotlt : ¬ (j < s) := by omega
        by_cases h2 : j - s < 16
        · have h128' : j - s < 128 := by omega
          simp only [h1, h2, hnotlt, h128', and_self, decide_true, decide_false, Bool.not_false,
            Bool.true_and, ↓reduceIte, BitVec.getLsbD_append]
          by_cases h8 : j - s < 8
          · simp [h8, Nat.mod_eq_of_lt h8]
          · simp [h8, show (j - s) % 8 = j - s - 8 by omega]
        · have hge16 : 16 ≤ j - s := by omega
          simp only [h1, h2, hnotlt, and_false, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
          rw [BitVec.getLsbD_of_ge _ _ hge16, Bool.and_false]
      · have hlt : j < s := by omega
        simp [h1, hlt]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or, hShift16]
    rcases (show j < 16 ∨ (16 ≤ j ∧ j < 32) ∨ (32 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 64) by omega) with
      h | h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp []
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      simp [show (j - 16) % 8 = j % 8 by omega]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [show (j - 32) % 8 = j % 8 by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [show (j - 48) % 8 = j % 8 by omega]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [broadcastByte16_getLsbD _ hj]
  dsimp only [v3, _root_.X86.computeSseShuffle, _root_.X86.packLanes]
  have hs0 : (((0x44#8 : BitVec 8) >>> (2 * 0)) &&& 3#8).toNat = 0 := by decide
  have hs1 : (((0x44#8 : BitVec 8) >>> (2 * 1)) &&& 3#8).toNat = 1 := by decide
  have hs2 : (((0x44#8 : BitVec 8) >>> (2 * 2)) &&& 3#8).toNat = 0 := by decide
  have hs3 : (((0x44#8 : BitVec 8) >>> (2 * 3)) &&& 3#8).toNat = 1 := by decide
  simp only [hs0, hs1, hs2, hs3]
  have hShift32 : ∀ (lane s : Nat),
      (((_root_.X86.xmmLane v2 32 lane).zeroExtend 128) <<< s).getLsbD j =
        if s ≤ j ∧ j - s < 32 then v2.getLsbD (lane * 32 + (j - s)) else false := by
    intro lane s
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    by_cases h1 : s ≤ j
    · have hnotlt : ¬ (j < s) := by omega
      by_cases h2 : j - s < 32
      · have h128' : j - s < 128 := by omega
        simp only [h1, h2, hnotlt, h128', and_self, decide_true, decide_false, Bool.not_false,
          Bool.true_and, ↓reduceIte, _root_.X86.xmmLane, BitVec.getLsbD_extractLsb']
      · have hge32 : 32 ≤ j - s := by omega
        simp only [h1, h2, hnotlt, and_false, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
        rw [BitVec.getLsbD_of_ge _ _ hge32, Bool.and_false]
    · have hlt : j < s := by omega
      simp [h1, hlt]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or, hShift32]
  rcases (show j < 32 ∨ (32 ≤ j ∧ j < 64) ∨ (64 ≤ j ∧ j < 96) ∨ (96 ≤ j ∧ j < 128) by omega) with
    h | h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simpa [show 0 * 32 + (j - 0) = j by omega] using hv2_low j (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    simpa [show 1 * 32 + (j - 32) = j by omega] using hv2_low j (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Bool.false_or, Bool.or_false, show 0 * 32 + (j - 64) = j - 64 by omega]
    rw [hv2_low (j - 64) (by omega)]; congr 1; omega
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Bool.or_false, show 1 * 32 + (j - 96) = j - 64 by omega]
    rw [hv2_low (j - 64) (by omega)]; congr 1; omega

/-! ## 3. `word128OfBytesLE` & `leBytes128` Byte-Lane Bridge -/

private theorem word32OfBytesLE_getLsbD (bs : List (BitVec 8)) (off lane b : Nat)
    (hl : lane < 4) (hb : b < 8) :
    (AsmCore.word32OfBytesLE bs off).getLsbD (lane * 8 + b) =
      (bs.getD (off + lane) 0#8).getLsbD b := by
  dsimp only [AsmCore.word32OfBytesLE]
  rcases (show lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append]
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

private theorem word64OfBytesLE_getLsbD (bs : List (BitVec 8)) (off lane b : Nat)
    (hl : lane < 8) (hb : b < 8) :
    (AsmCore.word64OfBytesLE bs off).getLsbD (lane * 8 + b) =
      (bs.getD (off + lane) 0#8).getLsbD b := by
  dsimp only [AsmCore.word64OfBytesLE]
  rw [BitVec.getLsbD_append]
  by_cases h4 : lane < 4
  · rw [ite_eq_left (by omega)]
    exact word32OfBytesLE_getLsbD bs off lane b h4 hb
  · rw [ite_eq_right (by omega)]
    have hsub : lane * 8 + b - 32 = (lane - 4) * 8 + b := by omega
    rw [hsub, word32OfBytesLE_getLsbD bs (off + 4) (lane - 4) b (by omega) hb,
        show off + 4 + (lane - 4) = off + lane by omega]

theorem word128OfBytesLE_getLsbD {bs : List (BitVec 8)} (hlen : bs.length = 16)
    {lane b : Nat} (hl : lane < 16) (hb : b < 8) :
    (AsmCore.word128OfBytesLE bs 0).getLsbD (lane * 8 + b) = bs[lane].getLsbD b := by
  dsimp only [AsmCore.word128OfBytesLE]
  rw [BitVec.getLsbD_append]
  have hget : ∀ k (hk : k < 16), bs.getD k 0#8 = bs[k]'(by omega) := by
    intro k hk; simp [List.getD, List.getElem?_eq_getElem (by omega : k < bs.length)]
  by_cases h8 : lane < 8
  · rw [ite_eq_left (by omega), word64OfBytesLE_getLsbD bs 0 lane b h8 hb, Nat.zero_add, hget lane hl]
  · rw [ite_eq_right (by omega)]
    have hsub : lane * 8 + b - 64 = (lane - 8) * 8 + b := by omega
    rw [hsub, word64OfBytesLE_getLsbD bs 8 (lane - 8) b (by omega) hb,
        show 8 + (lane - 8) = lane by omega, hget lane hl]

theorem xmmLane_word128OfBytesLE {bs : List (BitVec 8)} (hlen : bs.length = 16)
    {lane : Nat} (hl : lane < 16) :
    _root_.X86.xmmLane (AsmCore.word128OfBytesLE bs 0) 8 lane = bs[lane] := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  exact word128OfBytesLE_getLsbD hlen hl hb

private theorem leBytes64_getElem (w : BitVec 64) {lane : Nat} (hl : lane < 8) :
    (AsmCore.leBytes64 w)[lane]'(by simp [AsmCore.leBytes64]; exact hl) =
      w.extractLsb' (lane * 8) 8 := by
  rcases (show lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_getLsbD_eq; intro b hb
     simp [AsmCore.leBytes64, 
       hb] <;>
     try (congr 1; omega))

theorem leBytes128_length (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := by
  simp [AsmCore.leBytes128, AsmCore.leBytes64]

theorem leBytes128_getElem (v : BitVec 128) {lane : Nat} (hl : lane < 16) :
    (AsmCore.leBytes128 v)[lane]'(by rw [leBytes128_length]; exact hl) = _root_.X86.xmmLane v 8 lane := by
  simp only [AsmCore.leBytes128]
  by_cases h8 : lane < 8
  · rw [List.getElem_append_left (by simp [AsmCore.leBytes64]; exact h8), leBytes64_getElem _ h8]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [_root_.X86.xmmLane, hb, show lane * 8 + b < 64 by omega]
  · rw [List.getElem_append_right (by simp [AsmCore.leBytes64]; omega)]
    have hlen64 : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := by simp [AsmCore.leBytes64]
    simp only [hlen64]
    rw [leBytes64_getElem _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [_root_.X86.xmmLane, hb, show (lane - 8) * 8 + b < 64 by omega,
      show 64 + ((lane - 8) * 8 + b) = lane * 8 + b by omega]

theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs := by
  apply List.ext_getElem (by rw [leBytes128_length, hlen])
  intro i h1 h2
  rw [leBytes128_getElem _ (by omega), xmmLane_word128OfBytesLE hlen (by omega)]

/-! ## 4. `pmovmskb`, `matchByte16`, `matchEmpty16`, `matchEmptyOrDeleted16`, `convertSpecial` -/

private theorem pmovmskbAux_getLsbD (v : BitVec 128) :
    ∀ (n : Nat) (acc : BitVec 64) (i : Nat), n ≤ 16 → i < 64 →
      (_root_.X86.computePmovmskbAux v n acc).getLsbD i =
        if i < n then v.getLsbD (i * 8 + 7) || acc.getLsbD i else acc.getLsbD i
  | 0, acc, i, _, _ => by simp [_root_.X86.computePmovmskbAux]
  | n + 1, acc, i, hle, hi => by
    simp only [_root_.X86.computePmovmskbAux]
    rw [pmovmskbAux_getLsbD v n _ i (by omega) hi]
    by_cases hlt : i < n
    · have hlt' : i < n + 1 := by omega
      have hbit : (if v.getLsbD (n * 8 + 7) then (1#64 <<< n) else 0#64).getLsbD i = false := by
        split
        · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
          by_cases hni : i < n
          · simp [hni]
          · omega
        · simp
      simp [hlt, hlt', BitVec.getLsbD_or, hbit]
    · by_cases heq : i = n
      · subst heq
        have hlt' : i < i + 1 := by omega
        have hbit : (if v.getLsbD (i * 8 + 7) then (1#64 <<< i) else 0#64).getLsbD i = v.getLsbD (i * 8 + 7) := by
          split
          · rename_i ht; simp [ht, hi]
          · rename_i hf; simp [hf]
        simp [hlt, hlt', BitVec.getLsbD_or, hbit, Bool.or_comm]
      · have hnlt' : ¬ (i < n + 1) := by omega
        have hbit : (if v.getLsbD (n * 8 + 7) then (1#64 <<< n) else 0#64).getLsbD i = false := by
          split
          · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
            simp [show ¬ (i < n) by omega, show i - n ≠ 0 by omega]
          · simp
        simp [hlt, hnlt', BitVec.getLsbD_or, hbit]

theorem pmovmskb_getLsbD (v : BitVec 128) {i : Nat} (hi : i < 64) :
    (_root_.X86.computePmovmskbAux v 16 0#64).getLsbD i =
      if i < 16 then v.getLsbD (i * 8 + 7) else false := by
  rw [pmovmskbAux_getLsbD v 16 0#64 i (Nat.le_refl _) hi]
  simp

theorem pmovmskb_lt_65536 (v : BitVec 128) :
    (_root_.X86.computePmovmskbAux v 16 0#64).toNat < 2 ^ 16 := by
  have hhi : (_root_.X86.computePmovmskbAux v 16 0#64) >>> 16 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases hlt : 16 + i < 64
    · rw [pmovmskb_getLsbD v hlt]; simp [show ¬ (16 + i < 16) by omega]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hdiv : (_root_.X86.computePmovmskbAux v 16 0#64).toNat / 2 ^ 16 = 0 := by
    have := congrArg BitVec.toNat hhi
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
  omega

/-- Exact lane-match bitmask from `pcmpeqb grp (broadcastByte16 b)` + `pmovmskb`. -/
theorem matchByteMask16_getLsbD {bs : List (BitVec 8)} (hlen : bs.length = 16)
    (b : BitVec 8) {i : Nat} (hi : i < 64) :
    (_root_.X86.computePmovmskbAux
      (_root_.X86.computePackedInt (.pcmpeq .b8) (AsmCore.word128OfBytesLE bs 0) (broadcastByte16 b))
      16 0#64).getLsbD i =
      if h : i < 16 then (bs[i]'(by omega) == b) else false := by
  rw [pmovmskb_getLsbD _ hi]
  by_cases h16 : i < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    dsimp only [_root_.X86.computePackedInt, _root_.X86.SseElemSize.bits, _root_.X86.SseElemSize.lanes]
    rw [packLanes8_getLsbD _ (by omega)]
    have hdiv : (i * 8 + 7) / 8 = i := by omega
    have hmod : (i * 8 + 7) % 8 = 7 := by omega
    simp only [hdiv, hmod, xmmLane_word128OfBytesLE hlen h16, xmmLane_broadcastByte16 b h16]
    have hlt' : i < bs.length := by omega
    generalize (bs[i]'hlt') = x
    change (if (x == b) = true then ~~~0#8 else 0#8).getLsbD 7 = (x == b)
    by_cases hxb : x = b
    · subst hxb; simp
    · have hne : (x == b) = false := beq_eq_false_iff_ne.mpr hxb
      simp [hne]
  · simp [h16]

/-- `matchEmpty16` mask is zero iff no lane in `bs` equals `TAG_EMPTY`. -/
theorem matchEmptyMask16_eq_zero_iff {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    _root_.X86.computePmovmskbAux
      (_root_.X86.computePackedInt (.pcmpeq .b8)
        (AsmCore.word128OfBytesLE bs 0) (broadcastByte16 Pure.TAG_EMPTY))
      16 0#64 = 0#64 ↔
    ∀ i (hi : i < 16), bs[i]'(by omega) ≠ Pure.TAG_EMPTY := by
  constructor
  · intro h0 i hi
    have hb := congrArg (fun u : BitVec 64 => u.getLsbD i) h0
    rw [matchByteMask16_getLsbD hlen Pure.TAG_EMPTY (by omega)] at hb
    simp [hi] at hb
    exact hb
  · intro hall
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [matchByteMask16_getLsbD hlen Pure.TAG_EMPTY hi]
    simp only [BitVec.getLsbD_zero]
    split
    · rename_i h16
      simp [hall i h16]
    · rfl

/-- Exact `matchEmptyOrDeleted16` bitmask from `pmovmskb` on a raw 16-byte control group. -/
theorem matchEmptyOrDeletedMask16_getLsbD {bs : List (BitVec 8)} (hlen : bs.length = 16)
    {i : Nat} (hi : i < 64) :
    (_root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE bs 0) 16 0#64).getLsbD i =
      if h : i < 16 then (bs[i]'(by omega)).getLsbD 7 else false := by
  rw [pmovmskb_getLsbD _ hi]
  by_cases h16 : i < 16
  · simp only [h16, ↓reduceIte, ↓reduceDIte]
    exact word128OfBytesLE_getLsbD hlen h16 (by omega)
  · simp [h16]

private theorem bv8_slt_zero : ∀ x : BitVec 8, x.slt 0#8 = x.getLsbD 7 := by
  decide

/-- Exact 16-byte result of `pcmpgtb grp 0 | 0x80` (`convert_special_to_empty_and_full_to_deleted`). -/
theorem convertSpecial16_leBytes128 {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    AsmCore.leBytes128
      (_root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE bs 0) |||
        broadcastByte16 Pure.TAG_DELETED) =
      bs.map (fun b => if b.getLsbD 7 then Pure.TAG_EMPTY else Pure.TAG_DELETED) := by
  apply List.ext_getElem (by rw [leBytes128_length, List.length_map, hlen])
  intro lane h1 h2
  have hl : lane < 16 := by rw [leBytes128_length] at h1; exact h1
  rw [leBytes128_getElem _ hl, List.getElem_map]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [_root_.X86.xmmLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    hb, decide_true, Bool.true_and]
  rw [broadcastByte16_getLsbD Pure.TAG_DELETED (by omega)]
  dsimp only [_root_.X86.computePackedInt, _root_.X86.SseElemSize.bits, _root_.X86.SseElemSize.lanes]
  rw [packLanes8_getLsbD _ (by omega)]
  have hdiv : (lane * 8 + b) / 8 = lane := by omega
  have hmod : (lane * 8 + b) % 8 = b := by omega
  have h0lane : _root_.X86.xmmLane 0#128 8 lane = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [_root_.X86.xmmLane, hj]
  simp only [hdiv, hmod, xmmLane_word128OfBytesLE hlen hl, h0lane, bv8_slt_zero]
  have hlt' : lane < bs.length := by omega
  generalize (bs[lane]'hlt') = x
  have h255 : ∀ j : Fin 8, (255#8 : BitVec 8).getLsbD j.val = true := by decide
  cases x.getLsbD 7 <;> simp [Pure.TAG_EMPTY, Pure.TAG_DELETED, h255 ⟨b, hb⟩]

/-! ## 5. `FxHash`, Tag Classification, & 16-Bit Bitmask Iteration (`bvCtz`, `blsr`) -/

theorem h2Tag_msb_false (k : BitVec 64) : (Pure.h2Tag k).getLsbD 7 = false := by
  simp [Pure.h2Tag]

theorem h2Tag_ne_empty (k : BitVec 64) : Pure.h2Tag k ≠ Pure.TAG_EMPTY := by
  intro h
  have := congrArg (fun b : BitVec 8 => b.getLsbD 7) h
  rw [h2Tag_msb_false] at this
  exact Bool.false_ne_true this

theorem h2Tag_ne_deleted (k : BitVec 64) : Pure.h2Tag k ≠ Pure.TAG_DELETED := by
  intro h
  have := congrArg (fun b : BitVec 8 => b.getLsbD 7) h
  rw [h2Tag_msb_false] at this
  exact Bool.false_ne_true this

theorem bucketEntry_ctrlByte_msb (e : Pure.BucketEntry) :
    e.ctrlByte.getLsbD 7 = e.isSpecial := by
  cases e with
  | empty => rfl
  | deleted => rfl
  | full k v => exact h2Tag_msb_false k

/-- LLVM `hashbrown` x86-64 `imul 0x517cc1b727220a95` + `(s >>> 32) ^^^ s` matches `Pure.fxHash`. -/
theorem x86_fxHash_eq (k : BitVec 64) :
    ((Pure.FX_SEED * k) >>> 32) ^^^ (Pure.FX_SEED * k) = Pure.fxHash k := by
  dsimp only [Pure.fxHash, Pure.fxState]
  rw [BitVec.mul_comm Pure.FX_SEED k, BitVec.xor_comm]

theorem x86_h2Tag_eq (k : BitVec 64) :
    ((Pure.FX_SEED * k) >>> 57).truncate 8 = Pure.h2Tag k := by
  dsimp only [Pure.h2Tag, Pure.fxState]
  rw [BitVec.mul_comm Pure.FX_SEED k]

private theorem bvCtz_go_spec {n : Nat} (v : BitVec n) :
    ∀ (fuel i : Nat), i + fuel = n →
      (∃ k, i ≤ k ∧ k < n ∧ v.getLsbD k = true) →
      let r := bvCtz.go v i fuel
      i ≤ r ∧ r < n ∧ v.getLsbD r = true ∧ ∀ j, i ≤ j → j < r → v.getLsbD j = false
  | 0, i, hsum, ⟨k, hik, hkn, _⟩ => by omega
  | fuel + 1, i, hsum, hex => by
    simp only [bvCtz.go]
    split
    · rename_i ht
      exact ⟨Nat.le_refl _, by omega, ht, fun _ h1 h2 => by omega⟩
    · rename_i hf
      have hf' : v.getLsbD i = false := by cases h : v.getLsbD i <;> simp_all
      have hex' : ∃ k, i + 1 ≤ k ∧ k < n ∧ v.getLsbD k = true := by
        rcases hex with ⟨k, hik, hkn, hk⟩
        by_cases hki : k = i
        · subst hki; rw [hf'] at hk; contradiction
        · exact ⟨k, by omega, hkn, hk⟩
      have ih := bvCtz_go_spec v fuel (i + 1) (by omega) hex'
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j hij hjr => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hf'
      · exact ih.2.2.2 j (by omega) hjr

/-- For a nonzero 16-bit mask `m` (`0 < m.toNat < 2^16`), `bvCtz (m.truncate 32)` returns the
    lowest set bit index `lane < 16`. -/
theorem bvCtz_mask16_spec {m : BitVec 64} (hm0 : m ≠ 0#64) (hm16 : m.toNat < 2 ^ 16) :
    let lane := bvCtz (m.truncate 32)
    lane < 16 ∧ m.getLsbD lane = true ∧ ∀ j < lane, m.getLsbD j = false := by
  have hge16 : ∀ k, 16 ≤ k → m.getLsbD k = false := by
    intro k hk
    by_cases hk64 : k < 64
    · rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hdiv : m.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm16 hpow)
      simp [hdiv]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hex : ∃ k, 0 ≤ k ∧ k < 32 ∧ (m.truncate 32).getLsbD k = true :=
    Classical.byContradiction fun hno => by
      apply hm0; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_zero]
      by_cases hk16 : k < 16
      · have hk32 : k < 32 := by omega
        have hfalse : (m.truncate 32).getLsbD k = false := by
          cases h : (m.truncate 32).getLsbD k
          · rfl
          · exfalso; exact hno ⟨k, Nat.zero_le _, hk32, h⟩
        simpa [BitVec.getLsbD_setWidth, hk32] using hfalse
      · exact hge16 k (by omega)
  have hspec := bvCtz_go_spec (m.truncate 32) 32 0 rfl hex
  have hm_lane : m.getLsbD (bvCtz (m.truncate 32)) = true := by
    have := hspec.2.2.1
    simpa [bvCtz, BitVec.getLsbD_setWidth, hspec.2.1] using this
  have hlt16 : bvCtz (m.truncate 32) < 16 :=
    Classical.byContradiction fun hge => by
      rw [hge16 _ (by omega)] at hm_lane
      contradiction
  refine ⟨hlt16, hm_lane, fun j hj => ?_⟩
  have := hspec.2.2.2 j (Nat.zero_le _) hj
  simpa [bvCtz, BitVec.getLsbD_setWidth, show j < 32 by omega] using this

/-- Clearing the lowest set bit (`blsr`: `(m - 1) &&& m` in 16 bits, zero-extended to 64 bits)
    strictly decreases `m.toNat`, keeps `m'.toNat < 2^16`, clears bit `lane = bvCtz (m.truncate 32)`,
    and preserves every other bit. -/
theorem blsr_mask16_spec {m : BitVec 64} (hm0 : m ≠ 0#64) (hm16 : m.toNat < 2 ^ 16) :
    let lane := bvCtz (m.truncate 32)
    let m' : BitVec 64 := ((((m + 0xffffffffffffffff#64).truncate 16) &&& (m.truncate 16)).zeroExtend 32).zeroExtend 64
    m'.toNat < m.toNat ∧
    m'.toNat < 2 ^ 16 ∧
    (∀ j < 16, m'.getLsbD j = if j = lane then false else m.getLsbD j) := by
  intro lane m'
  have ⟨hl16, hml, hbelow⟩ := bvCtz_mask16_spec hm0 hm16
  have hmPos : 0 < m.toNat :=
    Classical.byContradiction fun h0 => by
      apply hm0; apply BitVec.eq_of_toNat_eq; simp; omega
  have hsub1 : ((m + 0xffffffffffffffff#64).truncate 16) = BitVec.ofNat 16 (m.toNat - 1) := by
    have h16 : m.toNat < 65536 := by simpa using hm16
    have hEq1 : (m + 0xffffffffffffffff#64).truncate 16 = m.truncate 16 - 1#16 := by bv_omega
    rw [hEq1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_setWidth]; omega)]
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (by omega : m.toNat - 1 < 65536)]
  have hm16eq : m.truncate 16 = BitVec.ofNat 16 m.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  have hpowl : 2 ^ lane ∣ m.toNat := by
    have hmod : ∀ k, k ≤ lane → m.toNat % 2 ^ k = 0 := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.mod_one]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hb := hbelow k (by omega)
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq] at hb
        have hdiv2 : (m.toNat / 2 ^ k) % 2 = 0 := by
          have : (m.toNat / 2 ^ k) % 2 ≠ 1 := by intro heq; simp [heq] at hb
          omega
        have hmul : m.toNat = 2 ^ k * (m.toNat / 2 ^ k) := by
          have := Nat.div_add_mod m.toNat (2 ^ k); omega
        have hq : m.toNat / 2 ^ k = 2 * ((m.toNat / 2 ^ k) / 2) := by omega
        have hfact : m.toNat = ((m.toNat / 2 ^ k) / 2) * (2 ^ (k + 1)) := by
          have hcomm : ∀ a b c : Nat, a * (b * c) = c * (a * b) := fun a b c => by
            rw [← Nat.mul_assoc, Nat.mul_comm]
          calc m.toNat
              = 2 ^ k * (m.toNat / 2 ^ k) := hmul
            _ = 2 ^ k * (2 * ((m.toNat / 2 ^ k) / 2)) := congrArg (2 ^ k * ·) hq
            _ = ((m.toNat / 2 ^ k) / 2) * (2 ^ k * 2) := hcomm _ _ _
            _ = ((m.toNat / 2 ^ k) / 2) * 2 ^ (k + 1) := by rw [Nat.pow_succ]
        rw [hfact]
        exact Nat.mul_mod_left _ _
    exact Nat.dvd_of_mod_eq_zero (hmod lane (Nat.le_refl _))
  have hodd : (m.toNat / 2 ^ lane) % 2 = 1 := by
    have hb := hml
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
  have hm_eq : m.toNat = (2 * ((m.toNat / 2 ^ lane) / 2) + 1) * 2 ^ lane := by
    rcases hpowl with ⟨q, hq⟩
    have hqeq : m.toNat / 2 ^ lane = q := by
      rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [hqeq] at hodd
    have hq2 : q = 2 * (q / 2) + 1 := by omega
    calc m.toNat = 2 ^ lane * q := hq
      _ = q * 2 ^ lane := Nat.mul_comm _ _
      _ = (2 * (q / 2) + 1) * 2 ^ lane := congrArg (· * 2 ^ lane) hq2
      _ = (2 * ((m.toNat / 2 ^ lane) / 2) + 1) * 2 ^ lane := by rw [hqeq]
  have hm1_bit : ∀ j < 16, (BitVec.ofNat 16 (m.toNat - 1)).getLsbD j =
      if j < lane then true else if j = lane then false else m.getLsbD j := by
    intro j hj
    rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hsub : m.toNat - 1 = 2 * ((m.toNat / 2 ^ lane) / 2) * 2 ^ lane + (2 ^ lane - 1) := by
      have hpos : 1 ≤ 2 ^ lane := Nat.one_le_pow _ _ (by omega)
      have := hm_eq
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    by_cases hlt : j < lane
    · simp only [hlt, ↓reduceIte]
      have hsplit : 2 ^ lane = 2 ^ j * 2 ^ (lane - j) := by
        rw [← Nat.pow_add, show j + (lane - j) = lane by omega]
      have heven : 2 ∣ 2 ^ (lane - j) := by
        rw [show lane - j = 1 + (lane - j - 1) by omega, Nat.pow_add]
        exact ⟨2 ^ (lane - j - 1), by simp⟩
      rcases heven with ⟨r, hr⟩
      have hposj : 0 < 2 ^ j := Nat.pow_pos (by omega)
      have hrpos : 1 ≤ r :=
        Classical.byContradiction fun hr0 => by
          have : r = 0 := by omega
          rw [this, Nat.mul_zero] at hr
          have := Nat.pow_pos (n := lane - j) (a := 2) (by omega)
          omega
      have hsub1' : 2 ^ lane - 1 = (2 * r - 1) * 2 ^ j + (2 ^ j - 1) := by
        have h1 : 2 ^ lane = 2 * r * 2 ^ j := by rw [hsplit, hr, Nat.mul_comm]
        have h2 : (2 * r - 1) * 2 ^ j + 2 ^ j = 2 * r * 2 ^ j := by
          rw [Nat.sub_mul, Nat.one_mul]
          have hle1 : 2 ^ j ≤ 2 * r * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
      have hnum : m.toNat - 1 = 2 ^ j * (2 * ((m.toNat / 2 ^ lane) / 2) * (2 * r) + (2 * r - 1)) + (2 ^ j - 1) := by
        have h1 : 2 ^ lane = (2 * r) * 2 ^ j := by rw [hsplit, hr, Nat.mul_comm]
        rw [hsub, hsub1']
        generalize (m.toNat / 2 ^ lane) / 2 = q
        rw [h1, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ j)]
      rw [hnum, Nat.mul_add_div hposj, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.add_zero]
      have hodd' : (2 * ((m.toNat / 2 ^ lane) / 2) * (2 * r) + (2 * r - 1)) % 2 = 1 := by
        generalize (m.toNat / 2 ^ lane) / 2 = q
        rw [Nat.mul_assoc 2 q (2 * r)]; omega
      simp [hodd']
    · by_cases heq : j = lane
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hposl : 0 < 2 ^ lane := Nat.pow_pos (by omega)
        have hsub' : m.toNat - 1 = 2 ^ lane * (2 * ((m.toNat / 2 ^ lane) / 2)) + (2 ^ lane - 1) := by
          rw [hsub, Nat.mul_comm _ (2 ^ lane)]
        rw [hsub', Nat.mul_add_div hposl, Nat.div_eq_of_lt (by omega : 2 ^ lane - 1 < 2 ^ lane), Nat.add_zero]
        have : (2 * (m.toNat / 2 ^ lane / 2)) % 2 = 0 := by omega
        simp [this]
      · simp only [hlt, heq, ↓reduceIte]
        have hposj : 0 < 2 ^ j := Nat.pow_pos (by omega)
        have hremPos : 0 < m.toNat % 2 ^ j :=
          Classical.byContradiction fun hrem0 => by
            have hdvdj : 2 ^ j ∣ m.toNat := Nat.dvd_of_mod_eq_zero (by omega)
            rcases hdvdj with ⟨q, hq⟩
            have hpowj : 2 ^ j = 2 ^ lane * (2 * 2 ^ (j - lane - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add, show lane + (j - lane - 1 + 1) = j by omega]
            have hdivl : m.toNat / 2 ^ lane = 2 * (2 ^ (j - lane - 1) * q) := by
              rw [hq, hpowj, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega)),
                  Nat.mul_assoc]
            rw [hdivl] at hodd
            omega
        have hsplitM : m.toNat - 1 = 2 ^ j * (m.toNat / 2 ^ j) + (m.toNat % 2 ^ j - 1) := by
          have := Nat.div_add_mod m.toNat (2 ^ j)
          omega
        have hremLt : m.toNat % 2 ^ j - 1 < 2 ^ j := by
          have := Nat.mod_lt m.toNat hposj; omega
        have hdivEq : (m.toNat - 1) / 2 ^ j = m.toNat / 2 ^ j := by
          rw [hsplitM, Nat.mul_add_div hposj, Nat.div_eq_of_lt hremLt, Nat.add_zero]
        rw [hdivEq, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
  have hbits : ∀ j < 16, m'.getLsbD j = if j = lane then false else m.getLsbD j := by
    intro j hj
    dsimp only [m']
    rw [hsub1, hm16eq]
    simp only [BitVec.getLsbD_setWidth, show j < 64 by omega, show j < 32 by omega, hj,
      decide_true, Bool.true_and, BitVec.getLsbD_and, hm1_bit j hj, BitVec.getLsbD_ofNat]
    have hmb : Nat.testBit m.toNat j = m.getLsbD j := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    rw [hmb]
    by_cases hlt : j < lane
    · simp [hlt, show j ≠ lane by omega]
    · by_cases heq : j = lane
      · simp [heq]
      · simp [hlt, heq]
  have h16_lt_32 : 2 ^ 16 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h16_lt_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hm'16 : m'.toNat < 2 ^ 16 := by
    dsimp only [m']
    simp only [BitVec.toNat_setWidth]
    have hlt := ((m + 0xffffffffffffffff#64).truncate 16 &&& m.truncate 16).isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt h16_lt_32),
        Nat.mod_eq_of_lt (Nat.lt_trans hlt h16_lt_64)]
    exact hlt
  have hltM : m'.toNat < m.toNat := by
    dsimp only [m']
    rw [hsub1, hm16eq]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show m.toNat - 1 < 2 ^ 16 by omega),
        Nat.mod_eq_of_lt (show m.toNat < 2 ^ 16 by omega)]
    have hle : ((m.toNat - 1) &&& m.toNat) ≤ m.toNat - 1 := Nat.and_le_left
    have hlt16 : ((m.toNat - 1) &&& m.toNat) < 2 ^ 16 := by omega
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt16 h16_lt_32),
        Nat.mod_eq_of_lt (Nat.lt_trans hlt16 h16_lt_64)]
    omega
  exact ⟨hltM, hm'16, hbits⟩

/-! ## 6. `TableBucketsOwn` Focus & `mirrorCtrlBytes16` Slice / Mirror Update -/

private theorem tableBucketsPrefixOwn_set_ge (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    (idx : Nat) (e' : Pure.BucketEntry) :
    ∀ n : Nat, n ≤ idx →
      TableBucketsPrefixOwn ctrl (entries.set idx e') n = TableBucketsPrefixOwn ctrl entries n
  | 0, _ => rfl
  | n + 1, hle => by
    simp only [TableBucketsPrefixOwn, tableBucketsPrefixOwn_set_ge ctrl entries idx e' n (by omega)]
    rw [List.getElem?_set_ne (by omega)]

theorem tableBucketsPrefixOwn_focus (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    ∀ (n idx : Nat) (hn : idx < n) (hle : n ≤ entries.length),
      TableBucketsPrefixOwn ctrl entries n ⊢
        BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'(by omega)) ∗
        (∀ₛ e' : Pure.BucketEntry,
          BucketSlotOwn (bucketSlotAddr ctrl idx) e' -∗
            TableBucketsPrefixOwn ctrl (entries.set idx e') n)
  | 0, _, hlt, _ => by omega
  | n + 1, idx, hlt, hle => by
    by_cases heq : idx = n
    · subst heq
      simp only [TableBucketsPrefixOwn, List.getElem?_eq_getElem (by omega : idx < entries.length),
        Option.getD_some]
      conv => lhs; rw [X86.sepConj_comm]
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepForall_intro fun e' => X86.sepImp_intro ?_
      rw [tableBucketsPrefixOwn_set_ge ctrl entries idx e' idx (Nat.le_refl _),
          List.getElem?_set_self (by omega), Option.getD_some]
      exact X86.Entails.rfl
    · simp only [TableBucketsPrefixOwn]
      have ih := tableBucketsPrefixOwn_focus ctrl entries n idx (by omega) (by omega)
      refine X86.Entails.trans (X86.sepConj_mono_left _ ih) ?_
      conv => lhs; rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      refine X86.sepForall_intro fun e' => X86.sepImp_intro ?_
      rw [List.getElem?_set_ne (by omega)]
      have hPerm :
          ((∀ₛ e'' : Pure.BucketEntry,
              BucketSlotOwn (bucketSlotAddr ctrl idx) e'' -∗
                TableBucketsPrefixOwn ctrl (entries.set idx e'') n) ∗
            BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)) ∗
          BucketSlotOwn (bucketSlotAddr ctrl idx) e' ⊢
          ((∀ₛ e'' : Pure.BucketEntry,
              BucketSlotOwn (bucketSlotAddr ctrl idx) e'' -∗
                TableBucketsPrefixOwn ctrl (entries.set idx e'') n) ∗
            BucketSlotOwn (bucketSlotAddr ctrl idx) e') ∗
          BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) := by sep_perm
      refine X86.Entails.trans hPerm (X86.sepConj_mono_left _ ?_)
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepForall_elim _ e')) ?_
      exact X86.sepImp_elim X86.Entails.rfl

theorem tableBucketsOwn_focus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries ⊢
      BucketSlotOwn (bucketSlotAddr ctrl idx) entries[idx] ∗
      (∀ₛ e' : Pure.BucketEntry,
        BucketSlotOwn (bucketSlotAddr ctrl idx) e' -∗
          TableBucketsOwn ctrl (entries.set idx e')) := by
  unfold TableBucketsOwn
  simpa [List.length_set] using tableBucketsPrefixOwn_focus ctrl entries entries.length idx hidx (Nat.le_refl _)

theorem tableBucketsOwn_focus_ro (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries ⊢
      BucketSlotOwn (bucketSlotAddr ctrl idx) entries[idx] ∗
      (BucketSlotOwn (bucketSlotAddr ctrl idx) entries[idx] -∗ TableBucketsOwn ctrl entries) := by
  refine X86.Entails.trans (tableBucketsOwn_focus ctrl entries hidx) (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans (X86.sepForall_elim _ entries[idx]) ?_
  rw [List.set_getElem_self]
  exact X86.Entails.rfl

/-- Slicing 16 bytes at `pos < entries.length` from `mirrorCtrlBytes16` gives bytes
    `groupLaneByte16 entries pos lane`. -/
theorem mirrorCtrlBytes16_slice16_getElem {entries : List Pure.BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ entries.length = 8 ∨ 16 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 16) :
    let mbs := mirrorCtrlBytes16 entries.length (entries.map Pure.BucketEntry.ctrlByte)
    ((mbs.drop pos).take 16)[lane]'(by
      simp only [mbs, List.length_take, List.length_drop,
        mirrorCtrlBytes16_length (List.length_map _) hb]; omega) =
      groupLaneByte16 entries pos lane := by
  simp only [List.getElem_take, List.getElem_drop]
  exact mirrorCtrlBytes16_getElem_groupLaneByte16 hb hpos hlane

/-- Updating primary byte `idx` and mirror byte `mirrorWriteOffset16 buckets idx` updates
    `mirrorCtrlBytes16` consistently with `entries.set idx e'`. -/
theorem mirrorCtrlBytes16_set_ctrl {entries : List Pure.BucketEntry} {idx : Nat}
    {e' : Pure.BucketEntry}
    (hb : entries.length = 4 ∨ entries.length = 8 ∨ 16 ≤ entries.length)
    (hidx : idx < entries.length) :
    let mbs := mirrorCtrlBytes16 entries.length (entries.map Pure.BucketEntry.ctrlByte)
    let mOff := mirrorWriteOffset16 entries.length idx
    (mbs.set idx e'.ctrlByte).set mOff e'.ctrlByte =
      mirrorCtrlBytes16 entries.length ((entries.set idx e').map Pure.BucketEntry.ctrlByte) := by
  intro mbs mOff
  have hlen1 : mbs.length = entries.length + 16 := mirrorCtrlBytes16_length (List.length_map _) hb
  have hlen2 : (mirrorCtrlBytes16 entries.length ((entries.set idx e').map Pure.BucketEntry.ctrlByte)).length =
      entries.length + 16 :=
    mirrorCtrlBytes16_length (by simp) hb
  apply List.ext_getElem (by rw [List.length_set, List.length_set, hlen1, hlen2])
  intro j h1 h2
  have hj : j < entries.length + 16 := by simpa [hlen1] using h1
  have hmOff_def : mOff = (idx + entries.length - 16 % entries.length) % entries.length + 16 := rfl
  rcases hb with hb4 | hb8 | hb16
  · have hmOff : mOff = idx + 16 := by
      rw [hmOff_def, hb4]; simp only [show 16 % 4 = 0 by decide, Nat.sub_zero]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hjm : j = mOff
    · subst hjm
      rw [List.getElem_set_self (by simp [hlen1]; omega)]
      dsimp only [mirrorCtrlBytes16]
      simp only [hb4, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hb4, hmOff])]
      simp only [List.length_append, List.length_map, List.length_set, List.length_replicate,
        hb4, hmOff, show idx + 16 - (4 + 12) = idx by omega, List.getElem_map, List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem_set_self (by simp [hlen1]; omega)]
        dsimp only [mirrorCtrlBytes16]
        simp only [hb4, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hb4]; omega),
            List.getElem_append_left (by simp [hb4]; omega),
            List.getElem_map, List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        dsimp only [mbs, mirrorCtrlBytes16]
        simp only [hb4, ↓reduceIte]
        by_cases hj4 : j < 4
        · rw [List.getElem_append_left (by simp [hb4]; omega),
              List.getElem_append_left (by simp [hb4]; omega),
              List.getElem_append_left (by simp [hb4]; omega),
              List.getElem_append_left (by simp [hb4]; omega),
              List.getElem_map, List.getElem_map]
          have hne : idx ≠ j := by omega
          exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp [hb4]; omega)).symm
        · by_cases hj16 : j < 16
          · rw [List.getElem_append_left (by simp [hb4]; omega),
                List.getElem_append_right (by simp [hb4]; omega),
                List.getElem_append_left (by simp [hb4]; omega),
                List.getElem_append_right (by simp [hb4]; omega)]
            simp
          · rw [List.getElem_append_right (by simp [hb4]; omega),
                List.getElem_append_right (by simp [hb4]; omega)]
            simp only [List.length_append, List.length_map, List.length_set, List.length_replicate,
              hb4, List.getElem_map]
            have hne : idx ≠ j - (4 + 12) := by omega
            exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp [hb4]; omega)).symm
  · have hmOff : mOff = idx + 16 := by
      rw [hmOff_def, hb8]; simp only [show 16 % 8 = 0 by decide, Nat.sub_zero]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hjm : j = mOff
    · subst hjm
      rw [List.getElem_set_self (by simp [hlen1]; omega)]
      dsimp only [mirrorCtrlBytes16]
      simp only [hb8, show (8 : Nat) ≠ 4 by decide, ↓reduceIte]
      rw [List.getElem_append_right (by simp [hb8, hmOff])]
      simp only [List.length_append, List.length_map, List.length_set, List.length_replicate,
        hb8, hmOff, show idx + 16 - (8 + 8) = idx by omega, List.getElem_map, List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem_set_self (by simp [hlen1]; omega)]
        dsimp only [mirrorCtrlBytes16]
        simp only [hb8, show (8 : Nat) ≠ 4 by decide, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hb8]; omega),
            List.getElem_append_left (by simp [hb8]; omega),
            List.getElem_map, List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        dsimp only [mbs, mirrorCtrlBytes16]
        simp only [hb8, show (8 : Nat) ≠ 4 by decide, ↓reduceIte]
        by_cases hj8 : j < 8
        · rw [List.getElem_append_left (by simp [hb8]; omega),
              List.getElem_append_left (by simp [hb8]; omega),
              List.getElem_append_left (by simp [hb8]; omega),
              List.getElem_append_left (by simp [hb8]; omega),
              List.getElem_map, List.getElem_map]
          have hne : idx ≠ j := by omega
          exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp [hb8]; omega)).symm
        · by_cases hj16 : j < 16
          · rw [List.getElem_append_left (by simp [hb8]; omega),
                List.getElem_append_right (by simp [hb8]; omega),
                List.getElem_append_left (by simp [hb8]; omega),
                List.getElem_append_right (by simp [hb8]; omega)]
            simp
          · rw [List.getElem_append_right (by simp [hb8]; omega),
                List.getElem_append_right (by simp [hb8]; omega)]
            simp only [List.length_append, List.length_map, List.length_set, List.length_replicate,
              hb8, List.getElem_map]
            have hne : idx ≠ j - (8 + 8) := by omega
            exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp [hb8]; omega)).symm
  · have hne4 : entries.length ≠ 4 := by omega
    have hne8 : entries.length ≠ 8 := by omega
    have hmOff : mOff = if idx < 16 then entries.length + idx else idx := by
      rw [hmOff_def]
      by_cases h16' : entries.length = 16
      · rw [h16']; simp only [show 16 % 16 = 0 by decide, Nat.sub_zero]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
        omega
      · have hgt16 : 16 < entries.length := by omega
        rw [Nat.mod_eq_of_lt hgt16]
        by_cases hi16 : idx < 16
        · rw [ite_eq_left hi16, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [ite_eq_right hi16]
          have hsub : idx + entries.length - 16 = (idx - 16) + entries.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    by_cases hjm : j = mOff
    · subst hjm
      rw [List.getElem_set_self (by simp [hlen1]; rw [hmOff]; split <;> omega)]
      dsimp only [mirrorCtrlBytes16]
      simp only [hne4, hne8, ↓reduceIte]
      by_cases hi16 : idx < 16
      · have hEq : mOff = entries.length + idx := by rw [hmOff, ite_eq_left hi16]
        rw [List.getElem_append_right (by simp [hEq])]
        simp only [List.length_map, List.length_set, hEq,
          show entries.length + idx - entries.length = idx by omega,
          List.getElem_take, List.getElem_map, List.getElem_set_self]
      · have hEq : mOff = idx := by rw [hmOff, ite_eq_right hi16]
        rw [List.getElem_append_left (by simp [hEq]; omega)]
        simp only [hEq, List.getElem_map, List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem_set_self (by simp [hlen1]; omega)]
        dsimp only [mirrorCtrlBytes16]
        simp only [hne4, hne8, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        dsimp only [mbs, mirrorCtrlBytes16]
        simp only [hne4, hne8, ↓reduceIte]
        by_cases hjb : j < entries.length
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_map, List.getElem_map]
          have hne : idx ≠ j := by omega
          exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp; omega)).symm
        · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_set, List.getElem_take, List.getElem_map]
          have hne : idx ≠ j - entries.length := by
            intro h; apply hjm; rw [hmOff]
            have hi16 : idx < 16 := by omega
            rw [ite_eq_left hi16]; omega
          exact congrArg Pure.BucketEntry.ctrlByte (List.getElem_set_ne hne (hj := by simp; omega)).symm

end CaseStudies.Hashbrown.X86
