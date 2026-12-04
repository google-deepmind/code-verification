/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import GeneratedLean.VDec.ScalarAsRadix16Decomp
import ProofLib.VDec.Extract.StateBridge

/-!
# Verification of `Scalar::as_radix_16` & `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` (`ScalarRecode`)

Proves `0-sorry` pure mathematical properties and `AbiCallOk` contracts for scalar recoding and
bit-iteration in `curve25519-dalek` (`LibsignalBinary`):
1. `Scalar::as_radix_16` (`scalar_as_radix_16_atom_ok`, `scalar_as_radix_16_sym_ok`) and
   `scalarAsRadix16_props` (64 signed radix-16 digits in `[-8, 8]` evaluating to `leBytesToNat bs`).
2. `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth`
   (`scalar_bits_le_rev_nth_atom_ok`, `scalar_bits_le_rev_nth_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs AbiSpec AbiCallOk Reaches regsOwn StackBelow ptsTo ptsToUninit ptsToU64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (leBytesToNat)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons leBytesToNat_nil)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
)

/-! ## 1. Pure Signed Radix-16 Recoding (`scalarAsRadix16` & `radix16Eval`) -/

/-- Evaluate a little-endian list of signed 8-bit digits in base 16. -/
@[expose] def radix16Eval : List (BitVec 8) → Int
  | [] => 0
  | d :: ds => d.toInt + 16 * radix16Eval ds

/-- Extract low and high 4-bit unsigned nibbles from each byte. -/
@[expose] def bytesToNibbles : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | b :: bs => (b &&& 0x0f#8) :: (b >>> 4) :: bytesToNibbles bs

/-- Recentered digit `cur - ((cur + 8) & 0xf0)` stored by `Scalar::as_radix_16`. -/
@[expose] def recenterStepOut (cur : BitVec 8) : BitVec 8 := cur - ((cur + 8#8) &&& 0xf0#8)

/-- Recentering carry `(cur + 8) >> 4` propagated to the next radix-16 digit. -/
@[expose] def recenterStepCarry (cur : BitVec 8) : BitVec 8 := (cur + 8#8) >>> 4

/-- Sequential carry-propagation pass across the remaining radix-16 nibbles. -/
@[expose] def recenterLoop (cur : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | [] => [cur]
  | nxt :: rest => recenterStepOut cur :: recenterLoop (nxt + recenterStepCarry cur) rest

/-- Pure model of `curve25519_dalek::scalar::Scalar::as_radix_16` on 32-byte little-endian input. -/
@[expose] def scalarAsRadix16 (bs : List (BitVec 8)) : List (BitVec 8) :=
  match bytesToNibbles (bs.take 32) with
  | [] => List.replicate 64 0#8
  | d0 :: rest => recenterLoop d0 rest

private theorem list_len32_expand {α : Type _} {l : List α} (h : l.length = 32) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
           x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
    _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23,
    _ | ⟨x24, _ | ⟨x25, _ | ⟨x26, _ | ⟨x27, _ | ⟨x28, _ | ⟨x29, _ | ⟨x30, _ | ⟨x31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, rfl⟩

private theorem bv8_forall_256 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ (hi : Fin 16) (lo : Fin 16), P (BitVec.ofNat 8 (hi.val * 16 + lo.val))) (b : BitVec 8) : P b := by
  have hb : b.toNat < 256 := b.isLt
  have heq : BitVec.ofNat 8 ((b.toNat / 16) * 16 + (b.toNat % 16)) = b := by
    rw [show (b.toNat / 16) * 16 + (b.toNat % 16) = b.toNat by omega]; simp
  rw [← heq]; exact h ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

private theorem bv8_cases_le16 (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ k : Fin 17, P (BitVec.ofNat 8 k.val)) {cur : BitVec 8} (hcur : cur.toNat ≤ 16) : P cur := by
  have heq : BitVec.ofNat 8 cur.toNat = cur := by simp
  rw [← heq]; exact h ⟨cur.toNat, by omega⟩

private theorem bv8_cases_le16_lt16 (P : BitVec 8 → BitVec 8 → Prop) [∀ a b, Decidable (P a b)]
    (h : ∀ (k : Fin 17) (j : Fin 16), P (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 j.val))
    {cur nxt : BitVec 8} (hcur : cur.toNat ≤ 16) (hnxt : nxt.toNat < 16) : P cur nxt := by
  have hc : BitVec.ofNat 8 cur.toNat = cur := by simp
  have hn : BitVec.ofNat 8 nxt.toNat = nxt := by simp
  rw [← hc, ← hn]; exact h ⟨cur.toNat, by omega⟩ ⟨nxt.toNat, hnxt⟩

private theorem toInt_eq_toNat_of_lt128 (x : BitVec 8) (h : x.toNat < 128) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; have h2 : 2 * x.toNat < 256 := by omega
  simp [h2]

private theorem nibble_lo_toNat (b : BitVec 8) : (b &&& 0x0f#8).toNat = b.toNat % 16 :=
  bv8_forall_256 (fun b => (b &&& 0x0f#8).toNat = b.toNat % 16) (by decide) b

private theorem nibble_hi_toNat (b : BitVec 8) : (b >>> 4).toNat = b.toNat / 16 :=
  bv8_forall_256 (fun b => (b >>> 4).toNat = b.toNat / 16) (by decide) b

private theorem bytesToNibbles_lt16 {bs : List (BitVec 8)} : ∀ x ∈ bytesToNibbles bs, x.toNat < 16 := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx; have hb : b.toNat < 256 := b.isLt
    simp only [bytesToNibbles, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · rw [nibble_lo_toNat]; omega
    · rw [nibble_hi_toNat]; omega
    · exact ih x hmem

private theorem radix16Eval_bytesToNibbles (bs : List (BitVec 8)) :
    radix16Eval (bytesToNibbles bs) = (leBytesToNat bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.isLt
    have hlo : (b &&& 0x0f#8).toNat < 128 := by rw [nibble_lo_toNat]; omega
    have hhi : (b >>> 4).toNat < 128 := by rw [nibble_hi_toNat]; omega
    simp only [bytesToNibbles, radix16Eval, ih, leBytesToNat_cons,
      toInt_eq_toNat_of_lt128 (b &&& 0x0f#8) hlo, toInt_eq_toNat_of_lt128 (b >>> 4) hhi,
      nibble_lo_toNat, nibble_hi_toNat]; omega

private theorem recenterStep_props {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    (recenterStepCarry cur).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut cur).toInt ∧
    (recenterStepOut cur).toInt ≤ 7 ∧
    (recenterStepOut cur).toInt + 16 * ((recenterStepCarry cur).toNat : Int) = (cur.toNat : Int) :=
  bv8_cases_le16
    (fun c => (recenterStepCarry c).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut c).toInt ∧
      (recenterStepOut c).toInt ≤ 7 ∧
      (recenterStepOut c).toInt + 16 * ((recenterStepCarry c).toNat : Int) = (c.toNat : Int))
    (by decide) hcur

private theorem recenterLoop_length (cur : BitVec 8) (rest : List (BitVec 8)) :
    (recenterLoop cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with | nil => rfl | cons _ _ ih => simp [recenterLoop, ih]

private theorem recenterLoop_eval {cur : BitVec 8} {rest : List (BitVec 8)}
    (hcur : cur.toNat ≤ 16) (hrest : ∀ x ∈ rest, x.toNat < 16) :
    radix16Eval (recenterLoop cur rest) = (cur.toNat : Int) + 16 * radix16Eval rest := by
  induction rest generalizing cur with
  | nil => simp [recenterLoop, radix16Eval, toInt_eq_toNat_of_lt128 cur (by omega)]
  | cons nxt rs ih =>
    have hnxt : nxt.toNat < 16 := hrest nxt (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.toNat < 16 := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    obtain ⟨hc_le, _, _, heval_step⟩ := recenterStep_props hcur
    have hnext_nat : (nxt + recenterStepCarry cur).toNat = nxt.toNat + (recenterStepCarry cur).toNat := by
      rw [BitVec.toNat_add]; omega
    have hnext_le : (nxt + recenterStepCarry cur).toNat ≤ 16 := by omega
    simp only [recenterLoop, radix16Eval, ih hnext_le hrs, hnext_nat,
      toInt_eq_toNat_of_lt128 nxt (by omega)]; omega

private theorem recenterLoop_bounds {cur : BitVec 8} {init : List (BitVec 8)} {last : BitVec 8}
    (hcur : cur.toNat ≤ 16) (hinit : ∀ x ∈ init, x.toNat < 16) (hlast : last.toNat < 8) :
    ∀ d ∈ recenterLoop cur (init ++ [last]), -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
  induction init generalizing cur with
  | nil =>
    obtain ⟨hc_le, hlo, hhi, _⟩ := recenterStep_props hcur
    have hfin_nat : (last + recenterStepCarry cur).toNat = last.toNat + (recenterStepCarry cur).toNat := by
      rw [BitVec.toNat_add]; omega
    intro d hd; simp only [List.nil_append, recenterLoop, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨hlo, by omega⟩
    · rw [toInt_eq_toNat_of_lt128 (last + recenterStepCarry cur) (by omega)]; omega
  | cons nxt rs ih =>
    have hnxt : nxt.toNat < 16 := hinit nxt (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.toNat < 16 := fun x hx => hinit x (List.mem_cons_of_mem _ hx)
    obtain ⟨hc_le, hlo, hhi, _⟩ := recenterStep_props hcur
    have hnext_le : (nxt + recenterStepCarry cur).toNat ≤ 16 := by rw [BitVec.toNat_add]; omega
    intro d hd; simp only [List.cons_append, recenterLoop, List.mem_cons] at hd
    rcases hd with rfl | hmem
    · exact ⟨hlo, by omega⟩
    · exact ih hnext_le hrs d hmem

/-- When `bs.length = 32` and `leBytesToNat bs < 2 ^ 255`, the top byte is `< 128`. -/
theorem byte31_lt_128_of_leBytesToNat_lt_two_pow_255 {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hlt : leBytesToNat bs < 2 ^ 255) :
    (bs.getD 31 0#8).toNat < 128 := by
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  change b31.toNat < 128; simp only [leBytesToNat_cons, leBytesToNat_nil] at hlt; omega

/-- Main correctness theorem for `scalarAsRadix16`: produces 64 signed digits in `[-8, 8]`
    whose base-16 evaluation equals `leBytesToNat bs`. -/
theorem scalarAsRadix16_props {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hb31 : (bs.getD 31 0#8).toNat < 128) :
    (scalarAsRadix16 bs).length = 64 ∧
    (∀ i < 64, -8 ≤ ((scalarAsRadix16 bs).getD i 0#8).toInt ∧
      ((scalarAsRadix16 bs).getD i 0#8).toInt ≤ 8) ∧
    radix16Eval (scalarAsRadix16 bs) = (leBytesToNat bs : Int) := by
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  have hb31' : b31.toNat < 128 := by simpa [List.getD] using hb31
  let bsFull : List (BitVec 8) :=
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  let d0 : BitVec 8 := b0 &&& 0x0f#8
  let init : List (BitVec 8) :=
    (b0 >>> 4) :: bytesToNibbles
      [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31 &&& 0x0f#8]
  let last : BitVec 8 := b31 >>> 4
  have hsr : scalarAsRadix16 bsFull = recenterLoop d0 (init ++ [last]) := rfl
  have hd0_le : d0.toNat ≤ 16 := by change (b0 &&& 0x0f#8).toNat ≤ 16; rw [nibble_lo_toNat]; have := b0.isLt; omega
  have hrest_lt : ∀ x ∈ init ++ [last], x.toNat < 16 := by
    have hnib : d0 :: (init ++ [last]) = bytesToNibbles bsFull := rfl
    exact fun x hx => bytesToNibbles_lt16 x (by rw [← hnib]; exact List.mem_cons_of_mem _ hx)
  have hinit_lt : ∀ x ∈ init, x.toNat < 16 := fun x hx => hrest_lt x (List.mem_append_left _ hx)
  have hlast_lt : last.toNat < 8 := by change (b31 >>> 4).toNat < 8; rw [nibble_hi_toNat]; omega
  have hlen_out : (scalarAsRadix16 bsFull).length = 64 := by rw [hsr, recenterLoop_length]; rfl
  have heval_out : radix16Eval (scalarAsRadix16 bsFull) = (leBytesToNat bsFull : Int) := by
    have hnib : bytesToNibbles bsFull = d0 :: (init ++ [last]) := rfl
    rw [hsr, recenterLoop_eval hd0_le hrest_lt, ← radix16Eval_bytesToNibbles bsFull, hnib,
      radix16Eval, toInt_eq_toNat_of_lt128 d0 (by omega)]
  have hall : ∀ d ∈ scalarAsRadix16 bsFull, -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
    rw [hsr]; exact recenterLoop_bounds hd0_le hinit_lt hlast_lt
  refine ⟨hlen_out, fun i hi => ?_, heval_out⟩
  have hgetD : (scalarAsRadix16 bsFull).getD i 0#8 = (scalarAsRadix16 bsFull)[i]'(by omega) := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : i < (scalarAsRadix16 bsFull).length)]
  change -8 ≤ ((scalarAsRadix16 bsFull).getD i 0#8).toInt ∧ ((scalarAsRadix16 bsFull).getD i 0#8).toInt ≤ 8
  rw [hgetD]; exact hall _ (List.getElem_mem _)

/-! ## 2. `Scalar::as_radix_16` Machine Contract (`scalar_as_radix_16_atom_ok`) -/

/-- AAPCS64 contract for `curve25519_dalek::scalar::Scalar::as_radix_16(out_x0, in_x1)`. -/
@[expose] def scalarAsRadix16Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs
  post := fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs

theorem scalarAsRadix16Spec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : (scalarAsRadix16Spec outPtr inPtr dqIn bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem scalarAsRadix16Spec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : (scalarAsRadix16Spec outPtr inPtr dqIn bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem writeOptSlice_single {α : Type} :
    ∀ (obs : List α) (off : Nat) (x : α), off < obs.length →
      obs.take off ++ [x] ++ obs.drop (off + 1) = obs.set off x
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | y :: ys, n + 1, x, h => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set]
    exact congrArg (y :: ·) (writeOptSlice_single ys n x (by simp at h; omega))

private theorem writeRW_byte64 (outPtr : BitVec 64) (obs : List (Option (BitVec 8)))
    (off : BitVec 64) (b : BitVec 8) (hlen : obs.length = 64) (hoff : off.toNat < 64) :
    VDec.Extract.writeRWRegions [(outPtr, obs)] (outPtr + off) [b] =
      some [(outPtr, obs.set off.toNat (some b))] := by
  simp only [VDec.Extract.writeRWRegions, VDec.Extract.writeOptSlice, bv64_add_sub_cancel_left,
    List.length_singleton, hlen, show off.toNat + 1 ≤ 64 by omega, decide_true, ↓reduceIte,
    List.map_cons, List.map_nil]
  rw [writeOptSlice_single obs off.toNat (some b) (by omega)]

private theorem writeRW_byte64_zero (outPtr : BitVec 64) (obs : List (Option (BitVec 8)))
    (b : BitVec 8) (hlen : obs.length = 64) :
    VDec.Extract.writeRWRegions [(outPtr, obs)] outPtr [b] = some [(outPtr, obs.set 0 (some b))] := by
  simpa [BitVec.add_zero] using writeRW_byte64 outPtr obs 0#64 b hlen (by decide)

private theorem readRW_byte64 (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64)
    (obs : List (Option (BitVec 8))) (off : BitVec 64) (b : BitVec 8)
    (hlen : obs.length = 64) (hoff : off.toNat < 64) (hget : obs[off.toNat]? = some (some b)) :
    VDec.Extract.readStateMem ro [(outPtr, obs)] (outPtr + off) .B8 = some [b] := by
  have hdrop : (obs.drop off.toNat).take 1 = [some b] := by
    have hlt : off.toNat < obs.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, hget]
  simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, Arm64.MemWidth.bytes,
    bv64_add_sub_cancel_left, hlen, show off.toNat + 1 ≤ 64 by omega, decide_true, ↓reduceIte,
    VDec.Extract.readOptSlice, hdrop, VDec.Extract.readOptBytes, Option.map_some]

private theorem readRW_byte64_head (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64)
    (b : BitVec 8) (rest : List (Option (BitVec 8))) (hlen : rest.length = 63) :
    VDec.Extract.readStateMem ro [(outPtr, some b :: rest)] outPtr .B8 = some [b] := by
  simpa [BitVec.add_zero] using readRW_byte64 ro outPtr (some b :: rest) 0#64 b (by simp [hlen]) (by decide) rfl

private theorem readRO_byte32 (outPtr inPtr : BitVec 64) (bs : List (BitVec 8))
    (obs : List (Option (BitVec 8))) (off : BitVec 64) (hbs : bs.length = 32) (hobs : obs.length = 64)
    (hoff : off.toNat < 32)
    (hno : ∀ o w, 0 < w → o + w ≤ 32 → ¬ ((inPtr + BitVec.ofNat 64 o - outPtr).toNat + w ≤ 64)) :
    VDec.Extract.readStateMem [(inPtr, bs)] [(outPtr, obs)] (inPtr + off) .B8 =
      some [bs[off.toNat]'(by omega)] := by
  have h0 := hno off.toNat 1 (by decide) (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h0
  have hdrop : (bs.drop off.toNat).take 1 = [bs[off.toNat]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, Arm64.MemWidth.bytes,
    hobs, h0, decide_false, Bool.false_eq_true, ↓reduceIte, VDec.Extract.readMemRegions,
    bv64_add_sub_cancel_left, hbs, show off.toNat + 1 ≤ 32 by omega, decide_true,
    Carbon.Pure.readSlice, hdrop]

private theorem readRO_byte32_zero (outPtr inPtr : BitVec 64) (bs : List (BitVec 8))
    (obs : List (Option (BitVec 8))) (hbs : bs.length = 32) (hobs : obs.length = 64)
    (hno : ∀ o w, 0 < w → o + w ≤ 32 → ¬ ((inPtr + BitVec.ofNat 64 o - outPtr).toNat + w ≤ 64)) :
    VDec.Extract.readStateMem [(inPtr, bs)] [(outPtr, obs)] inPtr .B8 = some [bs[0]'(by omega)] := by
  simpa [BitVec.add_zero] using readRO_byte32 outPtr inPtr bs obs 0#64 hbs hobs (by decide) hno

private theorem vdecNibLo (b : BitVec 8) : (b.zeroExtend 32 &&& 15#32).truncate 8 = b &&& 0x0f#8 :=
  bv8_forall_256 (fun x => (x.zeroExtend 32 &&& 15#32).truncate 8 = x &&& 0x0f#8) (by decide) b
private theorem vdecNibHi (b : BitVec 8) : (b.zeroExtend 32 >>> 4).truncate 8 = b >>> 4 :=
  bv8_forall_256 (fun x => (x.zeroExtend 32 >>> 4).truncate 8 = x >>> 4) (by decide) b
private theorem trunc8_zext32 (b : BitVec 8) : (b.zeroExtend 32).truncate 8 = b :=
  bv8_forall_256 (fun x => (x.zeroExtend 32).truncate 8 = x) (by decide) b
private theorem trunc32_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 :=
  bv8_forall_256 (fun x => (x.zeroExtend 64).truncate 32 = x.zeroExtend 32) (by decide) b
private theorem zext64_zext32 (b : BitVec 8) : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 :=
  bv8_forall_256 (fun x => (x.zeroExtend 32).zeroExtend 64 = x.zeroExtend 64) (by decide) b
private theorem trunc32_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem bind_some {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x :=
  Eq.symm (Eq.symm rfl)
private theorem headD_singleton (x : BitVec 8) : [x].headD 0#8 = x :=
  Eq.symm (Eq.symm rfl)
private theorem bv64_add_1 (p : BitVec 64) (n : Nat) :
    (p + BitVec.ofNat 64 n) + 1#64 = p + BitVec.ofNat 64 (n + 1) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
private theorem bv64_add_m1 (p : BitVec 64) (n : Nat) :
    (p + BitVec.ofNat 64 (n + 1)) + 18446744073709551615#64 = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]

private theorem vdecLoopOut_eq {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    ((cur.zeroExtend 64).truncate 32 - (((cur.zeroExtend 64).truncate 32 + 8#32) &&& 240#32)).truncate 8 =
      recenterStepOut cur :=
  bv8_cases_le16 (fun c =>
    ((c.zeroExtend 64).truncate 32 - (((c.zeroExtend 64).truncate 32 + 8#32) &&& 240#32)).truncate 8 =
      recenterStepOut c) (by decide) hcur

private theorem vdecSbfm_eq {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    ((Arm64.evalBitfield .W32 .SBFM 0#64
      (((cur.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4 =
      (recenterStepCarry cur).zeroExtend 32 :=
  bv8_cases_le16 (fun c =>
    ((Arm64.evalBitfield .W32 .SBFM 0#64
      (((c.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4 =
      (recenterStepCarry c).zeroExtend 32) (by decide) hcur

private theorem vdecLoopNext_eq {cur nxt : BitVec 8} (hcur : cur.toNat ≤ 16) (hnxt : nxt.toNat < 16) :
    (nxt.zeroExtend 32 +
      ((Arm64.evalBitfield .W32 .SBFM 0#64
        (((cur.zeroExtend 64).truncate 32 + 8#32).zeroExtend 64) 0 7).truncate 32).sshiftRight 4) =
      (nxt + recenterStepCarry cur).zeroExtend 32 := by
  rw [vdecSbfm_eq hcur]
  have hc := (recenterStep_props hcur).1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show nxt.toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show (recenterStepCarry cur).toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show nxt.toNat + (recenterStepCarry cur).toNat < 2 ^ 8 by omega),
      Nat.mod_eq_of_lt (show nxt.toNat + (recenterStepCarry cur).toNat < 2 ^ 32 by omega)]

private theorem list_set_pair_append {α : Type} (pref : List α) (a b a' b' : α) (rest : List α) :
    ((pref ++ a :: b :: rest).set pref.length a').set (pref.length + 1) b' =
      pref ++ a' :: b' :: rest := by
  induction pref with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, List.length_cons, List.set]; exact congrArg (x :: ·) ih

private theorem blk6_step_rw (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64)
    (kt : BitVec 64 → BitVec 64 → BitVec 64 → List VDec.Extract.RWRegion → Option (List VDec.Extract.RWRegion))
    (kf : List VDec.Extract.RWRegion → Option (List VDec.Extract.RWRegion))
    (pref tail : List (BitVec 8)) (prev cur nxt : BitVec 8)
    (hlen : pref.length + tail.length + 2 = 64) (hcur : cur.toNat ≤ 16) (hnxt : nxt.toNat < 16) :
    GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16Blk6Step ro kt kf
      (cur.zeroExtend 64) (outPtr + BitVec.ofNat 64 (pref.length + 1)) (BitVec.ofNat 64 (tail.length + 1))
      [VDec.Extract.RWRegion.init outPtr (pref ++ prev :: nxt :: tail)] =
    if Arm64.ConditionHolds .NE (Carbon.subPState (BitVec.ofNat 64 (tail.length + 1)) 1#64) then
      kt ((nxt + recenterStepCarry cur).zeroExtend 64) (outPtr + BitVec.ofNat 64 (pref.length + 2))
        (BitVec.ofNat 64 (tail.length + 1) - 1#64)
        [VDec.Extract.RWRegion.init outPtr ((pref ++ [recenterStepOut cur]) ++ (nxt + recenterStepCarry cur) :: tail)]
    else
      kf [VDec.Extract.RWRegion.init outPtr ((pref ++ [recenterStepOut cur]) ++ (nxt + recenterStepCarry cur) :: tail)] := by
  have hp0 : (BitVec.ofNat 64 pref.length).toNat = pref.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp1 : (BitVec.ofNat 64 (pref.length + 1)).toNat = pref.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let obs0 := (pref ++ prev :: nxt :: tail).map some
  have hmapLen : obs0.length = 64 := by simp [obs0]; omega
  have hget : obs0[(BitVec.ofNat 64 (pref.length + 1)).toNat]? = some (some nxt) := by
    rw [hp1, List.getElem?_map, List.getElem?_append_right (by omega), show pref.length + 1 - pref.length = 1 by omega]; rfl
  have hrd := readRW_byte64 ro outPtr obs0 (BitVec.ofNat 64 (pref.length + 1)) nxt hmapLen (by omega) hget
  have hwr1 := writeRW_byte64 outPtr obs0 (BitVec.ofNat 64 pref.length) (recenterStepOut cur) hmapLen (by omega)
  have hwr2 := writeRW_byte64 outPtr (obs0.set (BitVec.ofNat 64 pref.length).toNat (some (recenterStepOut cur)))
    (BitVec.ofNat 64 (pref.length + 1)) (nxt + recenterStepCarry cur)
    (by rw [List.length_set]; exact hmapLen) (by omega)
  unfold GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16Blk6Step
  dsimp (config := { zetaHave := true }) only [VDec.Extract.RWRegion.init]
  rw [hrd, bind_some, headD_singleton, vdecLoopOut_eq hcur, vdecLoopNext_eq hcur hnxt,
    trunc8_zext32, zext64_zext32, bv64_add_m1, bv64_add_1, hwr1, bind_some, hwr2, bind_some]
  have hset : (((pref ++ prev :: nxt :: tail).map some).set (BitVec.ofNat 64 pref.length).toNat (some (recenterStepOut cur))).set
      (BitVec.ofNat 64 (pref.length + 1)).toNat (some (nxt + recenterStepCarry cur)) =
      ((pref ++ [recenterStepOut cur]) ++ (nxt + recenterStepCarry cur) :: tail).map some := by
    rw [hp0, hp1]
    have hs := list_set_pair_append (pref.map some) (some prev) (some nxt)
      (some (recenterStepOut cur)) (some (nxt + recenterStepCarry cur)) (tail.map some)
    simp only [List.length_map] at hs
    simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
    exact hs
  rw [hset]

private theorem scalarAsRadix16_blk6_eval (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64) :
    ∀ (tail pref : List (BitVec 8)) (prev cur nxt : BitVec 8),
      pref.length + tail.length + 2 = 64 → cur.toNat ≤ 16 → nxt.toNat < 16 → (∀ d ∈ tail, d.toNat < 16) →
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk6 ro (tail.length + 2)
        (cur.zeroExtend 64) (outPtr + BitVec.ofNat 64 (pref.length + 1)) (BitVec.ofNat 64 (tail.length + 1))
        [VDec.Extract.RWRegion.init outPtr (pref ++ prev :: nxt :: tail)] =
        some [VDec.Extract.RWRegion.init outPtr (pref ++ recenterLoop cur (nxt :: tail))] := by
  intro tail; induction tail with
  | nil =>
    intro pref prev cur nxt hlen hcur hnxt _
    rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk6.eq_2]
    change GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16Blk6Step ro _ _ _ _ _ _ = _
    rw [blk6_step_rw ro outPtr _ _ pref [] prev cur nxt hlen hcur hnxt,
      show Arm64.ConditionHolds .NE (Carbon.subPState (BitVec.ofNat 64 (([] : List (BitVec 8)).length + 1)) 1#64) = false by
        rw [Carbon.conditionHolds_NE_subPState]; simp]
    simp [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk7, recenterLoop]
  | cons nxt2 rest ih =>
    intro pref prev cur nxt hlen hcur hnxt htail
    rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk6.eq_2]
    change GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16Blk6Step ro _ _ _ _ _ _ = _
    rw [blk6_step_rw ro outPtr _ _ pref (nxt2 :: rest) prev cur nxt hlen hcur hnxt]
    have hne : Arm64.ConditionHolds .NE (Carbon.subPState (BitVec.ofNat 64 ((nxt2 :: rest).length + 1)) 1#64) = true := by
      rw [Carbon.conditionHolds_NE_subPState, bne_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hlen ⊢; omega),
        Nat.mod_eq_of_lt (by decide)] at ht; simp at ht
    have hsub : BitVec.ofNat 64 ((nxt2 :: rest).length + 1) - 1#64 = BitVec.ofNat 64 (rest.length + 1) := by
      rw [show (nxt2 :: rest).length + 1 = (rest.length + 1) + 1 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [hne]; simp only [↓reduceIte]; rw [hsub]
    have hcur' : (nxt + recenterStepCarry cur).toNat ≤ 16 := by
      have := (recenterStep_props hcur).1; rw [BitVec.toNat_add]; omega
    simpa [List.append_assoc, recenterLoop] using
      ih (pref ++ [recenterStepOut cur]) (nxt + recenterStepCarry cur) (nxt + recenterStepCarry cur) nxt2
        (by simp at hlen ⊢; omega) hcur' (htail nxt2 (List.mem_cons_self ..))
        (fun d hd => htail d (List.mem_cons_of_mem _ hd))

private theorem scalarAsRadix16_cons (b0 : BitVec 8) (rest : List (BitVec 8)) (h : rest.length = 31) :
    scalarAsRadix16 (b0 :: rest) = recenterLoop (b0 &&& 0x0f#8) ((b0 >>> 4) :: bytesToNibbles rest) := by
  have htake : (b0 :: rest).take 32 = b0 :: rest := List.take_of_length_le (by simp [h])
  simp only [scalarAsRadix16, htake, bytesToNibbles]

set_option maxRecDepth 2048 in
private theorem scalarAsRadix16PureFuel_eval (outPtr inPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32)
    (hno : ∀ o w, 0 < w → o + w ≤ 32 → ¬ ((inPtr + BitVec.ofNat 64 o - outPtr).toNat + w ≤ 64)) :
    GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuel
      [(inPtr, bs)] 70 outPtr inPtr [VDec.Extract.RWRegion.uninit outPtr 64] =
      some [VDec.Extract.RWRegion.init outPtr (scalarAsRadix16 bs)] := by
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  let bsRest := [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  have hbs : (b0 :: bsRest).length = 32 := rfl
  unfold GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuel
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk0.eq_2]
  dsimp (config := { zetaHave := true }) only [VDec.Extract.RWRegion.uninit]
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk1.eq_2]
  dsimp (config := { zetaHave := true }) only
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk2.eq_2]
  dsimp (config := { zetaHave := true }) only
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk3.eq_2]
  dsimp (config := { zetaHave := true }) only
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk4.eq_2]
  dsimp (config := { zetaHave := true }) only
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  rw [GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk5.eq_2]
  dsimp (config := { zetaHave := true }) only
  set_option linter.unusedSimpArgs false in
  simp (config := { maxSteps := 500000 }) (discharger := first | exact hbs | exact hno | (simp only [List.length_set, List.length_replicate]) | decide) only [
    readRO_byte32_zero, readRO_byte32, writeRW_byte64_zero, writeRW_byte64, bind_some, headD_singleton]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    List.getElem_cons_zero, List.getElem_cons_succ, List.replicate, List.set,
    trunc32_zext64_8, trunc32_zext64_32, vdecNibLo, vdecNibHi, trunc8_zext32, zext64_zext32,
    show (63#32 : BitVec 32).zeroExtend 64 = 63#64 from rfl]
  rw [readRW_byte64_head _ _ _ _ rfl, bind_some, headD_singleton, scalarAsRadix16_cons b0 bsRest rfl]
  have hblk := scalarAsRadix16_blk6_eval [(inPtr, b0 :: bsRest)] outPtr (bytesToNibbles bsRest) []
    (b0 &&& 0x0f#8) (b0 &&& 0x0f#8) (b0 >>> 4) rfl
    (by rw [nibble_lo_toNat]; have := b0.isLt; omega)
    (by rw [nibble_hi_toNat]; have := b0.isLt; omega) bytesToNibbles_lt16
  simp only [List.nil_append, List.length_nil, Nat.zero_add,
    show (bytesToNibbles bsRest).length = 62 from rfl, show (62 + 2 : Nat) = 64 from rfl,
    show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 (62 + 1) = 63#64 from rfl] at hblk
  refine Eq.trans (congrArg (GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuelBlk6
    [(inPtr, b0 :: bsRest)] 64 ((b0 &&& 0x0f#8).zeroExtend 64) (outPtr + 1#64) 63#64) ?_) hblk
  rfl

theorem scalar_as_radix_16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
      (scalarAsRadix16Spec outPtr inPtr dqIn bs) := by
  by_cases hlen : bs.length = 32
  · have hst := VDec.Extract.liftFnAtom_state_void_sound (onExit := onExit) (pl := pl)
      rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16MachCFG
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16Hints
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16IR 2
      (fun rb => rb.x0 = outPtr ∧ rb.x1 = inPtr ∧
        ∀ o w, 0 < w → o + w ≤ 32 → ¬ ((inPtr + BitVec.ofNat 64 o - outPtr).toNat + w ≤ 64))
      (fun _ => [(inPtr, dqIn, bs)]) (fun _ => [VDec.Extract.RWRegion.uninit outPtr 64])
      (fun _ => [VDec.Extract.RWRegion.init outPtr (scalarAsRadix16 bs)]) (fun _ => 70)
      Carbon.Entails.rfl
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16_decompiled
      GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16_all64 rfl rfl rfl {}
      (fun rb ⟨hx0, hx1, hno⟩ => by
        rw [show VDec.Lift.readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl, hx0, hx1]
        exact GeneratedLean.VDec.ScalarAsRadix16Decomp.scalarAsRadix16PureFuel_eq_some _ _ _ _ _ _
          (scalarAsRadix16PureFuel_eval outPtr inPtr bs hlen hno))
    refine VDec.Extract.abiCallOk_of_stateVoid_spec_conseq (by dsimp only [scalarAsRadix16Spec]; decide) ?_ ?_ hst
    · intro rb; dsimp only [scalarAsRadix16Spec]
      apply Carbon.pure_sepConj_elim_left; rintro ⟨hx0, hx1, _, _, _⟩
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (VDec.Extract.ptsToUninit_to_rwBytesOwn outPtr 64)) ?_
      refine Carbon.Entails.trans (Carbon.sepAnd_intro
        (VDec.Extract.rwBytesOwn_ptsTo_noOverlap outPtr (List.replicate 64 none) inPtr dqIn bs) Carbon.Entails.rfl) ?_
      rw [Carbon.pers_and_eq_sepConj]; apply Carbon.pure_sepConj_elim_left; intro hno
      refine Carbon.pure_sepConj_intro_left ⟨hx0, hx1, fun o w hw hle => by simpa [hlen] using hno o w hw (by omega)⟩ ?_
      dsimp only [VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.uninit]; sep_perm
    · intro _ _
      dsimp only [scalarAsRadix16Spec, VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.init]
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _
        (VDec.Extract.rwBytesOwn_to_ptsTo outPtr (scalarAsRadix16 bs)))) ?_; sep_perm
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [scalarAsRadix16Spec]; sym_open_inv as ⟨_, _, hl, _, _⟩; exact False.elim (hlen hl)

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {rb1 : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rb1 → Reaches onExit pc (A ∗ regsOwn rbMid ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn rb1 ∗ B) post := h rb1 rfl

#derive_fn_specs sym "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16"
  from scalar_as_radix_16_atom_ok as scalar_as_radix_16_sym_ok

/-! ## 3. `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` Machine Contract -/

/-- AAPCS64 contract for `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth(iter_x0, n_x1)`
    when `1 ≤ n ∧ startIdx + n < endIdx ∧ endIdx ≤ 256`. -/
@[expose] def scalarBitsLeRevNthSpec (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx endIdx n : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = iterPtr ∧ rb.x1 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ startIdx + n < endIdx ∧
      endIdx ≤ 256 ∧ bs.length = 32 ∧ iterPtr.toNat + 24 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
    ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 endIdx) ∗ ptsTo scalarPtr dqBs bs
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (endIdx - (n + 1))) % 2)⌝ ∗
    ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
    ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 (endIdx - (n + 1))) ∗ ptsTo scalarPtr dqBs bs

theorem scalarBitsLeRevNthSpec_frameX16 (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx endIdx n : Nat) (bs : List (BitVec 8)) :
    (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx endIdx n bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem scalarBitsLeRevNthSpec_frameX30 (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx endIdx n : Nat) (bs : List (BitVec 8)) :
    (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx endIdx n bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem ptsTo_split_at_idx (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbnd : bs.length ≤ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
       ptsTo (p + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hbs : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    change bs = bs.take i ++ (bs[i]'hi :: bs.drop (i + 1))
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [hbs]
  rw [Carbon.ptsTo_append (by simp; omega), Carbon.ptsTo_append (by simp; omega)]
  have hlen_take : (bs.take i).length = i := by simp [Nat.le_of_lt hi]
  have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (i % 2 ^ 64 + 1) % 2 ^ 64 = (i + 1) % 2 ^ 64; omega
  simp only [hlen_take, List.length_singleton, BitVec.add_assoc, hadd, ← Carbon.sepConj_assoc]

private theorem getElem_leBytesToNat_eq (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero =>
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_zero, Nat.pow_zero, Nat.div_one, leBytesToNat_cons]; omega
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_succ, ih j hj, leBytesToNat_cons, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul, show (leBytesToNat bs * 256 + b.toNat) / 256 = leBytesToNat bs by omega]

private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  rw [getElem_leBytesToNat_eq bs (k / 8) (by omega)]
  have hp8 : 256 ^ (k / 8) = 2 ^ (8 * (k / 8)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hmod_div : ∀ (m r : Nat), r < 8 → ((m % 256) / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by
    intro m r hr
    have hr8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hr8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hp8, hmod_div _ (k % 8) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod k 8]

private theorem hwBitExtract_eq (b : BitVec 8) {r : Nat} (hr : r < 8) :
    BitVec.setWidth 64 b >>> r &&& 1#64 = BitVec.ofNat 64 ((b.toNat / 2 ^ r) % 2) :=
  bv8_forall_256
    (fun x => ∀ j : Fin 8, BitVec.setWidth 64 x >>> j.val &&& 1#64 = BitVec.ofNat 64 ((x.toNat / 2 ^ j.val) % 2))
    (by decide) b ⟨r, hr⟩

private theorem bv64_sub1_ofNat {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 256) :
    BitVec.ofNat 64 x - 1#64 = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (2 ^ 64 - 1 + x % 2 ^ 64) % 2 ^ 64 = (x - 1) % 2 ^ 64; omega

private theorem rev_nth_from_14_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m curEnd : Nat) (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac)
    (startIdx : Nat) (bs : List (BitVec 8)) (rbOrig rbMid : MachineRegs)
    (hlt : startIdx + (m + 1) < curEnd) (hend : curEnd ≤ 256) (hlen : bs.length = 32)
    (_hsp_align : rbOrig.sp.toNat % 16 = 0) (hsp_bnd : 16 ≤ rbOrig.sp.toNat)
    (hx0 : rbMid.x0 = iterPtr) (hx1 : rbMid.x1 = BitVec.ofNat 64 (m + 1))
    (hx8 : rbMid.x8 = BitVec.ofNat 64 startIdx) (hx9 : rbMid.x9 = BitVec.ofNat 64 startIdx)
    (hx11 : rbMid.x11 = BitVec.ofNat 64 curEnd) (hsp : rbMid.sp = rbOrig.sp - 16#64)
    (hcsp : rbMid.x19 = rbOrig.x19 ∧ rbMid.x20 = rbOrig.x20 ∧ rbMid.x21 = rbOrig.x21 ∧
      rbMid.x22 = rbOrig.x22 ∧ rbMid.x23 = rbOrig.x23 ∧ rbMid.x24 = rbOrig.x24 ∧
      rbMid.x25 = rbOrig.x25 ∧ rbMid.x26 = rbOrig.x26 ∧ rbMid.x27 = rbOrig.x27 ∧
      rbMid.x28 = rbOrig.x28 ∧ rbMid.simd = rbOrig.simd) :
    Reaches onExit
      (pl.atomAddr
        rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom.id +
        20#64)
      (CodeAtomLoaded
          rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl ∗
        regsOwn rbMid ∗ ptsToU64 iterPtr dq0 scalarPtr ∗
        ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 curEnd) ∗ ptsTo scalarPtr dqBs bs ∗
        ptsTo (rbOrig.sp - 16#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        StackBelow (rbOrig.sp - 16#64) 0)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ Carbon.sepExists fun rb' =>
        ⌜Carbon.CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 16 ∗
        ⌜rb'.x0 = BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (curEnd - (m + 2))) % 2)⌝ ∗
        ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
        ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 (curEnd - (m + 2))) ∗ ptsTo scalarPtr dqBs bs) := by
  induction m generalizing curEnd rbMid with
  | zero =>
    rw [Nat.zero_add]
    rcases hcsp with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd⟩
    have hmid : rbMid = { rbMid with x0 := iterPtr, x1 := 1#64, x8 := BitVec.ofNat 64 startIdx, x9 := BitVec.ofNat 64 startIdx, x11 := BitVec.ofNat 64 curEnd, x19 := rbOrig.x19, x20 := rbOrig.x20, x21 := rbOrig.x21, x22 := rbOrig.x22, x23 := rbOrig.x23, x24 := rbOrig.x24, x25 := rbOrig.x25, x26 := rbOrig.x26, x27 := rbOrig.x27, x28 := rbOrig.x28, sp := rbOrig.sp - 16#64, simd := rbOrig.simd } := by
      cases rbMid
      dsimp only at hx0 hx1 hx8 hx9 hx11 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hsp hsimd
      subst hx0 hx1 hx8 hx9 hx11 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hsp hsimd; rfl
    rw [hmid]; sym_block; sym_branch h18
    · exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h18); simp only [BitVec.toNat_ofNat] at ht; omega
    · sym_block; sym_branch h28
      · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h28; omega
      · rw [bv64_sub1_ofNat (by omega) hend]; sym_block; sym_branch h3c
        · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h3c; omega
        · sym_block; sym_branch h50
          · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h50; omega
          · rw [bv64_sub1_ofNat (by omega) (by omega), show curEnd - 1 - 1 = curEnd - 2 by omega]
            have hk_lt : curEnd - 2 < 256 := by omega
            have hlsr8 : BitVec.ofNat 64 (curEnd - 2) >>> 3 = BitVec.ofNat 64 ((curEnd - 2) / 8) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              change ((curEnd - 2) % 2 ^ 64) / 8 = ((curEnd - 2) / 8) % 2 ^ 64; omega
            rw [hlsr8, ptsTo_split_at_idx scalarPtr dqBs bs ((curEnd - 2) / 8) (by omega) (by omega)]
            sym_block
            sym_stack_free
            have hshift : (((curEnd - 2) % 4294967296 &&& 7) % 32) = (curEnd - 2) % 8 := by
              rw [Nat.mod_eq_of_lt (by omega : curEnd - 2 < 4294967296),
                  show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
            sym_ret
            rw [hshift, hwBitExtract_eq _ (by omega), bit_of_byte_eq_leBytesToNat hlen hk_lt]
  | succ m' ih =>
    have hmid : rbMid = { rbMid with x0 := iterPtr, x1 := BitVec.ofNat 64 (m' + 2), x8 := BitVec.ofNat 64 startIdx, x9 := BitVec.ofNat 64 startIdx, x11 := BitVec.ofNat 64 curEnd, sp := rbOrig.sp - 16#64 } := by
      cases rbMid; dsimp only at hx0 hx1 hx8 hx9 hx11 hsp; subst hx0 hx1 hx8 hx9 hx11 hsp; rfl
    rw [hmid]; sym_block; sym_branch h18
    · exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp h18); simp only [BitVec.toNat_ofNat] at ht; omega
    · sym_block; sym_branch h28
      · exfalso; simp only [BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq] at h28; omega
      · sym_block; sym_branch h34
        · rw [bv64_sub1_ofNat (by omega) hend, bv64_sub1_ofNat (by omega) (by omega)]
          apply reaches_bind_regs; intro rbNext hnext
          rw [← show curEnd - 1 - (m' + 2) = curEnd - (m' + 3) by omega]
          refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
            (ih (curEnd - 1) rbNext (by omega) (by omega)
              (by rw [hnext]) (by rw [hnext]; rfl) (by rw [hnext]) (by rw [hnext])
              (by rw [hnext]) (by rw [hnext]) ?_)
          rw [hnext]; dsimp only
          rcases hcsp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
          cases hsimd : rbMid.simd; simpa [hsimd] using h11
        · exfalso; have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp h34)
          simp only [BitVec.toNat_ofNat] at ht; omega

theorem scalar_bits_le_rev_nth_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac) (startIdx endIdx n : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom.id)
      (CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
      (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx endIdx n bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [scalarBitsLeRevNthSpec]
  sym_open_inv as ⟨hx0, hx1, hn, hlt, hend, hlen, _hiter_bnd, _hsc_bnd⟩
  have hrb : rb = { rb with x0 := iterPtr, x1 := BitVec.ofNat 64 n } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb]; sym_stack_alloc 16; sym_block to 0x14
  have hcsel : (if decide (BitVec.ofNat 64 startIdx < BitVec.ofNat 64 endIdx) = true then
      BitVec.ofNat 64 startIdx else BitVec.ofNat 64 endIdx) = BitVec.ofNat 64 startIdx := by
    simp [show BitVec.ofNat 64 startIdx < BitVec.ofNat 64 endIdx by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega]
  rw [hcsel]; apply reaches_bind_regs; intro rbMid hmid
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [show endIdx - (n + 1) = endIdx - ((n - 1) + 2) by omega]
  refine Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
    (rev_nth_from_14_reaches (n - 1) endIdx iterPtr scalarPtr dq0 dqBs startIdx bs
      { rb with x0 := iterPtr, x1 := BitVec.ofNat 64 n } rbMid (by omega) hend hlen hsp hsp_bound
      (by rw [hmid]) (by rw [hmid]; dsimp only; rw [← hn_eq]) (by rw [hmid])
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) ?_)
  rw [hmid]; dsimp only; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases rb.simd; rfl

#derive_fn_specs sym "_RNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1M_"
  from scalar_bits_le_rev_nth_atom_ok as scalar_bits_le_rev_nth_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
