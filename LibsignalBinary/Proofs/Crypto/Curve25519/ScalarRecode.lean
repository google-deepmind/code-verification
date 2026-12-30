/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.C25519V5ScalarAsRadix16Decomp
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Verification of `Scalar::as_radix_16` & `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` (`ScalarRecode`)

Proves `0-sorry` pure mathematical properties and `AbiCallOk` contracts for scalar recoding and
bit-iteration in `curve25519-dalek` (`LibsignalBinary`):
1. `Scalar::as_radix_16` (`scalar_as_radix_16_atom_ok`, `scalar_as_radix_16_sym_ok`) via ProofLib V5
   Tier 1 (`BufReaches` over `c25519ScalarAsRadix16_l2`, zero SL inside the body) and
   `scalarAsRadix16_props` (64 signed radix-16 digits in `[-8, 8]` evaluating to `leBytesToNat bs`).
2. `<Rev<Map<Range<usize>, Scalar::bits_le>> as Iterator>::nth`
   (`scalar_bits_le_rev_nth_atom_ok`, `scalar_bits_le_rev_nth_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs AbiSpec AbiCallOk Reaches regsOwn
  StackBelow ptsTo ptsToUninit ptsToU64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noRelocs)
open VerifiedLibraries.Common (leBytesToNat)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom)
open ProofLib.V4 (BlockId Val bvInsertBits)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (MidProg Mem2RegPlan BufCell BufMem BufReaches RegEnv updateBytes
  checkMem2Reg_empty initRegs promoteFn wpProgCall_materialize_uninit wpProgCall_of_bufReaches_noKept)
open ProofLib.Arm64.V5 (arm64ProgLinked_single abiCallOk_of_wpProgCall_gpr aapcs64GprVals)
open GeneratedLean.VDec.C25519V5ScalarAsRadix16Decomp (c25519ScalarAsRadix16_cc
  c25519ScalarAsRadix16_ccTable c25519ScalarAsRadix16_l2 c25519ScalarAsRadix16_lowerSound)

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

private theorem getElem_leBytesToNat (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    rw [leBytesToNat_cons]; have hb := b.isLt
    cases i with
    | zero => simp; omega
    | succ j =>
      simp only [List.getElem_cons_succ, Nat.pow_succ']
      rw [ih j (by simpa using hi), ← Nat.div_div_eq_div_mul,
        show (leBytesToNat rest * 256 + b.toNat) / 256 = leBytesToNat rest by omega]

private theorem nibble_lo_toNat (b : BitVec 8) : (b &&& 0x0f#8).toNat = b.toNat % 16 := by bv_solve
private theorem nibble_hi_toNat (b : BitVec 8) : (b >>> 4).toNat = b.toNat / 16 := by bv_solve
private theorem toInt_of_toNat_lt128 {x : BitVec 8} (h : x.toNat < 128) :
    x.toInt = (x.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
private theorem bytesToNibbles_append (xs ys : List (BitVec 8)) :
    bytesToNibbles (xs ++ ys) = bytesToNibbles xs ++ bytesToNibbles ys := by
  induction xs with | nil => rfl | cons _ _ ih => simp [bytesToNibbles, ih]
private theorem bytesToNibbles_length (bs : List (BitVec 8)) :
    (bytesToNibbles bs).length = 2 * bs.length := by
  induction bs with | nil => rfl | cons _ _ ih => simp [bytesToNibbles, ih]; omega

private theorem bytesToNibbles_lt16 (bs : List (BitVec 8)) : ∀ x ∈ bytesToNibbles bs, x.toNat < 16 := by
  induction bs with
  | nil => intro _ h; cases h
  | cons b _ ih =>
    intro x hx; simp only [bytesToNibbles, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · rw [nibble_lo_toNat]; omega
    · rw [nibble_hi_toNat]; have := b.isLt; omega
    · exact ih x hmem

private theorem radix16Eval_bytesToNibbles (bs : List (BitVec 8)) :
    radix16Eval (bytesToNibbles bs) = (leBytesToNat bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b _ ih =>
    simp only [bytesToNibbles, radix16Eval, ih, leBytesToNat_cons]
    have hlo := nibble_lo_toNat b; have hhi := nibble_hi_toNat b; have hb := b.isLt
    rw [toInt_of_toNat_lt128 (by omega), toInt_of_toNat_lt128 (by omega), hlo, hhi]; omega

private theorem recenterStep_props {cur : BitVec 8} (hcur : cur.toNat ≤ 16) :
    (recenterStepCarry cur).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut cur).toInt ∧
    (recenterStepOut cur).toInt ≤ 7 ∧
    (recenterStepOut cur).toInt + 16 * ((recenterStepCarry cur).toNat : Int) = (cur.toNat : Int) := by
  have hall : ∀ k : Fin 17, let x := BitVec.ofNat 8 k.val
      (recenterStepCarry x).toNat ≤ 1 ∧ -8 ≤ (recenterStepOut x).toInt ∧ (recenterStepOut x).toInt ≤ 7 ∧
      (recenterStepOut x).toInt + 16 * ((recenterStepCarry x).toNat : Int) = (x.toNat : Int) := by decide
  simpa using hall ⟨cur.toNat, by omega⟩

private theorem recenterLoop_length (cur : BitVec 8) (rest : List (BitVec 8)) :
    (recenterLoop cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with | nil => rfl | cons _ _ ih => simp [recenterLoop, ih]

private theorem recenterLoop_eval {cur : BitVec 8} {rest : List (BitVec 8)}
    (hcur : cur.toNat ≤ 16) (hrest : ∀ x ∈ rest, x.toNat < 16) :
    radix16Eval (recenterLoop cur rest) = (cur.toNat : Int) + 16 * radix16Eval rest := by
  induction rest generalizing cur with
  | nil => simp only [recenterLoop, radix16Eval]; rw [toInt_of_toNat_lt128 (by omega)]
  | cons nxt tl ih =>
    have hnxt := hrest nxt (List.mem_cons_self ..); have ⟨hc, _, _, heq⟩ := recenterStep_props hcur
    simp only [recenterLoop, radix16Eval]
    rw [ih (by rw [BitVec.toNat_add]; omega) (fun x hx => hrest x (List.mem_cons_of_mem _ hx)),
      BitVec.toNat_add, toInt_of_toNat_lt128 (x := nxt) (by omega)]; omega

private theorem recenterLoop_bounds {cur : BitVec 8} {init : List (BitVec 8)} {last : BitVec 8}
    (hcur : cur.toNat ≤ 16) (hinit : ∀ x ∈ init, x.toNat < 16) (hlast : last.toNat < 8) :
    ∀ d ∈ recenterLoop cur (init ++ [last]), -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
  induction init generalizing cur with
  | nil =>
    have ⟨hc, hlo, hhi, _⟩ := recenterStep_props hcur
    intro d hd; simp only [List.nil_append, recenterLoop, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · omega
    · rw [toInt_of_toNat_lt128 (by rw [BitVec.toNat_add]; omega), BitVec.toNat_add]; omega
  | cons nxt tl ih =>
    have hnxt := hinit nxt (List.mem_cons_self ..); have ⟨hc, hlo, hhi, _⟩ := recenterStep_props hcur
    intro d hd; rcases List.mem_cons.mp (by simpa [recenterLoop] using hd) with rfl | hmem
    · omega
    · exact ih (by rw [BitVec.toNat_add]; omega) (fun x hx => hinit x (List.mem_cons_of_mem _ hx)) d hmem

theorem byte31_lt_128_of_leBytesToNat_lt_two_pow_255 {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hlt : leBytesToNat bs < 2 ^ 255) :
    (bs.getD 31 0#8).toNat < 128 := by
  rw [show bs.getD 31 0#8 = bs[31]'(by omega) by simp [List.getD_eq_getElem?_getD, hlen],
    getElem_leBytesToNat bs 31 (by omega)]
  have : 256 ^ 31 * 128 = 2 ^ 255 := by decide
  omega

theorem scalarAsRadix16_props {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (hb31 : (bs.getD 31 0#8).toNat < 128) :
    (scalarAsRadix16 bs).length = 64 ∧
    (∀ i < 64, -8 ≤ ((scalarAsRadix16 bs).getD i 0#8).toInt ∧
               ((scalarAsRadix16 bs).getD i 0#8).toInt ≤ 8) ∧
    radix16Eval (scalarAsRadix16 bs) = (leBytesToNat bs : Int) := by
  let b31 : BitVec 8 := bs[31]'(by omega)
  have hb31' : b31.toNat < 128 := by simpa [b31, List.getD_eq_getElem?_getD, hlen] using hb31
  have htake31 : bs = bs.take 31 ++ [b31] := by
    have hdrop : bs.drop 31 = [b31] := by
      apply List.ext_getElem; · simp [hlen]
      intro i hi _
      have hi0 : i = 0 := by simp [hlen] at hi; omega
      subst hi0; simp [b31]
    rw [← hdrop, List.take_append_drop]
  cases h31 : bs.take 31 with
  | nil => have := congrArg List.length h31; simp [hlen] at this
  | cons b0 mid =>
    have hmid : mid.length = 30 := by have := congrArg List.length h31; simp [hlen] at this; omega
    have hnib : bytesToNibbles bs =
        (b0 &&& 0x0f#8) :: (((b0 >>> 4) :: bytesToNibbles mid ++ [b31 &&& 0x0f#8]) ++ [b31 >>> 4]) := by
      rw [show bs = b0 :: (mid ++ [b31]) by simpa [h31] using htake31]
      simp [bytesToNibbles, bytesToNibbles_append]
    have hdef : scalarAsRadix16 bs = recenterLoop (b0 &&& 0x0f#8)
        (((b0 >>> 4) :: bytesToNibbles mid ++ [b31 &&& 0x0f#8]) ++ [b31 >>> 4]) := by
      simp [scalarAsRadix16, List.take_of_length_le (by omega : bs.length ≤ 32), hnib]
    have hd0 : (b0 &&& 0x0f#8).toNat < 16 := by rw [nibble_lo_toNat]; omega
    have hinit : ∀ x ∈ ((b0 >>> 4) :: bytesToNibbles mid ++ [b31 &&& 0x0f#8]), x.toNat < 16 := by
      intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hmem) | rfl
      · rw [nibble_hi_toNat]; have := b0.isLt; omega
      · exact bytesToNibbles_lt16 mid x hmem
      · rw [nibble_lo_toNat]; omega
    have hlast : (b31 >>> 4).toNat < 8 := by rw [nibble_hi_toNat]; omega
    have hlen64 : (scalarAsRadix16 bs).length = 64 := by
      rw [hdef, recenterLoop_length]; simp [bytesToNibbles_length, hmid]
    refine ⟨hlen64, fun i hi => ?_, ?_⟩
    · have hmem : ∀ d ∈ scalarAsRadix16 bs, -8 ≤ d.toInt ∧ d.toInt ≤ 8 := by
        rw [hdef]; exact recenterLoop_bounds (by omega) hinit hlast
      rw [show (scalarAsRadix16 bs).getD i 0#8 = (scalarAsRadix16 bs)[i]'(by omega) by
        simp [List.getD_eq_getElem?_getD, hlen64, hi]]
      exact hmem _ (List.getElem_mem _)
    · rw [hdef, recenterLoop_eval (by omega)]
      · have heval := radix16Eval_bytesToNibbles bs
        rwa [hnib, radix16Eval, toInt_of_toNat_lt128 (by omega : (b0 &&& 0x0f#8).toNat < 128)] at heval
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hinit x h
        · simp only [List.mem_singleton] at h; subst h; omega

/-! ## 2. `Scalar::as_radix_16` ProofLib V5 Tier 1 (`BufReaches`) Contract -/

private abbrev asRadix16Atom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom

@[expose] def scalarAsRadix16Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      outPtr.toNat + 64 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs
  post := fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs

private def radix16Prog : MidProg := MidProg.add MidProg.empty 0 { fn := c25519ScalarAsRadix16_l2, cc := 0 }
private def radix16Ext (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr asRadix16Atom.id) c25519ScalarAsRadix16_ccTable

private theorem encodeLE_w16_pair (a b : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 (a.zeroExtend 16) (b.zeroExtend 16))) = [a, b] := by
  rw [ProofLib.V4.L2.bvInsertBits_pair_append (k := 8), ProofLib.V4.L2.encodeLE_w16_append]; rfl

private theorem updateBytes_two (bs : List (BitVec 8)) (off : Nat) (a b : BitVec 8)
    (h : off + 2 ≤ bs.length) : updateBytes bs off [a, b] = (bs.set off a).set (off + 1) b := by
  induction bs generalizing off with
  | nil => simp at h
  | cons x xs ih =>
    cases off with
    | zero => cases xs with | nil => simp at h | cons _ _ => rfl
    | succ k =>
      simp only [updateBytes, List.length_cons, List.length_nil, List.take_succ_cons,
        show k + 1 + 2 = (k + 2) + 1 by omega, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih k (by simpa using h))

private theorem updateBytes_append_pair (pref tail : List (BitVec 8)) (prev nxt a b : BitVec 8) :
    updateBytes (pref ++ prev :: nxt :: tail) pref.length [a, b] = pref ++ a :: b :: tail := by
  simp only [updateBytes, List.length_cons, List.length_nil]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, List.drop_append]
  simp [List.drop_eq_nil_of_le (by omega : pref.length ≤ pref.length + 2),
    show pref.length + 2 - pref.length = 2 by omega]

private theorem bufRead_zero {n : Nat} (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLen : bs.length = n) (hn : 0 < n ∧ n < 2 ^ 64) :
    (BufCell.init base dq bs).read base .w8 = some (.int .w8 (bs[0]'(by omega))) := by
  simpa using BufCell.read_init_w8 base dq bs 0 (by omega) (by omega)
private theorem bufRead_in_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : BitVec 64)
    (hBs : bs.length = 32) (hLt : off.toNat < 32) :
    (BufCell.init base dq bs).read (base + off) .w8 = some (.int .w8 (bs[off.toNat]'(by omega))) := by
  rw [show base + off = base + BitVec.ofNat 64 off.toNat by simp]
  exact BufCell.read_init_w8 base dq bs off.toNat (by omega) (by omega)
private theorem bufWrite_out_w8_zero (base : BitVec 64) (out : List (BitVec 8)) (b : BitVec 8)
    (hOut : out.length = 64) :
    (BufCell.init base .full out).write base .w8 (.int .w8 b) = some [.init base .full (out.set 0 b)] :=
  BufCell.write_init_w8_zero base out b (by omega) (by omega)
private theorem bufWrite_out_w8_at (base : BitVec 64) (out : List (BitVec 8)) (off : BitVec 64)
    (b : BitVec 8) (hOut : out.length = 64) (hLt : off.toNat < 64) :
    (BufCell.init base .full out).write (base + off) .w8 (.int .w8 b) =
      some [.init base .full (out.set off.toNat b)] := by
  rw [show base + off = base + BitVec.ofNat 64 off.toNat by simp]
  exact BufCell.write_init_w8 base out off.toNat b (by omega) (by omega)
private theorem bufWrite_out_w16_pair (base : BitVec 64) (out : List (BitVec 8)) (off : BitVec 64)
    (a b : BitVec 8) (hOut : out.length = 64) (hLt : off.toNat + 2 ≤ 64) :
    (BufCell.init base .full out).write (base + off) .w16
      (.int .w16 (bvInsertBits 8 8 (a.zeroExtend 16) (b.zeroExtend 16))) =
      some [.init base .full ((out.set off.toNat a).set (off.toNat + 1) b)] := by
  rw [show base + off = base + BitVec.ofNat 64 off.toNat by simp,
    BufCell.write_init_at base out off.toNat .w16 _ (by omega) (by change off.toNat + 2 ≤ out.length; omega),
    encodeLE_w16_pair, updateBytes_two out off.toNat a b (by omega)]
private theorem bufRead_loop_nxt (base : BitVec 64) (pref tail : List (BitVec 8))
    (prev nxt : BitVec 8) (hlen : pref.length + tail.length + 2 = 64) :
    (BufCell.init base .full (pref ++ prev :: nxt :: tail)).read
      (base + BitVec.ofNat 64 (pref.length + 1)) .w8 = some (.int .w8 nxt) := by
  have hL : (pref ++ prev :: nxt :: tail).length = 64 := by simp; omega
  simpa [List.getElem_append_right] using
    BufCell.read_init_w8 base .full (pref ++ prev :: nxt :: tail) (pref.length + 1) (by omega) (by omega)
private theorem bufWrite_loop_pair (base : BitVec 64) (pref tail : List (BitVec 8))
    (prev nxt a b : BitVec 8) (hlen : pref.length + tail.length + 2 = 64) :
    (BufCell.init base .full (pref ++ prev :: nxt :: tail)).write
      (base + BitVec.ofNat 64 (pref.length + 1) + (-1#64)) .w16
      (.int .w16 (bvInsertBits 8 8 (a.zeroExtend 16) (b.zeroExtend 16))) =
      some [.init base .full (pref ++ a :: b :: tail)] := by
  have hL : (pref ++ prev :: nxt :: tail).length = 64 := by simp; omega
  rw [show base + BitVec.ofNat 64 (pref.length + 1) + (-1#64) =
      base + BitVec.ofNat 64 pref.length by bv_solve,
    BufCell.write_init_at base _ pref.length .w16 _ (by omega) (by change pref.length + 2 ≤ _; omega),
    encodeLE_w16_pair, updateBytes_append_pair]
private theorem bufFuncMReaches_cons_append {α : Type} {c : BufCell} {rest : BufMem}
    {m : ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (h : ProofLib.Core.V5.BufFuncMReaches (c :: rest) m Q) :
    ProofLib.Core.V5.BufFuncMReaches ([c] ++ rest) m Q := h

local macro "buf_step_radix16 " hOut:ident hBs:ident : tactic =>
  `(tactic| (first
    | buf_pure 32
    | (buf_load 1; focus (first
        | (with_reducible apply bufRead_in_at; exact $hBs; decide)
        | (with_reducible apply bufRead_zero; exact $hBs; decide)))
    | (buf_load 0; focus (with_reducible apply bufRead_zero; ((try simp only [List.length_set]); exact $hOut); decide))
    | (buf_store 0; focus (first
        | (with_reducible apply bufWrite_out_w16_pair; ((try simp only [List.length_set]); exact $hOut); decide)
        | (with_reducible apply bufWrite_out_w8_at; ((try simp only [List.length_set]); exact $hOut); decide)
        | (with_reducible apply bufWrite_out_w8_zero; (try simp only [List.length_set]); exact $hOut));
       apply bufFuncMReaches_cons_append)))

@[local simp] private theorem v5_trunc32_zext64 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by bv_solve
@[local simp] private theorem v5_trunc8_zext64 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by bv_solve
@[local simp] private theorem v5_nibLo (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 15#32) = b &&& 0x0f#8 := by bv_solve
@[local simp] private theorem v5_nibHi (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b >>> 4) = b >>> 4 := by bv_solve
@[local simp] private theorem v5_nibHi64 (b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 b >>> 4) = b >>> 4 := by bv_solve
private theorem v5_loopOut_eq (cur : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 cur) -
      (BitVec.truncate 32 (BitVec.zeroExtend 64 cur) + 8#32 &&& 240#32)) = recenterStepOut cur := by bv_solve
private theorem v5_loopNext32_eq {cur nxt : BitVec 8} (hcur : cur.toNat ≤ 16) (hnxt : nxt.toNat < 16) :
    BitVec.zeroExtend 32 nxt +
      (((BitVec.truncate 32 (BitVec.zeroExtend 64 cur) + 8#32) <<< 24).sshiftRight 24).sshiftRight 4 =
      BitVec.zeroExtend 32 (nxt + recenterStepCarry cur) := by
  have hcarry : (((BitVec.truncate 32 (BitVec.zeroExtend 64 cur) + 8#32) <<< 24).sshiftRight 24).sshiftRight 4 =
      BitVec.zeroExtend 32 (recenterStepCarry cur) := by
    have hall : ∀ k : Fin 17, let x := BitVec.ofNat 8 k.val
        (((BitVec.truncate 32 (BitVec.zeroExtend 64 x) + 8#32) <<< 24).sshiftRight 24).sshiftRight 4 =
          BitVec.zeroExtend 32 (recenterStepCarry x) := by decide
    simpa using hall ⟨cur.toNat, by omega⟩
  rw [hcarry]; have hc := (recenterStep_props hcur).1; bv_solve

private theorem bytesToNibbles_getElem? (bs : List (BitVec 8)) (i : Nat) (hi : i < 2 * bs.length) :
    (bytesToNibbles bs)[i]? =
      some (if i % 2 = 0 then bs[i / 2]'(by omega) &&& 0x0f#8 else bs[i / 2]'(by omega) >>> 4) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons _ _ ih => match i with
    | 0 | 1 => simp [bytesToNibbles]
    | j + 2 =>
      simp only [bytesToNibbles, List.getElem?_cons_succ]
      rw [ih j (by simp at hi; omega)]
      simp [show (j + 2) % 2 = j % 2 by omega, show (j + 2) / 2 = j / 2 + 1 by omega]
private theorem forall_step {P : Nat → Prop} {lo hi : Nat} (_ : lo < hi)
    (h : P lo) (hrest : ∀ i, lo + 1 ≤ i → i < hi → P i) : ∀ i, lo ≤ i → i < hi → P i :=
  fun i h1 h2 => if heq : i = lo then heq ▸ h else hrest i (by omega) h2
private theorem forall_range_eq (a b : List (BitVec 8)) (lo hi : Nat)
    (h : ∀ j, lo ≤ j → j < hi → a.getD j 0#8 = b.getD j 0#8)
    {i : Nat} (h1 : lo ≤ i) (h2 : i < hi) : a.getD i 0#8 = b.getD i 0#8 := h i h1 h2
private theorem getD_set_ne_fast {l : List (BitVec 8)} {j i : Nat} {v : BitVec 8} (hne : j ≠ i) :
    (l.set j v).getD i 0#8 = l.getD i 0#8 := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
private theorem getD_set_ge {l : List (BitVec 8)} {i j k : Nat} {v : BitVec 8}
    (hi : i < k) (hj : k ≤ j) : (l.set j v).getD i 0#8 = l.getD i 0#8 := getD_set_ne_fast (by omega)
private theorem getD_set_eq_fast {l : List (BitVec 8)} {j i : Nat} {v : BitVec 8}
    (heq : j = i) (h : j < l.length) : (l.set j v).getD i 0#8 = v := by
  subst heq; simp [List.getD_eq_getElem?_getD, h]
private theorem getElem_eq_getD {l : List (BitVec 8)} {i : Nat} (h : i < l.length) :
    l[i]'h = l.getD i 0#8 := by simp [List.getD_eq_getElem?_getD, h]
private theorem list_eq_cons_tail {α : Type} (l : List α) (h : 0 < l.length) :
    l = l[0]'h :: l.tail := by cases l with | nil => simp at h | cons _ _ => rfl
private theorem bufReaches_congr {fn : ProofLib.Core.V5.PromotedFn}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {tls : BitVec 64} {Q : ProofLib.Core.V5.StepOutcome → BufMem → Prop} {b : BlockId}
    {vs₁ vs₂ : List Val} {rs : RegEnv} {m₁ m₂ : BufMem}
    (hvs : vs₁ = vs₂) (hm : m₁ = m₂) (h : BufReaches fn symAddr ab tls Q b vs₂ rs m₂) :
    BufReaches fn symAddr ab tls Q b vs₁ rs m₁ := hvs ▸ hm ▸ h
private theorem bufReaches_abs_out {fn : ProofLib.Core.V5.PromotedFn}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {tls outPtr inPtr : BitVec 64} {dqIn : Dfrac} {Q : ProofLib.Core.V5.StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {out bs : List (BitVec 8)} {P : List (BitVec 8) → Prop}
    (hLen : out.length = 64) (hP : P out)
    (hCont : ∀ out' : List (BitVec 8), out'.length = 64 → P out' →
      BufReaches fn symAddr ab tls Q b vs rs [.init outPtr .full out', .init inPtr dqIn bs]) :
    BufReaches fn symAddr ab tls Q b vs rs [.init outPtr .full out, .init inPtr dqIn bs] :=
  hCont out hLen hP

local macro "check_nib_fast " lo:num hi:num hOut:ident hBs:ident : tactic =>
  `(tactic| (
    have hO := $hOut; have hB := $hBs
    refine forall_range_eq _ _ $lo $hi ?_ (by omega) (by omega)
    repeat (apply forall_step; (focus decide); (focus (
      (try simp (disch := decide) only [getD_set_ne_fast])
      rw [getD_set_eq_fast (by decide) (by (try simp only [List.length_set]); rw [hO]; decide)]
      simp [bytesToNibbles_getElem?, hB])))
    intro _ _ _; omega))

private theorem radix16_loop (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) :
    ∀ (n : Nat) (tail pref : List (BitVec 8)) (prev cur nxt : BitVec 8) (rs : RegEnv),
      tail.length = n → pref.length + tail.length + 2 = 64 →
      cur.toNat ≤ 16 → nxt.toNat < 16 → (∀ d ∈ tail, d.toNat < 16) →
      pref ++ recenterLoop cur (nxt :: tail) = scalarAsRadix16 bs →
      BufReaches (promoteFn c25519ScalarAsRadix16_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
          m' = [.init outPtr .full (scalarAsRadix16 bs), .init inPtr dqIn bs])
        3 [.int .w64 (outPtr + BitVec.ofNat 64 (pref.length + 1)),
           .int .w64 (BitVec.ofNat 64 (tail.length + 1)),
           .int .w64 (BitVec.zeroExtend 64 cur)] rs
        [.init outPtr .full (pref ++ prev :: nxt :: tail), .init inPtr dqIn bs] := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro tail pref prev cur nxt rs htn hlen hcur hnxt htail heq
  buf_enter; buf_pure 8
  buf_load 0; · exact bufRead_loop_nxt outPtr pref tail prev nxt hlen
  buf_pure 32
  buf_store 0; · exact bufWrite_loop_pair outPtr pref tail prev nxt _ _ hlen
  apply bufFuncMReaches_cons_append
  rw [v5_loopOut_eq cur, v5_loopNext32_eq hcur hnxt,
    show BitVec.truncate 8 (BitVec.zeroExtend 32 (nxt + recenterStepCarry cur)) =
      nxt + recenterStepCarry cur by bv_solve,
    show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (nxt + recenterStepCarry cur)) =
      BitVec.zeroExtend 64 (nxt + recenterStepCarry cur) by bv_solve]
  buf_branch
  · rename_i hne; cases tail with
    | nil => simp at hne
    | cons nxt' tail' =>
      simp only [List.length_cons] at htn hlen ⊢
      have hc := (recenterStep_props hcur).1
      rw [show outPtr + BitVec.ofNat 64 (pref.length + 1) + 1#64 =
          outPtr + BitVec.ofNat 64 ((pref ++ [recenterStepOut cur]).length + 1) by
            simp only [List.length_append, List.length_cons, List.length_nil]; bv_solve,
        show BitVec.ofNat 64 (tail'.length + 1 + 1) - 1#64 =
          BitVec.ofNat 64 (tail'.length + 1) by bv_solve,
        show pref ++ recenterStepOut cur :: (nxt + recenterStepCarry cur) :: nxt' :: tail' =
          (pref ++ [recenterStepOut cur]) ++ (nxt + recenterStepCarry cur) :: nxt' :: tail' by simp]
      exact ih tail'.length (by omega) tail' (pref ++ [recenterStepOut cur])
        (nxt + recenterStepCarry cur) (nxt + recenterStepCarry cur) nxt' _ rfl (by simp; omega)
        (by rw [BitVec.toNat_add]; omega) (htail nxt' (List.mem_cons_self ..))
        (fun d hd => htail d (List.mem_cons_of_mem _ hd))
        (by simpa [recenterLoop, List.append_assoc] using heq)
  · rename_i hne; cases tail with
    | cons _ _ =>
      exfalso; simp only [List.length_cons, Bool.not_eq_true, bne_eq_false_iff_eq] at hlen hne
      have := congrArg BitVec.toNat hne; simp only [BitVec.toNat_ofNat] at this; omega
    | nil =>
      rw [show pref ++ recenterStepOut cur :: [nxt + recenterStepCarry cur] =
        scalarAsRadix16 bs by simpa [recenterLoop] using heq]
      buf_enter; v5_vcgen_block

private theorem radix16_buf_reaches (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (initOut bs : List (BitVec 8)) (hOut : initOut.length = 64) (hBs : bs.length = 32) :
    BufReaches (promoteFn c25519ScalarAsRadix16_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init outPtr .full (scalarAsRadix16 bs), .init inPtr dqIn bs])
      0 [.int .w64 outPtr, .int .w64 inPtr] (initRegs Mem2RegPlan.empty)
      [.init outPtr .full initOut, .init inPtr dqIn bs] := by
  buf_enter; (repeat buf_step_radix16 hOut hBs); buf_br
  refine bufReaches_abs_out (P := fun l => ∀ i < 25, i ≠ 1 → l.getD i 0#8 = (bytesToNibbles bs).getD i 0#8)
    (by simp only [List.length_set, hOut]) ?_ (fun out1 hOut1 hNib1 => ?_)
  · intro i hi hne; by_cases hi0 : i = 0
    · subst hi0; simp (disch := decide) only [getD_set_ne_fast]
      rw [getD_set_eq_fast rfl (by omega)]; simp [bytesToNibbles_getElem?, hBs]
    · check_nib_fast 2 25 hOut hBs
  · buf_enter; (repeat buf_step_radix16 hOut1 hBs); buf_br
    refine bufReaches_abs_out (P := fun l => ∀ i < 50, i ≠ 1 → l.getD i 0#8 = (bytesToNibbles bs).getD i 0#8)
      (by simp only [List.length_set, hOut1]) ?_ (fun out2 hOut2 hNib2 => ?_)
    · intro i hi hne; by_cases hi25 : i < 25
      · simp (disch := decide) only [getD_set_ge hi25]; exact hNib1 i hi25 hne
      · check_nib_fast 25 50 hOut1 hBs
    · buf_enter; (repeat buf_step_radix16 hOut2 hBs); buf_br
      have hBsEq : bs = bs[0]'(by omega) :: bs.tail := list_eq_cons_tail bs (by omega)
      have hTailLen : bs.tail.length = 31 := by simp [hBs]
      have hNibEq : bytesToNibbles bs =
          (bs[0]'(by omega) &&& 0x0f#8) :: (bs[0]'(by omega) >>> 4) :: bytesToNibbles bs.tail := by
        rw [show bytesToNibbles bs = bytesToNibbles (bs[0]'(by omega) :: bs.tail) from
          congrArg bytesToNibbles hBsEq]; rfl
      have hGoal := radix16_loop symAddr ab tls outPtr inPtr dqIn bs (bytesToNibbles bs.tail).length
        (bytesToNibbles bs.tail) [] (bs[0]'(by omega) &&& 0x0f#8) (bs[0]'(by omega) &&& 0x0f#8)
        (bs[0]'(by omega) >>> 4) (initRegs Mem2RegPlan.empty) rfl
        (by rw [bytesToNibbles_length, hTailLen]; simp) (by rw [nibble_lo_toNat]; omega)
        (by rw [nibble_hi_toNat]; have := (bs[0]'(by omega)).isLt; omega) (bytesToNibbles_lt16 bs.tail)
        (by simp [scalarAsRadix16, List.take_of_length_le (by omega : bs.length ≤ 32), hNibEq])
      refine bufReaches_congr ?_ ?_ hGoal
      · simp only [List.cons.injEq, Val.int.injEq, List.length_nil, Nat.zero_add,
          bytesToNibbles_length, hTailLen, true_and, and_true]
        congr 1; rw [getElem_eq_getD]
        simp (disch := decide) only [getD_set_ne_fast]
        simpa [List.getD_eq_getElem?_getD, hNibEq] using hNib2 0 (by omega) (by omega)
      · simp only [List.cons.injEq, and_true, BufCell.init.injEq, true_and, List.nil_append]
        rw [← hNibEq]
        apply List.ext_getElem
        · have h64 : (bytesToNibbles bs).length = 64 := by rw [bytesToNibbles_length, hBs]
          simp only [List.length_set, hOut2, h64]
        · intro i h1 h2
          have hi64 : i < 64 := by simp only [List.length_set, hOut2] at h1; exact h1
          rw [getElem_eq_getD h1, getElem_eq_getD h2]
          by_cases hi1 : i = 1
          · subst hi1; rw [getD_set_eq_fast (by decide) (by simp only [List.length_set, hOut2]; decide)]
            simp [bytesToNibbles_getElem?, hBs]
          · by_cases hi50 : i < 50
            · rw [getD_set_ne_fast (by simp; exact Ne.symm hi1)]
              simp (disch := decide) only [getD_set_ge hi50]; exact hNib2 i hi50 hi1
            · check_nib_fast 50 64 hOut2 hBs

theorem scalar_as_radix_16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
      (scalarAsRadix16Spec outPtr inPtr dqIn bs) := by
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := CodeAtomLoaded asRadix16Atom pl)
    (ext := radix16Ext pl) (stackOf := fun _ => 0) (flavor := .sysv)
    (sym := 0) (ccId := 0) (cc := c25519ScalarAsRadix16_cc) (fn := c25519ScalarAsRadix16_l2)
    (fun _ _ _ _ _ h => False.elim h) rfl
    (fun envCtx _ _ _ _ => c25519ScalarAsRadix16_lowerSound onExit pl (CodeAtomLoaded asRadix16Atom pl)
      envCtx (AtomSep.Entails.refl _)
      (AtomSep.Entails.trans (by sep_perm) (atomVeneersLoaded_of_noRelocs (by decide))))
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 2) (nRets := 0)
    (abiSpec := scalarAsRadix16Spec outPtr inPtr dqIn bs) hLinked rfl (Nat.le_refl 0)
    (fun xs => ⌜xs = [outPtr, inPtr] ∧ bs.length = 32⌝ ∗ ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs)
    (fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs)
    ?_ (fun _ _ => AtomSep.Entails.refl _) ?_ (by omega) (by omega)
  · intro rb; dsimp only [scalarAsRadix16Spec, aapcs64GprVals]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hx1, hlen, _, _⟩
    exact AtomSep.pure_sepConj_intro_left ⟨by simp [hx0, hx1], hlen⟩ (AtomSep.Entails.refl _)
  · intro xs _
    apply AtomSep.Entails.trans (Q := ⌜xs = [outPtr, inPtr] ∧ bs.length = 32⌝ ∗
      ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs) (by sep_cancel)
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hlen⟩
    change arm64V4Arch.logic.Entails
      (arm64V4Arch.logic.sepConj (arm64V4Arch.logic.ptsToUninit outPtr 64) (ptsTo inPtr dqIn bs)) _
    apply wpProgCall_materialize_uninit; intro initOut hOut
    apply AtomSep.Entails.trans (Q := ProofLib.Core.V5.interpBufMem arm64V4Arch.logic
      [.init outPtr .full initOut, .init inPtr dqIn bs] ∗ AtomSep.emp)
      (by simp [ProofLib.Arm64.V5.interpBufMem_arm64_init]; sep_perm)
    refine wpProgCall_of_bufReaches_noKept (A := arm64V4Arch) (P := radix16Prog) (ext := radix16Ext pl)
      (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o) (sym := 0) (cc := 0)
      (args := [.int .w64 outPtr, .int .w64 inPtr]) (rets := [])
      (m₁ := [.init outPtr .full (scalarAsRadix16 bs), .init inPtr dqIn bs])
      Mem2RegPlan.empty rfl rfl (checkMem2Reg_empty _) rfl
      (fun ab _ => radix16_buf_reaches _ ab 0#64 outPtr inPtr dqIn initOut bs hOut hlen) ?_
    simp [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V4.Bridges.matchGprList]; sep_perm

#derive_fn_specs sym "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16"
  from scalar_as_radix_16_atom_ok as scalar_as_radix_16_sym_ok

/-! ## 3. `Rev<Map<Range<usize>, Scalar::bits_le>>::nth` Machine Contract -/

private abbrev revNthAtom :=
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom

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

#derive_abi_frames scalarBitsLeRevNthSpec

private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  rw [getElem_leBytesToNat bs (k / 8) (by omega),
    show 256 ^ (k / 8) = 2 ^ (8 * (k / 8)) by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul],
    show 2 ^ k = 2 ^ (8 * (k / 8)) * 2 ^ (k % 8) by rw [← Nat.pow_add, Nat.div_add_mod],
    ← Nat.div_div_eq_div_mul]
  have hpos : 0 < 2 ^ (k % 8) := Nat.two_pow_pos _
  have h256 : 2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8)) = 256 := by
    calc 2 ^ (k % 8) * (2 * 2 ^ (7 - k % 8))
        = 2 ^ (k % 8 + 1 + (7 - k % 8)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
      _ = 2 ^ 8 := by rw [show k % 8 + 1 + (7 - k % 8) = 8 by omega]
      _ = 256 := by decide
  generalize leBytesToNat bs / 2 ^ (8 * (k / 8)) = q
  have hq : q / 2 ^ (k % 8) = 2 * (2 ^ (7 - k % 8) * (q / 256)) + q % 256 / 2 ^ (k % 8) := by
    rw [← Nat.mul_add_div hpos, ← Nat.mul_assoc 2, ← Nat.mul_assoc, h256, Nat.div_add_mod]
  rw [hq]; omega

private theorem hwBitExtract32_eq (b : BitVec 8) {idx : Nat} (_hidx : idx < 256) :
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 b >>> ((BitVec.truncate 32 (BitVec.ofNat 64 idx &&& 7#64)).toNat % 32) &&&
        1#32) = BitVec.ofNat 64 ((b.toNat / 2 ^ (idx % 8)) % 2) := by
  rw [show (BitVec.truncate 32 (BitVec.ofNat 64 idx &&& 7#64)).toNat % 32 = idx % 8 by bv_solve]
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 4294967296),
    Nat.mod_eq_of_lt (by omega : b.toNat / 2 ^ (idx % 8) % 2 < 18446744073709551616)]

private def RevNthSaved (rb0 rb : MachineRegs) : Prop :=
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧
  rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧ rb.simd.v12 = rb0.simd.v12 ∧
  rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15

private theorem rev_nth_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac) (startIdx : Nat) (bs : List (BitVec 8))
    (rb0 : MachineRegs) (hlen : bs.length = 32)
    (hsp_align : rb0.sp.toNat % 16 = 0) (hsp_bnd : 16 ≤ rb0.sp.toNat) :
    ∀ (m curEnd : Nat) (rb : MachineRegs),
      startIdx + (m + 1) < curEnd → curEnd ≤ 256 →
      rb.x0 = iterPtr → rb.x1 = BitVec.ofNat 64 (m + 1) →
      rb.x8 = BitVec.ofNat 64 startIdx → rb.x9 = BitVec.ofNat 64 startIdx →
      rb.x11 = BitVec.ofNat 64 curEnd → rb.sp = rb0.sp - 16#64 → RevNthSaved rb0 rb →
      Reaches onExit (pl.atomAddr revNthAtom.id + 0x14#64)
        (CodeAtomLoaded revNthAtom pl ∗ regsOwn rb ∗
          ptsToU64 (rb0.sp - 16#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x30 ∗
          StackBelow (rb0.sp - 16#64) 0 ∗ ptsToU64 iterPtr dq0 scalarPtr ∗
          ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
          ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 curEnd) ∗ ptsTo scalarPtr dqBs bs)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
          (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx curEnd (m + 1) bs).post rb0 rb') := by
  intro m; induction m with
  | zero =>
    intro curEnd rb hlt hend hx0 hx1 hx8 hx9 hx11 hsp hpres
    sym_steps; sym_branch hbeq; · exfalso; bv_solve
    sym_steps; sym_branch hbhs1; · exfalso; bv_solve
    sym_steps; sym_branch hbne; · exfalso; bv_solve
    sym_steps; sym_branch hbhs2; · exfalso; bv_solve
    sym_steps; sym_branch hbhs3; · exfalso; bv_solve
    let idx := curEnd - 2
    have hidx_lt : idx < 256 := by omega
    have hbyte_lt : idx / 8 < bs.length := by omega
    sym_steps to 0x5c
    have hbf : (AsmCore.BitfieldOp.UBFM == AsmCore.BitfieldOp.UBFM) = true := rfl
    simp only [hbf, ↓reduceIte]
    rw [show (rb.x11 - 1#64 - 1#64) >>> 3 = BitVec.ofNat 64 (idx / 8) by rw [hx11]; bv_solve,
      show rb.x11 - 1#64 - 1#64 = BitVec.ofNat 64 idx by rw [hx11]; bv_solve, hsp]
    sym_steps! to 0x6c; sym_stack_free
    dsimp only [scalarBitsLeRevNthSpec]
    rcases hpres with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    simp only [hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]
    have hx0_res : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ((AtomSep.Pure.readSlice bs ((curEnd - 2) / 8) 1).getD 0 0#8) >>>
            ((BitVec.truncate 32 (BitVec.ofNat 64 idx &&& 7#64)).toNat % 32) &&& 1#32) =
        BitVec.ofNat 64 ((leBytesToNat bs / 2 ^ (curEnd - (0 + 1 + 1))) % 2) := by
      rw [show (AtomSep.Pure.readSlice bs ((curEnd - 2) / 8) 1).getD 0 0#8 = bs[idx / 8]'hbyte_lt by
            simp [AtomSep.Pure.readSlice, idx, List.getD_eq_getElem?_getD, hbyte_lt],
          hwBitExtract32_eq (bs[idx / 8]'hbyte_lt) hidx_lt, bit_of_byte_eq_leBytesToNat hlen hidx_lt]
    sym_ret!
  | succ m' ih =>
    intro curEnd rb hlt hend hx0 hx1 hx8 hx9 hx11 hsp hpres
    sym_steps; sym_branch hbeq; · exfalso; bv_solve
    sym_steps; sym_branch hbhs1; · exfalso; bv_solve
    sym_steps; sym_branch hbne
    · sym_generalize_regs rbNext keeping [x0, x1, x8, x9, x11, sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      have hEndSub : rb.x11 - 1#64 = BitVec.ofNat 64 (curEnd - 1) := by rw [hx11]; bv_solve
      rw [hEndSub]
      refine AtomSep.Reaches.conseq (by sep_perm) ?_
        (ih (curEnd - 1) rbNext (by omega) (by omega)
          (by rw [‹rbNext.x0 = rb.x0›, hx0]) (by rw [‹rbNext.x1 = rb.x1 - 1#64›, hx1]; bv_solve)
          (by rw [‹rbNext.x8 = rb.x8›, hx8]) (by rw [‹rbNext.x9 = rb.x9›, hx9])
          (by rw [‹rbNext.x11 = rb.x11 - 1#64›, hEndSub]) (by rw [‹rbNext.sp = rb.sp›, hsp])
          (by simp only [RevNthSaved] at hpres ⊢; simp [*]))
      intro pc'; dsimp only [scalarBitsLeRevNthSpec]
      rw [show curEnd - 1 - (m' + 1 + 1) = curEnd - (m' + 1 + 1 + 1) by omega]
      exact AtomSep.Entails.refl _
    · exfalso; bv_solve

theorem scalar_bits_le_rev_nth_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (iterPtr scalarPtr : BitVec 64) (dq0 dqBs : Dfrac) (startIdx endIdx n : Nat)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom.id)
      (CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
      (scalarBitsLeRevNthSpec iterPtr scalarPtr dq0 dqBs startIdx endIdx n bs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp_align
  dsimp only [scalarBitsLeRevNthSpec]
  refine AtomSep.Reaches.conseq (P' :=
    ⌜rb0.x0 = iterPtr ∧ rb0.x1 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ startIdx + n < endIdx ∧
      endIdx ≤ 256 ∧ bs.length = 32 ∧ iterPtr.toNat + 24 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (CodeAtomLoaded revNthAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16 ∗
      ptsToU64 iterPtr dq0 scalarPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 startIdx) ∗
      ptsToU64 (iterPtr + 16#64) .full (BitVec.ofNat 64 endIdx) ∗ ptsTo scalarPtr dqBs bs))
    (by sep_perm) (fun _ => AtomSep.Entails.refl _) ?_
  apply AtomSep.Reaches.pure_left; rintro ⟨hx0, hx1, hn1, hlt, hend, hlen, _, _⟩
  cases n with
  | zero => omega
  | succ m =>
    sym_stack_alloc 16; sym_steps to 0x14
    sym_generalize_regs rbMid keeping [x0, x1, x8, x9, x11, sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    rw [show ptsTo (rb0.sp - 16#64) .full (AsmCore.leBytes64 rb0.x29 ++ AsmCore.leBytes64 rb0.x30) =
        (ptsToU64 (rb0.sp - 16#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x30) by
      rw [AtomSep.ptsTo_append (by simp),
        show rb0.sp - 16#64 + BitVec.ofNat 64 (AsmCore.leBytes64 rb0.x29).length = rb0.sp - 8#64 by
          simp; bv_solve]; rfl]
    refine AtomSep.Reaches.conseq (by sep_perm) (fun _ => AtomSep.Entails.refl _)
      (rev_nth_loop iterPtr scalarPtr dq0 dqBs startIdx bs rb0 hlen hsp_align (by omega)
        m endIdx rbMid hlt hend (by simp [*]) (by simp [*]) (by simp [*])
        (by bv_solve) (by simp [*]) (by simp [*]) (by simp only [RevNthSaved]; simp [*]))

#derive_fn_specs sym "_RNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1M_"
  from scalar_bits_le_rev_nth_atom_ok as scalar_bits_le_rev_nth_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
