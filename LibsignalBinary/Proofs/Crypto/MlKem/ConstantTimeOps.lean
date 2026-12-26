/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5CtCompareDecomp
import GeneratedLean.VDec.MlKemV5CtCompareCtDecomp
import GeneratedLean.VDec.MlKemV5CtCompareSelectDecomp

/-!
# `libcrux_ml_kem::constant_time_ops` Verification (`LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps`)

Re-exports `ConstantTimeSelect` (`inz`, `is_non_zero`, `select_ct`, `select_shared_secret_in_constant_time`)
and proves `0-sorry` `AbiCallOk` contracts for `compare`, `compare_ciphertexts_in_constant_time`, and
`compare_ciphertexts_select_shared_secret_in_constant_time` via ProofLib V5 (`MidProg` + `Arm64AtomBridge`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp ptsTo ptsTo_append
  ptsToUninit sepConj_elim_left sepConj_elim_right pure_intro pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId Val wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64AbiLowerSoundTermNoTpidrWith AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs checkArm64Atom arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (Arm64ExtCallee abiCallOk_of_midFn_ext matchGprList)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops3inzAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect (
  ctIsNonZero IsNonZeroCtx isNonZeroSpec is_non_zero_atom_ok
  SelectCtCtx selectCt32Spec SelectSharedSecretCtx selectSharedSecretSpec
  select_shared_secret_atom_ok
)
open GeneratedLean.VDec.MlKemV5CtCompareDecomp (
  mlkemV5CtCompare_cc mlkemV5CtCompare_ccTable mlkemV5CtCompare_hints
  mlkemV5CtCompare_l1 mlkemV5CtCompare_l2
)
open GeneratedLean.VDec.MlKemV5CtCompareCtDecomp (
  mlkemV5CtCompareCt_ccTable mlkemV5CtCompareCt_hints mlkemV5CtCompareCt_l2
  mlkemV5CtCompareCt_lowerSoundWith
)
open GeneratedLean.VDec.MlKemV5CtCompareSelectDecomp (
  mlkemV5CtCompareSelect_cc mlkemV5CtCompareSelect_ccTable mlkemV5CtCompareSelect_hints
  mlkemV5CtCompareSelect_l1 mlkemV5CtCompareSelect_l2
)

/-! ## 0. Veneer Discharge Helpers -/

private theorem atomVeneersLoaded_of_single_offset
    (atom : AtomSep.ObjLink.CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hven : pl.veneerAt atom.id off = none)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = off)) = true) :
    emp ⊢ AtomVeneersLoaded atom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  rw [hall]; exact hven

private theorem atomLiveVeneersLoaded_of_offsets
    (atom : AtomSep.ObjLink.CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement)
    (offs : List Nat) (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hchk : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
      offs.any (fun o => decide (r.offset = o))) = true) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have hany : hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hany, Bool.not_true, Bool.false_or] at hall
  obtain ⟨o, ho, heq⟩ := List.any_eq_true.mp hall
  rw [of_decide_eq_true heq]
  exact hven o ho

/-! ## 3. `constant_time_ops::compare` & `compare_ciphertexts_in_constant_time` -/

private theorem bv128_or_eq_zero_iff (a b : BitVec 128) :
    (a ||| b) = 0#128 ↔ a = 0#128 ∧ b = 0#128 := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa only [BitVec.getLsbD_zero] using hi.1
    · have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa only [BitVec.getLsbD_zero] using hi.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv128_xor_eq_zero_iff (a b : BitVec 128) :
    (a ^^^ b) = 0#128 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; simp

private theorem xor_or_zero_iff (v0 v1 q2 q3 q4 q5 : BitVec 128) :
    (((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) == 0#128) =
      (((v0 ||| v1) == 0#128) && (q2 == q4) && (q3 == q5)) := by
  have hiff :
      ((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) = 0#128 ↔
        (v0 ||| v1) = 0#128 ∧ q2 = q4 ∧ q3 = q5 := by
    simp only [bv128_or_eq_zero_iff, bv128_xor_eq_zero_iff]
    exact ⟨fun ⟨⟨h42, hv0⟩, ⟨h53, hv1⟩⟩ => ⟨⟨hv0, hv1⟩, h42.symm, h53.symm⟩,
           fun ⟨⟨hv0, hv1⟩, h24, h35⟩ => ⟨⟨h24.symm, hv0⟩, ⟨h35.symm, hv1⟩⟩⟩
  cases hL : (((q4 ^^^ q2 ||| v0) ||| (q5 ^^^ q3 ||| v1)) == 0#128) <;>
    cases hV : ((v0 ||| v1) == 0#128) <;>
    cases h2 : (q2 == q4) <;>
    cases h3 : (q3 == q5) <;>
    simp_all [beq_iff_eq, beq_eq_false_iff_ne]

private theorem horiz_or128_zero_iff (v0 v1 : BitVec 128) :
    let u := v1 ||| v0
    let extHi : BitVec 128 := ((u ++ u) >>> 64).truncate 128
    let d0 : BitVec 64 := (u.truncate 64) ||| (extHi.truncate 64)
    let x8_1 : BitVec 64 := d0 ||| (d0 >>> 32)
    let x8_2 : BitVec 64 := x8_1 ||| (x8_1 >>> 16)
    ((x8_2 ||| (x8_2 >>> 8)).truncate 8 == 0#8) = ((v0 ||| v1) == 0#128) := by
  intro u extHi d0 x8_1 x8_2
  by_cases hu : (v0 ||| v1) = 0#128
  · have hu' : u = 0#128 := by dsimp only [u]; rw [BitVec.or_comm]; exact hu
    have hw : (x8_2 ||| (x8_2 >>> 8)).truncate 8 = 0#8 := by
      dsimp only [x8_2, x8_1, d0, extHi]; rw [hu']; decide
    simp [hu, hw]
  · have huf : ((v0 ||| v1) == 0#128) = false := beq_false_of_ne hu
    rw [huf, beq_eq_false_iff_ne]
    intro hw0; apply hu
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hbit := congrArg (·.getLsbD (b % 8)) hw0
    have hlt8 : b % 8 < 8 := Nat.mod_lt b (by decide)
    have hb_decomp : b = 8 * (b / 8) + b % 8 := (Nat.div_add_mod b 8).symm
    dsimp only [x8_2, x8_1, d0, extHi, u] at hbit
    simp only [BitVec.getLsbD_setWidth, hlt8, show b % 8 < 64 by omega,
      show b % 8 < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero] at hbit
    rcases hq : b / 8 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | q16
    all_goals first | omega | (
      simp only [Bool.or_eq_false_iff] at hbit
      rcases h : b % 8 with _ | _ | _ | _ | _ | _ | _ | _ | r8
      all_goals first | omega | (rw [hq, h] at hb_decomp; subst hb_decomp; simp_all))

private theorem trunc8_zext64_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem trunc32_or64 (x y : BitVec 64) :
    BitVec.truncate 32 (x ||| y) = BitVec.truncate 32 x ||| BitVec.truncate 32 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc8_or32 (x y : BitVec 32) :
    BitVec.truncate 8 (x ||| y) = BitVec.truncate 8 x ||| BitVec.truncate 8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc8_trunc32 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 32 by omega, decide_true, Bool.true_and]

private theorem trunc8_or64 (x y : BitVec 64) :
    BitVec.truncate 8 (x ||| y) = BitVec.truncate 8 x ||| BitVec.truncate 8 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc64_or128 (x y : BitVec 128) :
    BitVec.truncate 64 (x ||| y) = BitVec.truncate 64 x ||| BitVec.truncate 64 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem trunc64_zext128_64 (x : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

/-- Persistent code context for `compare` and `compare_ciphertexts_in_constant_time`. -/
@[expose] def CompareCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
  IsNonZeroCtx pl

/-- AAPCS64 contract for `constant_time_ops::compare` on `32 * n`-byte slices (`1 ≤ n ≤ 63`). -/
@[expose] def compare32Spec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
      rb.x1 = BitVec.ofNat 64 (32 * n) ∧ rb.x3 = BitVec.ofNat 64 (32 * n)⌝ ∗
    ptsTo rb.x0 dqL lhs ∗
    ptsTo rb.x2 dqR rhs
  post := fun rb rb' =>
    ptsTo rb.x0 dqL lhs ∗
    ptsTo rb.x2 dqR rhs ∗
    ⌜rb'.x0 = if lhs == rhs then 0#64 else 1#64⌝

private theorem mul32_and_7e0_fin :
    ∀ k : Fin 64, BitVec.ofNat 64 (32 * k.val) &&& 2016#64 = BitVec.ofNat 64 (32 * k.val) := by
  decide

private theorem mul32_sub1_ule_false_fin :
    ∀ k : Fin 64, 0 < k.val →
      (BitVec.ofNat 64 (32 * k.val)).ule (BitVec.ofNat 64 (32 * k.val) - 1#64) = false := by
  decide

private theorem word128_beq_iff_slice16 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    (word128OfBytesLE a 0 == word128OfBytesLE b 0) = (a == b) := by
  have hle : ∀ xs : List (BitVec 8), xs.length = 16 → leBytes128 (word128OfBytesLE xs 0) = xs := by
    intro xs hxs
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : word128OfBytesLE a 0 ≠ word128OfBytesLE b 0 := fun hw =>
      hab (by rw [← hle a ha, hw, hle b hb])
    simp [beq_false_of_ne hab, beq_false_of_ne hne]

private theorem ptsTo_split32_head (p : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h32 : 32 ≤ xs.length) (hbnd : xs.length ≤ 2 ^ 64) :
    ptsTo p dq xs =
      (ptsTo p dq (xs.take 16) ∗
       ptsTo (p + 16#64) dq ((xs.drop 16).take 16) ∗
       ptsTo (p + 32#64) dq (xs.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 := (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 xs).symm.trans (congrArg (xs.take 16 ++ ·) h1)
  have ht1 : (xs.take 16).length = 16 := by simp [List.length_take]; omega
  have ht2 : ((xs.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have hd32 : (xs.drop 32).length = xs.length - 32 := List.length_drop
  conv => lhs; rw [hxs]
  rw [ptsTo_append (by rw [ht1, List.length_append, ht2, hd32]; omega),
      ptsTo_append (by rw [ht2, hd32]; omega), ht1, ht2, BitVec.add_assoc,
      show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl]

private theorem list_beq_split32 {xs ys : List (BitVec 8)}
    (_hx : 32 ≤ xs.length) (_hy : ys.length = xs.length) :
    (xs == ys) =
      ((xs.take 16 == ys.take 16) &&
       ((xs.drop 16).take 16 == (ys.drop 16).take 16) &&
       (xs.drop 32 == ys.drop 32)) := by
  have hxs : xs = xs.take 16 ++ ((xs.drop 16).take 16 ++ xs.drop 32) := by
    have h1 := (List.take_append_drop 16 (xs.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 xs).symm.trans (congrArg (xs.take 16 ++ ·) h1)
  have hys : ys = ys.take 16 ++ ((ys.drop 16).take 16 ++ ys.drop 32) := by
    have h1 := (List.take_append_drop 16 (ys.drop 16)).symm
    rw [List.drop_drop] at h1
    exact (List.take_append_drop 16 ys).symm.trans (congrArg (ys.take 16 ++ ·) h1)
  by_cases h1 : xs.take 16 = ys.take 16
  · by_cases h2 : (xs.drop 16).take 16 = (ys.drop 16).take 16
    · by_cases h3 : xs.drop 32 = ys.drop 32
      · have heq : xs = ys := by rw [hxs, hys, h1, h2, h3]
        simp [heq]
      · have hne : xs ≠ ys := fun heq => h3 (by rw [heq])
        simp [beq_false_of_ne hne, h1, h2, beq_false_of_ne h3]
    · have hne : xs ≠ ys := fun heq => h2 (by rw [heq])
      simp [beq_false_of_ne hne, h1, beq_false_of_ne h2]
  · have hne : xs ≠ ys := fun heq => h1 (by rw [heq])
    simp [beq_false_of_ne hne, beq_false_of_ne h1]

private def compareTailHints : Arm64AtomHints :=
  { mlkemV5CtCompare_hints with
    maxCalleeStack := 16,
    callees := mlkemV5CtCompare_hints.callees.map fun d => { d with stackNeed := 32 } }

private theorem compare_tail_atom_ok :
    checkArm64Atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
      mlkemV5CtCompare_ccTable compareTailHints mlkemV5CtCompare_l1 = true := by
  decide +kernel

private theorem compare_lowerSoundWith_tail
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (calleeStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom
      compareTailHints pl)
    (hTailLe : ∀ d ∈ compareTailHints.callees, calleeStack d ≤ 32)
    (hCalls : ∀ (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
        (calleeCc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : ProofLib.V4.V4CallSpec SepProp),
      desc ∈ compareTailHints.callees →
      mlkemV5CtCompare_ccTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id)
      ctx envCtx mlkemV5CtCompare_cc 32 .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout compareTailHints.frameSize compareTailHints.chunks)
      mlkemV5CtCompare_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := mlkemV5CtCompare_l2)
    (fnLo := mlkemV5CtCompare_l1) (hPers := hPers) rfl Entails.rfl
    (ProofLib.V4.L2.raiseFn_refines_term ProofLib.Arm64.V4.arm64V4Arch .erased ctx hPers
      mlkemV5CtCompare_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil ProofLib.Arm64.V4.arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty ProofLib.Arm64.V4.arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ctx
      mlkemV5CtCompare_ccTable mlkemV5CtCompare_cc compareTailHints mlkemV5CtCompare_l1
      envCtx 16 calleeStack rfl (fun _ h => h) (by decide +kernel) hCode hVen
      compare_tail_atom_ok
      (fun d hd hle => by
        have hd' := List.mem_singleton.mp hd; subst hd'
        simp [compareTailHints, mlkemV5CtCompare_hints] at hle)
      (fun d hd _ => hTailLe d hd)
      hCalls)

private theorem compare_loop_wp {P : MidProg} {ext : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {dqL dqR : Dfrac} (x0 x1 x2 x9 x10 x11 : BitVec 64) :
    ∀ (rem : Nat) (pL pR : BitVec 64) (v0 v1 : BitVec 128) (accEq : Bool)
      (lhsRem rhsRem : List (BitVec 8)) (R : SepProp),
      1 ≤ rem → rem ≤ 63 →
      lhsRem.length = 32 * rem → rhsRem.length = 32 * rem →
      ((v0 ||| v1) == 0#128) = accEq →
      (∀ v0' v1' : BitVec 128,
        ((v0' ||| v1') == 0#128) = (accEq && (lhsRem == rhsRem)) →
        (ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) ⊢
        wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
          .erased ext cfg mlkemV5CtCompare_l2 ab post tailPost onExit 3
          [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x9,
           .int .w64 x10, .int .w64 x11, .v128 v0', .v128 v1']) →
      (ptsTo pL dqL lhsRem ∗ ptsTo pR dqR rhsRem ∗ R) ⊢
      wpBlockTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg mlkemV5CtCompare_l2 ab post tailPost onExit 2
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 (pR + 16#64),
         .int .w64 x9, .int .w64 x10, .int .w64 x11, .int .w64 (pL + 16#64),
         .int .w64 (BitVec.ofNat 64 (32 * rem)), .v128 v0, .v128 v1] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ k ih =>
      intro pL pR v0 v1 accEq lhsRem rhsRem R _ hk63 hlLen hrLen hacc hcont
      have hL16a : (lhsRem.take 16).length = 16 := by simp [List.length_take]; omega
      have hL16b : ((lhsRem.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
      have hR16a : (rhsRem.take 16).length = 16 := by simp [List.length_take]; omega
      have hR16b : ((rhsRem.drop 16).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
      have hsplitL := ptsTo_split32_head pL dqL lhsRem (by omega) (by omega)
      have hsplitR := ptsTo_split32_head pR dqR rhsRem (by omega) (by omega)
      rw [hsplitL, hsplitR]
      prog_steps_block
      let qL0 := word128OfBytesLE (lhsRem.take 16) 0
      let qL1 := word128OfBytesLE ((lhsRem.drop 16).take 16) 0
      let qR0 := word128OfBytesLE (rhsRem.take 16) 0
      let qR1 := word128OfBytesLE ((rhsRem.drop 16).take 16) 0
      have hacc' :
          (((qR0 ^^^ qL0 ||| v0) ||| (qR1 ^^^ qL1 ||| v1)) == 0#128) =
            (accEq && (lhsRem.take 16 == rhsRem.take 16) &&
              ((lhsRem.drop 16).take 16 == (rhsRem.drop 16).take 16)) := by
        have h := xor_or_zero_iff v0 v1 qL0 qL1 qR0 qR1
        rw [hacc, word128_beq_iff_slice16 hL16a hR16a, word128_beq_iff_slice16 hL16b hR16b] at h
        exact h
      cases k with
      | zero =>
          have hcond : (BitVec.ofNat 64 (32 * 1) == 32#64) = true := by decide
          simp only [hcond, ↓reduceIte, ProofLib.V4.MemW.bytes, List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq hL16a), List.take_of_length_le (Nat.le_of_eq hL16b),
            List.take_of_length_le (Nat.le_of_eq hR16a), List.take_of_length_le (Nat.le_of_eq hR16b)]
          have hdL : lhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
          have hdR : rhsRem.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
          have hfin' : (((qR0 ^^^ qL0 ||| v0) ||| (qR1 ^^^ qL1 ||| v1)) == 0#128) =
              (accEq && (lhsRem == rhsRem)) := by
            rw [hacc', list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega), hdL, hdR]
            simp [Bool.and_assoc]
          refine Entails.trans ?_ (hcont ((qR0 ^^^ qL0) ||| v0) ((qR1 ^^^ qL1) ||| v1) hfin')
          rw [hsplitL, hsplitR]; sep_perm
      | succ k' =>
          have hcond : (BitVec.ofNat 64 (32 * (k' + 1 + 1)) == 32#64) = false := by
            apply beq_false_of_ne
            intro heq
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat] at this
            omega
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProofLib.V4.MemW.bytes, List.drop_zero,
            List.take_of_length_le (Nat.le_of_eq hL16a), List.take_of_length_le (Nat.le_of_eq hL16b),
            List.take_of_length_le (Nat.le_of_eq hR16a), List.take_of_length_le (Nat.le_of_eq hR16b)]
          have hstep32 : BitVec.ofNat 64 (32 * (k' + 1 + 1)) - 32#64 = BitVec.ofNat 64 (32 * (k' + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hadd48 : ∀ p : BitVec 64, p + 48#64 = (p + 32#64) + 16#64 := fun p => by
            rw [BitVec.add_assoc]; rfl
          rw [hstep32, hadd48 pR, hadd48 pL]
          refine Entails.trans ?_
            (ih (pL + 32#64) (pR + 32#64) ((qR0 ^^^ qL0) ||| v0) ((qR1 ^^^ qL1) ||| v1)
              (accEq && (lhsRem.take 16 == rhsRem.take 16) && ((lhsRem.drop 16).take 16 == (rhsRem.drop 16).take 16))
              (lhsRem.drop 32) (rhsRem.drop 32)
              (ptsTo pL dqL (lhsRem.take 16) ∗ ptsTo (pL + 16#64) dqL ((lhsRem.drop 16).take 16) ∗
               ptsTo pR dqR (rhsRem.take 16) ∗ ptsTo (pR + 16#64) dqR ((rhsRem.drop 16).take 16) ∗ R)
              (by omega) (by omega) (by simp; omega) (by simp; omega) hacc'
              (fun v0' v1' hfin => by
                have hfin' : ((v0' ||| v1') == 0#128) = (accEq && (lhsRem == rhsRem)) := by
                  rw [hfin, list_beq_split32 (xs := lhsRem) (ys := rhsRem) (by omega) (by omega)]
                  simp [Bool.and_assoc]
                refine Entails.trans ?_ (hcont v0' v1' hfin')
                rw [hsplitL, hsplitR]; sep_perm))
          sep_perm

private def compare32Pre (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [a0, a1, a2, a3] =>
      ⌜1 ≤ n ∧ n ≤ 63 ∧ lhs.length = 32 * n ∧ rhs.length = 32 * n ∧
        a1 = BitVec.ofNat 64 (32 * n) ∧ a3 = BitVec.ofNat 64 (32 * n)⌝ ∗
      ptsTo a0 dqL lhs ∗ ptsTo a2 dqR rhs
  | _ => ⌜False⌝

private def compare32Post (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [a0, _, a2, _], [r0] =>
      ptsTo a0 dqL lhs ∗ ptsTo a2 dqR rhs ∗
      ⌜r0 = if lhs == rhs then 0#64 else 1#64⌝
  | _, _ => ⌜False⌝

theorem compare_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id)
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl)
      (compare32Spec n dqL dqR lhs rhs) := by
  haveI : SepPersistent
      (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
        IsNonZeroCtx pl) := by infer_instance
  refine abiCallOk_of_midFn_ext (ccTable := mlkemV5CtCompare_ccTable) 1 0 4 1 mlkemV5CtCompare_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id)
        (fun _ => emp)
        (fun xs rs => match xs, rs with
          | [x0], [r0] => ⌜r0 = ctIsNonZero (x0.truncate 8)⌝
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (is_non_zero_atom_ok onExit pl hven_inz)) ]
    32 (compare32Pre n dqL dqR lhs rhs) (compare32Post dqL dqR lhs rhs)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      compare_lowerSoundWith_tail onExit pl _ envCtx _
        (sepConj_elim_left _ _)
        (Entails.trans (by sep_frame)
          (atomLiveVeneersLoaded_of_offsets _ compareTailHints pl [0x100]
            (fun off ho => by simp at ho; subst ho; exact hven_cmp)
            (by decide +kernel)))
        (fun d hd => by
          have hd' := List.mem_singleton.mp hd; subst hd'
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, isNonZeroSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have hd' := List.mem_singleton.mp hd; subst hd'
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3], _ =>
          dsimp only [compare32Pre, compare32Post]
          ipm enter as [hCtx, pure hpre, hL, hR]
          ipm exit
          obtain ⟨hn1, hn63, hlLen, hrLen, ha1, ha3⟩ := hpre
          subst ha1 ha3
          prog_inline; intro _ _
          prog_steps_block
          rw [mul32_sub1_ule_false_fin ⟨n, by omega⟩ (by dsimp; omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hand : BitVec.ofNat 64 (32 * n) &&& 2016#64 = BitVec.ofNat 64 (32 * n) :=
            mul32_and_7e0_fin ⟨n, by omega⟩
          rw [hand]
          refine Entails.trans (by sep_perm)
            (compare_loop_wp (dqL := dqL) (dqR := dqR)
              a0 (BitVec.ofNat 64 (32 * n)) a2 (BitVec.ofNat 64 (32 * n))
              (BitVec.ofNat 64 (32 * n)) (BitVec.ofNat 64 (32 * n) &&& 24#64)
              n a0 a2 0#128 0#128 true lhs rhs
              (CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
                IsNonZeroCtx pl)
              hn1 hn63 hlLen hrLen (by decide) ?_)
          intro v0' v1' hfin
          -- Block 3: horizontal OR across 16 bytes -> Block 10
          prog_steps_block
          simp only [beq_self_eq_true, ↓reduceIte]
          -- Block 10: tail-call is_non_zero
          prog_steps_block
          prog_ext_call! => r0
          dsimp only [matchGprList, compare32Post]
          ipm enter as [pure hr0, hL, hR, hCtx]
          ipm frame [hL, hR]
          ipm exit
          refine pure_intro ?_
          rw [hr0]
          have hhz := horiz_or128_zero_iff v0' v1'
          dsimp only at hhz
          simp only [Bool.true_and] at hfin
          rw [hfin] at hhz
          unfold ctIsNonZero
          simp only [show ∀ u, ProofLib.Arm64.V4.evalSimdExtVal true (8#4) u u =
              ((u ++ u) >>> 64).truncate 128 from fun _ => rfl,
            trunc64_zext128_64, trunc64_or128, trunc8_zext64_32,
            trunc32_or64, trunc8_or32, trunc8_trunc32, ← trunc8_or64]
          simpa [trunc64_or128] using
            congrArg (fun b : Bool => if b then (0#64 : BitVec 64) else 1#64) hhz)

/-- AAPCS64 contract for `compare_ciphertexts_in_constant_time`. -/
@[expose] def compareCiphertextsSpec (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiSpec :=
  { compare32Spec n dqL dqR lhs rhs with stackNeed := 64 }

theorem compare_ciphertexts_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (hven_cc : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id 0x0c = none)
    (n : Nat) (dqL dqR : Dfrac) (lhs rhs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id)
      (CompareCtx pl)
      (compareCiphertextsSpec n dqL dqR lhs rhs) := by
  haveI : SepPersistent (CompareCtx pl) := by unfold CompareCtx; infer_instance
  refine abiCallOk_of_midFn_ext (ccTable := mlkemV5CtCompareCt_ccTable) 1 0 4 1 mlkemV5CtCompareCt_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id)
        (compare32Pre n dqL dqR lhs rhs) (compare32Post dqL dqR lhs rhs)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (compare_atom_ok onExit pl hven_inz hven_cmp n dqL dqR lhs rhs)) ]
    64 (compare32Pre n dqL dqR lhs rhs) (compare32Post dqL dqR lhs rhs)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      mlkemV5CtCompareCt_lowerSoundWith onExit pl _ envCtx 32 _
        (sepConj_elim_left _ _)
        (Entails.trans (by sep_frame)
          (atomVeneersLoaded_of_single_offset _ pl 0x0c hven_cc (by decide +kernel)))
        (fun d hd => by
          have hd' := List.mem_singleton.mp hd; subst hd'
          simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, compare32Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have hd' := List.mem_singleton.mp hd; subst hd'
          refine ⟨rfl, rfl, ?_⟩
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3], _ =>
          dsimp only [compare32Pre]
          prog_inline; intro ab _
          prog_alloca_split (ab 0) into [12, 1, 3]
          prog_steps
          prog_ext_call! => r0
          dsimp only [compare32Post]
          ipm enter as [[hL, hR, pure hr0], hCtx, pure hab, [hU0, hU1, hU2], _]
          ipm exit
          prog_steps
          prog_reclaim
          dsimp only [matchGprList, compare32Post]
          rw [hr0]
          have hbyte :
              BitVec.zeroExtend 64
                (BitVec.truncate 8 (if (lhs == rhs) = true then (0#64 : BitVec 64) else 1#64)) =
              if (lhs == rhs) = true then 0#64 else 1#64 := by
            rcases lhs == rhs <;> rfl
          rw [hbyte]
          sep_frame)

/-! ## 4. `compare_ciphertexts_select_shared_secret_in_constant_time` -/

/-- Full persistent code context for `constant_time_ops`. -/
@[expose] def ConstantTimeOpsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom pl ∗
  CodeAtomLoaded rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom pl ∗
  IsNonZeroCtx pl

instance instSepPersistentConstantTimeOpsCtx (pl : LinkPlacement) :
    AtomSep.SepPersistent (ConstantTimeOpsCtx pl) := by
  unfold ConstantTimeOpsCtx IsNonZeroCtx
  infer_instance

/-- AAPCS64 contract for `compare_ciphertexts_select_shared_secret_in_constant_time`:
    compares `32 * n`-byte ciphertexts `(lhsCt @ rb.x1, rhsCt @ rb.x3)` and writes
    `if lhsCt == rhsCt then lhsSs else rhsSs` (`32` bytes) to sret `rb.x0`. -/
@[expose] def compareCiphertextsSelectSharedSecretSpec (n : Nat)
    (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
      lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
      rb.x2 = BitVec.ofNat 64 (32 * n) ∧ rb.x4 = BitVec.ofNat 64 (32 * n)⌝ ∗
    ptsTo rb.x1 dqCtL lhsCt ∗
    ptsTo rb.x3 dqCtR rhsCt ∗
    ptsTo rb.x5 dqSsL lhsSs ∗
    ptsTo rb.x6 dqSsR rhsSs ∗
    ptsToUninit rb.x0 32
  post := fun rb _ =>
    ptsTo rb.x1 dqCtL lhsCt ∗
    ptsTo rb.x3 dqCtR rhsCt ∗
    ptsTo rb.x5 dqSsL lhsSs ∗
    ptsTo rb.x6 dqSsR rhsSs ∗
    ptsTo rb.x0 .full (if lhsCt == rhsCt then lhsSs else rhsSs)

#derive_abi_frames compareCiphertextsSelectSharedSecretSpec

private def compareSelectTailHints : Arm64AtomHints :=
  { mlkemV5CtCompareSelect_hints with
    maxCalleeStack := 64,
    callees := mlkemV5CtCompareSelect_hints.callees.map fun d =>
      if d.sym == 0 then { d with stackNeed := 64 } else { d with stackNeed := 112 } }

private theorem compareSelect_tail_atom_ok :
    checkArm64Atom
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
      mlkemV5CtCompareSelect_ccTable compareSelectTailHints mlkemV5CtCompareSelect_l1 = true := by
  decide +kernel

private theorem compareSelect_lowerSoundWith_tail
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (calleeStack : ProofLib.Arm64.V4.Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
      compareSelectTailHints pl)
    (hCallLe : ∀ d ∈ compareSelectTailHints.callees, d.stackNeed ≤ 64 → calleeStack d ≤ 64)
    (hTailLe : ∀ d ∈ compareSelectTailHints.callees, calleeStack d ≤ 112)
    (hCalls : ∀ (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
        (calleeCc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : ProofLib.V4.V4CallSpec SepProp),
      desc ∈ compareSelectTailHints.callees →
      mlkemV5CtCompareSelect_ccTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id)
      ctx envCtx mlkemV5CtCompareSelect_cc 112 .sysv
      (ProofLib.Arm64.V4.FrameChunksAbLayout compareSelectTailHints.frameSize compareSelectTailHints.chunks)
      mlkemV5CtCompareSelect_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := mlkemV5CtCompareSelect_l2)
    (fnLo := mlkemV5CtCompareSelect_l1) (hPers := hPers) rfl Entails.rfl
    (ProofLib.V4.L2.raiseFn_refines_term ProofLib.Arm64.V4.arm64V4Arch .erased ctx hPers
      mlkemV5CtCompareSelect_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil ProofLib.Arm64.V4.arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty ProofLib.Arm64.V4.arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
      rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom
      pl ctx mlkemV5CtCompareSelect_ccTable mlkemV5CtCompareSelect_cc compareSelectTailHints
      mlkemV5CtCompareSelect_l1 envCtx 64 calleeStack rfl (fun _ h => h) (by decide +kernel)
      hCode hVen compareSelect_tail_atom_ok hCallLe (fun d hd _ => hTailLe d hd) hCalls)

theorem compare_ciphertexts_select_shared_secret_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven_inz : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops11is_non_zeroAtom.id 0x0c = none)
    (hven_cmp : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops7compareAtom.id 0x100 = none)
    (hven_cc : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id 0x0c = none)
    (hven_sel : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops9select_ctAtom.id 0x24 = none)
    (hven_ss : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id 0x10 = none)
    (hven_top1 : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x2c = none)
    (hven_top2 : pl.veneerAt rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0x50 = none)
    (n : Nat) (dqCtL dqCtR dqSsL dqSsR : Dfrac)
    (lhsCt rhsCt lhsSs rhsSs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id)
      (ConstantTimeOpsCtx pl)
      (compareCiphertextsSelectSharedSecretSpec n dqCtL dqCtR dqSsL dqSsR
        lhsCt rhsCt lhsSs rhsSs) := by
  have hctx_cmp : ConstantTimeOpsCtx pl ⊢ CompareCtx pl := by
    dsimp only [ConstantTimeOpsCtx, CompareCtx]; sep_frame
  have hctx_ss : ConstantTimeOpsCtx pl ⊢ SelectSharedSecretCtx pl := by
    dsimp only [ConstantTimeOpsCtx, SelectSharedSecretCtx, SelectCtCtx]; sep_frame
  refine abiCallOk_of_midFn_ext (ccTable := mlkemV5CtCompareSelect_ccTable) 2 0 7 0
    mlkemV5CtCompareSelect_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops36compare_ciphertexts_in_constant_timeAtom.id)
        (compare32Pre n dqCtL dqCtR lhsCt rhsCt) (compare32Post dqCtL dqCtR lhsCt rhsCt)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hctx_cmp
          (compare_ciphertexts_atom_ok onExit pl hven_inz hven_cmp hven_cc n dqCtL dqCtR lhsCt rhsCt)),
      Arm64ExtCallee.ofAbiCallOk 1 2 5 0
        (pl.atomAddr rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops37select_shared_secret_in_constant_timeAtom.id)
        (fun xs => match xs with
          | [a0, a1, a2, a3, _] =>
              ⌜lhsSs.length = 32 ∧ rhsSs.length = 32 ∧ a2 = 32#64⌝ ∗
              ptsTo a1 dqSsL lhsSs ∗ ptsTo a3 dqSsR rhsSs ∗ ptsToUninit a0 32
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [a0, a1, _, a3, a4], [] =>
              ptsTo a1 dqSsL lhsSs ∗ ptsTo a3 dqSsR rhsSs ∗
              ptsTo a0 .full (if a4.truncate 8 == 0#8 then lhsSs else rhsSs)
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hctx_ss
          (select_shared_secret_atom_ok onExit pl hven_inz hven_sel hven_ss dqSsL dqSsR lhsSs rhsSs)) ]
    112
    (fun xs => match xs with
      | [a0, a1, a2, a3, a4, a5, a6] =>
          ⌜1 ≤ n ∧ n ≤ 63 ∧ lhsCt.length = 32 * n ∧ rhsCt.length = 32 * n ∧
            lhsSs.length = 32 ∧ rhsSs.length = 32 ∧
            a2 = BitVec.ofNat 64 (32 * n) ∧ a4 = BitVec.ofNat 64 (32 * n)⌝ ∗
          ptsTo a1 dqCtL lhsCt ∗ ptsTo a3 dqCtR rhsCt ∗
          ptsTo a5 dqSsL lhsSs ∗ ptsTo a6 dqSsR rhsSs ∗ ptsToUninit a0 32
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [a0, a1, _, a3, _, a5, a6], [] =>
          ptsTo a1 dqCtL lhsCt ∗ ptsTo a3 dqCtR rhsCt ∗
          ptsTo a5 dqSsL lhsSs ∗ ptsTo a6 dqSsR rhsSs ∗
          ptsTo a0 .full (if lhsCt == rhsCt then lhsSs else rhsSs)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      compareSelect_lowerSoundWith_tail onExit pl _ envCtx _
        (by dsimp only [ConstantTimeOpsCtx]; sep_frame)
        (Entails.trans (by sep_frame)
          (atomLiveVeneersLoaded_of_offsets _ compareSelectTailHints pl [0x2c, 0x50]
            (fun off ho => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl
              · exact hven_top1
              · exact hven_top2)
            (by decide +kernel)))
        (fun d hd hle => by
          simp only [compareSelectTailHints, mlkemV5CtCompareSelect_hints, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, compareCiphertextsSpec,
              compare32Spec]
          · simp at hle)
        (fun d hd => by
          simp only [compareSelectTailHints, mlkemV5CtCompareSelect_hints, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, compareCiphertextsSpec,
              compare32Spec]
          · simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, selectSharedSecretSpec,
              selectCt32Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [compareSelectTailHints, mlkemV5CtCompareSelect_hints, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
          · refine ⟨rfl, rfl, ?_⟩
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3, a4, a5, a6], _ =>
          dsimp only
          ipm enter as [hCtx, pure hpre, hCtL, hCtR, hSsL, hSsR, hUn]
          ipm exit
          obtain ⟨hn1, hn63, hctL, hctR, hssL, hssR, ha2, ha4⟩ := hpre
          subst ha2 ha4
          prog_inline; intro _ _
          prog_steps
          prog_ext_call! => r0
          ipm enter as [[hCtL, hCtR, pure hr0], _hEmp, [[hCtx, hSsL], hSsR], hUn]
          ipm exit
          prog_steps
          prog_ext_call! => _
          dsimp only [matchGprList]
          rw [hr0]
          have hsel :
              (BitVec.truncate 8
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 (if (lhsCt == rhsCt) = true then (0#64 : BitVec 64) else 1#64))) == 0#8) =
              (lhsCt == rhsCt) := by
            rcases lhsCt == rhsCt <;> rfl
          rw [hsel]
          sep_frame)

end LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
