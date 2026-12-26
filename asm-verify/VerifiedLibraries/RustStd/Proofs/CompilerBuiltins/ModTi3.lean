/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivContracts

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivRem
import VerifiedLibraries.RustStd.Generated.CompilerBuiltins.UmodTi3Decomp
import VerifiedLibraries.RustStd.Generated.CompilerBuiltins.ModTi3Decomp

/-!
# 128-Bit Modulo Proofs (`VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.ModTi3`)

ProofLib V5 (Tier 0 `MidProg`) machine-code proofs for `compiler_builtins` 128-bit modulo:
- `__umodti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)` (`umodti3Spec`, `umodti3_atom_ok`,
  `umodti3_closed_atom_ok`, `umodti3_sym_ok`)
- `__modti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)` (`modti3Spec`, `modti3_atom_ok`,
  `modti3_closed_atom_ok`, `modti3_sym_ok`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.CompilerBuiltins.UmodTi3Decomp
open VerifiedLibraries.RustStd.Generated.CompilerBuiltins.ModTi3Decomp

public section

/-- Full 128-bit unsigned modulo contract for `__umodti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)`. -/
@[expose] def umodti3Spec : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜u128OfPair rb.x2 rb.x3 ≠ 0#128⌝
  post := fun rb rb' =>
    let r := u128OfPair rb.x0 rb.x1 % u128OfPair rb.x2 rb.x3
    ⌜rb'.x0 = u128Lo r ∧ rb'.x1 = u128Hi r⌝

#derive_abi_frames umodti3Spec

/-- Full 128-bit signed remainder contract for `__modti3(n : (x0, x1), d : (x2, x3)) -> (x0, x1)`.
    Note that `BitVec.srem (BitVec.intMin 128) (-1#128) = 0#128`, matching the compiled
    `__modti3` implementation (`|INT128_MIN| % |-1| = 2^127 % 1 = 0`, `-0 = 0`), so `d ≠ 0#128`
    is the sole precondition. -/
@[expose] def modti3Spec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜u128OfPair rb.x2 rb.x3 ≠ 0#128⌝
  post := fun rb rb' =>
    let r := BitVec.srem (u128OfPair rb.x0 rb.x1) (u128OfPair rb.x2 rb.x3)
    ⌜rb'.x0 = u128Lo r ∧ rb'.x1 = u128Hi r⌝

#derive_abi_frames modti3Spec

end

/-! ## Shared `u128_div_rem` `sret` V5 Adapter & Helpers -/

private def u128DivRemPre (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [_, _, dLo, dHi] =>
      ⌜u128OfPair dLo dHi ≠ 0#128 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 32
  | _ => ⌜False⌝

private def u128DivRemPost (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [nLo, nHi, dLo, dHi] =>
      let n := u128OfPair nLo nHi
      let d := u128OfPair dLo dHi
      let q := n / d
      let r := n % d
      ptsToU64 sretPtr .full (u128Lo q) ∗
      ptsToU64 (sretPtr + 8#64) .full (u128Hi q) ∗
      ptsToU64 (sretPtr + 16#64) .full (u128Lo r) ∗
      ptsToU64 (sretPtr + 24#64) .full (u128Hi r)
  | _ => ⌜False⌝

private abbrev u128DivRemV4Spec : V4CallSpec SepProp :=
  mkV4SretSpec 1 4 u128DivRemPre u128DivRemPost

private def umodti3V4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 0 4 2
    (fun | [_, _, dLo, dHi] => ⌜u128OfPair dLo dHi ≠ 0#128⌝ | _ => ⌜False⌝)
    (fun | [nLo, nHi, dLo, dHi], [r0, r1] =>
             let r := u128OfPair nLo nHi % u128OfPair dLo dHi
             ⌜r0 = u128Lo r ∧ r1 = u128Hi r⌝
         | _, _ => ⌜False⌝)

private def modti3V4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 0 4 2
    (fun | [_, _, dLo, dHi] => ⌜u128OfPair dLo dHi ≠ 0#128⌝ | _ => ⌜False⌝)
    (fun | [nLo, nHi, dLo, dHi], [r0, r1] =>
             let r := BitVec.srem (u128OfPair nLo nHi) (u128OfPair dLo dHi)
             ⌜r0 = u128Lo r ∧ r1 = u128Hi r⌝
         | _, _ => ⌜False⌝)

private theorem matchGprList_4_wp {pre : List (BitVec 64) → SepProp}
    {post : List (BitVec 64) → List Val → SepProp}
    {F : List Val → (List Val → SepProp) → SepProp} (args : List Val)
    (h : ∀ x0 x1 x2 x3 : BitVec 64,
      pre [x0, x1, x2, x3] ⊢
        F [Val.int .w64 x0, Val.int .w64 x1, Val.int .w64 x2, Val.int .w64 x3]
          (fun rets => post [x0, x1, x2, x3] rets)) :
    matchGprList 4 args pre ⊢ F args (fun rets => matchGprList 4 args (fun xs => post xs rets)) := by
  match args with
  | [Val.int .w64 x0, Val.int .w64 x1, Val.int .w64 x2, Val.int .w64 x3] =>
      exact h x0 x1 x2 x3
  | [] => exact pure_elim False.elim
  | [Val.int .w64 _] => exact pure_elim False.elim
  | [Val.int .w64 _, Val.int .w64 _] => exact pure_elim False.elim
  | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 _] => exact pure_elim False.elim
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: _ :: _ =>
      exact pure_elim False.elim
  | Val.int .w8 _ :: _ | Val.int .w16 _ :: _ | Val.int .w32 _ :: _
  | Val.v128 _ :: _ | Val.bool _ :: _ => exact pure_elim False.elim
  | Val.int .w64 _ :: Val.int .w8 _ :: _ | Val.int .w64 _ :: Val.int .w16 _ :: _
  | Val.int .w64 _ :: Val.int .w32 _ :: _ | Val.int .w64 _ :: Val.v128 _ :: _
  | Val.int .w64 _ :: Val.bool _ :: _ => exact pure_elim False.elim
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w8 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w16 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w32 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.v128 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.bool _ :: _ => exact pure_elim False.elim
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w8 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w16 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w32 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.v128 _ :: _
  | Val.int .w64 _ :: Val.int .w64 _ :: Val.int .w64 _ :: Val.bool _ :: _ =>
      exact pure_elim False.elim

private theorem alloca_32_unpack (ab : AllocaId → BitVec 64) {Q : SepProp}
    (h : (ab 0).toNat + 32 ≤ 2 ^ 64 → ptsToUninit (ab 0) 32 ⊢ Q) :
    (emp ∗ midAllocaRes «IPM».instIpmLogicAtomSep [{ size := 32, align := 16 }] ab) ⊢ Q := by
  rw [midAllocaRes_singleton]
  change (emp ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp)) ⊢ Q
  exact Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32)
    (pure_sepConj_elim_left h)

private theorem reclaim_4_u64_to_alloca32 (ab : AllocaId → BitVec 64)
    (v0 v1 v2 v3 : BitVec 64) (hBound : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    ((ptsToU64 (ab 0) .full v0 ∗ ptsToU64 (ab 0 + 8#64) .full v1 ∗
      ptsToU64 (ab 0 + 16#64) .full v2 ∗ ptsToU64 (ab 0 + 24#64) .full v3) ∗ emp) ⊢
      |==> (midAllocaRes «IPM».instIpmLogicAtomSep [{ size := 32, align := 16 }] ab ∗ emp) := by
  prog_reclaim

/-! ## Pure 128-bit Signed Remainder Lemmas -/

private theorem u128OfPair_msb (lo hi : BitVec 64) :
    (u128OfPair lo hi).msb = hi.msb := by
  unfold u128OfPair
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
  simp

private theorem u128_abs_ne_zero (d : BitVec 128) (hd : d ≠ 0#128) :
    (if d.msb then -d else d) ≠ 0#128 := by
  cases h : d.msb <;> simpa using hd

private theorem u128_srem_eq (n d : BitVec 128) :
    (if n.msb then -((if n.msb then -n else n) % (if d.msb then -d else d))
     else (if n.msb then -n else n) % (if d.msb then -d else d)) =
    BitVec.srem n d := by
  unfold BitVec.srem
  cases hn : n.msb <;> cases hd : d.msb <;> simp

private theorem sshiftRight_63 (x : BitVec 64) :
    x.sshiftRight 63 = if x.msb then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬(64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have hlt : 63 + 0 < 64 := by decide
    simp only [hlt, ↓reduceIte, Nat.add_zero]
    rw [← BitVec.msb_eq_getLsbD_last]
    cases x.msb
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_allOnes]; rfl
  · have hge : ¬(63 + i < 64) := by omega
    simp only [hge, ↓reduceIte]
    cases x.msb
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_allOnes]; simp [hi]

private theorem u128_neg_pair_eq (lo hi : BitVec 64) :
    u128OfPair (-lo) (0#64 - hi - (if lo = 0#64 then 0#64 else 1#64)) = -(u128OfPair lo hi) := by
  apply BitVec.eq_of_toNat_eq
  rw [u128OfPair_toNat, BitVec.toNat_neg, BitVec.toNat_neg, u128OfPair_toNat]
  have hlo := lo.isLt
  have hhi := hi.isLt
  by_cases h0 : lo = 0#64
  · subst h0
    simp only [BitVec.toNat_zero, ↓reduceIte, BitVec.sub_zero, BitVec.zero_sub, BitVec.toNat_neg,
      Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    by_cases hhi0 : hi.toNat = 0
    · simp [hhi0]
    · have h1 : (2 ^ 64 - hi.toNat) % 2 ^ 64 = 2 ^ 64 - hi.toNat := by omega
      have h2 : (2 ^ 128 - 2 ^ 64 * hi.toNat) % 2 ^ 128 = 2 ^ 128 - 2 ^ 64 * hi.toNat := by omega
      rw [h1, h2]
      have hpow : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      omega
  · have hloPos : 0 < lo.toNat := by
      rcases Nat.eq_zero_or_pos lo.toNat with hz | hp
      · exact False.elim (h0 (BitVec.eq_of_toNat_eq hz))
      · exact hp
    simp only [h0, ↓reduceIte, BitVec.zero_sub, BitVec.toNat_sub, BitVec.toNat_neg,
      BitVec.toNat_ofNat]
    have hloNeg : (2 ^ 64 - lo.toNat) % 2 ^ 64 = 2 ^ 64 - lo.toNat := by omega
    have h128Neg : (2 ^ 128 - (lo.toNat + 2 ^ 64 * hi.toNat)) % 2 ^ 128 =
        2 ^ 128 - (lo.toNat + 2 ^ 64 * hi.toNat) := by omega
    rw [hloNeg, h128Neg]
    by_cases hhi0 : hi.toNat = 0
    · simp only [hhi0, Nat.sub_zero, Nat.mod_self, Nat.mul_zero]
      have hpow : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      have hsub : (2 ^ 64 - 1 % 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - 1 := by decide
      rw [hsub]
      omega
    · have hhiNeg : (2 ^ 64 - hi.toNat) % 2 ^ 64 = 2 ^ 64 - hi.toNat := by omega
      rw [hhiNeg]
      have hhiSub : (2 ^ 64 - 1 % 2 ^ 64 + (2 ^ 64 - hi.toNat)) % 2 ^ 64 =
          2 ^ 64 - hi.toNat - 1 := by omega
      rw [hhiSub]
      have hpow : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
      omega

private theorem u128_abs_pair_eq (lo hi : BitVec 64) :
    u128OfPair ((lo ^^^ hi.sshiftRight 63) - hi.sshiftRight 63)
      (evalSbb W.w64 (hi ^^^ hi.sshiftRight 63) (hi.sshiftRight 63)
        ((lo ^^^ hi.sshiftRight 63).ult (hi.sshiftRight 63))) =
    if (u128OfPair lo hi).msb then -(u128OfPair lo hi) else u128OfPair lo hi := by
  rw [u128OfPair_msb, sshiftRight_63]
  cases hmsb : hi.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, BitVec.sub_zero]
    have hult : lo.ult 0#64 = false := by simp [BitVec.ult]
    rw [hult]
    simp [evalSbb]
  · simp only [↓reduceIte, BitVec.xor_allOnes]
    have hall : BitVec.allOnes 64 = -1#64 := by decide
    have hloEq : ~~~lo - BitVec.allOnes 64 = -lo := by
      rw [hall, BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_eq_not_add]
    have hult : (~~~lo).ult (BitVec.allOnes 64) = decide (lo ≠ 0#64) := by
      rw [BitVec.ult]
      have hnot : (~~~lo).toNat = 2 ^ 64 - 1 - lo.toNat := by
        rw [BitVec.toNat_not]
      have hallN : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
      rw [hnot, hallN]
      have hlt := lo.isLt
      by_cases h0 : lo = 0#64
      · subst h0; simp
      · have hpos : 0 < lo.toNat := by
          rcases Nat.eq_zero_or_pos lo.toNat with hz | hp
          · exact False.elim (h0 (BitVec.eq_of_toNat_eq hz))
          · exact hp
        simp [h0, show 2 ^ 64 - 1 - lo.toNat < 2 ^ 64 - 1 by omega]
    have hhiEq : evalSbb W.w64 (~~~hi) (BitVec.allOnes 64) (decide (lo ≠ 0#64)) =
        0#64 - hi - (if lo = 0#64 then 0#64 else 1#64) := by
      unfold evalSbb
      rw [hall]
      have hneg : ~~~hi - (-1#64) = 0#64 - hi := by
        rw [BitVec.zero_sub, BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_eq_not_add]
      rw [hneg]
      by_cases h0 : lo = 0#64 <;> simp [h0]
    rw [hloEq, hult, hhiEq]
    exact u128_neg_pair_eq lo hi

private theorem u128_neg_lo_hi (r : BitVec 128) :
    0#64 - u128Lo r = u128Lo (-r) ∧
    evalSbb W.w64 0#64 (u128Hi r) ((0#64 : BitVec 64).ult (u128Lo r)) = u128Hi (-r) := by
  have hPair : u128OfPair (0#64 - u128Lo r)
      (evalSbb W.w64 0#64 (u128Hi r) ((0#64 : BitVec 64).ult (u128Lo r))) = -r := by
    have hult : (0#64 : BitVec 64).ult (u128Lo r) = decide (u128Lo r ≠ 0#64) := by
      rw [BitVec.ult]
      by_cases h0 : u128Lo r = 0#64
      · simp [h0]
      · have hpos : 0 < (u128Lo r).toNat := by
          rcases Nat.eq_zero_or_pos (u128Lo r).toNat with hz | hp
          · exact False.elim (h0 (BitVec.eq_of_toNat_eq hz))
          · exact hp
        simp [h0, hpos]
    rw [hult]
    have hlo : 0#64 - u128Lo r = -(u128Lo r) := BitVec.zero_sub _
    have hhi : evalSbb W.w64 0#64 (u128Hi r) (decide (u128Lo r ≠ 0#64)) =
        0#64 - u128Hi r - (if u128Lo r = 0#64 then 0#64 else 1#64) := by
      unfold evalSbb
      by_cases h0 : u128Lo r = 0#64 <;> simp [h0]
    rw [hlo, hhi, u128_neg_pair_eq, u128OfPair_lo_hi]
  exact ⟨by rw [← hPair, u128Lo_ofPair], by rw [← hPair, u128Hi_ofPair]⟩

private theorem slt_zero_eq_msb (x : BitVec 64) :
    x.slt 0#64 = x.msb := by
  rw [BitVec.slt, BitVec.toInt_zero, BitVec.toInt_eq_msb_cond]
  have hx := x.isLt
  cases x.msb <;> simp <;> omega

/-! ## Public Atom & Symbol Theorems -/

public section

/-- Parametric-callee ProofLib V5 machine-code theorem for `__umodti3`. -/
theorem umodti3_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded umodti3Atom pl)
    (hven : ctx ⊢ ABI.V2.AtomVeneersLoaded umodti3Atom pl)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.atomAddr umodti3Atom.id) ctx umodti3Spec := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 0 then pl.symAddr u128DivRemSym else pl.atomAddr umodti3Atom.id
  let stackOf : SymId → Nat := fun s => if s = 0 then 0 else 48
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr umodti3_ccTable).withCall 0 1 u128DivRemV4Spec
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_empty symAddr umodti3_ccTable stackOf)
      rfl (callConvToCallSig?_aapcs64Sret 4 0 .sysv (by omega))
      (fnSpecAt_of_abiCallOk_sret (Nat.le_refl 0)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hdiv)
  have hCore : AbiCallOk onExit (ext.symAddr 1) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 4 2 0 0 false) 48 umodti3V4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (fn := umodti3_l2)
      hExt rfl (callConvToCallSig?_aapcs64C 4 2 48 .sysv (by omega) (by omega))
      (fun envCtx _ _ _ hEnv =>
        umodti3_lowerSound onExit pl ctx envCtx hcode hven fun desc calleeCc sig sp hMem hLk hSig hCall => by
          simp only [umodti3_hints, List.mem_singleton] at hMem
          subst hMem
          refine ⟨rfl, ?_⟩
          have h := hEnv 0 1 calleeCc sig sp hLk hSig hCall
          have hAddr : ext.symAddr 0 = pl.symAddr u128DivRemSym := rfl
          rw [hAddr] at h
          simpa [LinkPlacement.resolveTarget, u128DivRemSym] using h)
      (fun args => ?_)
    dsimp only [umodti3V4Spec, mkV4GprSpec]
    refine matchGprList_4_wp args fun nLo nHi dLo dHi => ?_
    refine pure_elim fun hNe => ?_
    prog_inline
    intro ab _
    refine alloca_32_unpack ab fun hBound => ?_
    prog_steps
    prog_ext_call! => _
    prog_steps
    prog_reclaim
    dsimp only [matchGprList]
    exact pure_intro ⟨rfl, rfl⟩
  exact hCore

/-- Closed turnkey ProofLib V5 machine-code theorem for `__umodti3`, discharging
    `u128_div_rem` via `u128_div_rem_sym_ok`. -/
theorem umodti3_closed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded umodti3Atom pl)
    (hven : ctx ⊢ ABI.V2.AtomVeneersLoaded umodti3Atom pl)
    (hcode_div : ctx ⊢ CodeAtomLoaded
      rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl)
    (hsym_div : pl.symAddr u128DivRemSym =
      pl.atomAddr rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom.id) :
    AbiCallOk onExit (pl.atomAddr umodti3Atom.id) ctx umodti3Spec :=
  umodti3_atom_ok hcode hven (AbiCallOk.mono_ctx hcode_div (u128_div_rem_sym_ok hsym_div))

#derive_fn_specs sym "__umodti3" from umodti3_closed_atom_ok as umodti3_sym_ok

/-- Parametric-callee ProofLib V5 machine-code theorem for `__modti3`. -/
theorem modti3_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded modti3Atom pl)
    (hven : ctx ⊢ ABI.V2.AtomVeneersLoaded modti3Atom pl)
    (hdiv : AbiCallOk onExit (pl.symAddr u128DivRemSym) ctx u128DivRemSpec) :
    AbiCallOk onExit (pl.atomAddr modti3Atom.id) ctx modti3Spec := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 0 then pl.symAddr u128DivRemSym else pl.atomAddr modti3Atom.id
  let stackOf : SymId → Nat := fun s => if s = 0 then 0 else 64
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr modti3_ccTable).withCall 0 1 u128DivRemV4Spec
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall
      (arm64ExtSound_empty symAddr modti3_ccTable stackOf)
      rfl (callConvToCallSig?_aapcs64Sret 4 0 .sysv (by omega))
      (fnSpecAt_of_abiCallOk_sret (Nat.le_refl 0)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hdiv)
  have hCore : AbiCallOk onExit (ext.symAddr 1) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 4 2 0 0 false) 64 modti3V4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (fn := modti3_l2)
      hExt rfl (callConvToCallSig?_aapcs64C 4 2 64 .sysv (by omega) (by omega))
      (fun envCtx _ _ _ hEnv =>
        modti3_lowerSound onExit pl ctx envCtx hcode hven fun desc calleeCc sig sp hMem hLk hSig hCall => by
          simp only [modti3_hints, List.mem_singleton] at hMem
          subst hMem
          refine ⟨rfl, ?_⟩
          have h := hEnv 0 1 calleeCc sig sp hLk hSig hCall
          have hAddr : ext.symAddr 0 = pl.symAddr u128DivRemSym := rfl
          rw [hAddr] at h
          simpa [LinkPlacement.resolveTarget, u128DivRemSym] using h)
      (fun args => ?_)
    dsimp only [modti3V4Spec, mkV4GprSpec]
    refine matchGprList_4_wp args fun nLo nHi dLo dHi => ?_
    refine pure_elim fun hNe => ?_
    prog_inline
    intro ab _
    refine alloca_32_unpack ab fun hBound => ?_
    prog_steps
    generalize hNLo : (nLo ^^^ nHi.sshiftRight 63) - nHi.sshiftRight 63 = aNLo
    generalize hNHi : evalSbb W.w64 (nHi ^^^ nHi.sshiftRight 63) (nHi.sshiftRight 63)
      ((nLo ^^^ nHi.sshiftRight 63).ult (nHi.sshiftRight 63)) = aNHi
    generalize hDLo : (dLo ^^^ dHi.sshiftRight 63) - dHi.sshiftRight 63 = aDLo
    generalize hDHi : evalSbb W.w64 (dHi ^^^ dHi.sshiftRight 63) (dHi.sshiftRight 63)
      ((dLo ^^^ dHi.sshiftRight 63).ult (dHi.sshiftRight 63)) = aDHi
    have hAbsN : u128OfPair aNLo aNHi =
        if (u128OfPair nLo nHi).msb then -(u128OfPair nLo nHi) else u128OfPair nLo nHi := by
      rw [← hNLo, ← hNHi]; exact u128_abs_pair_eq nLo nHi
    have hAbsD : u128OfPair aDLo aDHi =
        if (u128OfPair dLo dHi).msb then -(u128OfPair dLo dHi) else u128OfPair dLo dHi := by
      rw [← hDLo, ← hDHi]; exact u128_abs_pair_eq dLo dHi
    have hAbsDNe : u128OfPair aDLo aDHi ≠ 0#128 := by
      rw [hAbsD]; exact u128_abs_ne_zero _ hNe
    refine wpProgOps_call_ext_sret (sretPtr := ab 0) (xs := [aNLo, aNHi, aDLo, aDHi]) (F := emp)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
      (by
        dsimp only [u128DivRemPre]
        exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 32 ∗ emp)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hAbsDNe, hBound⟩ (Entails.refl _))))
      ?_
    dsimp only [u128DivRemPost]
    prog_steps
    have hPost :
        (if nHi.slt 0#64 = true then 0#64 - u128Lo (u128OfPair aNLo aNHi % u128OfPair aDLo aDHi)
         else u128Lo (u128OfPair aNLo aNHi % u128OfPair aDLo aDHi)) =
          u128Lo (BitVec.srem (u128OfPair nLo nHi) (u128OfPair dLo dHi)) ∧
        (if nHi.slt 0#64 = true then
           evalSbb W.w64 0#64 (u128Hi (u128OfPair aNLo aNHi % u128OfPair aDLo aDHi))
             ((0#64 : BitVec 64).ult (u128Lo (u128OfPair aNLo aNHi % u128OfPair aDLo aDHi)))
         else u128Hi (u128OfPair aNLo aNHi % u128OfPair aDLo aDHi)) =
          u128Hi (BitVec.srem (u128OfPair nLo nHi) (u128OfPair dLo dHi)) := by
      rw [hAbsN, hAbsD, slt_zero_eq_msb]
      let r := (if (u128OfPair nLo nHi).msb then -(u128OfPair nLo nHi) else u128OfPair nLo nHi) %
               (if (u128OfPair dLo dHi).msb then -(u128OfPair dLo dHi) else u128OfPair dLo dHi)
      have hNeg := u128_neg_lo_hi r
      change (if nHi.msb = true then 0#64 - u128Lo r else u128Lo r) = _ ∧
        (if nHi.msb = true then evalSbb W.w64 0#64 (u128Hi r) ((0#64 : BitVec 64).ult (u128Lo r)) else u128Hi r) = _
      rw [hNeg.1, hNeg.2, ← u128_srem_eq]
      cases hn : nHi.msb <;> simp [r, u128OfPair_msb, hn]
    refine Entails.trans ?_ (bupd_mono (sepConj_mono_right _ (by
      dsimp only [matchGprList]; exact (pure_intro hPost : emp ⊢ _))))
    exact reclaim_4_u64_to_alloca32 ab _ _ _ _ hBound
  exact hCore

/-- Closed turnkey ProofLib V5 machine-code theorem for `__modti3`, discharging
    `u128_div_rem` via `u128_div_rem_sym_ok`. -/
theorem modti3_closed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded modti3Atom pl)
    (hven : ctx ⊢ ABI.V2.AtomVeneersLoaded modti3Atom pl)
    (hcode_div : ctx ⊢ CodeAtomLoaded
      rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom pl)
    (hsym_div : pl.symAddr u128DivRemSym =
      pl.atomAddr rNvNtNtCs2CEOJDvxtsK_17compiler_builtins3int19specialized_div_rem12u128_div_remAtom.id) :
    AbiCallOk onExit (pl.atomAddr modti3Atom.id) ctx modti3Spec :=
  modti3_atom_ok hcode hven (AbiCallOk.mono_ctx hcode_div (u128_div_rem_sym_ok hsym_div))

#derive_fn_specs sym "__modti3" from modti3_closed_atom_ok as modti3_sym_ok

end

end VerifiedLibraries.RustStd
