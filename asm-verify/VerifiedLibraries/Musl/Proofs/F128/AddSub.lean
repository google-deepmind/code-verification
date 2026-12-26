/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128Addf128V4
import VerifiedLibraries.Musl.Generated.F128Addtf3V4

/-!
# IEEE-754 `binary128` Addition & Subtraction (`add_f128`, `__addtf3`, `__subtf3`)

Full IEEE-754 total-correctness machine-code proofs (ProofLib V5 `MidProg`) for Zig 0.17.1
`compiler_rt` `binary128` addition and subtraction over all `BitVec 128` inputs (normals,
subnormals, signed zeros, infinities, and NaNs):
- `add_f128` (`addf128CanonAtom`, 258 insns, 2 `.rodata` atoms `cst16ZeroCanonAtom` and
  `cst16QnanCanonAtom`)
- `__addtf3` (`addtf3CanonAtom`, 4 insns, tail-calls `add_f128`)
- `__subtf3` (`subtf3CanonAtom`, 11 insns, flips bit 127 of `q1` and tail-calls `add_f128`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Addf128V4
open VerifiedLibraries.Musl.Generated.F128Addtf3V4

/-! ## 1. Public `AbiSpec` Definitions -/

public section

/-- AAPCS64 specification for `compiler_rt.addf3.add_f128`: computes `f128Add v0 v1` (IEEE-754
    `binary128` RNE addition) into `v0`, using at most `144` bytes of stack. -/
@[expose] def addf128Spec : AbiSpec where
  stackNeed := 144
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Add rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- AAPCS64 specification for `__addtf3`: computes `f128Add v0 v1` into `v0`, using at most `160`
    bytes of stack (`16` B wrapper frame + `144` B `add_f128` callee stack). -/
@[expose] def addtf3Spec : AbiSpec where
  stackNeed := 160
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Add rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- AAPCS64 specification for `__subtf3`: computes `f128Sub v0 v1` into `v0`, using at most `144`
    bytes of stack (wrapper pops its `32` B frame before tail-calling `add_f128`). -/
@[expose] def subtf3Spec : AbiSpec where
  stackNeed := 144
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Sub rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

end

/-! ## 2. Template Transport & Pure Helpers -/

private theorem atomVeneersLoaded_of_matchesCodeAtomTemplate
    {idMap : AtomId → AtomId} {canon atom : CodeAtom} {pl : LinkPlacement}
    (hMatch : matchesCodeAtomTemplate idMap canon atom = true) :
    AtomVeneersLoaded atom pl ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
  unfold matchesCodeAtomTemplate at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨hId, _⟩, hRelocs⟩, _⟩, _⟩ := hMatch
  unfold AtomVeneersLoaded
  refine pers_mono ?_
  refine sepForall_intro fun r => sepForall_intro fun v => ?_
  refine sepImp_intro (pure_sepConj_elim_right fun ⟨hMem, hKind, hVen⟩ => ?_)
  have hMem' : remapReloc idMap r ∈ atom.relocs := by
    rw [hRelocs]; exact List.mem_map_of_mem hMem
  have hVen' : pl.veneerAt atom.id (remapReloc idMap r).offset = some v := by
    simpa [remapAtomPlacement, remapReloc, hId] using hVen
  have hRes : (remapAtomPlacement idMap pl).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc idMap r).target (remapReloc idMap r).addend := by
    cases hr : r.target <;>
      simp [hr, remapAtomPlacement, remapReloc, remapTargetRef,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hRes]
  have hCond : (remapReloc idMap r) ∈ atom.relocs ∧
      ((remapReloc idMap r).kind = .call26 ∨ (remapReloc idMap r).kind = .jump26) ∧
      pl.veneerAt atom.id (remapReloc idMap r).offset = some v :=
    ⟨hMem', hKind, hVen'⟩
  refine Entails.trans (sepForall_elim _ (remapReloc idMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (pure_sepConj_intro_right hCond Entails.rfl) ?_
  exact sepImp_elim Entails.rfl

private theorem f128IsNaN_iff_unpackFp_nan (x : BitVec 128) :
    f128IsNaN x = true ↔ ∃ s, fpFormat128.unpackFp x = .nan s := by
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hunp : fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then AsmCore.UnpackedFp.inf ((x.toNat >>> 127 &&& 1) != 0)
        else AsmCore.UnpackedFp.nan (((f128Mant x).toNat >>> 111 &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        AsmCore.UnpackedFp.zero ((x.toNat >>> 127 &&& 1) != 0)
      else
        let (s, sig, exp2) := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite s sig exp2 := by
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw
    dsimp only [fpFormat128, AsmCore.FpFormat.maxExp]
    change (if (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) == 32767 then
        if (x.toNat &&& ((1 <<< 112) - 1)) == 0 then AsmCore.UnpackedFp.inf ((x.toNat >>> 127 &&& 1) != 0)
        else AsmCore.UnpackedFp.nan ((((x.toNat &&& ((1 <<< 112) - 1)) >>> 111) &&& 1) == 0)
      else if (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) == 0 && (x.toNat &&& ((1 <<< 112) - 1)) == 0 then
        AsmCore.UnpackedFp.zero ((x.toNat >>> 127 &&& 1) != 0)
      else
        let (s, sig, exp2) := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite s sig exp2) = _
    rw [h1, h2]
    rfl
  rw [hunp]
  unfold f128IsNaN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨he, hm⟩
    have he' : (f128Exp x).toNat = 32767 := by rw [he]; rfl
    have hm' : (f128Mant x).toNat ≠ 0 := fun h0 => hm (BitVec.eq_of_toNat_eq h0)
    refine ⟨((f128Mant x).toNat >>> 111 &&& 1) == 0, ?_⟩
    simp [he', hm']
  · rintro ⟨s, hs⟩
    by_cases he : (f128Exp x).toNat = 32767
    · by_cases hm : (f128Mant x).toNat = 0
      · simp [he, hm] at hs
      · exact ⟨BitVec.eq_of_toNat_eq he, fun h0 => hm (by rw [h0]; rfl)⟩
    · simp only [he, ↓reduceIte] at hs
      split at hs <;> cases hs

private theorem f128IsNaN_or_quiet (x : BitVec 128) (hx : f128IsNaN x = true) :
    f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
  unfold f128IsNaN f128Exp f128Mant at hx ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx ⊢
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hxe := congrArg BitVec.toNat hx.1
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at hxe ⊢
    have hq : (BitVec.ofNat 128 (1 <<< 111)).toNat = 2 ^ 111 := by decide
    rw [hq, ← hxe]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < 15
    · simp [hi]
    · simp [hi]
  · intro h0
    have h0' := congrArg (fun v : BitVec 112 => v.getLsbD 111) h0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0'
    simp at h0'

private theorem fpProcessNaNs2_isNaN_of_some {a b res : BitVec 128}
    (h : fpProcessNaNs2 fpFormat128 a b = some res) : f128IsNaN res = true := by
  unfold fpProcessNaNs2 at h
  cases ha : fpFormat128.unpackFp a with
  | nan sa =>
    cases sa
    · cases hb : fpFormat128.unpackFp b with
      | nan sb =>
        cases sb
        · rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan a).2 ⟨false, ha⟩
        · rw [ha, hb] at h; cases h; exact f128IsNaN_or_quiet b ((f128IsNaN_iff_unpackFp_nan b).2 ⟨true, hb⟩)
      | _ => rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan a).2 ⟨false, ha⟩
    · rw [ha] at h; cases h
      exact f128IsNaN_or_quiet a ((f128IsNaN_iff_unpackFp_nan a).2 ⟨true, ha⟩)
  | _ =>
    cases hb : fpFormat128.unpackFp b with
    | nan sb =>
      cases sb
      · rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan b).2 ⟨false, hb⟩
      · rw [ha, hb] at h; cases h; exact f128IsNaN_or_quiet b ((f128IsNaN_iff_unpackFp_nan b).2 ⟨true, hb⟩)
    | _ => rw [ha, hb] at h; cases h

private theorem fpProcessNaNs2_isSome_iff (a b : BitVec 128) :
    (fpProcessNaNs2 fpFormat128 a b).isSome = (f128IsNaN a || f128IsNaN b) := by
  have haN := f128IsNaN_iff_unpackFp_nan a
  have hbN := f128IsNaN_iff_unpackFp_nan b
  unfold fpProcessNaNs2
  cases ha : fpFormat128.unpackFp a with
  | nan sa =>
    have hA : f128IsNaN a = true := haN.2 ⟨sa, ha⟩
    cases sa
    · cases hb : fpFormat128.unpackFp b with
      | nan sb => cases sb <;> rw [hA] <;> rfl
      | inf _ | zero _ | finite _ _ _ => rw [hA]; rfl
    · rw [hA]; rfl
  | inf _ | zero _ | finite _ _ _ =>
    have hA : f128IsNaN a = false := by
      cases h : f128IsNaN a; · rfl
      · obtain ⟨_, hs⟩ := haN.1 h; rw [ha] at hs; cases hs
    cases hb : fpFormat128.unpackFp b with
    | nan sb =>
      have hB : f128IsNaN b = true := hbN.2 ⟨sb, hb⟩
      cases sb <;> rw [hA, hB] <;> rfl
    | inf _ | zero _ | finite _ _ _ =>
      have hB : f128IsNaN b = false := by
        cases h : f128IsNaN b; · rfl
        · obtain ⟨_, hs⟩ := hbN.1 h; rw [hb] at hs; cases hs
      rw [hA, hB]; rfl

private theorem f128Sub_eq_f128Add_neg_rel (a b r : BitVec 128)
    (h : F128ResultEq (f128Add a (f128Neg b)) r) :
    F128ResultEq (f128Sub a b) r := by
  have hNeg : fpNegPure fpFormat128 b = f128Neg b := rfl
  unfold F128ResultEq at h ⊢
  unfold f128Sub fpSubRN
  unfold f128Add fpAddRN at h
  cases hNaN : fpProcessNaNs2 fpFormat128 a b with
  | none =>
    rw [hNeg]
    exact h
  | some res =>
    have hResNaN : f128IsNaN res = true := fpProcessNaNs2_isNaN_of_some hNaN
    have hSome2 : (fpProcessNaNs2 fpFormat128 a (f128Neg b)).isSome = true := by
      rw [fpProcessNaNs2_isSome_iff, f128IsNaN_neg, ← fpProcessNaNs2_isSome_iff, hNaN]; rfl
    rcases Option.isSome_iff_exists.mp hSome2 with ⟨res2, hNaN2⟩
    have hRes2NaN : f128IsNaN res2 = true := fpProcessNaNs2_isNaN_of_some hNaN2
    simp only [hResNaN, ↓reduceIte]
    simp only [hNaN2, hRes2NaN, ↓reduceIte] at h
    exact h

private theorem leBytes128_flip_msb (b : BitVec 128) :
    (leBytes128 b).set 15 (((leBytes128 b).getD 15 0#8) ^^^ 0x80#8) =
      leBytes128 (f128Neg b) := by
  have h64 : ∀ (y : BitVec 64) (j : Nat) (hj : j < 8),
      (leBytes64 y)[j]'(by simp [leBytes64]; omega) = y.extractLsb' (8 * j) 8 := by
    intro y j hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      apply BitVec.eq_of_getLsbD_eq; intro t ht; simp [leBytes64, BitVec.getLsbD_extractLsb']
  have hbyte : ∀ (x : BitVec 128) (k : Nat) (hk : k < 16),
      (leBytes128 x)[k]'(by simp [leBytes128, leBytes64]; omega) = x.extractLsb' (8 * k) 8 := by
    intro x k hk
    unfold leBytes128
    by_cases hk8 : k < 8
    · rw [List.getElem_append_left (by simp [leBytes64]; omega), h64 _ k hk8]
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp only [BitVec.getLsbD_extractLsb']
      have h1 : 8 * k + t < 64 := by omega
      simp [ht, h1]
    · rw [List.getElem_append_right (by simp [leBytes64]; omega)]
      have hlen8 : (leBytes64 (x.extractLsb' 0 64)).length = 8 := by simp [leBytes64]
      simp only [hlen8]
      rw [h64 _ (k - 8) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp only [BitVec.getLsbD_extractLsb']
      have h1 : 8 * (k - 8) + t < 64 := by omega
      have h2 : 64 + (8 * (k - 8) + t) = 8 * k + t := by omega
      simp [ht, h1, h2]
  have hlen : (leBytes128 b).length = 16 := by simp [leBytes128, leBytes64]
  apply List.ext_getElem
  · simp [leBytes128, leBytes64]
  · intro i h1 h2
    have hi : i < 16 := by simp [leBytes128, leBytes64] at h1; omega
    have hNegXor : f128Neg b = b ^^^ (1#128 <<< 127) := rfl
    rw [List.getElem_set]
    by_cases hi15 : 15 = i
    · subst hi15
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hbyte b 15 (by omega), hbyte (f128Neg b) 15 (by omega), hNegXor]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
      by_cases hj7 : j = 7
      · subst hj7
        have h1 : (0x80#8 : BitVec 8).getLsbD 7 = true := by decide
        have h2 : (1#128 <<< 127 : BitVec 128).getLsbD 127 = true := by decide
        rw [h1, h2]; simp
      · have h1 : (0x80#8 : BitVec 8).getLsbD j = false := by
          have : ∀ k : Fin 7, (0x80#8 : BitVec 8).getLsbD k.val = false := by decide
          exact this ⟨j, by omega⟩
        have h2 : (1#128 <<< 127 : BitVec 128).getLsbD (8 * 15 + j) = false := by
          rw [BitVec.getLsbD_shiftLeft]
          have : ¬ (127 ≤ 8 * 15 + j) := by omega
          simp [this]
        rw [h1, h2]; simp
    · simp only [hi15, ↓reduceIte]
      rw [hbyte b i hi, hbyte (f128Neg b) i hi, hNegXor]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
      have h0 : (1#128 <<< 127 : BitVec 128).getLsbD (8 * i + j) = false := by
        rw [BitVec.getLsbD_shiftLeft]
        have : ¬ (127 ≤ 8 * i + j) := by omega
        simp [this]
      rw [h0, Bool.xor_false]

/-! ## 3. Wrapper Proofs: `__addtf3` and `__subtf3` (Parametric on `add_f128`) -/

private def addf128V4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.v128 _, .v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜F128ResultEq (f128Add a b) r⌝
    | _, _ => ⌜False⌝

private theorem addtf3_canon_of_addf128
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded addtf3CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded addtf3CanonAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv) :
    AbiCallOk onExit (pl.atomAddr addtf3CanonId) ctx addtf3Spec .sysv := by
  let extBase : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then pl.atomAddr addf128CanonId else pl.atomAddr addtf3CanonId
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := addtf3_ccTable }
  let ext : Arm64EnvCtx := extBase.withCall 0 1 (addf128V4Spec 1)
  let stackOf : SymId → Nat := fun s => if s == 0 then 144 else 160
  have hSig1 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hSig0 : callConvToCallSig? addtf3_cc 160 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 160 .sysv) := rfl
  have hAddFn : ctx ⊢ FnSpecAt onExit (ext.symAddr 0)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    refine abiCallOk_seam_fnSpecAt hSig1 (Nat.le_refl 144) ?_ ?_ hAddf128
    · intro rb; exact Entails.rfl
    · intro rb rb'; exact Entails.rfl
  have hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) .sysv = some sig' →
      ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp) := by
    intro s cId c sig' sp hCall hLk hSig'
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hFalse
    · have hC : c = addf128_cc := by
        change addtf3_ccTable.lookup 1 = some c at hLk
        have h1 : addtf3_ccTable.lookup 1 = some addf128_cc := rfl
        rw [h1] at hLk; exact Option.some.inj hLk.symm
      subst hC
      have hS : sig' = CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv := by
        change callConvToCallSig? addf128_cc 144 .sysv = some sig' at hSig'
        rw [hSig1] at hSig'; exact Option.some.inj hSig'.symm
      subst hS
      exact hAddFn
    · exact False.elim hFalse
  have hLk0 : ext.callConvs.lookup 0 = some addtf3_cc := rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx addtf3_cc (stackOf 1) .sysv addtf3_l2 := by
    intro envCtx hSym hInd hConv hEnv
    have hLow := addtf3_lowerSoundWith onExit pl ctx envCtx 144 (fun _ => 144) hCode hVen
      (by intro d hd; simp [addtf3_hints] at hd; subst hd; omega)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [addtf3_hints, List.mem_singleton] at hMem
        subst hMem
        refine ⟨rfl, ?_⟩
        dsimp only
        have hSym0 : ext.symAddr 0 = pl.resolveTarget (.atom addf128CanonId 0) 0 := by
          change pl.atomAddr addf128CanonId = pl.resolveTarget (.atom addf128CanonId 0) 0
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [← hSym0]
        exact hEnv 0 1 calleeCc sig spec hLk hSig hCall)
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr addtf3CanonId) ctx envCtx addtf3_cc 160 .sysv addtf3_l2
    exact hLow.forget
  have hAbi := abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (spec := addf128V4Spec 0)
    hExt hLk0 hSig0 hLower fun args => by
      match args with
      | [.v128 a, .v128 b] =>
        prog_inline
        intro ab _
        prog_enter
        dsimp only [wpOps]
        exact arm64WpProgTerm_tailCall_ext
          (F := emp)
          (spec := addf128V4Spec 1)
          rfl
          (Arm64EnvCtx.withCall_self ..)
          (by change emp ⊢ emp ∗ emp; sep_perm)
          (fun rets => by
            change ((addf128V4Spec 1).post [.v128 a, .v128 b] rets ∗ emp) ⊢
              (addf128V4Spec 0).post [.v128 a, .v128 b] rets
            dsimp only [addf128V4Spec]; sep_perm)
      | [] | [.int _ _] | [.bool _] | [.v128 _]
      | .int _ _ :: _ :: _ | .bool _ :: _ :: _
      | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _
      | .v128 _ :: .v128 _ :: _ :: _ =>
        exact pure_elim False.elim
  exact hAbi.conseq (Nat.le_refl 160) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

private theorem subtf3_canon_of_addf128
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded subtf3CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded subtf3CanonAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv) :
    AbiCallOk onExit (pl.atomAddr subtf3CanonId) ctx subtf3Spec .sysv := by
  have hSig1 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hAddFn : ctx ⊢ FnSpecAt onExit (pl.atomAddr addf128CanonId)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    refine abiCallOk_seam_fnSpecAt hSig1 (Nat.le_refl 144) ?_ ?_ hAddf128
    · intro rb; exact Entails.rfl
    · intro rb rb'; exact Entails.rfl
  have hTargetFn : ctx ⊢ FnSpecAt onExit
      (pl.callTargetAddend subtf3CanonId 0x28 (.atom addf128CanonId 0) 0)
      (V4CallSpec.toCallSpec (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) (addf128V4Spec 1)) := by
    have hRes : pl.resolveTarget (.atom addf128CanonId 0) 0 = pl.atomAddr addf128CanonId := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) ?_
    refine Entails.trans (sepConj_mono hVen hAddFn) ?_
    rw [← hRes]
    exact atomVeneersLoaded_callTargetAddend (atom := subtf3CanonAtom)
      (r := { offset := 0x28, kind := .jump26, target := .atom addf128CanonId 0, addend := 0 })
      (by decide) (Or.inr rfl)
  have hTargetOk : AbiCallOk onExit
      (pl.callTargetAddend subtf3CanonId 0x28 (.atom addf128CanonId 0) 0) ctx addf128Spec .sysv := by
    have hAbi1 := abiCallOk_of_fnSpecAt (ctx := ctx) hTargetFn
    exact hAbi1.conseq (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  sym_stack_alloc 32
  sym_steps 10
  sym_stack_free
  have hRel : relocSiteAt subtf3CanonAtom.relocs 0x28 =
      some { offset := 0x28, kind := .jump26, target := .atom addf128CanonId 0, addend := 0 } := by
    decide
  have hV1Flip : word128OfBytesLE
      (Pure.writeSlice (leBytes128 rb.simd.v1) 15
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                549755814016#64)))])
      0 = f128Neg rb.simd.v1 := by
    have hByte : BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
              549755814016#64))) =
        ((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8 := by
      have hRead : (Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8 =
          (leBytes128 rb.simd.v1).getD 15 0#8 := by
        unfold Pure.readSlice
        have hlen : (leBytes128 rb.simd.v1).length = 16 := by simp [leBytes128, leBytes64]
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [hRead]
      generalize ((leBytes128 rb.simd.v1).getD 15 0#8) = x
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : ∀ (k : Fin 8),
          (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 x ^^^ 549755814016#64)))).getLsbD k.val =
          (x ^^^ 0x80#8).getLsbD k.val := by
        intro ⟨k, hk⟩
        have hk32 : k < 32 := by omega
        have hk64 : k < 64 := by omega
        have hm : (549755814016#64 : BitVec 64).getLsbD k = (0x80#8 : BitVec 8).getLsbD k := by
          exact (by decide : ∀ j : Fin 8, (549755814016#64 : BitVec 64).getLsbD j.val = (0x80#8 : BitVec 8).getLsbD j.val) ⟨k, hk⟩
        change (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.setWidth 64 x ^^^ 549755814016#64)))).getLsbD k = _
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
          hk, hk32, hk64, decide_true, Bool.true_and, hm]
      exact this ⟨i, hi⟩
    rw [hByte]
    have hWr : Pure.writeSlice (leBytes128 rb.simd.v1) 15
        [((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8] =
        (leBytes128 rb.simd.v1).set 15 (((leBytes128 rb.simd.v1).getD 15 0#8) ^^^ 0x80#8) := by
      unfold Pure.writeSlice
      have hlen : (leBytes128 rb.simd.v1).length = 16 := by simp [leBytes128, leBytes64]
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        have hi : i < 16 := by simp [hlen] at h2; omega
        rw [List.getElem_set]
        by_cases hi15 : 15 = i
        · subst hi15
          have hdrop : (leBytes128 rb.simd.v1).drop (15 + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          simp only [List.length_cons, List.length_nil, Nat.zero_add, hdrop, List.append_nil,
            ↓reduceIte]
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        · have hlt : i < 15 := by omega
          have hdrop : (leBytes128 rb.simd.v1).drop (15 + 1) = [] := by
            rw [List.drop_eq_nil_iff]; omega
          simp only [List.length_cons, List.length_nil, Nat.zero_add, hdrop, List.append_nil,
            hi15, ↓reduceIte]
          rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    rw [hWr, leBytes128_flip_msb]
    exact word128OfBytesLE_leBytes128 (f128Neg rb.simd.v1)
  have hCs : CalleeSavedPreserved rb
      { rb with
        x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
            549755814016#64))
        simd := { rb.simd with
          v1 := word128OfBytesLE
            (Pure.writeSlice (leBytes128 rb.simd.v1) 15
              [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                  549755814016#64)))])
            0 } } := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre ?_
    (step_atom_tail_jump26_addend_conseq (R := emp) (rb0 := rb)
      (rb := { rb with
        x8 := BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
            549755814016#64))
        simd := { rb.simd with
          v1 := word128OfBytesLE
            (Pure.writeSlice (leBytes128 rb.simd.v1) 15
              [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 ((Pure.readSlice (leBytes128 rb.simd.v1) 15 1).getD 0 0#8) ^^^
                  549755814016#64)))])
            0 } })
      hCode hRel
      (by decide) rfl (by decide) (by decide)
      rfl hCs hsp (Nat.le_refl 144) hTargetOk
      fun rb' _ => ?_)
  · dsimp only [addf128Spec, subtf3Spec]
    sep_perm
  · dsimp only [addf128Spec, subtf3Spec]
    rw [hV1Flip]
    refine Entails.trans (by sep_perm :
        (StackBelow rb.sp 144 ∗ ⌜F128ResultEq (f128Add rb.simd.v0 (f128Neg rb.simd.v1)) rb'.simd.v0⌝ ∗ emp) ⊢
        (StackBelow rb.sp 144 ∗ ⌜F128ResultEq (f128Add rb.simd.v0 (f128Neg rb.simd.v1)) rb'.simd.v0⌝)) ?_
    refine pure_sepConj_elim_right fun hEq => ?_
    exact pure_sepConj_intro_right (f128Sub_eq_f128Add_neg_rel rb.simd.v0 rb.simd.v1 rb'.simd.v0 hEq) Entails.rfl

/-! ## 4. Pure `binary128` Decomposition, Guards, 128-Bit Shifts, & CLZ -/

private theorem nat_and_pow2_sub1 (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod n k

private theorem nat_or_shiftLeft_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hadd : (a <<< k) + b = a * 2 ^ k + b := by rw [Nat.shiftLeft_eq]
  rw [hadd]
  by_cases hi : i < k
  · have hlt : ¬ (k ≤ i) := by omega
    have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hk, show a * (2 ^ i * 2 ^ (k - i)) = 2 ^ i * (a * 2 ^ (k - i)) by
        rw [Nat.mul_left_comm]]
      exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
    have hpow2 : 2 ∣ 2 ^ (k - i) := by
      have h1 : k - i = (k - i - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases hpow2 with ⟨m, hm⟩
    simp only [hlt, decide_false, Bool.false_and, Bool.false_or, Nat.testBit,
      Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
    rw [hm, Nat.mul_left_comm a 2 m, Nat.mul_add_mod]
  · have hge : k ≤ i := by omega
    have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      have hi' : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hi', ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hb0, Bool.or_false]
    simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b = 0#64) ↔ (a = 0#64 ∧ b = 0#64) := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_xor_eq_zero_iff (a b : BitVec 64) :
    (a ^^^ b = 0#64) ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl; simp

private theorem nat_mul_add_eq_zero_iff {a b p : Nat} (hp : 0 < p) :
    a * p + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb0 : b = 0 := by omega
    have ha0 : a * p = 0 := by omega
    rcases Nat.mul_eq_zero.mp ha0 with h1 | h2
    · exact ⟨h1, hb0⟩
    · omega
  · rintro ⟨rfl, rfl⟩; simp

private theorem nat_lex_lt_iff {a1 a2 b1 b2 p : Nat} (ha2 : a2 < p) (hb2 : b2 < p) :
    a1 * p + a2 < b1 * p + b2 ↔ (a1 < b1 ∨ (a1 = b1 ∧ a2 < b2)) := by
  constructor
  · intro h
    by_cases hlt : a1 < b1
    · exact Or.inl hlt
    · by_cases heq : a1 = b1
      · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
      · exfalso
        have h1 : (b1 + 1) * p ≤ a1 * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
  · rintro (hlt | ⟨rfl, hlt2⟩)
    · have h1 : (a1 + 1) * p ≤ b1 * p := Nat.mul_le_mul_right p hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · omega

private theorem f128_decomp (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let hi := x.extractLsb' 64 64
    let absHi := hi &&& 0x7fffffffffffffff#64
    hi ++ lo = x ∧
    x.toNat = hi.toNat * 2 ^ 64 + lo.toNat ∧
    hi.msb = x.msb ∧
    absHi.toNat = (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 ∧
    lo.toNat = (f128Mant x).toNat % 2 ^ 64 ∧
    (hi &&& 0xffffffffffff#64).toNat = (f128Mant x).toNat / 2 ^ 64 ∧
    (hi.extractLsb' 48 15) = f128Exp x ∧
    (hi &&& 0x8000000000000000#64) = (if x.msb then 0x8000000000000000#64 else 0#64) ∧
    (f128Abs x).toNat = absHi.toNat * 2 ^ 64 + lo.toNat := by
  dsimp only
  have hcat : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64]
    · have h2 : i - 64 < 64 := by omega
      have h3 : 64 + (i - 64) = i := by omega
      simp [h64, h2, h3]
  have htoNat : x.toNat = (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    have h1 := congrArg BitVec.toNat hcat
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add (x.extractLsb' 0 64).isLt] at h1
    exact h1.symm
  have hmsb : (x.extractLsb' 64 64).msb = x.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp []
  have hexpEq : (x.extractLsb' 64 64).extractLsb' 48 15 = f128Exp x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Exp; simp only [BitVec.getLsbD_extractLsb']
    have h1 : 48 + i < 64 := by omega
    have h2 : 64 + (48 + i) = 112 + i := by omega
    simp [hi, h1, h2]
  have hmantLo : (x.extractLsb' 0 64).toNat = (f128Mant x).toNat % 2 ^ 64 := by
    unfold f128Mant
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 64 ∣ 2 ^ 112 from Nat.pow_dvd_pow 2 (by omega))]
  have hmantHi : (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat = (f128Mant x).toNat / 2 ^ 64 := by
    unfold f128Mant
    rw [BitVec.toNat_and, show (0xffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 from rfl,
      nat_and_pow2_sub1, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow]
    have h1 : (x.toNat / 2 ^ 64) % 2 ^ 64 % 2 ^ 48 = (x.toNat / 2 ^ 64) % 2 ^ 48 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h1]
    have h2 : x.toNat % 2 ^ 112 / 2 ^ 64 = (x.toNat / 2 ^ 64) % 2 ^ 48 := by
      rw [show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl, Nat.mod_mul_right_div_self]
    exact h2.symm
  have habsHi : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat =
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 := by
    rw [← hmantHi, ← hexpEq]
    generalize x.extractLsb' 64 64 = hi64
    rw [BitVec.toNat_and, BitVec.toNat_and,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      show (0xffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 from rfl,
      nat_and_pow2_sub1, nat_and_pow2_sub1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    generalize hi64.toNat = h
    have h1 : h % 2 ^ 63 = (h % 2 ^ 63 / 2 ^ 48) * 2 ^ 48 + (h % 2 ^ 63) % 2 ^ 48 := by
      have := Nat.div_add_mod (h % 2 ^ 63) (2 ^ 48); rw [Nat.mul_comm] at this; exact this.symm
    have h2 : h % 2 ^ 63 / 2 ^ 48 = (h / 2 ^ 48) % 2 ^ 15 := by
      rw [show (2 : Nat) ^ 63 = 2 ^ 48 * 2 ^ 15 from rfl, Nat.mod_mul_right_div_self]
    have h3 : h % 2 ^ 63 % 2 ^ 48 = h % 2 ^ 48 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h1, h2, h3]
  have hsignMask : (x.extractLsb' 64 64 &&& 0x8000000000000000#64) =
      (if x.msb then 0x8000000000000000#64 else 0#64) := by
    rw [← hmsb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h63 : i = 63
    · subst h63
      have hlsb : (x.extractLsb' 64 64).getLsbD 63 = (x.extractLsb' 64 64).msb :=
        (BitVec.msb_eq_getLsbD_last _).symm
      rw [hlsb]
      cases (x.extractLsb' 64 64).msb <;> decide
    · have hm : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        change (2 ^ 63).testBit i = false
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [hm, Bool.and_false]
      cases (x.extractLsb' 64 64).msb
      · simp
      · exact hm.symm
  have habsNat : (f128Abs x).toNat =
      (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    unfold f128Abs
    rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
      nat_and_pow2_sub1, htoNat, BitVec.toNat_and,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl, nat_and_pow2_sub1]
    have hloLt := (x.extractLsb' 0 64).isLt
    have h1 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := rfl
    have hq : (x.extractLsb' 64 64).toNat =
        (x.extractLsb' 64 64).toNat / 2 ^ 63 * 2 ^ 63 + (x.extractLsb' 64 64).toNat % 2 ^ 63 := by
      have := Nat.div_add_mod (x.extractLsb' 64 64).toNat (2 ^ 63)
      rw [Nat.mul_comm] at this; exact this.symm
    have hmulEq : (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat =
        ((x.extractLsb' 64 64).toNat / 2 ^ 63) * (2 ^ 63 * 2 ^ 64) +
          ((x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat) := by
      calc (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat
        _ = ((x.extractLsb' 64 64).toNat / 2 ^ 63 * 2 ^ 63 + (x.extractLsb' 64 64).toNat % 2 ^ 63) * 2 ^ 64 +
              (x.extractLsb' 0 64).toNat := by rw [← hq]
        _ = ((x.extractLsb' 64 64).toNat / 2 ^ 63) * (2 ^ 63 * 2 ^ 64) +
              ((x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hbound : (x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat < 2 ^ 63 * 2 ^ 64 := by
      have hlt1 : (x.extractLsb' 64 64).toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (Nat.two_pow_pos 63)
      have hmul : ((x.extractLsb' 64 64).toNat % 2 ^ 63 + 1) * 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hlt1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    rw [h1, hmulEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbound]
  exact ⟨hcat, htoNat, hmsb, habsHi, hmantLo, hmantHi, hexpEq, hsignMask, habsNat⟩

/-- Special-case guard (`b0`/`b1`): `sbcs xzr, (absHi + c), c` with borrow iff `x` is `±0`, `±Inf`, or `NaN`. -/
private theorem special_guard_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let c : BitVec 64 := 0x8001000000000000#64
    ((absHi + c).toNat < c.toNat + if 1#64 ≤ lo then 0 else 1) ↔
      (f128IsZero x = true ∨ f128IsInf x = true ∨ f128IsNaN x = true) := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  dsimp only
  have hc : (0x8001000000000000#64 : BitVec 64).toNat = 32769 * 2 ^ 48 := rfl
  have h264 : (2 : Nat) ^ 64 = 65536 * 2 ^ 48 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hexpLt : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  have hZeroIff : f128IsZero x = true ↔ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 := by
    unfold f128IsZero
    rw [beq_iff_eq, BitVec.toNat_eq, habsNat, habsHi, hlo,
      show (0#128 : BitVec 128).toNat = 0 from rfl,
      nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64),
      nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)]
    constructor
    · rintro ⟨⟨he0, hmh0⟩, hml0⟩; exact ⟨he0, by rw [hdm, hmh0, hml0]⟩
    · rintro ⟨he0, hm0⟩; rw [hm0]; simp [he0]
  have hInfOrNaN : (f128IsInf x = true ∨ f128IsNaN x = true) ↔ (f128Exp x).toNat = 32767 := by
    unfold f128IsInf f128IsNaN
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, BitVec.toNat_eq]
    have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
    have h0m : (0#112 : BitVec 112).toNat = 0 := rfl
    rw [h32767, h0m]
    by_cases hm : (f128Mant x).toNat = 0 <;> simp [hm]
  rw [hZeroIff, hInfOrNaN]
  have hloGe1 : (1#64 ≤ x.extractLsb' 0 64) ↔ (f128Mant x).toNat % 2 ^ 64 ≠ 0 := by
    rw [BitVec.le_def, hlo]; change 1 ≤ _ ↔ _; omega
  by_cases hexpMax : (f128Exp x).toNat = 32767
  · simp only [hexpMax, or_true, iff_true]
    have hsum : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat + (0x8001000000000000#64).toNat =
        2 ^ 64 + (f128Mant x).toNat / 2 ^ 64 := by
      rw [habsHi, hexpMax, hc, h264]; omega
    rw [BitVec.toNat_add, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [h264]; omega), hc]
    split <;> omega
  · have hsumLt : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat + (0x8001000000000000#64).toNat < 2 ^ 64 := by
      rw [habsHi, hc, h264]
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt, habsHi, hc]
    simp only [hexpMax, or_false]
    by_cases h1 : 1#64 ≤ x.extractLsb' 0 64
    · simp only [h1, ↓reduceIte, Nat.add_zero]
      have hne : (f128Mant x).toNat % 2 ^ 64 ≠ 0 := hloGe1.mp h1
      constructor <;> intro h <;> omega
    · simp only [h1, ↓reduceIte]
      have h0 : (f128Mant x).toNat % 2 ^ 64 = 0 := Classical.not_not.mp (mt hloGe1.mpr h1)
      constructor
      · intro hlt
        have hzero : (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 = 0 := by omega
        rcases (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)).mp hzero with ⟨he0, hmh0⟩
        exact ⟨he0, by rw [hdm, hmh0, h0]⟩
      · rintro ⟨he0, hm0⟩
        rw [he0, hm0]; simp

/-- NaN guard (`b10`/`b13`): `absHi < 0x7fff000000000000 + (if 1 ≤ lo then 0 else 1)` iff `x` is not NaN. -/
private theorem nan_guard_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    (absHi.toNat < (0x7fff000000000000#64 : BitVec 64).toNat + if 1#64 ≤ lo then 0 else 1) ↔
      f128IsNaN x = false := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, _⟩
  dsimp only
  have hinf : (0x7fff000000000000#64 : BitVec 64).toNat = 32767 * 2 ^ 48 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hexpLt : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  have hloGe1 : (1#64 ≤ x.extractLsb' 0 64) ↔ (f128Mant x).toNat % 2 ^ 64 ≠ 0 := by
    rw [BitVec.le_def, hlo]; change 1 ≤ _ ↔ _; omega
  have hNaNIff : f128IsNaN x = false ↔ ¬ ((f128Exp x).toNat = 32767 ∧ (f128Mant x).toNat ≠ 0) := by
    unfold f128IsNaN
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, ne_eq,
      BitVec.toNat_eq]
    have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
    have h0 : (0#112 : BitVec 112).toNat = 0 := rfl
    rw [h32767, h0]; omega
  rw [habsHi, hinf, hNaNIff]
  by_cases h1 : 1#64 ≤ x.extractLsb' 0 64
  · simp only [h1, ↓reduceIte, Nat.add_zero]
    have hne : (f128Mant x).toNat % 2 ^ 64 ≠ 0 := hloGe1.mp h1
    constructor <;> intro h
    · rintro ⟨he, _⟩; rw [he] at h; omega
    · have hlt : (f128Exp x).toNat < 32767 := by omega
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · simp only [h1, ↓reduceIte]
    have h0 : (f128Mant x).toNat % 2 ^ 64 = 0 := Classical.not_not.mp (mt hloGe1.mpr h1)
    constructor <;> intro h
    · rintro ⟨he, hm⟩
      have hmhPos : 0 < (f128Mant x).toNat / 2 ^ 64 := by omega
      rw [he] at h; omega
    · by_cases he : (f128Exp x).toNat = 32767
      · have hm0 : (f128Mant x).toNat = 0 := by omega
        rw [he, hm0]; simp
      · have hlt : (f128Exp x).toNat < 32767 := by omega
        have hmul : ((f128Exp x).toNat + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega

/-- Infinity guard (`b20`/`b31`): `lo ||| (absHi ^^^ 0x7fff000000000000) = 0` iff `f128IsInf x = true`. -/
private theorem inf_guard_iff (x : BitVec 128) :
    (x.extractLsb' 0 64 ||| ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64) ↔
      f128IsInf x = true := by
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, _⟩
  rw [bv64_or_eq_zero_iff, bv64_xor_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq, habsHi, hlo]
  have hinf : (0x7fff000000000000#64 : BitVec 64).toNat = 32767 * 2 ^ 48 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have hmantHiLt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hdm : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  unfold f128IsInf
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.toNat_eq, hinf, h0]
  have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
  have h0m : (0#112 : BitVec 112).toNat = 0 := rfl
  rw [h32767, h0m]
  constructor
  · rintro ⟨hlo0, hhi⟩
    have hdiv : ((f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64) / 2 ^ 48 = 32767 := by
      rw [hhi, Nat.mul_div_cancel _ (Nat.two_pow_pos 48)]
    have hmod : ((f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64) % 2 ^ 48 = 0 := by
      rw [hhi, Nat.mul_mod_left]
    rw [Nat.mul_comm _ (2 ^ 48), Nat.mul_add_div (Nat.two_pow_pos 48),
      Nat.div_eq_of_lt hmantHiLt, Nat.add_zero] at hdiv
    rw [Nat.mul_comm _ (2 ^ 48), Nat.mul_add_mod, Nat.mod_eq_of_lt hmantHiLt] at hmod
    exact ⟨hdiv, by rw [hdm, hmod, hlo0]⟩
  · rintro ⟨he, hm⟩
    rw [he, hm]; simp

/-- Zero guard (`b32`/`b33`/`b35`): `lo ||| absHi = 0` iff `f128IsZero x = true`. -/
private theorem zero_guard_iff (x : BitVec 128) :
    (x.extractLsb' 0 64 ||| (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) = 0#64) ↔
      f128IsZero x = true := by
  rcases f128_decomp x with ⟨_, _, _, _, _, _, _, _, habsNat⟩
  unfold f128IsZero
  rw [bv64_or_eq_zero_iff, beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_eq, BitVec.toNat_eq, habsNat,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (0#128 : BitVec 128).toNat = 0 from rfl,
    nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Opposite-infinity test (`b21`): `((bLo ^^^ aLo) ||| ((bHi ^^^ aHi) ^^^ 0x8000000000000000)) = 0` iff `b = f128Neg a`. -/
private theorem opp_eq_iff (a b : BitVec 128) :
    ((b.extractLsb' 0 64 ^^^ a.extractLsb' 0 64) |||
      ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) ^^^ 0x8000000000000000#64) = 0#64) ↔
      b = f128Neg a := by
  rw [bv64_or_eq_zero_iff, bv64_xor_eq_zero_iff, bv64_xor_eq_zero_iff]
  have hNegHi : (f128Neg a).extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ 0x8000000000000000#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Neg; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    have h1 : ¬ (64 + i < 64) := by omega
    have h2 : 64 + i - 64 = i := by omega
    simp [hi, h1, h2]
  have hNegLo : (f128Neg a).extractLsb' 0 64 = a.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Neg; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
    simp [hi]
  constructor
  · rintro ⟨hLo, hHi⟩
    have hHi' : b.extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ 0x8000000000000000#64 := by
      have h1 := congrArg (· ^^^ a.extractLsb' 64 64) hHi
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm] at h1
      exact h1
    rw [← (f128_decomp b).1, ← (f128_decomp (f128Neg a)).1, hNegHi, hNegLo, hLo, hHi']
  · rintro rfl
    rw [hNegLo, hNegHi]
    refine ⟨rfl, ?_⟩
    rw [BitVec.xor_comm (a.extractLsb' 64 64), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Magnitude ordering (`b2`): `absHiA < absHiB + (if loB ≤ loA then 0 else 1)` iff `|a| < |b|`. -/
private theorem mag_lt_iff (a b : BitVec 128) :
    let absHiA := a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let absHiB := b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let loA := a.extractLsb' 0 64
    let loB := b.extractLsb' 0 64
    (absHiA.toNat < absHiB.toNat + if loB ≤ loA then 0 else 1) ↔
      (f128Abs a).toNat < (f128Abs b).toNat := by
  have ha := (f128_decomp a).2.2.2.2.2.2.2.2
  have hb := (f128_decomp b).2.2.2.2.2.2.2.2
  rw [ha, hb, nat_lex_lt_iff (a.extractLsb' 0 64).isLt (b.extractLsb' 0 64).isLt]
  dsimp only
  by_cases hle : b.extractLsb' 0 64 ≤ a.extractLsb' 0 64
  · simp only [hle, ↓reduceIte, Nat.add_zero]
    rw [BitVec.le_def] at hle; omega
  · simp only [hle, ↓reduceIte]
    rw [BitVec.le_def] at hle; omega

/-- `bvClz v = n - 1 - Nat.log2 v.toNat` for every non-zero `v : BitVec n`. -/
private theorem bvClz_eq_sub_log2 {n : Nat} (v : BitVec n) (hv : v.toNat ≠ 0) :
    bvClz v = n - 1 - Nat.log2 v.toNat := by
  unfold bvClz
  have hgo : ∀ k ≤ n, (∀ j, k ≤ j → j < n → v.getLsbD j = false) →
      bvClz.go v k = n - 1 - Nat.log2 v.toNat := by
    intro k hk hhi
    induction k with
    | zero =>
      exfalso
      apply hv
      have h0 : v = BitVec.ofNat n 0 := BitVec.eq_of_getLsbD_eq fun i hi => by
        rw [hhi i (Nat.zero_le i) hi]; simp
      rw [h0]; simp
    | succ k ih =>
      simp only [bvClz.go]
      by_cases hbit : v.getLsbD k = true
      · simp only [hbit, ↓reduceIte]
        have hlog : Nat.log2 v.toNat = k := by
          apply Nat.le_antisymm
          · have hlt : v.toNat < 2 ^ (k + 1) := by
              have hlt' : ∀ j, k + 1 ≤ j → v.toNat.testBit j = false := by
                intro j hj
                by_cases hjn : j < n
                · exact hhi j hj hjn
                · exact Nat.testBit_lt_two_pow
                    (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
              have hmod : v.toNat = v.toNat % 2 ^ (k + 1) := by
                apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_mod_two_pow]
                by_cases hj : j < k + 1
                · simp [hj]
                · simp [hj, hlt' j (by omega)]
              rw [hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            exact Nat.lt_succ_iff.mp ((Nat.log2_lt hv).mpr hlt)
          · have hge : 2 ^ k ≤ v.toNat := by
              apply Classical.byContradiction; intro hlt
              have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
              have hbit' : v.toNat.testBit k = true := hbit
              rw [hbit'] at this; cases this
            exact (Nat.le_log2 hv).mpr hge
        rw [hlog]
      · have hbitF : v.getLsbD k = false := by cases h : v.getLsbD k <;> simp_all
        simp only [hbitF, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) fun j hj hjn => by
          by_cases hjk : j = k
          · subst hjk; exact hbitF
          · exact hhi j (by omega) hjn
  exact hgo n (Nat.le_refl n) (fun _ h1 h2 => absurd h1 (Nat.not_le_of_lt h2))

/-- 128-bit `clz` from two 64-bit halves: `127 - Nat.log2 (hi * 2^64 + lo)`. -/
private theorem clz128_eq_sub_log2 (hi lo : BitVec 64) (hne : hi.toNat * 2 ^ 64 + lo.toNat ≠ 0) :
    (if hi ≠ 0#64 then bvClz hi else bvClz lo + 64) = 127 - Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat) := by
  by_cases hhi : hi = 0#64
  · subst hhi
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hlo : lo.toNat ≠ 0 := by simpa using hne
    rw [bvClz_eq_sub_log2 lo hlo]
    have hlogLt : Nat.log2 lo.toNat < 64 := (Nat.log2_lt hlo).mpr lo.isLt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    omega
  · simp only [ne_eq, hhi, not_false_eq_true, ↓reduceIte]
    have hhiN : hi.toNat ≠ 0 := fun h => hhi (BitVec.eq_of_toNat_eq h)
    rw [bvClz_eq_sub_log2 hi hhiN]
    have hlog : Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat) = Nat.log2 hi.toNat + 64 := by
      have hge1 : 2 ^ Nat.log2 hi.toNat ≤ hi.toNat := Nat.log2_self_le hhiN
      have hlt1 : hi.toNat < 2 ^ (Nat.log2 hi.toNat + 1) := Nat.lt_log2_self
      have hloLt := lo.isLt
      apply Nat.le_antisymm
      · refine Nat.lt_succ_iff.mp ((Nat.log2_lt hne).mpr ?_)
        have hpow : 2 ^ (Nat.log2 hi.toNat + 64 + 1) = 2 ^ (Nat.log2 hi.toNat + 1) * 2 ^ 64 := by
          rw [← Nat.pow_add, Nat.add_right_comm]
        rw [hpow]
        have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ (Nat.log2 hi.toNat + 1) * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hlt1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        generalize (2 : Nat) ^ 64 = p64 at hmul hloLt ⊢; omega
      · refine (Nat.le_log2 hne).mpr ?_
        rw [Nat.pow_add]
        have hmul : 2 ^ Nat.log2 hi.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hge1
        generalize (2 : Nat) ^ 64 = p64 at hmul ⊢; omega
    have hlogLt : Nat.log2 hi.toNat < 64 := (Nat.log2_lt hhiN).mpr hi.isLt
    omega

/-- 128-bit left shift `(hi, lo) <<< s` (`1 ≤ s < 128`) as computed by `b15`/`b16`/`b25`. -/
private theorem shl128_pair (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s < 128) :
    let s64 : Nat := s % 64
    let loShl := lo <<< s64
    let hiShl := hi <<< s64
    let carry := (lo >>> 1) >>> (63 - s64)
    let hi' := if 64 ≤ s then loShl else (hiShl ||| carry)
    let lo' := if 64 ≤ s then 0#64 else loShl
    hi'.toNat * 2 ^ 64 + lo'.toNat = ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s) % 2 ^ 128 := by
  dsimp only
  have hpack : ∀ x y : BitVec 64, x.toNat * 2 ^ 64 + y.toNat = (x ++ y).toNat := by
    intro x y
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact (nat_or_shiftLeft_eq_add y.isLt).symm
  have h128 : ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s) % 2 ^ 128 = ((hi ++ lo) <<< s).toNat := by
    rw [hpack hi lo, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hpack, h128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  by_cases h64 : 64 ≤ s
  · simp only [h64, ↓reduceIte]
    by_cases hi64 : i < 64
    · have hlt : i < s := by omega
      simp [hi64, hlt]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_shiftLeft]
      have hmod : s % 64 = s - 64 := by omega
      rw [hmod]
      have hi64' : i - 64 < 64 := by omega
      have hi128' : i < 128 := by omega
      by_cases hlt : i < s
      · have hlt' : i - 64 < s - 64 := by omega
        simp [hi64', hi128', hlt, hlt']
      · have hlt' : ¬ (i - 64 < s - 64) := by omega
        have hlt64 : i - s < 64 := by omega
        have heq : i - 64 - (s - 64) = i - s := by omega
        simp [hi64', hi128', hlt, hlt', hlt64, heq]
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hi128' : i < 128 := by omega
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_shiftLeft]
      by_cases hlt : i < s
      · simp [hi128', hlt]
      · have hlt64 : i - s < 64 := by omega
        simp [hi128', hlt, hlt64]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight]
      have hi64' : i - 64 < 64 := by omega
      have hnotLt : ¬ (i < s) := by omega
      by_cases hlt : i - 64 < s
      · have hlt64 : i - s < 64 := by omega
        have h4 : 1 + (63 - s + (i - 64)) = i - s := by omega
        simp [hi64', hi128', hnotLt, hlt, hlt64, h4]
      · have hge64 : ¬ (i - s < 64) := by omega
        have h2 : lo.getLsbD (1 + (63 - s + (i - 64))) = false :=
          BitVec.getLsbD_of_ge lo _ (by omega)
        have h3 : i - s - 64 = i - 64 - s := by omega
        simp [hi64', hi128', hnotLt, hlt, hge64, h2, h3]

/-- 128-bit logical right shift `(hi, lo) >>> s` (`1 ≤ s < 128`) as computed by `b6` and `b30`. -/
private theorem shr128_pair (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s < 128) :
    let s64 : Nat := s % 64
    let hiShr := hi >>> s64
    let loShr := lo >>> s64
    let carry := (hi <<< 1) <<< (63 - s64)
    let hi' := if 64 ≤ s then 0#64 else hiShr
    let lo' := if 64 ≤ s then hiShr else (carry ||| loShr)
    hi'.toNat * 2 ^ 64 + lo'.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s := by
  dsimp only
  have hpack : ∀ x y : BitVec 64, x.toNat * 2 ^ 64 + y.toNat = (x ++ y).toNat := by
    intro x y
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    exact (nat_or_shiftLeft_eq_add y.isLt).symm
  have h128 : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s = ((hi ++ lo) >>> s).toNat := by
    rw [hpack hi lo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hpack, h128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  by_cases h64 : 64 ≤ s
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s - 64 := by omega
    rw [hmod]
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      have hge64 : ¬ (s + i < 64) := by omega
      have heq : s + i - 64 = s - 64 + i := by omega
      simp [hge64, heq]
    · have hge64 : ¬ (s + i < 64) := by omega
      have h1 : hi.getLsbD (s + i - 64) = false := BitVec.getLsbD_of_ge hi _ (by omega)
      simp [hi64, hge64, h1]
  · simp only [h64, ↓reduceIte]
    have hmod : s % 64 = s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight]
      by_cases hlt : s + i < 64
      · have hnot : i < 63 - s ∨ i = 63 - s := by omega
        rcases hnot with h1 | h2
        · simp [hlt, h1]
        · subst h2; simp [hlt]
      · have hnotLt : ¬ (i < 63 - s) := by omega
        have hnotLt1 : ¬ (i - (63 - s) < 1) := by omega
        have hlt1 : i - (63 - s) < 64 := by omega
        have hlo0 : lo.getLsbD (s + i) = false := BitVec.getLsbD_of_ge lo _ (by omega)
        have heq : i - (63 - s) - 1 = s + i - 64 := by omega
        simp [hlt, hnotLt, hnotLt1, hlt1, hlo0, heq]
    · simp only [hi64, ↓reduceIte, BitVec.getLsbD_ushiftRight]
      have hge64 : ¬ (s + i < 64) := by omega
      have heq : s + i - 64 = s + (i - 64) := by omega
      simp [hge64, heq]

/-- Sticky test of `b6`: shifting `(hi, lo)` left by `128 - s` (`1 ≤ s ≤ 127`) is non-zero iff
    `(hi * 2^64 + lo) % 2^s ≠ 0`. -/
private theorem sticky_shl_ne_zero_iff (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 127) :
    let ns := (128 - s) % 64
    let loShl := lo <<< ns
    let hiShl := hi <<< ns
    let loCarry := (lo >>> 1) >>> ((s - 1) % 64)
    let hiOut := if 64 ≤ 128 - s then loShl else (hiShl ||| loCarry)
    let loOut := if 64 ≤ 128 - s then 0#64 else loShl
    ((loOut ||| hiOut) ≠ 0#64) ↔ (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s ≠ 0 := by
  dsimp only
  have h128s : 1 ≤ 128 - s ∧ 128 - s < 128 := by omega
  have hshl := shl128_pair hi lo (128 - s) h128s.1 h128s.2
  have hhiEq : (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
        else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> ((s - 1) % 64)) =
      (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
        else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> (63 - (128 - s) % 64)) := by
    by_cases h64 : 64 ≤ 128 - s
    · simp [h64]
    · simp only [h64, ↓reduceIte]
      have hmod1 : (128 - s) % 64 = 128 - s := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (s - 1) % 64 = s - 65 := by omega
      have hsub : 63 - (128 - s) % 64 = (s - 1) % 64 := by rw [hmod1, hmod2]; omega
      rw [hsub]
  rw [hhiEq]
  generalize hHi' : (if 64 ≤ 128 - s then lo <<< ((128 - s) % 64)
      else hi <<< ((128 - s) % 64) ||| (lo >>> 1) >>> (63 - (128 - s) % 64)) = hi' at hshl ⊢
  generalize hLo' : (if 64 ≤ 128 - s then 0#64 else lo <<< ((128 - s) % 64)) = lo' at hshl ⊢
  have horNe : (lo' ||| hi' ≠ 0#64) ↔ hi'.toNat * 2 ^ 64 + lo'.toNat ≠ 0 := by
    rw [ne_eq, bv64_or_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      ne_eq, nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)]
    exact ⟨fun h ⟨h1, h2⟩ => h ⟨h2, h1⟩, fun h ⟨h1, h2⟩ => h ⟨h2, h1⟩⟩
  rw [horNe]
  dsimp only at hshl
  rw [hHi', hLo'] at hshl
  rw [hshl]
  have hmod : ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ (128 - s)) % 2 ^ 128 =
      ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ s) * 2 ^ (128 - s) := by
    have hpow : (2 : Nat) ^ 128 = 2 ^ s * 2 ^ (128 - s) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  rw [hmod]
  have hp : 2 ^ (128 - s) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  exact ⟨fun h hm => h (by rw [hm, Nat.zero_mul]), fun h hm => h ((Nat.mul_eq_zero.mp hm).resolve_right hp)⟩

/-! ## 5. Pure IEEE-754 `binary128` Addition, Normalization, & Rounding Equivalence -/

/-- Exact post-normalization packing and RNE rounding computed by `b26..b30`. -/
private def hwPackF128 (sOut : Bool) (resSig116 : Nat) (resExp : Int) : BitVec 128 :=
  if 32767 ≤ resExp then
    BitVec.ofNat 128 (fpFormat128.packInf sOut)
  else if resExp ≤ 0 then
    (if sOut then (1#128 <<< 127) else 0#128) |||
      BitVec.ofNat 128 (resSig116 / 2 ^ (4 - resExp).toNat)
  else
    let q := resSig116 / 8
    let rgs := resSig116 % 8
    let inc := if 4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 128 ((if sOut then 2 ^ 127 else 0) + resExp.toNat * 2 ^ 112 + (q - 2 ^ 112) + inc)

/-- Normalized `(sig, expI)` representation of a finite non-zero `binary128` value (`2^112 ≤ sig < 2^113`,
    `-111 ≤ expI ≤ 32766`, value `= (-1)^sign * sig * 2^(expI - 16495)`). -/
private def normF128 (x : BitVec 128) : Nat × Int :=
  let e := (f128Exp x).toNat
  let m := (f128Mant x).toNat
  if e = 0 then
    let shift := 112 - Nat.log2 m
    (m * 2 ^ shift, 1 - Int.ofNat shift)
  else
    (2 ^ 112 + m, Int.ofNat e)

private theorem fpFormat128_packNat_eq (sign : Bool) (e m : Nat) (he : e < 32768) (hm : m < 2 ^ 112) :
    fpFormat128.packNat sign e m = (if sign then 2 ^ 127 else 0) + e * 2 ^ 112 + m := by
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  rw [show (1 <<< 15 : Nat) = 32768 from rfl, show (1 <<< 112 : Nat) = 2 ^ 112 from rfl,
    show (1 <<< (15 + 112) : Nat) = 2 ^ 127 from rfl,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm, Nat.shiftLeft_eq]
  have h1 : (if sign then 2 ^ 127 else 0) = (if sign then 1 else 0) * 2 ^ 127 := by
    cases sign <;> simp
  have hemLt : e * 2 ^ 112 + m < 2 ^ 127 := by
    have hmul : (e + 1) * 2 ^ 112 ≤ 32768 * 2 ^ 112 := Nat.mul_le_mul_right _ he
    rw [show (32768 : Nat) * 2 ^ 112 = 2 ^ 127 from rfl, Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [h1, Nat.or_assoc, nat_or_shiftLeft_eq_add hm, nat_or_shiftLeft_eq_add hemLt]
  cases sign <;> simp [Nat.add_assoc]

private theorem f128_finite_unpack (x : BitVec 128)
    (hNZ : f128IsZero x = false) (hNI : f128IsInf x = false) (hNN : f128IsNaN x = false) :
    let e := (f128Exp x).toNat
    let m := (f128Mant x).toNat
    e < 32767 ∧ (e = 0 → 0 < m) ∧
    fpFormat128.unpackFp x =
      if e = 0 then .finite x.msb m (-16494)
      else .finite x.msb (2 ^ 112 + m) ((e : Int) - 16495) := by
  dsimp only
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl,
      nat_and_pow2_sub1]
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, (f128Exp x).toNat, (f128Mant x).toNat) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  have heLt32768 : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have heNeMax : (f128Exp x).toNat ≠ 32767 := by
    intro he
    by_cases hm : (f128Mant x).toNat = 0
    · unfold f128IsInf at hNI
      have he' : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq he
      have hm' : f128Mant x = 0#112 := BitVec.eq_of_toNat_eq hm
      simp [he', hm'] at hNI
    · unfold f128IsNaN at hNN
      have he' : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq he
      have hm' : f128Mant x ≠ 0#112 := fun h0 => hm (by rw [h0]; rfl)
      simp [he', hm'] at hNN
  have hPosOfE0 : (f128Exp x).toNat = 0 → 0 < (f128Mant x).toNat := by
    intro he0
    apply Classical.byContradiction; intro hle
    have hm0 : (f128Mant x).toNat = 0 := by omega
    have hAbs := (f128_decomp x).2.2.2.2.2.2.2.2
    have hAbsHi := (f128_decomp x).2.2.2.1
    have hLo := (f128_decomp x).2.2.2.2.1
    unfold f128IsZero at hNZ
    have h0 : f128Abs x = 0#128 := BitVec.eq_of_toNat_eq (by rw [hAbs, hAbsHi, hLo, he0, hm0]; rfl)
    simp [h0] at hNZ
  refine ⟨by omega, hPosOfE0, ?_⟩
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite
  dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  dsimp only [fpFormat128, AsmCore.FpFormat.maxExp, AsmCore.FpFormat.minExp2, AsmCore.FpFormat.bias]
  simp only [heNeMax, show (1 <<< 15) - 1 = 32767 from rfl, beq_iff_eq, ↓reduceIte]
  by_cases he0 : (f128Exp x).toNat = 0
  · have hmPos : (f128Mant x).toNat ≠ 0 := Nat.ne_of_gt (hPosOfE0 he0)
    simp [he0, hmPos]
  · have heNe0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne he0
    simp only [he0, heNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hor : (1 <<< 112) ||| (f128Mant x).toNat = 2 ^ 112 + (f128Mant x).toNat := by
      have := nat_or_shiftLeft_eq_add (a := 1) (f128Mant x).isLt
      simpa [Nat.one_mul] using this
    rw [hor]
    congr 1
    rw [show Int.ofNat (1 <<< (15 - 1) - 1) = (16383 : Int) from rfl,
      show Int.ofNat 112 = (112 : Int) from rfl, Int.ofNat_eq_natCast]
    omega

private theorem normF128_props (x : BitVec 128)
    (hNZ : f128IsZero x = false) (hNI : f128IsInf x = false) (hNN : f128IsNaN x = false) :
    let e := (f128Exp x).toNat
    let m := (f128Mant x).toNat
    2 ^ 112 ≤ (normF128 x).1 ∧ (normF128 x).1 < 2 ^ 113 ∧
    -111 ≤ (normF128 x).2 ∧ (normF128 x).2 ≤ 32766 ∧
    (e = 0 → (normF128 x).2 ≤ 0 ∧ (normF128 x).1 = m * 2 ^ (1 - (normF128 x).2).toNat ∧
      2 ^ (1 - (normF128 x).2).toNat ∣ (normF128 x).1) ∧
    (e ≠ 0 → (normF128 x).2 = (e : Int) ∧ (normF128 x).1 = 2 ^ 112 + m) := by
  rcases f128_finite_unpack x hNZ hNI hNN with ⟨heLt, hPos, _⟩
  unfold normF128
  by_cases he0 : (f128Exp x).toNat = 0
  · simp only [he0, ↓reduceIte]
    have hmPos := hPos he0
    have hmNe : (f128Mant x).toNat ≠ 0 := Nat.ne_of_gt hmPos
    have hlogLt : Nat.log2 (f128Mant x).toNat < 112 := (Nat.log2_lt hmNe).mpr (f128Mant x).isLt
    have hge : 2 ^ Nat.log2 (f128Mant x).toNat ≤ (f128Mant x).toNat := Nat.log2_self_le hmNe
    have hlt : (f128Mant x).toNat < 2 ^ (Nat.log2 (f128Mant x).toNat + 1) := Nat.lt_log2_self
    have hlo : 2 ^ 112 ≤ (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) := by
      have h1 : 2 ^ Nat.log2 (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) ≤
          (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) := Nat.mul_le_mul_right _ hge
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)] at h1; exact h1
    have hhi : (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) < 2 ^ 113 := by
      have h1 : (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) <
          2 ^ (Nat.log2 (f128Mant x).toNat + 1) * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      rw [← Nat.pow_add, show Nat.log2 (f128Mant x).toNat + 1 + (112 - Nat.log2 (f128Mant x).toNat) = 113 by omega] at h1
      exact h1
    have hExpCast : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat) =
        1 - ((112 - Nat.log2 (f128Mant x).toNat : Nat) : Int) := rfl
    have hShift : (1 - (1 - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat))).toNat =
        112 - Nat.log2 (f128Mant x).toNat := by rw [hExpCast]; omega
    refine ⟨hlo, hhi, by rw [hExpCast]; omega, by rw [hExpCast]; omega,
      fun _ => ⟨by rw [hExpCast]; omega, by rw [hShift], by rw [hShift]; exact Nat.dvd_mul_left _ _⟩,
      fun hne => absurd rfl hne⟩
  · simp only [he0, ↓reduceIte]
    have hmLt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
    have hCast : Int.ofNat (f128Exp x).toNat = ((f128Exp x).toNat : Int) := rfl
    refine ⟨by omega, by rw [show (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 from by rfl]; omega,
      by rw [hCast]; omega, by rw [hCast]; omega, fun h => False.elim h, fun _ => ⟨rfl, trivial⟩⟩

private theorem normF128_mono {a b : BitVec 128}
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false)
    (hle : (f128Abs a).toNat ≤ (f128Abs b).toNat) :
    (normF128 a).2 ≤ (normF128 b).2 ∧
    ((normF128 a).2 = (normF128 b).2 → (normF128 a).1 ≤ (normF128 b).1) := by
  have habsEq : ∀ x : BitVec 128, (f128Abs x).toNat = (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat := by
    intro x
    rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
    rw [habsNat, habsHi, hlo, Nat.add_mul, Nat.mul_assoc,
      show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 from rfl, Nat.add_assoc]
    have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
    rw [Nat.mul_comm] at hdm; rw [hdm]
  rw [habsEq a, habsEq b] at hle
  have hLex : (f128Exp a).toNat < (f128Exp b).toNat ∨
      ((f128Exp a).toNat = (f128Exp b).toNat ∧ (f128Mant a).toNat ≤ (f128Mant b).toNat) := by
    by_cases hlt : (f128Exp a).toNat < (f128Exp b).toNat
    · exact Or.inl hlt
    · by_cases heq : (f128Exp a).toNat = (f128Exp b).toNat
      · exact Or.inr ⟨heq, by rw [heq] at hle; omega⟩
      · exfalso
        have h1 : ((f128Exp b).toNat + 1) * 2 ^ 112 ≤ (f128Exp a).toNat * 2 ^ 112 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hmb := (f128Mant b).isLt
        omega
  rcases normF128_props a haZ haI haN with ⟨_, _, _, _, haSub, haNorm⟩
  rcases normF128_props b hbZ hbI hbN with ⟨_, _, _, _, hbSub, hbNorm⟩
  by_cases ha0 : (f128Exp a).toNat = 0
  · by_cases hb0 : (f128Exp b).toNat = 0
    · have hmLe : (f128Mant a).toNat ≤ (f128Mant b).toNat := by
        rcases hLex with hlt | ⟨_, hm⟩; · omega
        · exact hm
      have haPos := (f128_finite_unpack a haZ haI haN).2.1 ha0
      have hbPos := (f128_finite_unpack b hbZ hbI hbN).2.1 hb0
      have hlogLe : Nat.log2 (f128Mant a).toNat ≤ Nat.log2 (f128Mant b).toNat :=
        (Nat.le_log2 (Nat.ne_of_gt hbPos)).mpr (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt haPos)) hmLe)
      have hlogA : Nat.log2 (f128Mant a).toNat < 112 := (Nat.log2_lt (Nat.ne_of_gt haPos)).mpr (f128Mant a).isLt
      have hlogB : Nat.log2 (f128Mant b).toNat < 112 := (Nat.log2_lt (Nat.ne_of_gt hbPos)).mpr (f128Mant b).isLt
      dsimp only [normF128]
      simp only [ha0, hb0, ↓reduceIte]
      have hA : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant a).toNat) = 1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int) := rfl
      have hB : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant b).toNat) = 1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int) := rfl
      constructor
      · rw [hA, hB]; omega
      · intro heq
        rw [hA, hB] at heq
        have hlogEq : Nat.log2 (f128Mant a).toNat = Nat.log2 (f128Mant b).toNat := by omega
        rw [hlogEq]; exact Nat.mul_le_mul_right _ hmLe
    · rcases haSub ha0 with ⟨haE, _, _⟩
      rcases hbNorm hb0 with ⟨hbE, _⟩
      constructor <;> omega
  · have hb0 : (f128Exp b).toNat ≠ 0 := by rcases hLex with hlt | ⟨heq, _⟩ <;> omega
    rcases haNorm ha0 with ⟨haE, haS⟩
    rcases hbNorm hb0 with ⟨hbE, hbS⟩
    rcases hLex with hlt | ⟨heq, hm⟩
    · constructor <;> omega
    · constructor
      · omega
      · intro _; rw [haS, hbS]; omega

/-- Commutativity of `f128Add` on finite non-zero operands. -/
private theorem f128Add_comm_finite (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    f128Add a b = f128Add b a := by
  have hNaN1 : fpProcessNaNs2 fpFormat128 a b = none := by
    cases h : fpProcessNaNs2 fpFormat128 a b with
    | none => rfl
    | some _ =>
      have hSome := fpProcessNaNs2_isSome_iff a b
      rw [h, haN, hbN] at hSome; cases hSome
  have hNaN2 : fpProcessNaNs2 fpFormat128 b a = none := by
    cases h : fpProcessNaNs2 fpFormat128 b a with
    | none => rfl
    | some _ =>
      have hSome := fpProcessNaNs2_isSome_iff b a
      rw [h, haN, hbN] at hSome; cases hSome
  rcases f128_finite_unpack a haZ haI haN with ⟨_, _, huA⟩
  rcases f128_finite_unpack b hbZ hbI hbN with ⟨_, _, huB⟩
  unfold f128Add fpAddRN
  rw [hNaN1, hNaN2, huA, huB]
  have hSym : ∀ sA mA eA sB mB eB,
      fpAddFiniteDyadicRN fpFormat128 sA mA eA sB mB eB =
        fpAddFiniteDyadicRN fpFormat128 sB mB eB sA mA eA := by
    intro sA mA eA sB mB eB
    unfold fpAddFiniteDyadicRN
    by_cases hgt : eB < eA
    · have h1 : eA ≥ eB := by omega
      have h2 : ¬ (eB ≥ eA) := by omega
      simp [h1, h2]
    · by_cases hlt : eA < eB
      · have h1 : ¬ (eA ≥ eB) := by omega
        have h2 : eB ≥ eA := by omega
        simp [h1, h2]
      · have heq : eA = eB := by omega
        subst heq
        simp only [ge_iff_le, Int.le_refl, ↓reduceIte, Int.sub_self, Int.toNat_zero,
          show (0 : Nat) ≤ 2 * fpFormat128.fracBits + 6 from Nat.zero_le _, Nat.shiftLeft_zero,
          Bool.not_false]
        by_cases hs : sA = sB
        · subst hs; simp [Nat.add_comm]
        · have hs1 : (sA == sB) = false := beq_false_of_ne hs
          have hs2 : (sB == sA) = false := beq_false_of_ne (Ne.symm hs)
          simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte]
          by_cases hm : mA = mB
          · subst hm; simp
          · by_cases hltM : mA < mB
            · have h1 : (mA == mB) = false := beq_false_of_ne hm
              have h2 : (mB == mA) = false := beq_false_of_ne (Ne.symm hm)
              have h3 : ¬ (mA > mB) := by omega
              have h4 : mB > mA := by omega
              simp [h1, h2, h3, h4]
            · have h1 : (mA == mB) = false := beq_false_of_ne hm
              have h2 : (mB == mA) = false := beq_false_of_ne (Ne.symm hm)
              have h3 : mA > mB := by omega
              have h4 : ¬ (mB > mA) := by omega
              simp [h1, h2, h3, h4]
  by_cases ha0 : (f128Exp a).toNat = 0 <;> by_cases hb0 : (f128Exp b).toNat = 0 <;>
    simp only [ha0, hb0, ↓reduceIte] <;> rw [hSym]

/-- Core normal-range & overflow rounding equivalence: relates `hwPackF128` (`resExp ≥ 1`) to
    `fpRoundDyadicRN` on any exact positive dyadic `M * 2^e`. -/
private theorem hwPackF128_eq_fpRoundDyadicRN_normal (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32767)
    (heLe : e ≤ resExp - 16495)
    (hBounds : let q := resSig116 / 8; let d := (resExp - 16495 - e).toNat
      q * 2 ^ d ≤ M ∧ M < (q + 1) * 2 ^ d)
    (hZeroD : (resExp - 16495 - e).toNat = 0 → resSig116 % 8 = 0)
    (hHalf : let q := resSig116 / 8; let rgs := resSig116 % 8; let d := (resExp - 16495 - e).toNat
      0 < d →
        (rgs < 4 → 2 * M < (2 * q + 1) * 2 ^ d) ∧
        (rgs = 4 → 2 * M = (2 * q + 1) * 2 ^ d) ∧
        (4 < rgs → (2 * q + 1) * 2 ^ d < 2 * M)) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  let q := resSig116 / 8
  let rgs := resSig116 % 8
  let d := (resExp - 16495 - e).toNat
  change q * 2 ^ d ≤ M ∧ M < (q + 1) * 2 ^ d at hBounds
  change d = 0 → rgs = 0 at hZeroD
  change 0 < d → (rgs < 4 → 2 * M < (2 * q + 1) * 2 ^ d) ∧
    (rgs = 4 → 2 * M = (2 * q + 1) * 2 ^ d) ∧
    (4 < rgs → (2 * q + 1) * 2 ^ d < 2 * M) at hHalf
  have hqLo : 2 ^ 112 ≤ q := by omega
  have hqHi : q < 2 ^ 113 := by omega
  have hMLo : 2 ^ (112 + d) ≤ M := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hqLo) hBounds.1
  have hMHi : M < 2 ^ (113 + d) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le hBounds.2 (Nat.mul_le_mul_right _ hqHi)
  have hMNe : M ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hMLo)
  have hLogM : Nat.log2 M = 112 + d := by
    apply Nat.le_antisymm
    · have hMHi' : M < 2 ^ (112 + d + 1) := by
        rwa [show 112 + d + 1 = 113 + d by omega]
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr hMHi')
    · exact (Nat.le_log2 hMNe).mpr hMLo
  have hEd : e + Int.ofNat d = resExp - 16495 := by rw [Int.ofNat_eq_natCast]; omega
  have hNotTiny : ¬ (resExp - 16495 < -16494) := by omega
  -- Unfold fpRoundDyadicRN
  unfold fpRoundDyadicRN
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have hExpNorm : e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) = resExp - 16495 := by
    rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hUlp : (if decide (e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
      then fpFormat128.minExp2 else e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
      resExp - 16495 := by
    rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
  -- Compute (quot, roundBit, stickyBit)
  have hQRS :
      (if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false) =
      (q, decide (4 ≤ rgs), decide (4 < rgs)) ∨
      ((if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false).1 = q ∧
       (if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false).2.1 = false ∧
       rgs < 4) := by
    by_cases hd0 : d = 0
    · have hGe : e - (resExp - 16495) ≥ 0 := by omega
      have hToNat : (e - (resExp - 16495)).toNat = 0 := by omega
      have hMEq : M = q := by rw [hd0] at hBounds; simp at hBounds; omega
      have hrgs0 : rgs = 0 := hZeroD hd0
      left
      simp only [hGe, ↓reduceIte, hToNat, hMEq, hrgs0, Nat.shiftLeft_zero]
      rfl
    · have hdPos : 0 < d := by omega
      have hNotGe : ¬ (e - (resExp - 16495) ≥ 0) := by omega
      have hNegToNat : (-(e - (resExp - 16495))).toNat = d := by omega
      simp only [hNotGe, ↓reduceIte, hNegToNat]
      unfold fpRshiftWithRoundSticky
      have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
      simp only [hLeMax, ↓reduceIte, Bool.or_false]
      have hQuot : M >>> d = q := by
        rw [Nat.shiftRight_eq_div_pow]
        have h1 : q * 2 ^ d ≤ M := hBounds.1
        have h2 : M < (q + 1) * 2 ^ d := hBounds.2
        have hdm := Nat.div_add_mod M (2 ^ d)
        have hmodLt := Nat.mod_lt M (Nat.two_pow_pos d)
        rw [Nat.mul_comm] at hdm
        apply Nat.le_antisymm
        · apply Classical.byContradiction; intro hgt
          have hmul : (q + 1) * 2 ^ d ≤ (M / 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
          omega
        · apply Classical.byContradiction; intro hlt
          have hmul : (M / 2 ^ d + 1) * 2 ^ d ≤ q * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hRem : M = q * 2 ^ d + M % 2 ^ d := by
        have hdm := Nat.div_add_mod M (2 ^ d)
        rw [Nat.mul_comm, ← Nat.shiftRight_eq_div_pow, hQuot] at hdm
        exact hdm.symm
      have hPowSplit : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have h1 : 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) (by omega)
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      have hRBit : ((M >>> (d - 1) &&& 1) != 0) = decide (2 ^ (d - 1) ≤ M % 2 ^ d) := by
        have hM2 : M = 2 ^ (d - 1) * (2 * q) + M % 2 ^ d := by
          have h1 : q * 2 ^ d = 2 ^ (d - 1) * (2 * q) := by
            rw [hPowSplit, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_comm _ (2 ^ (d - 1))]
          rw [← h1]; exact hRem
        have hLhs : M >>> (d - 1) &&& 1 = (M % 2 ^ d / 2 ^ (d - 1)) % 2 := by
          calc M >>> (d - 1) &&& 1
              = M / 2 ^ (d - 1) % 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
            _ = (2 ^ (d - 1) * (2 * q) + M % 2 ^ d) / 2 ^ (d - 1) % 2 := by rw [← hM2]
            _ = (2 * q + M % 2 ^ d / 2 ^ (d - 1)) % 2 := by rw [Nat.mul_add_div (Nat.two_pow_pos (d - 1))]
            _ = (M % 2 ^ d / 2 ^ (d - 1)) % 2 := Nat.mul_add_mod 2 q _
        rw [hLhs]
        have hlt2' : M % 2 ^ d < 2 * 2 ^ (d - 1) := by rw [← hPowSplit]; exact Nat.mod_lt M (Nat.two_pow_pos d)
        have hdiv : M % 2 ^ d / 2 ^ (d - 1) = if 2 ^ (d - 1) ≤ M % 2 ^ d then 1 else 0 := by
          split
          · apply Nat.le_antisymm
            · have := Nat.div_lt_of_lt_mul (by omega : M % 2 ^ d < 2 ^ (d - 1) * 2); omega
            · exact Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by omega)
          · exact Nat.div_eq_of_lt (by omega)
        rw [hdiv]
        by_cases hge : 2 ^ (d - 1) ≤ M % 2 ^ d <;> simp [hge]
      have hSBit : ((M &&& (1 <<< (d - 1)) - 1) != 0) = decide (M % 2 ^ (d - 1) ≠ 0) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1]
        by_cases h0 : M % 2 ^ (d - 1) = 0 <;> simp [h0]
      rcases hHalf hdPos with ⟨hLt4, hEq4, hGt4⟩
      have h2M : 2 * M = 2 * q * 2 ^ d + 2 * (M % 2 ^ d) := by
        have := congrArg (2 * ·) hRem
        rw [Nat.mul_add, ← Nat.mul_assoc] at this; exact this
      by_cases hrLt : rgs < 4
      · right
        have h2lt := hLt4 hrLt
        rw [h2M, Nat.add_mul, Nat.one_mul] at h2lt
        have hRemLt : M % 2 ^ d < 2 ^ (d - 1) := by
          have : 2 * (M % 2 ^ d) < 2 ^ d := by omega
          rw [hPowSplit] at this; omega
        refine ⟨hQuot, ?_, hrLt⟩
        rw [hRBit]; exact decide_eq_false (by omega)
      · by_cases hrEq : rgs = 4
        · left
          have h2eq := hEq4 hrEq
          rw [h2M, Nat.add_mul, Nat.one_mul] at h2eq
          have hRemEq : M % 2 ^ d = 2 ^ (d - 1) := by
            have : 2 * (M % 2 ^ d) = 2 ^ d := by omega
            rw [hPowSplit] at this; omega
          have hMod0 : M % 2 ^ (d - 1) = 0 := by
            have h1 : M % 2 ^ (d - 1) = (M % 2 ^ d) % 2 ^ (d - 1) :=
              (Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 2 (by omega))).symm
            rw [h1, hRemEq, Nat.mod_self]
          rw [hQuot, hRBit, hSBit, hRemEq, hMod0]
          simp [hrEq]
        · left
          have hrGt : 4 < rgs := by omega
          have h2gt := hGt4 hrGt
          rw [h2M, Nat.add_mul, Nat.one_mul] at h2gt
          have hRemGt : 2 ^ (d - 1) < M % 2 ^ d := by
            have : 2 ^ d < 2 * (M % 2 ^ d) := by omega
            rw [hPowSplit] at this; omega
          have hRemLt : M % 2 ^ d < 2 * 2 ^ (d - 1) := by rw [← hPowSplit]; exact Nat.mod_lt M (Nat.two_pow_pos d)
          have hModNe : M % 2 ^ (d - 1) ≠ 0 := by
            have h1 : M % 2 ^ (d - 1) = (M % 2 ^ d) % 2 ^ (d - 1) :=
              (Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 2 (by omega))).symm
            rw [h1]
            have hsub : M % 2 ^ d = 2 ^ (d - 1) + (M % 2 ^ d - 2 ^ (d - 1)) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hQuot, hRBit, hSBit]
          have h1 : decide (2 ^ (d - 1) ≤ M % 2 ^ d) = true := decide_eq_true (by omega)
          have h2 : decide (M % 2 ^ (d - 1) ≠ 0) = true := decide_eq_true hModNe
          have h3 : decide (4 ≤ rgs) = true := decide_eq_true (by omega)
          have h4 : decide (4 < rgs) = true := decide_eq_true hrGt
          rw [h1, h2, h3, h4]
  -- Finish packing comparison
  rw [hUlp]
  let qrs := if e - (resExp - 16495) ≥ 0 then (M <<< (e - (resExp - 16495)).toNat, false, false)
    else fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false
  change hwPackF128 sOut resSig116 resExp =
    BitVec.ofNat 128 (
      let (quot, roundBit, stickyBit) := qrs
      let inc := roundBit && (stickyBit || ((quot &&& 1) != 0))
      let qRounded := if inc then quot + 1 else quot
      let (qFinal, exp2Final) :=
        if qRounded ≥ 1 <<< (fpFormat128.fracBits + 1) then
          (qRounded >>> 1, (resExp - 16495) + 1)
        else
          (qRounded, resExp - 16495)
      if exp2Final > fpFormat128.maxExp2 then
        fpFormat128.packInf sOut
      else if qFinal < 1 <<< fpFormat128.fracBits then
        fpFormat128.packNat sOut 0 qFinal
      else
        let biasedExp := (exp2Final - fpFormat128.minExp2 + 1).toNat
        fpFormat128.packNat sOut biasedExp (qFinal - (1 <<< fpFormat128.fracBits)))
  dsimp only
  change qrs = (q, decide (4 ≤ rgs), decide (4 < rgs)) ∨
    (qrs.1 = q ∧ qrs.2.1 = false ∧ rgs < 4) at hQRS
  have hQeq : qrs.1 = q := by
    rcases hQRS with h | ⟨h, _, _⟩
    · rw [h]
    · exact h
  have hIncEq : (qrs.2.1 && (qrs.2.2 || ((qrs.1 &&& 1) != 0))) =
      decide (4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1)) := by
    rw [hQeq, Nat.and_one_is_mod]
    rcases hQRS with h | ⟨_, hR, hrLt⟩
    · rw [h]; dsimp only
      by_cases hgt : 4 < rgs
      · have hle : 4 ≤ rgs := by omega
        simp [hgt, hle]
      · by_cases heq : rgs = 4
        · rw [heq]; simp only [Nat.lt_irrefl, decide_false, Nat.le_refl, decide_true, Bool.true_and,
            Bool.false_or, false_or, true_and]
          by_cases hodd : q % 2 = 1 <;> simp [hodd] <;> omega
        · have hnot : ¬ (4 ≤ rgs) := by omega
          simp [hgt, heq, hnot]
    · rw [hR]; simp only [Bool.false_and]
      have h1 : ¬ (4 < rgs) := by omega
      have h2 : rgs ≠ 4 := by omega
      simp [h1, h2]
  let inc := if 4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1) then 1 else 0
  have hQRounded : (if (qrs.2.1 && (qrs.2.2 || ((qrs.1 &&& 1) != 0))) = true then qrs.1 + 1 else qrs.1) =
      q + inc := by
    rw [hIncEq, hQeq]; dsimp only [inc]; split <;> simp_all
  rw [hQRounded]
  have hincLe : inc ≤ 1 := by dsimp only [inc]; split <;> omega
  unfold hwPackF128
  by_cases hOvf : 32767 ≤ resExp
  · simp only [hOvf, ↓reduceIte]
    have hGtMax : resExp - 16495 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
    have hGtMax1 : resExp - 16495 + 1 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
    by_cases hC : q + inc ≥ 1 <<< (fpFormat128.fracBits + 1)
    · simp only [hC, ↓reduceIte, hGtMax1]
    · simp only [hC, ↓reduceIte, hGtMax]
  · have hNotLe0 : ¬ (resExp ≤ 0) := by omega
    simp only [hOvf, hNotLe0, ↓reduceIte]
    have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by
      rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
    by_cases hCarry : q + inc ≥ 2 ^ 113
    · have hEq2113 : q + inc = 2 ^ 113 := by omega
      have hGeShift : q + inc ≥ 1 <<< (fpFormat128.fracBits + 1) := by
        rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hCarry
      have hShr : (q + inc) >>> 1 = 2 ^ 112 := by
        rw [hEq2113, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]
      simp only [hGeShift, ↓reduceIte, hShr]
      by_cases hExpMax : resExp = 32766
      · subst hExpMax
        have hGtMax : (32766 : Int) - 16495 + 1 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
        simp only [hGtMax, ↓reduceIte]
        unfold AsmCore.FpFormat.packInf
        rw [show fpFormat128.maxExp = 32767 from by decide,
          fpFormat128_packNat_eq sOut 32767 0 (by omega) (Nat.two_pow_pos 112)]
        apply congrArg (BitVec.ofNat 128)
        have hqEq : resSig116 / 8 = 2 ^ 113 - 1 := by omega
        have hincEq1 : (if 4 < resSig116 % 8 ∨ resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1 then 1 else 0) = 1 :=
          show inc = 1 by omega
        have hToNat : (32766 : Int).toNat = 32766 := rfl
        have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
        rw [h2113] at hqEq
        generalize (2 : Nat) ^ 112 = p at hqEq h2112pos ⊢
        rw [hToNat, hincEq1, hqEq]
        omega
      · have hNotGt : ¬ (resExp - 16495 + 1 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hNotGt, hNotLt, ↓reduceIte]
        have hBiased : (resExp - 16495 + 1 - fpFormat128.minExp2 + 1).toNat = resExp.toNat + 1 := by
          rw [hMinExp]; omega
        have hFrac0 : 2 ^ 112 - 1 <<< fpFormat128.fracBits = 0 := by rw [h112, Nat.sub_self]
        rw [hBiased, hFrac0, fpFormat128_packNat_eq sOut (resExp.toNat + 1) 0 (by omega) (Nat.two_pow_pos 112)]
        apply congrArg (BitVec.ofNat 128)
        have hqEq : resSig116 / 8 = 2 ^ 113 - 1 := by omega
        have hincEq1 : (if 4 < resSig116 % 8 ∨ resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1 then 1 else 0) = 1 :=
          show inc = 1 by omega
        have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
        rw [hincEq1, hqEq, h2113, Nat.add_mul, Nat.one_mul]
        generalize (2 : Nat) ^ 112 = p at h2112pos ⊢
        omega
    · have hNotGeShift : ¬ (q + inc ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
        rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hCarry
      have hNotGt : ¬ (resExp - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
      have hNotLt : ¬ (q + inc < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
      simp only [hNotGeShift, hNotGt, hNotLt, ↓reduceIte]
      have hBiased : (resExp - 16495 - fpFormat128.minExp2 + 1).toNat = resExp.toNat := by
        rw [hMinExp]; omega
      have hFracLt : q + inc - 1 <<< fpFormat128.fracBits < 2 ^ 112 := by
        rw [h112]; omega
      rw [hBiased, fpFormat128_packNat_eq sOut resExp.toNat _ (by omega) hFracLt, h112]
      apply congrArg (BitVec.ofNat 128)
      dsimp only [q, rgs, inc]
      omega

/-- Subnormal-output rounding equivalence: whenever `resExp ≤ 0` and `resSig116` is exact at scale
    `2^(-16494)` with `e ≥ -16494`, `hwPackF128` equals `fpRoundDyadicRN`. -/
private theorem hwPackF128_eq_fpRoundDyadicRN_subnormal (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : -111 ≤ resExp) (hExpHi : resExp ≤ 0)
    (heGe : -16494 ≤ e)
    (hMEq : M * 2 ^ (e - -16494).toNat = resSig116 / 2 ^ (4 - resExp).toNat) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  let k := (4 - resExp).toNat
  let qSub := resSig116 / 2 ^ k
  let sh := (e - -16494).toNat
  have hkLo : 4 ≤ k := by omega
  have hkHi : k ≤ 115 := by omega
  have hqSubPos : 0 < qSub := by
    refine Nat.div_pos_iff.mpr ⟨Nat.two_pow_pos k, ?_⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hkHi) hSigLo
  have hqSubLt : qSub < 2 ^ 112 := by
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr ?_
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hSigHi (Nat.pow_le_pow_right (by omega) (by omega))
  have hMNe : M ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hMEq; exact Nat.ne_of_gt hqSubPos hMEq.symm
  have hMLt : M * 2 ^ sh < 2 ^ 112 := by rw [hMEq]; exact hqSubLt
  have hLogLt : Nat.log2 M + sh < 112 := by
    have hge : 2 ^ (Nat.log2 M + sh) ≤ M * 2 ^ sh := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hMNe)
    have hlt : 2 ^ (Nat.log2 M + sh) < 2 ^ 112 := Nat.lt_of_le_of_lt hge hMLt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  unfold fpRoundDyadicRN
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have hIsTiny : e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) < -16494 := by
    rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  simp only [hMinExp, decide_eq_true hIsTiny, ↓reduceIte]
  have hGe : e - -16494 ≥ 0 := by omega
  have hShl : M <<< (e - -16494).toNat = qSub := by
    rw [Nat.shiftLeft_eq]; exact hMEq
  simp only [hGe, ↓reduceIte, hShl, Bool.false_and, Bool.false_eq_true]
  have hNotGe : ¬ (qSub ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
    have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hNotGt : ¬ ((-16494 : Int) > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
  have hLtFrac : qSub < 1 <<< fpFormat128.fracBits := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hqSubLt
  simp only [hNotGe, hNotGt, hLtFrac, ↓reduceIte]
  rw [fpFormat128_packNat_eq sOut 0 qSub (by omega) hqSubLt]
  unfold hwPackF128
  have hNotOvf : ¬ (32767 ≤ resExp) := by omega
  simp only [hNotOvf, hExpHi, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hSignBv : (if sOut then (1#128 <<< 127 : BitVec 128) else 0#128).toNat =
      if sOut then 2 ^ 127 else 0 := by cases sOut <;> decide
  rw [hSignBv, Nat.zero_mul, Nat.add_zero]
  have hqMod : qSub % 2 ^ 128 = qSub := Nat.mod_eq_of_lt (Nat.lt_trans hqSubLt (by decide))
  have hsumMod : ((if sOut then 2 ^ 127 else 0) + qSub) % 2 ^ 128 = (if sOut then 2 ^ 127 else 0) + qSub := by
    apply Nat.mod_eq_of_lt
    have h2128 : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := rfl
    have h2112 : (2 : Nat) ^ 112 < 2 ^ 127 := by decide
    cases sOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [hqMod, hsumMod]
  cases sOut
  · simp
  · have := nat_or_shiftLeft_eq_add (a := 1) (k := 127) (Nat.lt_trans hqSubLt (by decide))
    simpa [Nat.one_mul] using this

private theorem fpRoundDyadicRN_exact_normal (sOut : Bool) (M q : Nat) (e resExp : Int)
    (hMNe : M ≠ 0) (hqLo : 2 ^ 112 ≤ q) (hqHi : q < 2 ^ 113)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766)
    (heGe : resExp - 16495 ≤ e)
    (hLog : e + Int.ofNat (Nat.log2 M + 1) - 113 = resExp - 16495)
    (hShl : M <<< (e - (resExp - 16495)).toNat = q) :
    fpRoundDyadicRN fpFormat128 sOut M e false =
      fpFormat128.packNat sOut resExp.toNat (q - 2 ^ 112) := by
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have hNotTiny : ¬ (resExp - 16495 < -16494) := by omega
  have hGe : e - (resExp - 16495) ≥ 0 := by omega
  have hNotGe : ¬ (q ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_le.mpr hqHi
  have hNotGt : ¬ (resExp - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
  have hNotLt : ¬ (q < 2 ^ 112) := Nat.not_lt.mpr hqLo
  have hExpNorm : e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) = resExp - 16495 := by
    rw [hFracBits]; exact hLog
  unfold fpRoundDyadicRN
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hUlp2 : (if decide (e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
      then fpFormat128.minExp2
      else e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
      resExp - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
  rw [hUlp2]
  rw [show (if e - (resExp - 16495) ≥ 0 then (M <<< (e - (resExp - 16495)).toNat, false, false)
      else fpRshiftWithRoundSticky (Nat.log2 M + 1 + 1) M (-(e - (resExp - 16495))).toNat false) =
      (q, false, false) by simp only [hGe, ↓reduceIte, hShl]]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [show (if q ≥ 1 <<< (fpFormat128.fracBits + 1) then (q >>> 1, resExp - 16495 + 1) else (q, resExp - 16495)) =
      (q, resExp - 16495) by simp only [hNotGe, ↓reduceIte]]
  rw [h112, hMinExp]
  simp only [hNotGt, hNotLt, ↓reduceIte]
  rw [show (resExp - 16495 - -16494 + 1).toNat = resExp.toNat by omega]

private theorem exact_log2_aux (resSig116 M sh : Nat)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hMEq : resSig116 = M * 2 ^ sh * 8) :
    M ≠ 0 ∧ sh ≤ 112 ∧ Nat.log2 M = 112 - sh ∧
    2 ^ 112 ≤ resSig116 / 8 ∧ resSig116 / 8 < 2 ^ 113 ∧
    resSig116 / 8 = M * 2 ^ sh ∧ resSig116 % 8 = 0 := by
  have hqEq : resSig116 / 8 = M * 2 ^ sh := by
    rw [hMEq, Nat.mul_div_cancel _ (by decide)]
  have hrgs0 : resSig116 % 8 = 0 := by rw [hMEq, Nat.mul_mod_left]
  have hqLo : 2 ^ 112 ≤ resSig116 / 8 := by
    refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    rwa [show 2 ^ 112 * 8 = 2 ^ 115 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
  have hqHi : resSig116 / 8 < 2 ^ 113 := by
    refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
    rwa [show 2 ^ 113 * 8 = 2 ^ 116 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
  have hMNe : M ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hqEq
    exact Nat.not_le.mpr (Nat.two_pow_pos 112) (hqEq ▸ hqLo)
  have hShLe : sh ≤ 112 := by
    apply Classical.byContradiction; intro hgt
    have h1 : 2 ^ 113 ≤ M * 2 ^ sh := by
      have hm1 : 1 ≤ M := Nat.pos_of_ne_zero hMNe
      have hp : 2 ^ 113 ≤ 2 ^ sh :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Nat.lt_of_not_le hgt))
      calc 2 ^ 113 = 1 * 2 ^ 113 := (Nat.one_mul _).symm
        _ ≤ M * 2 ^ sh := Nat.mul_le_mul hm1 hp
    exact Nat.not_lt.mpr (hqEq ▸ h1) hqHi
  have hLogM : Nat.log2 M = 112 - sh := by
    apply Nat.le_antisymm
    · refine Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr ?_)
      have h1 : M * 2 ^ sh < 2 ^ (112 - sh + 1) * 2 ^ sh := by
        rw [← Nat.pow_add, show 112 - sh + 1 + sh = 113 by clear hSigLo hSigHi hqLo hqHi; omega]
        exact hqEq ▸ hqHi
      exact Nat.lt_of_mul_lt_mul_right h1
    · refine (Nat.le_log2 hMNe).mpr ?_
      have h1 : 2 ^ (112 - sh) * 2 ^ sh ≤ M * 2 ^ sh := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hShLe]; exact hqEq ▸ hqLo
      exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)
  exact ⟨hMNe, hShLe, hLogM, hqLo, hqHi, hqEq, hrgs0⟩

private theorem hwPackF128_normal_rgs0 (sOut : Bool) (resSig116 : Nat) (resExp : Int)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766) (hrgs0 : resSig116 % 8 = 0) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 ((if sOut then 2 ^ 127 else 0) + resExp.toNat * 2 ^ 112 + (resSig116 / 8 - 2 ^ 112)) := by
  unfold hwPackF128
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  apply congrArg (BitVec.ofNat 128)
  have hInc0 : (if 4 < resSig116 % 8 ∨ (resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1) then 1 else 0) = 0 := by
    rw [hrgs0]; exact ite_eq_right_iff.mpr (by intro h; rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide))
  exact Eq.trans (congrArg _ hInc0) (Nat.add_zero _)

/-- Exact normal-output left-shift equivalence: whenever `1 ≤ resExp ≤ 32766`, `resExp - 16495 ≤ e`,
    and `resSig116 = (M * 2^(e - (resExp - 16495)).toNat) * 8`, `hwPackF128` equals `fpRoundDyadicRN`. -/
private theorem hwPackF128_eq_fpRoundDyadicRN_exact (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766)
    (heGe : resExp - 16495 ≤ e)
    (hMEq : resSig116 = M * 2 ^ (e - (resExp - 16495)).toNat * 8) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  rcases exact_log2_aux resSig116 M (e - (resExp - 16495)).toNat hSigLo hSigHi hMEq with
    ⟨hMNe, hShLe, hLogM, hqLo, hqHi, hqEq, hrgs0⟩
  have hLog : e + Int.ofNat (Nat.log2 M + 1) - 113 = resExp - 16495 := by
    rw [hLogM, Int.ofNat_eq_natCast]
    exact (fun (e r : Int) (_ : r - 16495 ≤ e) (_ : (e - (r - 16495)).toNat ≤ 112) => by omega) e resExp heGe hShLe
  have hShl : M <<< (e - (resExp - 16495)).toNat = resSig116 / 8 := by rw [Nat.shiftLeft_eq]; exact hqEq.symm
  have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
  have hFracLt : resSig116 / 8 - 2 ^ 112 < 2 ^ 112 := Nat.sub_lt_left_of_lt_add hqLo (h2113 ▸ hqHi)
  have hResLt : resExp.toNat < 32768 :=
    (fun (r : Int) (_ : 1 ≤ r) (_ : r ≤ 32766) => by omega) resExp hExpLo hExpHi
  rw [fpRoundDyadicRN_exact_normal sOut M (resSig116 / 8) e resExp hMNe hqLo hqHi hExpLo hExpHi heGe hLog hShl,
    fpFormat128_packNat_eq sOut resExp.toNat (resSig116 / 8 - 2 ^ 112) hResLt hFracLt,
    hwPackF128_normal_rgs0 sOut resSig116 resExp hExpLo hExpHi hrgs0]

/-- Rounding any dyadic value strictly within `±2^(d-3)` of a normal `binary128` significand `sigB * 2^d`
    (with `d ≥ 4` and any `stickyIn`) always rounds back to `(sOut, eB, sigB - 2^112)`. -/
private theorem fpRoundDyadicRN_near_normal (sOut : Bool) (sigB eB M d : Nat) (st : Bool)
    (hSigLo : 2 ^ 112 ≤ sigB) (hSigHi : sigB < 2 ^ 113)
    (heLo : 1 ≤ eB) (heHi : eB ≤ 32766)
    (hd : 4 ≤ d)
    (hLo : sigB * 2 ^ d < M + 2 ^ (d - 3))
    (hHi : M + 2 ^ (d - 3) < (sigB + 1) * 2 ^ d ∧ M < sigB * 2 ^ d + 2 ^ (d - 3)) :
    BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M ((eB : Int) - 16495 - (d : Int)) st) =
      BitVec.ofNat 128 (fpFormat128.packNat sOut eB (sigB - 2 ^ 112)) := by
  have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
  have hPowD : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have h1 : 2 ^ d = 2 ^ (3 + (d - 3)) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_add]
  have hPowD2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have h1 : 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hPowDm1 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
    have h1 : 2 ^ (d - 1) = 2 ^ (2 + (d - 3)) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_add]
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have h113 : (1 <<< (fpFormat128.fracBits + 1) : Nat) = 2 ^ 113 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have hMNe : M ≠ 0 := by
    have h1 : 2 ^ 112 * 2 ^ d ≤ sigB * 2 ^ d := Nat.mul_le_mul_right _ hSigLo
    have h2 : 2 ^ (d - 3) < 2 ^ 112 * 2 ^ d := by
      have hpos : 0 < 2 ^ (d - 3) := Nat.two_pow_pos (d - 3)
      rw [hPowD]
      calc 2 ^ (d - 3) < 8 * 2 ^ (d - 3) := by omega
        _ = 1 * (8 * 2 ^ (d - 3)) := (Nat.one_mul _).symm
        _ ≤ 2 ^ 112 * (8 * 2 ^ (d - 3)) := Nat.mul_le_mul_right _ (Nat.two_pow_pos 112)
    omega
  by_cases hGeB : sigB * 2 ^ d ≤ M
  · -- Case 1: M ≥ sigB * 2^d; quot = sigB, roundBit = false
    have hMLo : 2 ^ (112 + d) ≤ M := by
      rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hSigLo) hGeB
    have hMHi : M < 2 ^ (113 + d) := by
      rw [Nat.pow_add]
      have h1 : M < (sigB + 1) * 2 ^ d := by omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hSigHi)
    have hLogM : Nat.log2 M = 112 + d := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d + 1 = 113 + d by omega]; exact hMHi))
      · exact (Nat.le_log2 hMNe).mpr hMLo
    unfold fpRoundDyadicRN
    have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
    simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
    have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
        (eB : Int) - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    have hNotTiny : ¬ ((eB : Int) - 16495 < -16494) := by omega
    have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
        then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
        (eB : Int) - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
    rw [hUlp]
    have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495) ≥ 0) := by omega
    have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495))).toNat = d := by omega
    simp only [hNotGe, ↓reduceIte, hNeg]
    unfold fpRshiftWithRoundSticky
    have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
    simp only [hLeMax, ↓reduceIte]
    have hQuot : M >>> d = sigB := by
      rw [Nat.shiftRight_eq_div_pow]
      have hMsplit : M = 2 ^ d * sigB + (M - sigB * 2 ^ d) := by rw [Nat.mul_comm]; omega
      rw [hMsplit, Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hRBit : (M >>> (d - 1) &&& 1) = 0 := by
      have hMsplit : M = 2 ^ (d - 1) * (2 * sigB) + (M - sigB * 2 ^ d) := by
        have : sigB * 2 ^ d = 2 ^ (d - 1) * (2 * sigB) := by
          rw [hPowD2, ← Nat.mul_assoc, Nat.mul_comm sigB 2, Nat.mul_comm _ (2 ^ (d - 1))]
        omega
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hMsplit,
        Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
        Nat.mul_mod_right]
    simp only [hQuot, hRBit, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hNotGe113 : ¬ (sigB ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
    have hNotGt : ¬ ((eB : Int) - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
    have hNotLt : ¬ (sigB < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
    simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
    have hBiased : ((eB : Int) - 16495 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
    rw [hBiased, h112]
  · -- Case 2: M < sigB * 2^d
    have hLtB : M < sigB * 2 ^ d := by omega
    by_cases hEqMin : sigB = 2 ^ 112
    · -- Subcase 2a: sigB = 2^112, so M is just below 2^(112 + d), log2 M = 112 + d - 1
      have hMLo : 2 ^ (112 + d - 1) ≤ M := by
        have h1 : 2 ^ (112 + d - 1) = 2 ^ 112 * 2 ^ (d - 1) := by
          rw [← Nat.pow_add, show 112 + d - 1 = 112 + (d - 1) by omega]
        rw [hEqMin, hPowD2] at hLo
        have : 2 ^ 112 * (2 * 2 ^ (d - 1)) = 2 ^ 112 * 2 ^ (d - 1) + 2 ^ 112 * 2 ^ (d - 1) := by
          rw [Nat.mul_left_comm, Nat.two_mul]
        have : 2 ^ (d - 3) ≤ 2 ^ 112 * 2 ^ (d - 1) := by
          have : 1 ≤ 2 ^ 112 := Nat.two_pow_pos 112
          calc 2 ^ (d - 3) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 1 * 2 ^ (d - 1) := (Nat.one_mul _).symm
            _ ≤ 2 ^ 112 * 2 ^ (d - 1) := Nat.mul_le_mul_right _ this
        omega
      have hMHi : M < 2 ^ (112 + d) := by rw [Nat.pow_add, ← hEqMin]; exact hLtB
      have hLogM : Nat.log2 M = 112 + d - 1 := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d - 1 + 1 = 112 + d by omega]; exact hMHi))
        · exact (Nat.le_log2 hMNe).mpr hMLo
      unfold fpRoundDyadicRN
      have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
      simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
      by_cases he1 : eB = 1
      · -- Sub-subcase: eB = 1, ulpExp2 = -16494 = minExp2, shift = -d, quot = 2^112 - 1, round=1, sticky=1 → carries to (1, 0)
        subst he1
        have hIsTiny : ((((1 : Nat) : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) < -16494) := by
          rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        simp only [hMinExp, decide_eq_true hIsTiny, ↓reduceIte]
        have hNotGe : ¬ ((((1 : Nat) : Int) - 16495 - (d : Int)) - -16494 ≥ 0) := by omega
        have hNeg : (-((((1 : Nat) : Int) - 16495 - (d : Int)) - -16494)).toNat = d := by omega
        simp only [hNotGe, ↓reduceIte, hNeg]
        unfold fpRshiftWithRoundSticky
        have hLeMax : ¬ (d > 112 + d - 1 + 1 + 1) := by omega
        simp only [hLeMax, ↓reduceIte]
        have hRemEq : M = 2 ^ d * (2 ^ 112 - 1) + (2 ^ d - (2 ^ 112 * 2 ^ d - M)) := by
          rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
          have : 2 ^ d ≤ 2 ^ 112 * 2 ^ d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 112)
          rw [hEqMin] at hLo hLtB; omega
        have hDelta : 2 ^ 112 * 2 ^ d - M < 2 ^ (d - 3) := by rw [hEqMin] at hLo hLtB; omega
        have hDeltaPos : 0 < 2 ^ 112 * 2 ^ d - M := by rw [hEqMin] at hLtB; omega
        have hQuot : M >>> d = 2 ^ 112 - 1 := by
          rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos d),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hSplit : M = 2 ^ (d - 1) * (2 * (2 ^ 112 - 1) + 1) + (2 ^ (d - 1) - (2 ^ 112 * 2 ^ d - M)) := by
          have h1 : 2 ^ (d - 1) * (2 * (2 ^ 112 - 1) + 1) = 2 ^ 112 * 2 ^ d - 2 ^ (d - 1) := by
            have h2112p : 1 ≤ (2 : Nat) ^ 112 := Nat.two_pow_pos 112
            rw [hPowD2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 1)) 2]
            generalize (2 : Nat) ^ 112 = p at h2112p ⊢
            generalize (2 : Nat) ^ (d - 1) = q
            rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc 2 q p, Nat.mul_comm q p]
            have hge : 2 * q ≤ 2 * (p * q) := by
              rw [Nat.mul_comm p q, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h2112p
            omega
          rw [h1]; omega
        have hRBit : (M >>> (d - 1) &&& 1) = 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
            Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
            Nat.mul_add_mod]
        have hSBit : (M &&& (1 <<< (d - 1)) - 1) ≠ 0 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1,
            hSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hSNe : ((M &&& (1 <<< (d - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
        simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
        have hAdd1 : 2 ^ 112 - 1 + 1 = 2 ^ 112 := Nat.sub_add_cancel (Nat.two_pow_pos 112)
        rw [hAdd1]
        have hNotGe113 : ¬ ((2 : Nat) ^ 112 ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
        have hNotGt : ¬ ((-16494 : Int) > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
        rw [h112, hEqMin, Nat.sub_self]
        rfl
      · -- Sub-subcase: eB ≥ 2, ulpExp2 = eB - 1 - 16495, shift = -(d - 1), quot = 2^113 - 1, round=1, sticky=1 → carries to (eB, 0)
        have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
            (eB : Int) - 1 - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        have hNotTiny : ¬ ((eB : Int) - 1 - 16495 < -16494) := by omega
        have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
            then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
            (eB : Int) - 1 - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
        rw [hUlp]
        have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 1 - 16495) ≥ 0) := by omega
        have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 1 - 16495))).toNat = d - 1 := by omega
        simp only [hNotGe, ↓reduceIte, hNeg]
        unfold fpRshiftWithRoundSticky
        have hLeMax : ¬ (d - 1 > 112 + d - 1 + 1 + 1) := by omega
        simp only [hLeMax, ↓reduceIte]
        have hPowDm2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
          have h1 : 2 ^ (d - 1) = 2 ^ ((d - 2) + 1) := congrArg (2 ^ ·) (by omega)
          rw [h1, Nat.pow_succ, Nat.mul_comm]
        have hPowDm2' : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
          have h1 : 2 ^ (d - 2) = 2 ^ ((d - 3) + 1) := congrArg (2 ^ ·) (by omega)
          rw [h1, Nat.pow_succ, Nat.mul_comm]
        have h2113eq : 2 ^ 113 * 2 ^ (d - 1) = 2 ^ 112 * 2 ^ d := by
          rw [hPowD2, ← Nat.mul_assoc, Nat.pow_succ 2 112, Nat.mul_comm (2 ^ 112) 2]
        have hDelta : 2 ^ 113 * 2 ^ (d - 1) - M < 2 ^ (d - 3) := by rw [h2113eq, ← hEqMin]; omega
        have hDeltaPos : 0 < 2 ^ 113 * 2 ^ (d - 1) - M := by rw [h2113eq, ← hEqMin]; omega
        have hRemEq : M = 2 ^ (d - 1) * (2 ^ 113 - 1) + (2 ^ (d - 1) - (2 ^ 113 * 2 ^ (d - 1) - M)) := by
          rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
          have : 2 ^ (d - 1) ≤ 2 ^ 113 * 2 ^ (d - 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 113)
          omega
        have hQuot : M >>> (d - 1) = 2 ^ 113 - 1 := by
          rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos (d - 1)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hSplit : M = 2 ^ (d - 2) * (2 * (2 ^ 113 - 1) + 1) + (2 ^ (d - 2) - (2 ^ 113 * 2 ^ (d - 1) - M)) := by
          have h1 : 2 ^ (d - 2) * (2 * (2 ^ 113 - 1) + 1) = 2 ^ 113 * 2 ^ (d - 1) - 2 ^ (d - 2) := by
            have h2113p : 1 ≤ (2 : Nat) ^ 113 := Nat.two_pow_pos 113
            rw [hPowDm2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 2)) 2]
            generalize (2 : Nat) ^ 113 = p at h2113p ⊢
            generalize (2 : Nat) ^ (d - 2) = q
            rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc 2 q p, Nat.mul_comm q p]
            have hge : 2 * q ≤ 2 * (p * q) := by
              rw [Nat.mul_comm p q, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h2113p
            omega
          rw [h1]; omega
        have hRBit : (M >>> (d - 1 - 1) &&& 1) = 1 := by
          rw [show d - 1 - 1 = d - 2 by omega, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
            Nat.mul_add_div (Nat.two_pow_pos (d - 2)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
            Nat.mul_add_mod]
        have hSBit : (M &&& (1 <<< (d - 1 - 1)) - 1) ≠ 0 := by
          rw [show d - 1 - 1 = d - 2 by omega, Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1,
            hSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hSNe : ((M &&& (1 <<< (d - 1 - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
        simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
        have hAdd1 : 2 ^ 113 - 1 + 1 = 2 ^ 113 := Nat.sub_add_cancel (Nat.two_pow_pos 113)
        rw [hAdd1]
        have hGe113 : (2 : Nat) ^ 113 ≥ 1 <<< (fpFormat128.fracBits + 1) := by rw [h113]; exact Nat.le_refl _
        have hShr : (2 : Nat) ^ 113 >>> 1 = 2 ^ 112 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]
        have hNotGt : ¬ ((eB : Int) - 1 - 16495 + 1 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hGe113, hShr, hNotGt, hNotLt, ↓reduceIte]
        have hBiased : ((eB : Int) - 1 - 16495 + 1 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
        rw [hBiased, h112, hEqMin, Nat.sub_self]
    · -- Subcase 2b: sigB > 2^112, so M is in [(sigB - 1) * 2^d + 7/8 * 2^d, sigB * 2^d); quot = sigB - 1, round=1, sticky=1 → sigB
      have hSigGt : 2 ^ 112 < sigB := by omega
      have hMLo : 2 ^ (112 + d) ≤ M := by
        rw [Nat.pow_add]
        have h1 : 2 ^ 112 * 2 ^ d + 2 ^ d ≤ sigB * 2 ^ d := by
          have hadd : 2 ^ 112 * 2 ^ d + 2 ^ d = (2 ^ 112 + 1) * 2 ^ d := by rw [Nat.add_mul, Nat.one_mul]
          rw [hadd]; exact Nat.mul_le_mul_right _ hSigGt
        omega
      have hMHi : M < 2 ^ (113 + d) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le hLtB (Nat.mul_le_mul_right _ (Nat.le_of_lt hSigHi))
      have hLogM : Nat.log2 M = 112 + d := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d + 1 = 113 + d by omega]; exact hMHi))
        · exact (Nat.le_log2 hMNe).mpr hMLo
      unfold fpRoundDyadicRN
      have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
      simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
      have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
          (eB : Int) - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      have hNotTiny : ¬ ((eB : Int) - 16495 < -16494) := by omega
      have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
          then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
          (eB : Int) - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
      rw [hUlp]
      have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495) ≥ 0) := by omega
      have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495))).toNat = d := by omega
      simp only [hNotGe, ↓reduceIte, hNeg]
      unfold fpRshiftWithRoundSticky
      have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
      simp only [hLeMax, ↓reduceIte]
      have hDelta : sigB * 2 ^ d - M < 2 ^ (d - 3) := by omega
      have hDeltaPos : 0 < sigB * 2 ^ d - M := by omega
      have hRemEq : M = 2 ^ d * (sigB - 1) + (2 ^ d - (sigB * 2 ^ d - M)) := by
        rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
        have : 2 ^ d ≤ sigB * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hQuot : M >>> d = sigB - 1 := by
        rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos d),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hSplit : M = 2 ^ (d - 1) * (2 * (sigB - 1) + 1) + (2 ^ (d - 1) - (sigB * 2 ^ d - M)) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 1)) 2, ← hPowD2]; omega
      have hRBit : (M >>> (d - 1) &&& 1) = 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
          Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
          Nat.mul_add_mod]
      have hSBit : (M &&& (1 <<< (d - 1)) - 1) ≠ 0 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1, hSplit, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hSNe : ((M &&& (1 <<< (d - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
      simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
      have hAdd1 : sigB - 1 + 1 = sigB := Nat.sub_add_cancel (by omega)
      rw [hAdd1]
      have hNotGe113 : ¬ (sigB ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
      have hNotGt : ¬ ((eB : Int) - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
      have hNotLt : ¬ (sigB < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
      simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
      have hBiased : ((eB : Int) - 16495 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
      rw [hBiased, h112]

private theorem f128_unpackFp_inf {x : BitVec 128} (hInf : f128IsInf x = true) :
    fpFormat128.unpackFp x = .inf x.msb := by
  have hInf' := hInf
  unfold f128IsInf at hInf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hInf'
  rcases hInf' with ⟨he, hm⟩
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = 32767 := by
    have hE : (f128Exp x).toNat = 32767 := by rw [he]; rfl
    unfold f128Exp at hE
    rw [BitVec.extractLsb'_toNat] at hE
    rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]; exact hE
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = 0 := by
    have hM : (f128Mant x).toNat = 0 := by rw [hm]; rfl
    unfold f128Mant at hM
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hM
    rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, nat_and_pow2_sub1]; exact hM
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, 32767, 0) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  unfold AsmCore.FpFormat.unpackFp; dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  have hMax : fpFormat128.maxExp = 32767 := by decide
  rw [hMax]; rfl

private theorem fpProcessNaNs2_eq_none {a b : BitVec 128}
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  have hS : (fpProcessNaNs2 fpFormat128 a b).isSome = false := by
    rw [fpProcessNaNs2_isSome_iff, haN, hbN]; rfl
  cases h : fpProcessNaNs2 fpFormat128 a b with
  | none => rfl
  | some _ => simp [h] at hS

private theorem f128ResultEq_of_eq {a b : BitVec 128} (h : a = b) : F128ResultEq a b := by
  subst h; unfold F128ResultEq; split <;> simp_all

private theorem f128ResultEq_of_nan {a b : BitVec 128}
    (ha : f128IsNaN a = true) (hb : f128IsNaN b = true) : F128ResultEq a b := by
  unfold F128ResultEq; simp [ha, hb]

private theorem f128Add_of_finite {a b : BitVec 128}
    {sA sB : Bool} {mA mB : Nat} {eA eB : Int}
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false)
    (hUa : fpFormat128.unpackFp a = .finite sA mA eA)
    (hUb : fpFormat128.unpackFp b = .finite sB mB eB) :
    f128Add a b = BitVec.ofNat 128 (fpAddFiniteDyadicRN fpFormat128 sA mA eA sB mB eB) := by
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, hUa, hUb]
  rfl

private theorem f128_toNat_sign_abs (x : BitVec 128) :
    x.toNat = (if x.msb then 2 ^ 127 else 0) + (f128Abs x).toNat := by
  have habs : (f128Abs x).toNat = x.toNat % 2 ^ 127 := by
    unfold f128Abs
    rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
      nat_and_pow2_sub1]
  rw [habs, BitVec.msb_eq_decide, show (2 : Nat) ^ (128 - 1) = 2 ^ 127 from rfl]
  have hlt : x.toNat < 2 ^ 127 + 2 ^ 127 := by
    have : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := by rw [Nat.pow_succ, Nat.mul_two]
    have := x.isLt; omega
  by_cases hge : 2 ^ 127 ≤ x.toNat
  · simp only [decide_eq_true hge, ↓reduceIte]
    have hsub : x.toNat = 2 ^ 127 + (x.toNat - 2 ^ 127) := by omega
    have hmod : x.toNat % 2 ^ 127 = x.toNat - 2 ^ 127 := by
      calc x.toNat % 2 ^ 127 = (2 ^ 127 + (x.toNat - 2 ^ 127)) % 2 ^ 127 := by rw [← hsub]
        _ = (x.toNat - 2 ^ 127) % 2 ^ 127 := Nat.add_mod_left _ _
        _ = x.toNat - 2 ^ 127 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem f128_isZero_decomp {x : BitVec 128} (hZero : f128IsZero x = true) :
    (f128Abs x).toNat = 0 ∧ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 ∧ f128IsNaN x = false := by
  have hAbs0 : (f128Abs x).toNat = 0 := by
    unfold f128IsZero at hZero; rw [beq_iff_eq.mp hZero]; rfl
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  have h1 : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat = 0 ∧ (x.extractLsb' 0 64).toNat = 0 := by
    have := hAbs0; rw [habsNat] at this
    exact (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)).mp this
  have h2 : (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat / 2 ^ 64 = 0 := by
    have := h1.1; rw [habsHi] at this
    exact (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)).mp this
  have hm0 : (f128Mant x).toNat = 0 := by
    have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
    have hmod0 : (f128Mant x).toNat % 2 ^ 64 = 0 := by rw [← hlo]; exact h1.2
    rw [h2.2, hmod0] at hdm; omega
  have hNN : f128IsNaN x = false := by
    unfold f128IsNaN
    have heNe : f128Exp x ≠ 0x7fff#15 := by
      intro h; have := congrArg BitVec.toNat h; rw [h2.1] at this; exact absurd this (by decide)
    simp [heNe]
  exact ⟨hAbs0, h2.1, hm0, hNN⟩

private theorem f128_unpackFp_zero {x : BitVec 128} (hZero : f128IsZero x = true) :
    fpFormat128.unpackFp x = .zero x.msb := by
  rcases f128_isZero_decomp hZero with ⟨_, he0, hm0, _⟩
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = 0 := by
    unfold f128Exp at he0; rw [BitVec.extractLsb'_toNat] at he0
    rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]; exact he0
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = 0 := by
    unfold f128Mant at hm0; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hm0
    rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, nat_and_pow2_sub1]; exact hm0
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, 0, 0) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  unfold AsmCore.FpFormat.unpackFp; dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  have hMax : fpFormat128.maxExp = 32767 := by decide
  rw [hMax]; rfl

private theorem f128Add_nan_left (a b : BitVec 128) (ha : f128IsNaN a = true) :
    F128ResultEq (f128Add a b) (a ||| (1#128 <<< 111)) := by
  have hSome : (fpProcessNaNs2 fpFormat128 a b).isSome = true := by
    rw [fpProcessNaNs2_isSome_iff, ha]; rfl
  rcases Option.isSome_iff_exists.mp hSome with ⟨res, hres⟩
  have hAdd : f128Add a b = res := by unfold f128Add fpAddRN; rw [hres]
  rw [hAdd]
  exact f128ResultEq_of_nan (fpProcessNaNs2_isNaN_of_some hres) (f128IsNaN_or_quiet a ha)

private theorem f128Add_nan_right (a b : BitVec 128) (hb : f128IsNaN b = true) :
    F128ResultEq (f128Add a b) (b ||| (1#128 <<< 111)) := by
  have hSome : (fpProcessNaNs2 fpFormat128 a b).isSome = true := by
    rw [fpProcessNaNs2_isSome_iff, hb, Bool.or_true]
  rcases Option.isSome_iff_exists.mp hSome with ⟨res, hres⟩
  have hAdd : f128Add a b = res := by unfold f128Add fpAddRN; rw [hres]
  rw [hAdd]
  exact f128ResultEq_of_nan (fpProcessNaNs2_isNaN_of_some hres) (f128IsNaN_or_quiet b hb)

private theorem f128Add_inf_left (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) (haI : f128IsInf a = true) :
    F128ResultEq (f128Add a b) (if f128IsInf b && (a.msb != b.msb) then f128DefaultQNaN else a) := by
  apply f128ResultEq_of_eq
  have hNone := fpProcessNaNs2_eq_none haN hbN
  have hUa := f128_unpackFp_inf haI
  unfold f128Add fpAddRN
  rw [hNone, hUa]
  by_cases hbI : f128IsInf b = true
  · have hUb := f128_unpackFp_inf hbI
    rw [hUb]; dsimp only
    by_cases hSame : a.msb = b.msb
    · simp [hbI, hSame]
    · have hNe : (a.msb == b.msb) = false := beq_false_of_ne hSame
      have hBne : (a.msb != b.msb) = true := bne_iff_ne.mpr hSame
      simp only [hbI, hNe, hBne, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      rfl
  · have hbIf : f128IsInf b = false := Bool.eq_false_iff.mpr hbI
    simp only [hbIf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hbZ : f128IsZero b = true
    · rw [f128_unpackFp_zero hbZ]
    · have hbZf : f128IsZero b = false := Bool.eq_false_iff.mpr hbZ
      have hFin := (f128_finite_unpack b hbZf hbIf hbN).2.2
      by_cases he0 : (f128Exp b).toNat = 0
      · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
      · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

private theorem f128Add_inf_right (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false)
    (haI : f128IsInf a = false) (hbI : f128IsInf b = true) :
    F128ResultEq (f128Add a b) b := by
  apply f128ResultEq_of_eq
  have hNone := fpProcessNaNs2_eq_none haN hbN
  have hUb := f128_unpackFp_inf hbI
  unfold f128Add fpAddRN
  rw [hNone, hUb]
  by_cases haZ : f128IsZero a = true
  · rw [f128_unpackFp_zero haZ]
  · have haZf : f128IsZero a = false := Bool.eq_false_iff.mpr haZ
    have hFin := (f128_finite_unpack a haZf haI haN).2.2
    by_cases he0 : (f128Exp a).toNat = 0
    · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
    · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

private theorem f128Add_zero_zero (a b : BitVec 128)
    (haZ : f128IsZero a = true) (hbZ : f128IsZero b = true) :
    F128ResultEq (f128Add a b) (b &&& a) := by
  apply f128ResultEq_of_eq
  have haN := (f128_isZero_decomp haZ).2.2.2
  have hbN := (f128_isZero_decomp hbZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero haZ, f128_unpackFp_zero hbZ]
  change BitVec.ofNat 128 (fpFormat128.packZero (a.msb && b.msb)) = b &&& a
  have hToNat : ∀ x : BitVec 128, f128IsZero x = true → x = if x.msb then (1#128 <<< 127) else 0#128 := by
    intro x hx
    have hAbs0 := (f128_isZero_decomp hx).1
    apply BitVec.eq_of_toNat_eq
    rw [f128_toNat_sign_abs x, hAbs0, Nat.add_zero]
    cases x.msb <;> decide
  have haEq := hToNat a haZ
  have hbEq := hToNat b hbZ
  unfold AsmCore.FpFormat.packZero
  rw [fpFormat128_packNat_eq (a.msb && b.msb) 0 0 (by decide) (Nat.two_pow_pos 112)]
  rw [haEq, hbEq]
  cases a.msb <;> cases b.msb <;> decide

private theorem f128Add_zero_left (a b : BitVec 128)
    (haZ : f128IsZero a = true)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    F128ResultEq (f128Add a b) b := by
  apply f128ResultEq_of_eq
  have haN := (f128_isZero_decomp haZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero haZ]
  have hFin := (f128_finite_unpack b hbZ hbI hbN).2.2
  by_cases he0 : (f128Exp b).toNat = 0
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

private theorem f128Add_zero_right (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = true) :
    F128ResultEq (f128Add a b) a := by
  apply f128ResultEq_of_eq
  have hbN := (f128_isZero_decomp hbZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero hbZ]
  have hFin := (f128_finite_unpack a haZ haI haN).2.2
  by_cases he0 : (f128Exp a).toNat = 0
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

private theorem f128_packNat_self (x : BitVec 128) :
    BitVec.ofNat 128 (fpFormat128.packNat x.msb (f128Exp x).toNat (f128Mant x).toNat) = x := by
  rw [fpFormat128_packNat_eq x.msb (f128Exp x).toNat (f128Mant x).toNat (f128Exp x).isLt (f128Mant x).isLt]
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
  rw [Nat.mul_comm] at hdm
  rw [BitVec.toNat_ofNat, f128_toNat_sign_abs x, habsNat, habsHi, hlo, Nat.add_mul, Nat.mul_assoc,
    show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 from rfl, Nat.add_assoc ((f128Exp x).toNat * 2 ^ 112), hdm]
  have hlt : (if x.msb = true then 2 ^ 127 else 0) + ((f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat) < 2 ^ 128 := by
    have h1 : (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat < 2 ^ 127 := by
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 112 ≤ 32768 * 2 ^ 112 :=
        Nat.mul_le_mul_right _ (f128Exp x).isLt
      have hltM := (f128Mant x).isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have : 32768 * 2 ^ 112 = 2 ^ 127 := by rw [show (32768 : Nat) = 2 ^ 15 from rfl, ← Nat.pow_add]
      omega
    have h2128 : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := by rw [Nat.pow_succ, Nat.mul_two]
    cases x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [← Nat.add_assoc] at hlt ⊢
  exact Nat.mod_eq_of_lt hlt

/-- When `align = expB - expS ≥ 128` (`b17`), `f128Add big small = big` for both same and opposite signs. -/
private theorem f128Add_align_ge_128 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    f128Add big small = big := by
  rcases f128_finite_unpack big hbZ hbI hbN with ⟨heBLt, _, hUb⟩
  rcases f128_finite_unpack small hsZ hsI hsN with ⟨heSLt, hPosS, hUs⟩
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  have hExpBGe17 : 17 ≤ (normF128 big).2 := by omega
  have heBNe0 : (f128Exp big).toNat ≠ 0 := by
    intro h0; have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  let eB := (f128Exp big).toNat
  let sigB := 2 ^ 112 + (f128Mant big).toNat
  let mS := if (f128Exp small).toNat = 0 then (f128Mant small).toNat else 2 ^ 112 + (f128Mant small).toNat
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else ((f128Exp small).toNat : Int) - 16495
  have hUb' : fpFormat128.unpackFp big = .finite big.msb sigB ((eB : Int) - 16495) := by
    simp only [heBNe0, ↓reduceIte] at hUb; exact hUb
  have hUs' : fpFormat128.unpackFp small = .finite small.msb mS eS := by
    dsimp only [mS, eS]
    by_cases h0 : (f128Exp small).toNat = 0 <;> simp only [h0, ↓reduceIte] at hUs ⊢ <;> exact hUs
  rw [f128Add_of_finite hbN hsN hUb' hUs']
  have heBGe17 : 17 ≤ eB := by rw [hExpBEq] at hExpBGe17; omega
  have heBLe : eB ≤ 32766 := by omega
  have hSigBLo' : 2 ^ 112 ≤ sigB := by dsimp only [sigB]; omega
  have hSigBHi' : sigB < 2 ^ 113 := by
    have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    have := (f128Mant big).isLt; dsimp only [sigB]; omega
  -- Key bound: eB - 16495 ≥ eS, diff ≥ 16, and mS + 1 < 2^(diff - 3)
  have hExpGe : (eB : Int) - 16495 ≥ eS := by
    dsimp only [eS]; split
    · omega
    · rename_i hne; have := (hSne hne).1; omega
  have hDiffBound : 16 ≤ ((eB : Int) - 16495 - eS).toNat ∧
      mS + 1 < 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) := by
    by_cases h0 : (f128Exp small).toNat = 0
    · have hmPos := hPosS h0
      have hmS : mS = (f128Mant small).toNat := by simp [mS, h0]
      have heS : eS = -16494 := by simp [eS, h0]
      have hDiffEq : ((eB : Int) - 16495 - eS).toNat = eB - 1 := by rw [heS]; omega
      rcases hS0 h0 with ⟨hExpSLe0, hSigSEq, _⟩
      have hShiftGe : 128 + 1 - eB ≤ (1 - (normF128 small).2).toNat := by omega
      have hLtPow : (f128Mant small).toNat * 2 ^ (1 - (normF128 small).2).toNat < 2 ^ 113 := by
        rw [← hSigSEq]; exact hSigSHi
      have hMLt : (f128Mant small).toNat < 2 ^ (eB - 15) := by
        have h1 : (f128Mant small).toNat * 2 ^ (1 - (normF128 small).2).toNat <
            2 ^ (eB - 15) * 2 ^ (1 - (normF128 small).2).toNat := by
          rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hLtPow (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨by rw [hDiffEq]; omega, ?_⟩
      rw [hmS, hDiffEq]
      have hPow : 2 ^ (eB - 15) + 1 < 2 ^ (eB - 1 - 3) := by
        have h1 : 2 ^ (eB - 1 - 3) = 2 ^ 11 * 2 ^ (eB - 15) := by
          rw [← Nat.pow_add, show 11 + (eB - 15) = eB - 1 - 3 by omega]
        have hpos := Nat.two_pow_pos (eB - 15)
        rw [h1, show (2 : Nat) ^ 11 = 2048 from rfl]; omega
      omega
    · have hmS : mS = 2 ^ 112 + (f128Mant small).toNat := by simp [mS, h0]
      have heS : eS = ((f128Exp small).toNat : Int) - 16495 := by simp [eS, h0]
      have hExpSEq := (hSne h0).1
      have hDiffGe : 128 ≤ ((eB : Int) - 16495 - eS).toNat := by rw [heS]; omega
      refine ⟨by omega, ?_⟩
      have hmSLt : mS < 2 ^ 113 := by
        have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
        have := (f128Mant small).isLt; rw [hmS]; omega
      have hPow : 2 ^ 113 + 1 < 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) := by
        have hle : 2 ^ 125 ≤ 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h125 : 2 ^ 125 = 2 ^ 12 * 2 ^ 113 := by rw [← Nat.pow_add]
        have hpos := Nat.two_pow_pos 113
        rw [h125, show (2 : Nat) ^ 12 = 4096 from rfl] at hle; omega
      omega
  -- Now unfold fpAddFiniteDyadicRN and apply fpRoundDyadicRN_near_normal in both diff ≤ 230 and diff > 230
  have hPackEq : BitVec.ofNat 128 (fpFormat128.packNat big.msb eB (sigB - 2 ^ 112)) = big := by
    have hSub : sigB - 2 ^ 112 = (f128Mant big).toNat := by dsimp only [sigB]; omega
    rw [hSub]; exact f128_packNat_self big
  refine Eq.trans ?_ hPackEq
  unfold fpAddFiniteDyadicRN
  simp only [hExpGe, ↓reduceIte]
  let diff := ((eB : Int) - 16495 - eS).toNat
  change 16 ≤ diff ∧ mS + 1 < 2 ^ (diff - 3) at hDiffBound
  have heBPos : 1 ≤ eB := by omega
  have hMaxShift : 2 * fpFormat128.fracBits + 6 = 230 := rfl
  rw [hMaxShift]
  by_cases hLe230 : diff ≤ 230
  · simp only [show ((eB : Int) - 16495 - eS).toNat ≤ 230 from hLe230, ↓reduceIte]
    have heSEq : eS = (eB : Int) - 16495 - (diff : Int) := by dsimp only [diff]; omega
    have hDiffSelf : ((eB : Int) - 16495 - ((eB : Int) - 16495 - (diff : Int))).toNat = diff := by omega
    rw [heSEq, hDiffSelf, Nat.shiftLeft_eq]
    have hmSPos : 0 < mS := by
      dsimp only [mS]; split
      · rename_i h0; exact hPosS h0
      · have := Nat.two_pow_pos 112; omega
    have hmSLt : mS < 2 ^ (diff - 3) := by have := hDiffBound.2; omega
    have hPowD : 2 ^ diff = 8 * 2 ^ (diff - 3) := by
      have h1 : 2 ^ diff = 2 ^ (3 + (diff - 3)) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_add]
    by_cases hSame : big.msb = small.msb
    · simp only [hSame, beq_self_eq_true, ↓reduceIte]
      have hHi1 : sigB * 2 ^ diff + mS + 2 ^ (diff - 3) < (sigB + 1) * 2 ^ diff := by
        rw [Nat.add_mul sigB 1, Nat.one_mul, hPowD]; omega
      exact fpRoundDyadicRN_near_normal small.msb sigB eB (sigB * 2 ^ diff + mS) diff false
        hSigBLo' hSigBHi' heBPos heBLe (by omega) (by omega) ⟨hHi1, by omega⟩
    · have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hSame
      have hGt : sigB * 2 ^ diff > mS := by
        have h1 : 8 * 2 ^ (diff - 3) ≤ sigB * 2 ^ diff :=
          hPowD ▸ Nat.le_mul_of_pos_left (2 ^ diff) (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hSigBLo')
        omega
      have hNe : (sigB * 2 ^ diff == mS) = false := beq_false_of_ne (by omega)
      simp only [hBeqF, Bool.false_eq_true, Bool.not_false, hNe, hGt, ↓reduceIte]
      have hLo1 : sigB * 2 ^ diff < sigB * 2 ^ diff - mS + 2 ^ (diff - 3) := by omega
      have hHi1 : sigB * 2 ^ diff - mS + 2 ^ (diff - 3) < (sigB + 1) * 2 ^ diff := by
        rw [Nat.add_mul sigB 1, Nat.one_mul, hPowD]; omega
      exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ diff - mS) diff false
        hSigBLo' hSigBHi' heBPos heBLe (by omega) hLo1 ⟨hHi1, by omega⟩
  · simp only [show ¬ (((eB : Int) - 16495 - eS).toNat ≤ 230) from hLe230, ↓reduceIte]
    rw [Nat.shiftLeft_eq]
    have h230eq : Int.ofNat 230 = (230 : Int) := rfl
    rw [h230eq]
    have hm2Lt : (if diff - 230 > 256 then 0 else mS >>> (diff - 230)) + 1 < 2 ^ 227 := by
      have hmSLt : mS < 2 ^ 113 := by
        dsimp only [mS]; split
        · exact Nat.lt_trans (f128Mant small).isLt (Nat.pow_lt_pow_right (by decide) (by decide))
        · have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
          have := (f128Mant small).isLt; omega
      have hLe : (if diff - 230 > 256 then 0 else mS >>> (diff - 230)) ≤ mS := by
        split
        · exact Nat.zero_le _
        · rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hPow227 : 2 ^ 113 + 1 < 2 ^ 227 := by
        have h1 : 2 ^ 227 = 2 ^ 114 * 2 ^ 113 := by rw [← Nat.pow_add]
        have h2 : 2 ≤ 2 ^ 114 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 114)
        have h3 := Nat.two_pow_pos 113
        rw [h1]; have : 2 * 2 ^ 113 ≤ 2 ^ 114 * 2 ^ 113 := Nat.mul_le_mul_right _ h2; omega
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hLe (Nat.le_of_lt hmSLt)) 1) hPow227
    have hPow230 : 2 ^ 230 = 8 * 2 ^ 227 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    let m2s := if diff - 230 > 256 then 0 else mS >>> (diff - 230)
    let st := if diff - 230 > 256 then (mS != 0) else ((mS &&& ((1 <<< (diff - 230)) - 1)) != 0)
    change BitVec.ofNat 128 (if (big.msb == small.msb) = true then
        fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 + m2s) ((eB : Int) - 16495 - 230) st
      else if (!st) = true then
        if (sigB * 2 ^ 230 == m2s) = true then fpFormat128.packZero false
        else if sigB * 2 ^ 230 > m2s then
          fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 - m2s) ((eB : Int) - 16495 - 230) false
        else fpRoundDyadicRN fpFormat128 small.msb (m2s - sigB * 2 ^ 230) ((eB : Int) - 16495 - 230) false
      else fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 - m2s - 1) ((eB : Int) - 16495 - 230) true) = _
    have h227pos : 0 < (2 : Nat) ^ 227 := Nat.two_pow_pos 227
    have hGt : sigB * 2 ^ 230 > m2s := by
      have h1 : 8 * 2 ^ 227 ≤ sigB * 2 ^ 230 :=
        calc 8 * 2 ^ 227 = 2 ^ 230 := hPow230.symm
          _ ≤ sigB * 2 ^ 230 := Nat.le_mul_of_pos_left (2 ^ 230) (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hSigBLo')
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      generalize (2 : Nat) ^ 227 = p227 at h1 hm2Lt' h227pos
      generalize sigB * 2 ^ 230 = sb at h1 ⊢
      omega
    have hAdd1 : (sigB + 1) * 2 ^ 230 = sigB * 2 ^ 230 + 8 * 2 ^ 227 := by
      rw [Nat.add_mul sigB 1, Nat.one_mul, hPow230]
    have h230sub : (2 : Nat) ^ (230 - 3) = 2 ^ 227 := rfl
    by_cases hSame : big.msb = small.msb
    · simp only [hSame, beq_self_eq_true, ↓reduceIte]
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 + m2s + 2 ^ 227 := by
        generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
      have hHi1 : sigB * 2 ^ 230 + m2s + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
        rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at hm2Lt' h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
      have hHi2 : sigB * 2 ^ 230 + m2s < sigB * 2 ^ 230 + 2 ^ 227 := by
        generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb; omega
      exact fpRoundDyadicRN_near_normal small.msb sigB eB (sigB * 2 ^ 230 + m2s) 230 st
        hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩
    · have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hSame
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      cases hst : st
      · have hNe : (sigB * 2 ^ 230 == m2s) = false := beq_false_of_ne (Nat.ne_of_gt hGt)
        simp only [Bool.not_false, hNe, hGt, Bool.false_eq_true, ↓reduceIte]
        have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 - m2s + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb at hGt ⊢; omega
        have hHi1 : sigB * 2 ^ 230 - m2s + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
          rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        have hHi2 : sigB * 2 ^ 230 - m2s < sigB * 2 ^ 230 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ 230 - m2s) 230 false
          hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 - m2s - 1 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb at hGt ⊢; omega
        have hHi1 : sigB * 2 ^ 230 - m2s - 1 + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
          rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        have hHi2 : sigB * 2 ^ 230 - m2s - 1 < sigB * 2 ^ 230 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ 230 - m2s - 1) 230 true
          hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩

/-- Hardware packing for `align ≥ 128` (`b17`), same sign (`b17 → b8 → b26 → b28 → b29`):
    `hwPackF128 big.msb (sigB * 8 + 1) expB = big`. -/
private theorem hwPackF128_align_ge_128_same (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    hwPackF128 big.msb ((normF128 big).1 * 8 + 1) (normF128 big).2 = f128Add big small := by
  rw [f128Add_align_ge_128 big small hbZ hbI hbN hsZ hsI hsN hAlign]
  rcases normF128_props big hbZ hbI hbN with ⟨_, _, _, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, _, _, _⟩
  have heBNe0 : (f128Exp big).toNat ≠ 0 := fun h0 => by have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  rw [hExpBEq, hSigBEq]
  unfold hwPackF128
  have hExpGe17 : 17 ≤ (f128Exp big).toNat := by omega
  have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int)) := by omega
  have hNotLe0 : ¬ (((f128Exp big).toNat : Int) ≤ 0) := by omega
  simp only [hNotOvf, hNotLe0, ↓reduceIte]
  have hDiv : ((2 ^ 112 + (f128Mant big).toNat) * 8 + 1) / 8 = 2 ^ 112 + (f128Mant big).toNat := by omega
  have hMod : ((2 ^ 112 + (f128Mant big).toNat) * 8 + 1) % 8 = 1 := by omega
  have hToNat : (((f128Exp big).toNat : Int)).toNat = (f128Exp big).toNat := Int.toNat_natCast _
  rw [hDiv, hMod, hToNat]
  have hInc0 : (if 4 < 1 ∨ (1 = 4 ∧ (2 ^ 112 + (f128Mant big).toNat) % 2 = 1) then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr (by intro h; rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide))
  rw [hInc0, Nat.add_zero, Nat.add_sub_cancel_left]
  rw [← fpFormat128_packNat_eq big.msb (f128Exp big).toNat (f128Mant big).toNat (f128Exp big).isLt (f128Mant big).isLt]
  exact f128_packNat_self big

/-- Hardware packing for `align ≥ 128` (`b17`), opposite sign (`b17 → b18 → b24 → {b26, b25→b28}`):
    both `mantB > 0` (`resSig116 = sigB * 8 - 1, resExp = expB`) and `mantB = 0` (`resSig116 = (2^115 - 1) * 2, resExp = expB - 1`)
    pack back to `big = f128Add big small`. -/
private theorem hwPackF128_align_ge_128_opp (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    (if (normF128 big).1 = 2 ^ 112 then
      hwPackF128 big.msb (((normF128 big).1 * 8 - 1) * 2) ((normF128 big).2 - 1)
    else
      hwPackF128 big.msb ((normF128 big).1 * 8 - 1) (normF128 big).2) = f128Add big small := by
  rw [f128Add_align_ge_128 big small hbZ hbI hbN hsZ hsI hsN hAlign]
  rcases normF128_props big hbZ hbI hbN with ⟨_, _, _, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, _, _, _⟩
  have heBNe0 : (f128Exp big).toNat ≠ 0 := fun h0 => by have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  rw [hExpBEq, hSigBEq]
  have hExpGe17 : 17 ≤ (f128Exp big).toNat := by omega
  have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
  by_cases hm0 : (f128Mant big).toNat = 0
  · simp only [hm0, Nat.add_zero, ↓reduceIte]
    unfold hwPackF128
    have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int) - 1) := by omega
    have hNotLe0 : ¬ (((f128Exp big).toNat : Int) - 1 ≤ 0) := by omega
    simp only [hNotOvf, hNotLe0, ↓reduceIte]
    have hDiv : ((2 ^ 112 * 8 - 1) * 2) / 8 = 2 ^ 112 + 2 ^ 112 - 1 := by
      generalize (2 : Nat) ^ 112 = p at h2112pos ⊢; omega
    have hMod : ((2 ^ 112 * 8 - 1) * 2) % 8 = 6 := by
      generalize (2 : Nat) ^ 112 = p at h2112pos ⊢; omega
    have hToNat : (((f128Exp big).toNat : Int) - 1).toNat = (f128Exp big).toNat - 1 := by omega
    rw [hDiv, hMod, hToNat]
    have hSelf : BitVec.ofNat 128 ((if big.msb then 2 ^ 127 else 0) + (f128Exp big).toNat * 2 ^ 112 + 0) = big := by
      have h1 := f128_packNat_self big
      rw [hm0, fpFormat128_packNat_eq big.msb (f128Exp big).toNat 0 (f128Exp big).isLt (Nat.two_pow_pos 112)] at h1
      exact h1
    refine Eq.trans ?_ hSelf
    apply congrArg (BitVec.ofNat 128)
    have hInc1 : (if 4 < 6 ∨ (6 = 4 ∧ True) then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by decide)) h)
    rw [hInc1]
    have hmul : ((f128Exp big).toNat - 1) * 2 ^ 112 + 2 ^ 112 = (f128Exp big).toNat * 2 ^ 112 := by
      have h1 : (f128Exp big).toNat = ((f128Exp big).toNat - 1) + 1 := by omega
      calc ((f128Exp big).toNat - 1) * 2 ^ 112 + 2 ^ 112
          = ((f128Exp big).toNat - 1 + 1) * 2 ^ 112 := by rw [Nat.add_mul, Nat.one_mul]
        _ = (f128Exp big).toNat * 2 ^ 112 := by rw [← h1]
    generalize (2 : Nat) ^ 112 = p at h2112pos hmul ⊢
    omega
  · have hNe : ¬ (2 ^ 112 + (f128Mant big).toNat = 2 ^ 112) := by omega
    simp only [hNe, ↓reduceIte]
    unfold hwPackF128
    have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int)) := by omega
    have hNotLe0 : ¬ (((f128Exp big).toNat : Int) ≤ 0) := by omega
    simp only [hNotOvf, hNotLe0, ↓reduceIte]
    have hDiv : ((2 ^ 112 + (f128Mant big).toNat) * 8 - 1) / 8 = 2 ^ 112 + (f128Mant big).toNat - 1 := by omega
    have hMod : ((2 ^ 112 + (f128Mant big).toNat) * 8 - 1) % 8 = 7 := by omega
    have hToNat : (((f128Exp big).toNat : Int)).toNat = (f128Exp big).toNat := Int.toNat_natCast _
    rw [hDiv, hMod, hToNat]
    have hSelf : BitVec.ofNat 128 ((if big.msb then 2 ^ 127 else 0) + (f128Exp big).toNat * 2 ^ 112 + (f128Mant big).toNat) = big := by
      have h1 := f128_packNat_self big
      rw [fpFormat128_packNat_eq big.msb (f128Exp big).toNat (f128Mant big).toNat (f128Exp big).isLt (f128Mant big).isLt] at h1
      exact h1
    refine Eq.trans ?_ hSelf
    apply congrArg (BitVec.ofNat 128)
    have hInc1 : (if 4 < 7 ∨ (7 = 4 ∧ (2 ^ 112 + (f128Mant big).toNat - 1) % 2 = 1) then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by decide)) h)
    rw [hInc1]
    generalize (2 : Nat) ^ 112 = p at h2112pos ⊢
    omega

/-- Common dyadic bridge for `0 ≤ align ≤ 127`: expresses `f128Add big small` directly via
    `fpRoundDyadicRN` with `stickyIn = false` at scale `eS ≥ -16494`, relating `M * 2^shiftS`
    to `sigB * 2^align ± sigS`. -/
private theorem f128Add_finite_align_le_127 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
    let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
    expS ≤ expB ∧ -16494 ≤ eS ∧ eS = expS - 16495 + Int.ofNat shiftS ∧
    sigS ≤ sigB * 2 ^ align ∧
    (2 ^ shiftS ∣ sigS) ∧ (2 ^ shiftS ∣ sigB * 2 ^ align) ∧
    (big.msb = small.msb →
      f128Add big small =
        BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb ((sigB * 2 ^ align + sigS) / 2 ^ shiftS) eS false)) ∧
    (big.msb ≠ small.msb → sigB * 2 ^ align = sigS → f128Add big small = 0#128) ∧
    (big.msb ≠ small.msb → sigS < sigB * 2 ^ align →
      f128Add big small =
        BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb ((sigB * 2 ^ align - sigS) / 2 ^ shiftS) eS false)) := by
  rcases f128_finite_unpack big hbZ hbI hbN with ⟨heBLt, hPosB, hUb⟩
  rcases f128_finite_unpack small hsZ hsI hsN with ⟨heSLt, hPosS, hUs⟩
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases normF128_mono hsZ hsI hsN hbZ hbI hbN hle with ⟨hExpLe, hSigLeEq⟩
  dsimp only
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let mB := if (f128Exp big).toNat = 0 then (f128Mant big).toNat else 2 ^ 112 + (f128Mant big).toNat
  let eB : Int := if (f128Exp big).toNat = 0 then -16494 else ((f128Exp big).toNat : Int) - 16495
  let mS := if (f128Exp small).toNat = 0 then (f128Mant small).toNat else 2 ^ 112 + (f128Mant small).toNat
  have hUb' : fpFormat128.unpackFp big = .finite big.msb mB eB := by
    dsimp only [mB, eB]
    by_cases h0 : (f128Exp big).toNat = 0 <;> simp only [h0, ↓reduceIte] at hUb ⊢ <;> exact hUb
  have hUs' : fpFormat128.unpackFp small = .finite small.msb mS eS := by
    dsimp only [mS, eS, expS]
    by_cases h0 : (f128Exp small).toNat = 0
    · simp only [h0, ↓reduceIte] at hUs ⊢; exact hUs
    · simp only [h0, ↓reduceIte] at hUs ⊢
      rw [(hSne h0).1]; exact hUs
  have heSGe : -16494 ≤ eS := by
    dsimp only [eS, expS]; split
    · omega
    · rename_i hne; have := (hSne hne).1; omega
  have heSEq : eS = expS - 16495 + Int.ofNat shiftS := by
    dsimp only [eS, shiftS, expS]; split
    · rename_i h0; have := (hS0 h0).1; rw [Int.ofNat_eq_natCast]; omega
    · rw [show Int.ofNat 0 = (0 : Int) from rfl]; omega
  have hExpGe : eB ≥ eS := by
    dsimp only [eB, eS, expS]; split <;> split
    · omega
    · rename_i hB0' hSNe0
      have := (hB0 hB0').1; have := (hSne hSNe0).1; omega
    · omega
    · rename_i hBNe0 hSNe0
      have := (hBne hBNe0).1; have := (hSne hSNe0).1; omega
  have hDiffLe : (eB - eS).toNat ≤ align := by
    dsimp only [eB, eS, align, expB, expS]; split <;> split
    · omega
    · rename_i hB0' hSNe0
      have := (hB0 hB0').1; have := (hSne hSNe0).1; omega
    · rename_i hBNe0 hS0'
      have := (hBne hBNe0).1; have := (hS0 hS0').1; omega
    · rename_i hBNe0 hSNe0
      have := (hBne hBNe0).1; have := (hSne hSNe0).1; omega
  have hSigSMul : sigS = mS * 2 ^ shiftS := by
    dsimp only [sigS, mS, shiftS, expS]; split
    · rename_i h0; exact (hS0 h0).2.1
    · rename_i hne; rw [Nat.pow_zero, Nat.mul_one]; exact (hSne hne).2
  have hSigBMul : sigB * 2 ^ align = (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
    by_cases hB0' : (f128Exp big).toNat = 0
    · have hS0' : (f128Exp small).toNat = 0 := by
        apply Classical.byContradiction; intro hne
        have := (hB0 hB0').1; have := (hSne hne).1; omega
      have heBEq : eB = -16494 := by simp [eB, hB0']
      have heSEq' : eS = -16494 := by simp [eS, hS0']
      have hmBEq : mB = (f128Mant big).toNat := by simp [mB, hB0']
      have hShSEq : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
      have hBInfo := hB0 hB0'
      have hSInfo := hS0 hS0'
      rw [heBEq, heSEq', hmBEq, hShSEq]
      simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
      dsimp only [sigB, expB, expS]
      rw [hBInfo.2.1, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; dsimp only [align, expB, expS]; omega
    · have hmBEq : mB = sigB := by simp only [mB, sigB, hB0', ↓reduceIte]; exact (hBne hB0').2.symm
      have heBEq : eB = expB - 16495 := by simp only [eB, expB, hB0', ↓reduceIte]; rw [(hBne hB0').1]
      rw [hmBEq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      have hAdd : (eB - eS).toNat + shiftS = align := by
        rw [heBEq, heSEq, Int.ofNat_eq_natCast] at hExpGe ⊢
        dsimp only [align]; omega
      exact hAdd.symm
  have hDvdS : 2 ^ shiftS ∣ sigS := by rw [hSigSMul]; exact Nat.dvd_mul_left _ _
  have hDvdB : 2 ^ shiftS ∣ sigB * 2 ^ align := by rw [hSigBMul]; exact Nat.dvd_mul_left _ _
  have hSigLe : sigS ≤ sigB * 2 ^ align := by
    by_cases hEq : expS = expB
    · have ha0 : align = 0 := by dsimp only [align]; omega
      rw [ha0, Nat.pow_zero, Nat.mul_one]; exact hSigLeEq hEq
    · have haGe1 : 1 ≤ align := by dsimp only [align]; omega
      have hPow2 : 2 ≤ 2 ^ align := Nat.pow_le_pow_right (by decide : 0 < 2) haGe1
      have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 * 2 := by rw [Nat.pow_succ]
      calc sigS ≤ 2 ^ 113 := Nat.le_of_lt hSigSHi
        _ = 2 ^ 112 * 2 := h2113
        _ ≤ sigB * 2 ^ align := Nat.mul_le_mul hSigBLo hPow2
  have hmSLe : mS ≤ mB * 2 ^ (eB - eS).toNat := by
    have h1 : mS * 2 ^ shiftS ≤ (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
      rw [← hSigSMul, ← hSigBMul]; exact hSigLe
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos shiftS)
  have hSumDiv : (sigB * 2 ^ align + sigS) / 2 ^ shiftS = mB * 2 ^ (eB - eS).toNat + mS := by
    rw [hSigBMul, hSigSMul, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos shiftS)]
  have hSubDiv : (sigB * 2 ^ align - sigS) / 2 ^ shiftS = mB * 2 ^ (eB - eS).toNat - mS := by
    rw [hSigBMul, hSigSMul, ← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos shiftS)]
  have hLe230 : (eB - eS).toNat ≤ 2 * fpFormat128.fracBits + 6 := by
    change (eB - eS).toNat ≤ 230; dsimp only [align] at hDiffLe; omega
  have hAddUnfold : f128Add big small =
      BitVec.ofNat 128 (
        if (big.msb == small.msb) = true then
          fpRoundDyadicRN fpFormat128 big.msb (mB * 2 ^ (eB - eS).toNat + mS) eS false
        else if (mB * 2 ^ (eB - eS).toNat == mS) = true then
          fpFormat128.packZero false
        else if mB * 2 ^ (eB - eS).toNat > mS then
          fpRoundDyadicRN fpFormat128 big.msb (mB * 2 ^ (eB - eS).toNat - mS) eS false
        else
          fpRoundDyadicRN fpFormat128 small.msb (mS - mB * 2 ^ (eB - eS).toNat) eS false) := by
    rw [f128Add_of_finite hbN hsN hUb' hUs']
    unfold fpAddFiniteDyadicRN
    simp only [hExpGe, hLe230, ↓reduceIte, Bool.not_false, Nat.shiftLeft_eq]
  refine ⟨hExpLe, heSGe, heSEq, hSigLe, hDvdS, hDvdB, ?_, ?_, ?_⟩
  · intro hSame
    rw [hAddUnfold, hSumDiv]
    simp only [hSame, beq_self_eq_true, ↓reduceIte]; rfl
  · intro hOpp hEq
    have hmEq : mB * 2 ^ (eB - eS).toNat = mS := by
      have h1 : (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS = mS * 2 ^ shiftS := by
        rw [← hSigBMul, ← hSigSMul]; exact hEq
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos shiftS) h1
    have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hOpp
    rw [hAddUnfold]
    simp only [hBeqF, Bool.false_eq_true, hmEq, beq_self_eq_true, ↓reduceIte]
    unfold AsmCore.FpFormat.packZero
    rw [fpFormat128_packNat_eq false 0 0 (by decide) (Nat.two_pow_pos 112)]
    rfl
  · intro hOpp hLt
    have hmGt : mB * 2 ^ (eB - eS).toNat > mS := by
      have h1 : mS * 2 ^ shiftS < (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
        rw [← hSigSMul, ← hSigBMul]; exact hLt
      exact Nat.lt_of_mul_lt_mul_right h1
    have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hOpp
    have hNe : (mB * 2 ^ (eB - eS).toNat == mS) = false := beq_false_of_ne (Nat.ne_of_gt hmGt)
    rw [hAddUnfold, hSubDiv]
    simp only [hBeqF, Bool.false_eq_true, hNe, hmGt, ↓reduceIte]; rfl

/-- Bitwise OR with `1` (or `0`) on a natural number: preserves `n / 2` and `n / 8`, and shifts
    `n % 8` by at most `+1` (only setting bit 0 when `n` was even). -/
private theorem nat_or_bit0_props (n : Nat) (b : Bool) :
    let m := n ||| (if b then 1 else 0)
    m / 2 = n / 2 ∧ m / 8 = n / 8 ∧ m % 8 = (n % 8) ||| (if b then 1 else 0) ∧
    (b = false → m = n) ∧
    (b = true → (n % 2 = 0 → m = n + 1) ∧ (n % 2 = 1 → m = n)) := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
    exact ⟨trivial, trivial, trivial, fun _ => trivial, fun h => absurd h (by decide)⟩
  · simp only [↓reduceIte]
    have hmEq : n ||| 1 = if n % 2 = 0 then n + 1 else n := by
      have hdm := Nat.div_add_mod n 2
      have h1 : n = (n / 2) * 2 + n % 2 := by rw [Nat.mul_comm] at hdm; exact hdm.symm
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte]
        have hOr := nat_or_shiftLeft_eq_add (a := n / 2) (b := 1) (k := 1) (by decide)
        have h2 : (n / 2) * 2 = n := by omega
        have h3 : n ||| 1 = (n / 2 * 2 ^ 1) ||| 1 := by rw [Nat.pow_one, h2]
        rw [h3, hOr, Nat.pow_one, h2]
      · have ho : n % 2 = 1 := by omega
        simp only [he, ↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero, ho]
        | succ k => simp [Nat.testBit_succ]
    have hDiv2 : (n ||| 1) / 2 = n / 2 := by rw [hmEq]; split <;> omega
    have hDiv8 : (n ||| 1) / 8 = n / 8 := by rw [hmEq]; split <;> omega
    have hMod8 : (n ||| 1) % 8 = (n % 8) ||| 1 := by
      rw [hmEq]
      have h1 : (n % 8) ||| 1 = if (n % 8) % 2 = 0 then n % 8 + 1 else n % 8 := by
        have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
        revert hlt; generalize n % 8 = r; intro hlt
        match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      rw [h1]; split <;> split <;> omega
    refine ⟨hDiv2, hDiv8, hMod8, fun h => absurd h (by decide), fun _ => ⟨?_, ?_⟩⟩
    · intro he; rw [hmEq]; simp only [he, ↓reduceIte]
    · intro ho; rw [hmEq]; simp only [show ¬ (n % 2 = 0) by omega, ↓reduceIte]

/-- Hardware same-sign addition equivalence for `0 ≤ align ≤ 127` (`b8`/`b9 → b26 → b28 → {b27, b29, b30}`). -/
private theorem hwPackF128_align_le_127_same (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hSame : big.msb = small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let qS := (sigS * 8) / 2 ^ align
    let remS := (sigS * 8) % 2 ^ align
    let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
    let sum := sigB * 8 + sHw
    (if sum < 2 ^ 116 then
      hwPackF128 big.msb sum expB
    else
      hwPackF128 big.msb ((sum / 2) ||| (sum % 2)) (expB + 1)) = f128Add big small := by
  dsimp only
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, _, hDvdS, hDvdB, hAddSame, _, _⟩
  rw [hAddSame hSame]
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let M := (sigB * 2 ^ align + sigS) / 2 ^ shiftS
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let sum := sigB * 8 + sHw
  change eS = expS - 16495 + Int.ofNat shiftS at heSEq
  change -16494 ≤ eS at heSGe
  have hMScale : M * 2 ^ shiftS = sigB * 2 ^ align + sigS := by
    dsimp only [M]; exact Nat.div_mul_cancel (Nat.dvd_add hDvdB hDvdS)
  have hRemDm : sigS * 8 = qS * 2 ^ align + remS := by
    have := Nat.div_add_mod (sigS * 8) (2 ^ align); rw [Nat.mul_comm] at this; exact this.symm
  have hRemLt : remS < 2 ^ align := Nat.mod_lt _ (Nat.two_pow_pos align)
  have hMScale8 : M * 2 ^ shiftS * 8 = (sigB * 8 + qS) * 2 ^ align + remS := by
    rw [hMScale, Nat.add_mul, Nat.mul_right_comm sigB (2 ^ align) 8, hRemDm, ← Nat.add_assoc, ← Nat.add_mul]
  have hOrProps := nat_or_bit0_props qS (decide (remS ≠ 0))
  have hsHwEq : sHw = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by
    dsimp only [sHw]; by_cases h : remS ≠ 0 <;> simp [h]
  have hsHwDiv8 : sHw / 8 = qS / 8 := by rw [hsHwEq]; exact hOrProps.2.1
  have hsHwMod8 : sHw % 8 = (qS % 8) ||| (if decide (remS ≠ 0) then 1 else 0) := by
    rw [hsHwEq]; exact hOrProps.2.2.1
  have hsHwBounds : qS ≤ sHw ∧ sHw ≤ qS + 1 := by
    rw [hsHwEq]
    by_cases hr : remS ≠ 0
    · have h1 := hOrProps.2.2.2.2 (decide_eq_true hr)
      by_cases he : qS % 2 = 0
      · rw [h1.1 he]; omega
      · rw [h1.2 (by omega)]; omega
    · rw [hOrProps.2.2.2.1 (decide_eq_false hr)]; omega
  have hSumEq8 : sum / 8 = sigB + qS / 8 ∧ sum % 8 = sHw % 8 := by
    dsimp only [sum]; constructor <;> omega
  -- Helper for subnormal inputs (expB ≤ 0): both big and small are subnormal, remS = 0, exact!
  have hSubExact : expB ≤ 0 → remS = 0 ∧ (f128Exp big).toNat = 0 ∧ (f128Exp small).toNat = 0 ∧
      eS = -16494 ∧ shiftS = (1 - expS).toNat ∧
      sum = M * 2 ^ (4 - expB).toNat := by
    intro hExpBLe0
    have heB0 : (f128Exp big).toNat = 0 := by
      apply Classical.byContradiction; intro hne; have := (hBne hne).1; omega
    have heS0 : (f128Exp small).toNat = 0 := by
      apply Classical.byContradiction; intro hne; have := (hSne hne).1; omega
    have heSEq' : eS = -16494 := by simp [eS, heS0]
    have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, heS0]
    have hAlignLeShS : align ≤ shiftS := by dsimp only [align]; rw [hShS]; omega
    have hDvdSAlign : 2 ^ align ∣ sigS := Nat.dvd_trans (Nat.pow_dvd_pow 2 hAlignLeShS) hDvdS
    have hRem0 : remS = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hDvdSAlign 8)
    have hsHwEqQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    have hSumMul : sum * 2 ^ align = M * 2 ^ (4 - expB).toNat * 2 ^ align := by
      dsimp only [sum]; rw [hsHwEqQ]
      have h1 : (sigB * 8 + qS) * 2 ^ align = M * 2 ^ shiftS * 8 := by rw [hMScale8, hRem0, Nat.add_zero]
      rw [h1, Nat.mul_assoc M, Nat.mul_assoc M, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; dsimp only [align]; rw [hShS]; omega
    exact ⟨hRem0, heB0, heS0, heSEq', hShS, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align) hSumMul⟩
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hSumLo : 2 ^ 115 ≤ sum := by dsimp only [sum]; rw [h2115]; omega
  change (if sum < 2 ^ 116 then hwPackF128 big.msb sum expB
    else hwPackF128 big.msb ((sum / 2) ||| (sum % 2)) (expB + 1)) =
    BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb M eS false)
  -- Split on carry vs no-carry
  by_cases hNoCarry : sum < 2 ^ 116
  · simp only [hNoCarry, ↓reduceIte]
    by_cases hExpBLe0 : expB ≤ 0
    · -- Subnormal output (no carry)
      rcases hSubExact hExpBLe0 with ⟨_, _, _, heSEq', _, hSumM⟩
      have hMEq : M * 2 ^ (eS - -16494).toNat = sum / 2 ^ (4 - expB).toNat := by
        rw [heSEq', Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, hSumM,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb sum expB M eS hSumLo hNoCarry
        hExpBLo hExpBLe0 heSGe hMEq
    · -- Normal output (no carry): expB ≥ 1
      have hExpBGe1 : 1 ≤ expB := by omega
      have heLe : eS ≤ expB - 16495 := by
        dsimp only [eS]; split
        · omega
        · omega
      let d := (expB - 16495 - eS).toNat
      have hdEq : d + shiftS = align := by
        have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
        dsimp only [d, align]; rw [h1]; omega
      have hM8 : M * 2 ^ shiftS * 8 = ((sum / 8) * 8 + qS % 8) * 2 ^ align + remS := by
        rw [hMScale8, hSumEq8.1]
        have hdm := Nat.div_add_mod qS 8
        have : (sigB + qS / 8) * 8 + qS % 8 = sigB * 8 + qS := by omega
        rw [this]
      have hPowSplit : 2 ^ align = 2 ^ d * 2 ^ shiftS := by rw [← Nat.pow_add, hdEq]
      have hM8' : M * 8 * 2 ^ shiftS = (sum / 8) * 2 ^ d * 8 * 2 ^ shiftS + ((qS % 8) * 2 ^ align + remS) := by
        rw [Nat.mul_right_comm M 8 (2 ^ shiftS), hM8, Nat.add_mul, Nat.add_assoc]
        congr 1
        rw [hPowSplit]; ac_rfl
      have hPow8 : 2 ^ d * (8 * 2 ^ shiftS) = 8 * 2 ^ align := by rw [hPowSplit]; ac_rfl
      have hBounds : (sum / 8) * 2 ^ d ≤ M ∧ M < (sum / 8 + 1) * 2 ^ d := by
        have hPosSh : 0 < 2 ^ shiftS := Nat.two_pow_pos shiftS
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by omega
        have h1 : (sum / 8) * 2 ^ d * (8 * 2 ^ shiftS) ≤ M * (8 * 2 ^ shiftS) := by
          rw [← Nat.mul_assoc M 8, ← Nat.mul_assoc ((sum / 8) * 2 ^ d) 8, hM8']; omega
        have h2 : M * (8 * 2 ^ shiftS) < (sum / 8 + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
          have hqLt : qS % 8 < 8 := Nat.mod_lt qS (by decide)
          have hremBound : (qS % 8) * 2 ^ align + remS < 8 * 2 ^ align := by
            have hmul : (qS % 8 + 1) * 2 ^ align ≤ 8 * 2 ^ align := Nat.mul_le_mul_right _ hqLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [← Nat.mul_assoc M 8, hM8', Nat.add_mul (sum / 8) 1, Nat.one_mul, Nat.add_mul,
            hPow8, ← Nat.mul_assoc ((sum / 8) * 2 ^ d) 8]
          omega
        exact ⟨Nat.le_of_mul_le_mul_right h1 hPos8Sh, Nat.lt_of_mul_lt_mul_right h2⟩
      have hZeroD : d = 0 → sum % 8 = 0 := by
        intro hd0
        have haEq : align = shiftS := by omega
        have hDvdAlign : 2 ^ align ∣ sigS := haEq ▸ hDvdS
        have hRem0 : remS = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hDvdAlign 8)
        have hqMod0 : qS % 8 = 0 := by
          rcases hDvdAlign with ⟨k, hk⟩
          have hqEq : qS = k * 8 := by
            dsimp only [qS]; rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos align)]
          rw [hqEq, Nat.mul_mod_left]
        rw [hSumEq8.2, hsHwMod8, hqMod0, decide_eq_false (by omega)]; rfl
      have hHalf : 0 < d →
          (sum % 8 < 4 → 2 * M < (2 * (sum / 8) + 1) * 2 ^ d) ∧
          (sum % 8 = 4 → 2 * M = (2 * (sum / 8) + 1) * 2 ^ d) ∧
          (4 < sum % 8 → (2 * (sum / 8) + 1) * 2 ^ d < 2 * M) := by
        intro _
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h2M : 2 * M * (8 * 2 ^ shiftS) =
            (2 * (sum / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 2 * ((qS % 8) * 2 ^ align + remS) := by
          have h1 := congrArg (2 * ·) hM8'
          rw [Nat.mul_add] at h1
          have hL : 2 * (M * 8 * 2 ^ shiftS) = 2 * M * (8 * 2 ^ shiftS) := by ac_rfl
          have hR : 2 * ((sum / 8) * 2 ^ d * 8 * 2 ^ shiftS) =
              2 * (sum / 8) * 2 ^ d * (8 * 2 ^ shiftS) := by ac_rfl
          rw [hL, hR] at h1; exact h1
        have hHalfRHS : (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) =
            (2 * (sum / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 8 * 2 ^ align := by
          rw [Nat.add_mul (2 * (sum / 8)) 1, Nat.one_mul, Nat.add_mul, hPow8]
        have hRgsCase : (sum % 8 < 4 → qS % 8 ≤ 3) ∧
            (sum % 8 = 4 → qS % 8 = 4 ∧ remS = 0) ∧
            (4 < sum % 8 → 5 ≤ qS % 8 ∨ (qS % 8 = 4 ∧ 0 < remS)) := by
          rw [hSumEq8.2, hsHwMod8]
          have hqLt : qS % 8 < 8 := Nat.mod_lt qS (by decide)
          by_cases hr : remS ≠ 0
          · simp only [decide_eq_true hr, ↓reduceIte]
            have hSub : ∀ r < 8, (r ||| 1 < 4 → r ≤ 3) ∧ (r ||| 1 ≠ 4) ∧ (4 < r ||| 1 → 5 ≤ r ∨ r = 4) := by
              intro r hrLt; match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            rcases hSub (qS % 8) hqLt with ⟨h1, h2, h3⟩
            refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
            rcases h3 h with h5 | h4
            · exact Or.inl h5
            · exact Or.inr ⟨h4, Nat.pos_of_ne_zero hr⟩
          · have hr0 : remS = 0 := Classical.byContradiction hr
            simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
            exact ⟨fun h => by omega, fun h => ⟨h, hr0⟩, fun h => Or.inl (by omega)⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hlt
          have hqLe := hRgsCase.1 hlt
          have hStrict : 2 * ((qS % 8) * 2 ^ align + remS) < 8 * 2 ^ align := by
            have hmul : (qS % 8) * 2 ^ align ≤ 3 * 2 ^ align := Nat.mul_le_mul_right _ hqLe
            omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            2 * M * (8 * 2 ^ shiftS) < (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS))
        · intro heq
          rcases hRgsCase.2.1 heq with ⟨hq4, hr0⟩
          have hEqMul : 2 * M * (8 * 2 ^ shiftS) = (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
            rw [h2M, hHalfRHS, hq4, hr0, Nat.add_zero]; omega
          exact Nat.eq_of_mul_eq_mul_right hPos8Sh hEqMul
        · intro hgt
          have hStrict : 8 * 2 ^ align < 2 * ((qS % 8) * 2 ^ align + remS) := by
            rcases hRgsCase.2.2 hgt with h5 | ⟨h4, hpos⟩
            · have hmul : 5 * 2 ^ align ≤ (qS % 8) * 2 ^ align := Nat.mul_le_mul_right _ h5
              have hpa := Nat.two_pow_pos align; omega
            · rw [h4]; omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) < 2 * M * (8 * 2 ^ shiftS))
      exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb sum expB M eS hSumLo hNoCarry
        hExpBGe1 (by omega) heLe hBounds hZeroD hHalf
  · -- Carry case: 2^116 ≤ sum < 2^117
    simp only [hNoCarry, ↓reduceIte]
    have hSumGe : 2 ^ 116 ≤ sum := by omega
    have hqSLt : qS < 2 ^ 116 := by
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1
    have hSumLt117 : sum < 2 ^ 117 := by
      have h2117 : (2 : Nat) ^ 117 = 2 ^ 116 + 2 ^ 116 := by rw [Nat.pow_succ, Nat.mul_two]
      have h1 : sigB * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : sHw ≤ 2 ^ 116 := by omega
      dsimp only [sum]; omega
    let resSig := (sum / 2) ||| (sum % 2)
    have hResProps := nat_or_bit0_props (sum / 2) (decide (sum % 2 = 1))
    have hResEq : resSig = (sum / 2) ||| (if decide (sum % 2 = 1) then 1 else 0) := by
      have hmod2 : sum % 2 = if decide (sum % 2 = 1) = true then 1 else 0 := by
        have hlt := Nat.mod_lt sum (by decide : 0 < 2)
        by_cases h : sum % 2 = 1
        · simp [h]
        · simp [h]; omega
      exact congrArg ((sum / 2) ||| ·) hmod2
    have hResLo : 2 ^ 115 ≤ resSig := by
      have h1 : 2 ^ 115 ≤ sum / 2 := by
        refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
        rwa [show (2 : Nat) ^ 115 * 2 = 2 ^ 116 from (Nat.pow_succ 2 115).symm]
      have h2 : sum / 2 ≤ resSig := by
        rw [hResEq]
        by_cases h : sum % 2 = 1
        · have hp := hResProps.2.2.2.2 (decide_eq_true h)
          by_cases he : (sum / 2) % 2 = 0
          · rw [hp.1 he]; omega
          · rw [hp.2 (by omega)]; omega
        · rw [hResProps.2.2.2.1 (decide_eq_false h)]; exact Nat.le_refl _
      exact Nat.le_trans h1 h2
    have hResHi : resSig < 2 ^ 116 := by
      have h1 : sum / 2 < 2 ^ 116 := by
        refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
        rwa [show (2 : Nat) ^ 116 * 2 = 2 ^ 117 from (Nat.pow_succ 2 116).symm]
      have h2 : sum / 2 % 2 = 0 → sum / 2 + 1 < 2 ^ 116 := by
        intro he
        have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
        omega
      rw [hResEq]
      by_cases h : sum % 2 = 1
      · have hp := hResProps.2.2.2.2 (decide_eq_true h)
        by_cases he : (sum / 2) % 2 = 0
        · rw [hp.1 he]; exact h2 he
        · rw [hp.2 (by omega)]; exact h1
      · rw [hResProps.2.2.2.1 (decide_eq_false h)]; exact h1
    by_cases hExpBLeM1 : expB + 1 ≤ 0
    · -- Subnormal output (with carry, expB ≤ -1)
      rcases hSubExact (by omega) with ⟨_, _, _, heSEq', _, hSumM⟩
      have h4sub : 4 - expB = (4 - (expB + 1)) + 1 := by omega
      have hPowSub : 2 ^ (4 - expB).toNat = 2 ^ (4 - (expB + 1)).toNat * 2 := by
        have h1 : (4 - expB).toNat = (4 - (expB + 1)).toNat + 1 := by omega
        rw [h1, Nat.pow_succ]
      have hSumEven : sum % 2 = 0 := by
        rw [hSumM, hPowSub, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      have hResExact : resSig = M * 2 ^ (4 - (expB + 1)).toNat := by
        dsimp only [resSig]; rw [hSumEven, Nat.or_zero, hSumM, hPowSub, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by decide)]
      have hMEq : M * 2 ^ (eS - -16494).toNat = resSig / 2 ^ (4 - (expB + 1)).toNat := by
        rw [heSEq', Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, hResExact,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb resSig (expB + 1) M eS hResLo hResHi
        (by omega) hExpBLeM1 heSGe hMEq
    · -- Normal output (with carry, expB + 1 ≥ 1, so expB + 1 ≤ 32767)
      have hExpGe1 : 1 ≤ expB + 1 := by omega
      have heLe : eS ≤ (expB + 1) - 16495 := by
        dsimp only [eS]; split
        · omega
        · omega
      let d := (expB + 1 - 16495 - eS).toNat
      have hdEq : d + shiftS = align + 1 := by
        have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
        dsimp only [d, align]; rw [h1]; omega
      have hResDiv8 : resSig / 8 = (sigB * 8 + qS) / 16 := by
        have h1 : resSig / 8 = (sum / 2) / 8 := by rw [hResEq]; exact hResProps.2.1
        have h2 : (sum / 2) / 8 = sum / 16 := Nat.div_div_eq_div_mul sum 2 8
        have h3 : sum / 16 = (sigB * 8 + qS) / 16 := by
          have : (sigB * 8 + qS) / 8 = sum / 8 := by dsimp only [sum]; omega
          rw [← Nat.div_div_eq_div_mul (sigB * 8 + qS) 8 2, ← Nat.div_div_eq_div_mul sum 8 2, this]
        rw [h1, h2, h3]
      have hPow16 : 2 ^ d * (8 * 2 ^ shiftS) = 16 * 2 ^ align := by
        have hPowSplit : 2 ^ (align + 1) = 2 ^ d * 2 ^ shiftS := by rw [← Nat.pow_add, hdEq]
        calc 2 ^ d * (8 * 2 ^ shiftS)
            = 8 * (2 ^ d * 2 ^ shiftS) := by ac_rfl
          _ = 8 * 2 ^ (align + 1) := by rw [hPowSplit]
          _ = 16 * 2 ^ align := by rw [Nat.pow_succ]; omega
      have hM8 : M * 8 * 2 ^ shiftS =
          (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
        have hdm16 := Nat.div_add_mod (sigB * 8 + qS) 16
        have hSplit16 : sigB * 8 + qS = (resSig / 8) * 16 + (sigB * 8 + qS) % 16 := by
          rw [hResDiv8]; rw [Nat.mul_comm] at hdm16; exact hdm16.symm
        have hTerm1 : (resSig / 8) * 16 * 2 ^ align = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS := by
          calc (resSig / 8) * 16 * 2 ^ align
              = (resSig / 8) * (16 * 2 ^ align) := Nat.mul_assoc _ _ _
            _ = (resSig / 8) * (2 ^ d * (8 * 2 ^ shiftS)) := by rw [← hPow16]
            _ = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS := by ac_rfl
        calc M * 8 * 2 ^ shiftS
            = M * 2 ^ shiftS * 8 := Nat.mul_right_comm M 8 (2 ^ shiftS)
          _ = (sigB * 8 + qS) * 2 ^ align + remS := hMScale8
          _ = ((resSig / 8) * 16 + (sigB * 8 + qS) % 16) * 2 ^ align + remS := by rw [← hSplit16]
          _ = (resSig / 8) * 16 * 2 ^ align + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
                rw [Nat.add_mul, Nat.add_assoc]
          _ = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
                rw [hTerm1]
      have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h1 : (resSig / 8) * 2 ^ d * (8 * 2 ^ shiftS) ≤ M * (8 * 2 ^ shiftS) := by
          rw [← Nat.mul_assoc M 8, ← Nat.mul_assoc ((resSig / 8) * 2 ^ d) 8, hM8]; omega
        have h2 : M * (8 * 2 ^ shiftS) < (resSig / 8 + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          have hremBound : ((sigB * 8 + qS) % 16) * 2 ^ align + remS < 16 * 2 ^ align := by
            have hmul : ((sigB * 8 + qS) % 16 + 1) * 2 ^ align ≤ 16 * 2 ^ align := Nat.mul_le_mul_right _ hr16Lt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [← Nat.mul_assoc M 8, hM8, Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul,
            hPow16, ← Nat.mul_assoc ((resSig / 8) * 2 ^ d) 8]
          omega
        exact ⟨Nat.le_of_mul_le_mul_right h1 hPos8Sh, Nat.lt_of_mul_lt_mul_right h2⟩
      have hZeroD : d = 0 → resSig % 8 = 0 := by
        intro hd0
        -- d = 0 means shiftS = align + 1, so small is subnormal and 2^(align + 1) ∣ sigS, and also expB = 0 (subnormal)
        have hS0' : (f128Exp small).toNat = 0 := by
          apply Classical.byContradiction; intro hne
          have : shiftS = 0 := by simp [shiftS, hne]
          omega
        have hB0' : (f128Exp big).toNat = 0 := by
          have : expB = 0 := by
            have := (hS0 hS0').1; dsimp only [d, eS] at hd0; simp only [hS0', ↓reduceIte] at hd0; omega
          apply Classical.byContradiction; intro hne; have := (hBne hne).1; omega
        rcases hSubExact (by have := (hB0 hB0').1; omega) with ⟨hRem0, _, _, _, hShS, hSumM⟩
        have hExpB0 : expB = 0 := by
          dsimp only [d, eS] at hd0; simp only [hS0', ↓reduceIte] at hd0; have := (hB0 hB0').1; omega
        have hSumM16 : sum = M * 16 := by rw [hSumM, hExpB0]; rfl
        have hRes8 : resSig = M * 8 := by
          dsimp only [resSig]; rw [hSumM16, show M * 16 = (M * 8) * 2 by omega, Nat.mul_mod_left,
            Nat.or_zero, Nat.mul_div_cancel _ (by decide)]
        rw [hRes8, Nat.mul_mod_left]
      have hHalf : 0 < d →
          (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
          (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
          (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
        intro _
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h2M : 2 * M * (8 * 2 ^ shiftS) =
            (2 * (resSig / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
          have h1 := congrArg (2 * ·) hM8
          rw [Nat.mul_add] at h1
          have hL : 2 * (M * 8 * 2 ^ shiftS) = 2 * M * (8 * 2 ^ shiftS) := by ac_rfl
          have hR : 2 * ((resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS) =
              2 * (resSig / 8) * 2 ^ d * (8 * 2 ^ shiftS) := by ac_rfl
          rw [hL, hR] at h1; exact h1
        have hHalfRHS : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) =
            (2 * (resSig / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 16 * 2 ^ align := by
          rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, hPow16]
        -- Relate resSig % 8 to r16 := (sigB * 8 + qS) % 16 and remS
        have hResMod : resSig % 8 = (((sigB * 8 + qS) % 16) / 2) |||
            (if ((sigB * 8 + qS) % 16) % 2 = 1 ∨ remS ≠ 0 then 1 else 0) := by
          have hSumMod16 : sum % 16 = ((sigB * 8 + qS) % 16) ||| (if remS ≠ 0 then 1 else 0) := by
            have h1 : sum / 8 = (sigB * 8 + qS) / 8 := by dsimp only [sum]; omega
            have h2 : sum % 8 = ((sigB * 8 + qS) % 8) ||| (if remS ≠ 0 then 1 else 0) := by
              rw [hSumEq8.2, hsHwMod8]
              have hqM : (sigB * 8 + qS) % 8 = qS % 8 := by omega
              rw [hqM]; by_cases hr : remS ≠ 0 <;> simp [hr]
            have hdmA : sum = (sum / 8) * 8 + sum % 8 := by have := Nat.div_add_mod sum 8; omega
            have hdmB : sigB * 8 + qS = ((sigB * 8 + qS) / 8) * 8 + (sigB * 8 + qS) % 8 := by
              have := Nat.div_add_mod (sigB * 8 + qS) 8; omega
            have h16eq : ∀ k r : Nat, r < 8 → (k * 8 + r) % 16 = (k % 2) * 8 + r := by
              intro k r hr
              have hk := Nat.div_add_mod k 2
              have h1 : k * 8 + r = 16 * (k / 2) + ((k % 2) * 8 + r) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hdmA, h16eq _ _ (Nat.mod_lt sum (by decide)), h1, h2]
            have hB16 : (sigB * 8 + qS) % 16 = ((sigB * 8 + qS) / 8 % 2) * 8 + (sigB * 8 + qS) % 8 := by
              calc (sigB * 8 + qS) % 16
                  = (((sigB * 8 + qS) / 8) * 8 + (sigB * 8 + qS) % 8) % 16 := by rw [← hdmB]
                _ = ((sigB * 8 + qS) / 8 % 2) * 8 + (sigB * 8 + qS) % 8 := h16eq _ _ (Nat.mod_lt _ (by decide))
            rw [hB16]
            have hbitLt : (sigB * 8 + qS) % 8 < 8 := Nat.mod_lt _ (by decide)
            have hkLt : (sigB * 8 + qS) / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
            by_cases hr : remS ≠ 0
            · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
              revert hbitLt hkLt
              generalize (sigB * 8 + qS) % 8 = r; generalize (sigB * 8 + qS) / 8 % 2 = k
              intro hrLt hkLt
              match k, r with
              | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
              | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 => decide
              | _ + 2, _ | _, _ + 8 => omega
            · simp only [hr, ↓reduceIte, Nat.or_zero]
          have hSumDiv2Mod8 : (sum / 2) % 8 = (sum % 16) / 2 := by
            rw [show (16 : Nat) = 2 * 8 from rfl, Nat.mod_mul_right_div_self]
          have hSumMod2 : sum % 2 = (sum % 16) % 2 := (Nat.mod_mod_of_dvd sum (by decide)).symm
          rw [hResEq, hResProps.2.2.1, hSumDiv2Mod8, hSumMod2, hSumMod16]
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte, or_true]
            revert hr16Lt; generalize (sigB * 8 + qS) % 16 = r16; intro hlt
            match r16 with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
            | _ + 16 => omega
          · simp only [hr, ↓reduceIte, Nat.or_zero, or_false]
            revert hr16Lt; generalize (sigB * 8 + qS) % 16 = r16; intro hlt
            match r16 with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
            | _ + 16 => omega
        have hRgsCase : (resSig % 8 < 4 → (sigB * 8 + qS) % 16 ≤ 7) ∧
            (resSig % 8 = 4 → (sigB * 8 + qS) % 16 = 8 ∧ remS = 0) ∧
            (4 < resSig % 8 → 9 ≤ (sigB * 8 + qS) % 16 ∨ ((sigB * 8 + qS) % 16 = 8 ∧ 0 < remS)) := by
          rw [hResMod]
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, or_true, ↓reduceIte]
            have hFin : ∀ r16 < 16, ((r16 / 2) ||| 1 < 4 → r16 ≤ 7) ∧ ((r16 / 2) ||| 1 ≠ 4) ∧
                (4 < (r16 / 2) ||| 1 → 9 ≤ r16 ∨ r16 = 8) := by
              intro r16 hlt
              match r16 with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
              | _ + 16 => omega
            rcases hFin ((sigB * 8 + qS) % 16) hr16Lt with ⟨h1, h2, h3⟩
            refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
            rcases h3 h with h9 | h8
            · exact Or.inl h9
            · exact Or.inr ⟨h8, Nat.pos_of_ne_zero hr⟩
          · have hr0 : remS = 0 := Classical.byContradiction hr
            simp only [hr, or_false]
            have hFin : ∀ r16 < 16,
                (((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) < 4 → r16 ≤ 7) ∧
                (((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) = 4 → r16 = 8) ∧
                (4 < ((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) → 9 ≤ r16) := by
              intro r16 hlt
              match r16 with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
              | _ + 16 => omega
            rcases hFin ((sigB * 8 + qS) % 16) hr16Lt with ⟨h1, h2, h3⟩
            exact ⟨h1, fun h => ⟨h2 h, hr0⟩, fun h => Or.inl (h3 h)⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hlt
          have hqLe := hRgsCase.1 hlt
          have hStrict : 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) < 16 * 2 ^ align := by
            have hmul : ((sigB * 8 + qS) % 16) * 2 ^ align ≤ 7 * 2 ^ align := Nat.mul_le_mul_right _ hqLe
            omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            2 * M * (8 * 2 ^ shiftS) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS))
        · intro heq
          rcases hRgsCase.2.1 heq with ⟨hq8, hr0⟩
          have hEqMul : 2 * M * (8 * 2 ^ shiftS) = (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
            rw [h2M, hHalfRHS, hq8, hr0, Nat.add_zero]; omega
          exact Nat.eq_of_mul_eq_mul_right hPos8Sh hEqMul
        · intro hgt
          have hStrict : 16 * 2 ^ align < 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
            rcases hRgsCase.2.2 hgt with h9 | ⟨h8, hpos⟩
            · have hmul : 9 * 2 ^ align ≤ ((sigB * 8 + qS) % 16) * 2 ^ align := Nat.mul_le_mul_right _ h9
              have hpa := Nat.two_pow_pos align; omega
            · rw [h8]; omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) < 2 * M * (8 * 2 ^ shiftS))
      exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig (expB + 1) M eS hResLo hResHi
        hExpGe1 (by omega) heLe hBounds hZeroD hHalf

/-- Exact opposite-sign cancellation (`b18 → b19`): when `sigB * 8 = sHw`, `f128Add big small = +0`. -/
private theorem f128Add_cancel_eq_posZero (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hOpp : big.msb ≠ small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hEqHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (normF128 big).1 * 8 = qS ||| (if remS ≠ 0 then 1 else 0)) :
    f128Add big small = 0#128 := by
  dsimp only at hEqHw
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, _, _, _, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, hSigSHi, _, _, _, _⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨_, _, _, _, _, _, _, hCancel, _⟩
  let sigB := (normF128 big).1
  let sigS := (normF128 small).1
  let align := ((normF128 big).2 - (normF128 small).2).toNat
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  have hAlign0 : align = 0 := by
    apply Classical.byContradiction; intro hne
    have h2 : 2 ≤ 2 ^ align := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
      simpa using this
    have hqLt : qS < 2 ^ 115 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h1 : sigS * 8 < 2 ^ 116 := by
        have : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
        omega
      have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from (Nat.pow_succ 2 115)]
        exact Nat.mul_le_mul_left _ h2
      omega
    have hOr := nat_or_bit0_props qS (decide (remS ≠ 0))
    have hHwLt : qS ||| (if remS ≠ 0 then 1 else 0) < 2 ^ 115 := by
      have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
      by_cases hr : remS ≠ 0
      · have h1 : qS ||| (if remS ≠ 0 then 1 else 0) = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by simp [hr]
        rw [h1]
        have hp := hOr.2.2.2.2 (decide_eq_true hr)
        by_cases he : qS % 2 = 0
        · rw [hp.1 he]; omega
        · rw [hp.2 (by omega)]; exact hqLt
      · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
    have hBGe : 2 ^ 115 ≤ sigB * 8 := by
      rw [show (2 : Nat) ^ 115 = 2 ^ 112 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
      omega
    change sigB * 8 = qS ||| (if remS ≠ 0 then 1 else 0) at hEqHw
    omega
  have hSigEq : sigB * 2 ^ align = sigS := by
    have hPow1 : (2 : Nat) ^ align = 1 := by rw [hAlign0]
    have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
    have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
    change sigB * 8 = qS ||| (if remS ≠ 0 then 1 else 0) at hEqHw
    rw [hqEq, hrEq] at hEqHw
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero] at hEqHw
    rw [hPow1, Nat.mul_one]; omega
  exact hCancel hOpp hSigEq

/-- Hardware opposite-sign subtraction equivalence for `0 ≤ align ≤ 127` (`b18 → b24 → {b26, b25 → b28}`). -/
private theorem hwPackF128_align_le_127_opp (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hOpp : big.msb ≠ small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hNeHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (normF128 big).1 * 8 ≠ qS ||| (if remS ≠ 0 then 1 else 0)) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let qS := (sigS * 8) / 2 ^ align
    let remS := (sigS * 8) % 2 ^ align
    let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
    let diff := sigB * 8 - sHw
    let sh := 115 - Nat.log2 diff
    hwPackF128 big.msb (diff * 2 ^ sh) (expB - Int.ofNat sh) = f128Add big small := by
  dsimp only at hNeHw ⊢
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, hSigLe, hDvdS, hDvdB, _, _, hAddOpp⟩
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let M := (sigB * 2 ^ align - sigS) / 2 ^ shiftS
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let diff := sigB * 8 - sHw
  let sh := 115 - Nat.log2 diff
  let resSig := diff * 2 ^ sh
  let resExp := expB - Int.ofNat sh
  change eS = expS - 16495 + Int.ofNat shiftS at heSEq
  change -16494 ≤ eS at heSGe
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hRemDm : sigS * 8 = qS * 2 ^ align + remS := by
    have := Nat.div_add_mod (sigS * 8) (2 ^ align); rw [Nat.mul_comm] at this; exact this.symm
  have hRemLt : remS < 2 ^ align := Nat.mod_lt _ (Nat.two_pow_pos align)
  have hOrProps := nat_or_bit0_props qS (decide (remS ≠ 0))
  have hsHwEq : sHw = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by
    dsimp only [sHw]; by_cases h : remS ≠ 0 <;> simp [h]
  -- sHw < sigB * 8 (so diff > 0) and sigS < sigB * 2^align
  have hsHwLeB : sHw ≤ sigB * 8 := by
    by_cases ha0 : align = 0
    · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
      have h1 : sigS ≤ sigB := by
        have := hSigLe; change sigS ≤ sigB * 2 ^ align at this
        rw [hPow1, Nat.mul_one] at this; exact this
      have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
      have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
      dsimp only [sHw]; rw [hqEq, hrEq]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]; omega
    · have h2 : 2 ≤ 2 ^ align := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
        simpa using this
      have hqLt : qS < 2 ^ 115 := by
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
        have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
        have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
          rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from Nat.pow_succ 2 115]
          exact Nat.mul_le_mul_left _ h2
        omega
      have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
      have hHwLt : sHw < 2 ^ 115 := by
        rw [hsHwEq]
        by_cases hr : remS ≠ 0
        · have hp := hOrProps.2.2.2.2 (decide_eq_true hr)
          by_cases he : qS % 2 = 0
          · rw [hp.1 he]; omega
          · rw [hp.2 (by omega)]; exact hqLt
        · rw [hOrProps.2.2.2.1 (decide_eq_false hr)]; exact hqLt
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      omega
  have hDiffPos : 0 < diff := by
    change sigB * 8 ≠ sHw at hNeHw; dsimp only [diff]; omega
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  have hDiffLt116 : diff < 2 ^ 116 := by
    have : sigB * 8 < 2 ^ 116 := by rw [h2116]; omega
    dsimp only [diff]; omega
  have hLogLe115 : Nat.log2 diff ≤ 115 :=
    Nat.lt_succ_iff.mp ((Nat.log2_lt hDiffNe).mpr hDiffLt116)
  have hResLo : 2 ^ 115 ≤ resSig := by
    have hge := Nat.log2_self_le hDiffNe
    have h1 : 2 ^ Nat.log2 diff * 2 ^ sh ≤ diff * 2 ^ sh := Nat.mul_le_mul_right _ hge
    rw [← Nat.pow_add, show Nat.log2 diff + sh = 115 by dsimp only [sh]; omega] at h1
    exact h1
  have hResHi : resSig < 2 ^ 116 := by
    have hlt := Nat.lt_log2_self (n := diff)
    have h1 : diff * 2 ^ sh < 2 ^ (Nat.log2 diff + 1) * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh)
    rw [← Nat.pow_add, show Nat.log2 diff + 1 + sh = 116 by dsimp only [sh]; omega] at h1
    exact h1
  have hSigLt : sigS < sigB * 2 ^ align := by
    by_cases ha0 : align = 0
    · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
      have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
      have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
      change sigB * 8 ≠ sHw at hNeHw
      dsimp only [sHw] at hNeHw; rw [hqEq, hrEq] at hNeHw
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero] at hNeHw
      have := hSigLe; change sigS ≤ sigB * 2 ^ align at this
      rw [hPow1, Nat.mul_one] at this ⊢; omega
    · have h2 : 2 ≤ 2 ^ align := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
        simpa using this
      have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
      calc sigS < 2 ^ 113 := hSigSHi
        _ = 2 ^ 112 * 2 := h2113
        _ ≤ sigB * 2 ^ align := Nat.mul_le_mul hSigBLo h2
  rw [hAddOpp hOpp hSigLt]
  change hwPackF128 big.msb resSig resExp = BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb M eS false)
  have hMScale : M * 2 ^ shiftS = sigB * 2 ^ align - sigS := by
    dsimp only [M]; exact Nat.div_mul_cancel (Nat.dvd_sub hDvdB hDvdS)
  have hMScale8 : M * 2 ^ shiftS * 8 = sigB * 8 * 2 ^ align - sigS * 8 := by
    rw [hMScale, Nat.sub_mul, Nat.mul_right_comm sigB (2 ^ align) 8]
  -- Split on remS = 0 (exact diff) vs remS ≠ 0 (sticky bit active)
  by_cases hRem0 : remS = 0
  · -- Subcase 1: remS = 0 (sHw = qS, exact subtraction)
    have hsHwQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    have hDiffMul : diff * 2 ^ align = M * 2 ^ shiftS * 8 := by
      dsimp only [diff]; rw [hsHwQ, Nat.sub_mul, hMScale8, hRemDm, hRem0, Nat.add_zero]
    have hResMul : resSig * 2 ^ align = M * 2 ^ (shiftS + sh) * 8 := by
      dsimp only [resSig]
      calc diff * 2 ^ sh * 2 ^ align
          = diff * 2 ^ align * 2 ^ sh := Nat.mul_right_comm diff (2 ^ sh) (2 ^ align)
        _ = M * 2 ^ shiftS * 8 * 2 ^ sh := by rw [hDiffMul]
        _ = M * (2 ^ shiftS * 2 ^ sh) * 8 := by ac_rfl
        _ = M * 2 ^ (shiftS + sh) * 8 := by rw [← Nat.pow_add]
    have hExpRel : eS - (resExp - 16495) = Int.ofNat (shiftS + sh) - Int.ofNat align := by
      have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
      dsimp only [resExp, align]
      rw [h1, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    by_cases hResLe0 : resExp ≤ 0
    · -- Subnormal output
      have hExpSum : (eS - -16494).toNat + (4 - resExp).toNat + align = shiftS + sh + 3 := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
      have hResExact : resSig = M * 2 ^ (eS - -16494).toNat * 2 ^ (4 - resExp).toNat := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align)
        rw [hResMul, show (8 : Nat) = 2 ^ 3 from rfl, Nat.mul_assoc M, ← Nat.pow_add,
          Nat.mul_assoc M, Nat.mul_assoc M, ← Nat.pow_add, ← Nat.pow_add, hExpSum]
      have hMNe : M ≠ 0 := by
        intro h0; rw [h0, Nat.zero_mul, Nat.zero_mul] at hResExact
        exact Nat.not_le.mpr (Nat.two_pow_pos 115) (hResExact ▸ hResLo)
      have hExpLo : -111 ≤ resExp := by
        have h1 : 2 ^ (4 - resExp).toNat ≤ resSig := by
          rw [hResExact]
          have hpos : 0 < M * 2 ^ (eS - -16494).toNat :=
            Nat.mul_pos (Nat.pos_of_ne_zero hMNe) (Nat.two_pow_pos _)
          exact Nat.le_mul_of_pos_left _ hpos
        have hlt : 2 ^ (4 - resExp).toNat < 2 ^ 116 := Nat.lt_of_le_of_lt h1 hResHi
        have hle115 : (4 - resExp).toNat < 116 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      have hMEq : M * 2 ^ (eS - -16494).toNat = resSig / 2 ^ (4 - resExp).toNat := by
        rw [hResExact, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb resSig resExp M eS hResLo hResHi
        hExpLo hResLe0 heSGe hMEq
    · -- Normal output (resExp ≥ 1)
      have hResGe1 : 1 ≤ resExp := by omega
      have hResLeMax : resExp ≤ 32766 := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
      by_cases heGe : resExp - 16495 ≤ eS
      · -- Exact left-shift cancellation (resExp - 16495 ≤ eS)
        have hExpSum : (eS - (resExp - 16495)).toNat + align = shiftS + sh := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
        have hResExact : resSig = M * 2 ^ (eS - (resExp - 16495)).toNat * 8 := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align)
          rw [hResMul, Nat.mul_right_comm _ 8 (2 ^ align),
            Nat.mul_assoc M (2 ^ (eS - (resExp - 16495)).toNat), ← Nat.pow_add, hExpSum]
        exact hwPackF128_eq_fpRoundDyadicRN_exact big.msb resSig resExp M eS hResLo hResHi
          hResGe1 hResLeMax heGe hResExact
      · -- Exact right-shift normal (eS < resExp - 16495, so d > 0)
        have heLe : eS ≤ resExp - 16495 := by omega
        let d := (resExp - 16495 - eS).toNat
        have hdPos : 0 < d := by dsimp only [d]; omega
        have hdEq : d + (shiftS + sh) = align := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
        have hM8 : M * 8 = resSig * 2 ^ d := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (shiftS + sh))
          rw [Nat.mul_right_comm M 8, ← hResMul, Nat.mul_assoc resSig, ← Nat.pow_add, hdEq]
        have hM8Split : M * 8 = (resSig / 8) * 2 ^ d * 8 + (resSig % 8) * 2 ^ d := by
          have hdm := Nat.div_add_mod resSig 8
          calc M * 8 = resSig * 2 ^ d := hM8
            _ = ((resSig / 8) * 8 + resSig % 8) * 2 ^ d := congrArg (· * 2 ^ d) (by omega)
            _ = (resSig / 8) * 2 ^ d * 8 + (resSig % 8) * 2 ^ d := by
                rw [Nat.add_mul, Nat.mul_right_comm (resSig / 8) 8 (2 ^ d)]
        have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
          have hrLt : resSig % 8 < 8 := Nat.mod_lt resSig (by decide)
          have hrMul : (resSig % 8) * 2 ^ d < 8 * 2 ^ d := Nat.mul_lt_mul_of_pos_right hrLt (Nat.two_pow_pos d)
          have h1 : (resSig / 8) * 2 ^ d * 8 ≤ M * 8 := by rw [hM8Split]; omega
          have h2 : M * 8 < (resSig / 8 + 1) * 2 ^ d * 8 := by
            rw [hM8Split, Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ d) 8]; omega
          exact ⟨by omega, by omega⟩
        have hZeroD : d = 0 → resSig % 8 = 0 := fun h => absurd h (Nat.ne_of_gt hdPos)
        have hHalf : 0 < d →
            (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
            (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
            (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
          intro _
          have h2M8 : 2 * M * 8 = 2 * (resSig / 8) * 2 ^ d * 8 + 2 * (resSig % 8) * 2 ^ d := by
            have := congrArg (2 * ·) hM8Split
            rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this
            exact this
          have hRhs8 : (2 * (resSig / 8) + 1) * 2 ^ d * 8 = 2 * (resSig / 8) * 2 ^ d * 8 + 8 * 2 ^ d := by
            rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ d) 8]
          have hPosD := Nat.two_pow_pos d
          refine ⟨?_, ?_, ?_⟩
          · intro hlt
            have h1 : 2 * (resSig % 8) * 2 ^ d < 8 * 2 ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hPosD
            have : 2 * M * 8 < (2 * (resSig / 8) + 1) * 2 ^ d * 8 := by rw [h2M8, hRhs8]; omega
            omega
          · intro heq
            have : 2 * M * 8 = (2 * (resSig / 8) + 1) * 2 ^ d * 8 := by rw [h2M8, hRhs8, heq]
            omega
          · intro hgt
            have h1 : 8 * 2 ^ d < 2 * (resSig % 8) * 2 ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hPosD
            have : (2 * (resSig / 8) + 1) * 2 ^ d * 8 < 2 * M * 8 := by rw [h2M8, hRhs8]; omega
            omega
        exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig resExp M eS hResLo hResHi
          hResGe1 (by omega) heLe hBounds hZeroD hHalf
  · -- Subcase 2: remS ≠ 0 (sticky bit active: shiftS + 4 ≤ align, sh ∈ {0, 1}, resExp ≥ 1, d ≥ 3)
    have hAlignGe4 : shiftS + 4 ≤ align := by
      apply Classical.byContradiction; intro hlt
      have hLe : align ≤ shiftS + 3 := by omega
      have hDvd8 : 2 ^ (shiftS + 3) ∣ sigS * 8 := by
        rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
        exact Nat.mul_dvd_mul_right hDvdS 8
      have hDvdA : 2 ^ align ∣ sigS * 8 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hLe) hDvd8
      exact hRem0 (Nat.mod_eq_zero_of_dvd hDvdA)
    have hPow16 : 16 ≤ 2 ^ align := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hqSLt112 : qS < 2 ^ 112 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : 2 ^ 116 ≤ 2 ^ 112 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 112 * 16 from by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]]
        exact Nat.mul_le_mul_left _ hPow16
      omega
    have hsHwLt112 : sHw < 2 ^ 112 := by
      have hEven : (2 : Nat) ^ 112 % 2 = 0 := by rw [Nat.pow_succ 2 111, Nat.mul_mod_left]
      rw [hsHwEq]
      have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqSLt112
    have hDiffGt114 : 2 ^ 114 < diff := by
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
      have h114 : (2 : Nat) ^ 114 = 4 * 2 ^ 112 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      have hpos := Nat.two_pow_pos 112
      dsimp only [diff]; omega
    have hLogGe114 : 114 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr (Nat.le_of_lt hDiffGt114)
    have hShLe1 : sh ≤ 1 := by dsimp only [sh]; omega
    have hExpBGe2 : 2 ≤ expB := by
      by_cases hS0' : (f128Exp small).toNat = 0
      · have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
        have hExpSLe0 := (hS0 hS0').1
        dsimp only [align] at hAlignGe4; omega
      · have hExpSGe1 : 1 ≤ expS := by have := (hSne hS0').1; omega
        dsimp only [align] at hAlignGe4; omega
    have hResGe1 : 1 ≤ resExp := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
    have hResLeMax : resExp ≤ 32766 := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
    have hExpRel : resExp - 16495 - eS = Int.ofNat align - Int.ofNat (shiftS + sh) := by
      have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
      dsimp only [resExp, align]
      rw [h1, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    have heLe : eS ≤ resExp - 16495 := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
    let d := (resExp - 16495 - eS).toNat
    have hdGe3 : 3 ≤ d := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
    have hdEq : d + (shiftS + sh) = align := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
    have hZeroD : d = 0 → resSig % 8 = 0 := fun h => by omega
    have hPowSplit : 2 ^ d * (8 * 2 ^ (shiftS + sh)) = 8 * 2 ^ align := by
      have h1 : 2 ^ align = 2 ^ d * 2 ^ (shiftS + sh) := by rw [← Nat.pow_add, hdEq]
      rw [h1]; ac_rfl
    have hPos8 : 0 < 8 * 2 ^ (shiftS + sh) := by have := Nat.two_pow_pos (shiftS + sh); omega
    have hPosA : 0 < 2 ^ align := Nat.two_pow_pos align
    have hRemPos : 0 < remS := Nat.pos_of_ne_zero hRem0
    have hDiffOdd : diff % 2 = 1 := by
      have hsHwOdd : sHw % 2 = 1 := by
        rw [hsHwEq]
        have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
        by_cases he : qS % 2 = 0
        · rw [hp.1 he]; omega
        · rw [hp.2 (by omega)]; omega
      have hEvenB : (sigB * 8) % 2 = 0 := by omega
      dsimp only [diff]; omega
    -- Split on qS % 2 = 0 (sHw = qS + 1) vs qS % 2 = 1 (sHw = qS)
    have hExactRel :
        (M * (8 * 2 ^ (shiftS + sh)) = resSig * 2 ^ align + 2 ^ sh * (2 ^ align - remS) ∧ qS % 2 = 0) ∨
        (M * (8 * 2 ^ (shiftS + sh)) + 2 ^ sh * remS = resSig * 2 ^ align ∧ qS % 2 = 1) := by
      have hM8A : M * (8 * 2 ^ (shiftS + sh)) = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS)) * 2 ^ sh := by
        calc M * (8 * 2 ^ (shiftS + sh))
            = M * 2 ^ shiftS * 8 * 2 ^ sh := by rw [Nat.pow_add]; ac_rfl
          _ = (sigB * 8 * 2 ^ align - sigS * 8) * 2 ^ sh := by rw [hMScale8]
          _ = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS)) * 2 ^ sh := by rw [hRemDm]
      have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
      by_cases hqEven : qS % 2 = 0
      · left; refine ⟨?_, hqEven⟩
        have hsEq : sHw = qS + 1 := by rw [hsHwEq, hp.1 hqEven]
        have hSub : sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) =
            diff * 2 ^ align + (2 ^ align - remS) := by
          dsimp only [diff]; rw [hsEq, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
          have hge1 : (qS + 1) * 2 ^ align ≤ sigB * 8 * 2 ^ align := Nat.mul_le_mul_right _ (hsEq ▸ hsHwLeB)
          rw [Nat.add_mul, Nat.one_mul] at hge1; omega
        rw [hM8A, hSub, Nat.add_mul, Nat.mul_right_comm diff (2 ^ align) (2 ^ sh),
          Nat.mul_comm (2 ^ align - remS) (2 ^ sh)]
      · right; have hqOdd : qS % 2 = 1 := by omega
        refine ⟨?_, hqOdd⟩
        have hsEq : sHw = qS := by rw [hsHwEq, hp.2 hqOdd]
        have hSub : sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) + remS = diff * 2 ^ align := by
          dsimp only [diff]; rw [hsEq, Nat.sub_mul]
          have hge1 : qS * 2 ^ align + remS ≤ sigB * 8 * 2 ^ align := by
            rw [← hRemDm]; have := Nat.mul_le_mul_right 8 hSigLe
            rw [Nat.mul_right_comm sigB (2 ^ align) 8] at this; exact this
          omega
        calc M * (8 * 2 ^ (shiftS + sh)) + 2 ^ sh * remS
            = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) + remS) * 2 ^ sh := by
                rw [hM8A, Nat.add_mul, Nat.mul_comm (2 ^ sh) remS]
          _ = diff * 2 ^ align * 2 ^ sh := by rw [hSub]
          _ = resSig * 2 ^ align := Nat.mul_right_comm diff (2 ^ align) (2 ^ sh)
    -- In all 4 cases (qS even/odd × sh ∈ {0, 1}), prove hBounds and hHalf
    have hResMod : (sh = 0 → resSig % 8 = 1 ∨ resSig % 8 = 3 ∨ resSig % 8 = 5 ∨ resSig % 8 = 7) ∧
        (sh = 1 → resSig % 8 = 2 ∨ resSig % 8 = 6) := by
      constructor
      · intro h0; dsimp only [resSig]; rw [h0, Nat.pow_zero, Nat.mul_one]; omega
      · intro h1; dsimp only [resSig]; rw [h1, Nat.pow_one]; omega
    have hResSplit : resSig * 2 ^ align = (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + (resSig % 8) * 2 ^ align := by
      have hdm := Nat.div_add_mod resSig 8
      have h1 : resSig = (resSig / 8) * 8 + resSig % 8 := by omega
      calc resSig * 2 ^ align
          = ((resSig / 8) * 8 + resSig % 8) * 2 ^ align := by rw [← h1]
        _ = (resSig / 8) * (8 * 2 ^ align) + (resSig % 8) * 2 ^ align := by rw [Nat.add_mul, Nat.mul_assoc]
        _ = (resSig / 8) * (2 ^ d * (8 * 2 ^ (shiftS + sh))) + (resSig % 8) * 2 ^ align := by rw [← hPowSplit]
        _ = (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + (resSig % 8) * 2 ^ align := by rw [← Nat.mul_assoc]
    have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
      have hRhsMul : (resSig / 8 + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) =
          (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + 8 * 2 ^ align := by
        rw [Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul, hPowSplit]
      rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hResSplit] at hEq
        have hDeltaLt : (resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS) < 8 * 2 ^ align := by
          by_cases h0 : sh = 0
          · rcases hResMod.1 h0 with hm | hm | hm | hm <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
          · have h1 : sh = 1 := by omega
            rcases hResMod.2 h1 with hm | hm <;> rw [hm, h1, Nat.pow_one] <;> omega
        exact ⟨Nat.le_of_mul_le_mul_right (by rw [hEq]; omega) hPos8,
          Nat.lt_of_mul_lt_mul_right (by rw [hEq, hRhsMul]; omega)⟩
      · rw [hResSplit] at hEq
        have hSubBounds : 2 ^ sh * remS < (resSig % 8) * 2 ^ align ∧ (resSig % 8) * 2 ^ align < 8 * 2 ^ align := by
          by_cases h0 : sh = 0
          · rcases hResMod.1 h0 with hm | hm | hm | hm <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
          · have h1 : sh = 1 := by omega
            rcases hResMod.2 h1 with hm | hm <;> rw [hm, h1, Nat.pow_one] <;> omega
        exact ⟨Nat.le_of_mul_le_mul_right (by omega) hPos8,
          Nat.lt_of_mul_lt_mul_right (by rw [hRhsMul]; omega)⟩
    have hHalf : 0 < d →
        (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
        (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
        (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
      intro _
      have hHalfRhs : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) =
          2 * ((resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh))) + 8 * 2 ^ align := by
        rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, hPowSplit]; ac_rfl
      have hNe4 : resSig % 8 ≠ 4 := by
        by_cases h0 : sh = 0
        · rcases hResMod.1 h0 with hm | hm | hm | hm <;> omega
        · rcases hResMod.2 (by omega) with hm | hm <;> omega
      refine ⟨?_, fun h => absurd h hNe4, ?_⟩
      · intro hlt
        rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
        · rw [hResSplit] at hEq
          have hStrict : 2 * ((resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS)) < 8 * 2 ^ align := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : 2 * M * (8 * 2 ^ (shiftS + sh)) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, ← Nat.mul_assoc] at h2; rw [h2, hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
        · rw [hResSplit] at hEq
          have hStrict : 2 * ((resSig % 8) * 2 ^ align) < 8 * 2 ^ align + 2 * (2 ^ sh * remS) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : 2 * M * (8 * 2 ^ (shiftS + sh)) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h2; rw [hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
      · intro hgt
        rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
        · rw [hResSplit] at hEq
          have hStrict : 8 * 2 ^ align < 2 * ((resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS)) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) < 2 * M * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, ← Nat.mul_assoc] at h2; rw [h2, hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
        · rw [hResSplit] at hEq
          have hStrict : 8 * 2 ^ align + 2 * (2 ^ sh * remS) < 2 * ((resSig % 8) * 2 ^ align) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) < 2 * M * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h2; rw [hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
    exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig resExp M eS hResLo hResHi
      hResGe1 (by omega) heLe hBounds hZeroD hHalf

/-! ## 6. Machine Proof of `add_f128` on ProofLib V5 (`MidProg`) -/

private theorem cst16Zero_bytes_eq :
    cst16ZeroCanonAtom.bytes = AsmCore.leBytes128 0#128 := by decide

private theorem cst16Qnan_bytes_eq :
    cst16QnanCanonAtom.bytes = AsmCore.leBytes128 f128DefaultQNaN := by decide

private def addf128EnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == 0 then pl.atomAddr cst16ZeroCanonId
    else if s == 1 then pl.atomAddr cst16QnanCanonId
    else pl.atomAddr addf128CanonId
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := addf128_ccTable

private def addf128MidProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := addf128_l2, cc := 0 }

private def addf128RoRes (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded (AsmCore.leBytes128 0#128) ∗
  ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)

private def addf128BaseRes (pl : LinkPlacement) (ab : AllocaId → BitVec 64) : SepProp :=
  addf128RoRes pl ∗ midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab

private abbrev addf128MidCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) : MidBlockCtx arm64V4Arch .erased where
  prog := addf128MidProg
  ext := addf128EnvCtx pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := addf128_l2
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab ∗
      (addf128V4Spec 0).post [.v128 a, .v128 b] rets)

private def addf128AfterB0Res (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (a b : BitVec 128) : SepProp :=
  addf128RoRes pl ∗
  ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0) 96 ∗
  ptsTo (ab 0 + 96#64) .full (AsmCore.leBytes128 b) ∗
  ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 a)

private theorem addf128AfterB0Res_reclaim (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (a b : BitVec 128) :
    addf128AfterB0Res pl ab a b ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab := by
  unfold addf128AfterB0Res
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_reclaim

private theorem addf128_finish_post_of_reclaim (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).post [.v128 r] := by
  dsimp only [addf128MidCtx, addf128V4Spec]
  refine Entails.trans hRec ?_
  refine Entails.trans (by sep_perm : (|==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab) ⊢
    (|==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab) ∗ emp) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (pure_intro hRes)) ?_
  exact bupd_frame_r _ _

/-- Helper: combine two adjacent 64-bit `ptsTo` chunks into a 128-bit `ptsTo` before a `.w128` load. -/
private theorem ptsTo_u64_pair_to_u128 (addr : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo addr .full (AsmCore.leBytes64 lo) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 hi)) ⊢
    ptsTo addr .full (AsmCore.leBytes128 (hi ++ lo)) := by
  rw [leBytes128_append64 hi lo, ptsTo_append (by simp [leBytes64])]
  have hlen : BitVec.ofNat 64 (AsmCore.leBytes64 lo).length = 8#64 := by simp [leBytes64]
  rw [hlen]
  exact Entails.rfl

/-- Helper: split `ptsTo addr .full (leBytes128 v)` into two adjacent 64-bit `ptsTo` chunks. -/
private theorem ptsTo_u128_to_u64_pair (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (AsmCore.leBytes128 v) ⊢
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64))) := by
  rw [AtomSep.Pure.leBytes128_eq_append_leBytes64 v, ptsTo_append (by simp [leBytes64])]
  have hlen : BitVec.ofNat 64 (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8#64 := by simp [leBytes64]
  rw [hlen]
  exact Entails.rfl

private theorem wpBlk_b12 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 12 [.v128 r] := by
  prog_steps_block
  rw [BitVec.or_self]
  exact addf128_finish_post_of_reclaim onExit pl ab a b r P hRec hRes

private theorem wpBlk_b23 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b r : BitVec 128) (P : SepProp)
    (hRec : P ⊢ |==> midAllocaRes arm64V4Arch.logic addf128_l2.allocas ab)
    (hRes : F128ResultEq (f128Add a b) r) :
    P ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 23 [.v128 r] := by
  prog_steps_block
  rw [BitVec.or_self, BitVec.or_self]
  exact addf128_finish_post_of_reclaim onExit pl ab a b r P hRec hRes

/-- Helper: fuse two adjacent `.w64` `Val.encodeLE` stores into one 128-bit `ptsTo`. -/
private theorem ptsTo_encodeLE_u64_pair_to_u128 {addr addr8 : BitVec 64} {lo hi : BitVec 64} {R : SepProp}
    (hOff : addr + 8#64 = addr8) :
    (ptsTo addr8 .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo addr .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes128 (hi ++ lo)) ∗ R) := by
  subst hOff
  have h1 : Val.encodeLE .w64 (.int .w64 hi) = AsmCore.leBytes64 hi := rfl
  have h2 : Val.encodeLE .w64 (.int .w64 lo) = AsmCore.leBytes64 lo := rfl
  rw [h1, h2]
  refine Entails.trans (by sep_perm) (sepConj_mono (ptsTo_u64_pair_to_u128 addr lo hi) Entails.rfl)

private theorem wpBlk_b27 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (sOut : Bool) (signMask : BitVec 64)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hRes : F128ResultEq (f128Add a b)
      (BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112))) :
    addf128AfterB0Res pl ab a b ⊢ (addf128MidCtx onExit pl ab a b).wpBlk 27 [.int .w64 signMask] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [48, 8, 8, 32]
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · have hEq : (signMask ||| 0x7fff000000000000#64) ++ 0#64 =
        BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112) := by
      subst hSign; cases sOut <;> decide
    rw [hEq]; exact hRes

private theorem bv64_bit6_ne_zero (k : Nat) (hk : k < 128) :
    (BitVec.ofNat 64 k &&& 64#64 != 0#64) = decide (64 ≤ k) := by
  have hGet : ∀ i, i < 64 → (BitVec.ofNat 64 k &&& 64#64).getLsbD i =
      if i = 6 then decide (64 ≤ k) else false := by
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases hi6 : i = 6
    · subst hi6
      have h64 : (64#64 : BitVec 64).getLsbD 6 = true := by decide
      rw [h64, Bool.and_true]
      simp only [↓reduceIte, show (6 : Nat) < 64 by decide, decide_true, Bool.true_and]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 6 = 64 from rfl]
      by_cases h : 64 ≤ k <;> simp [h] <;> omega
    · have h64 : (64#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hlt : i < 6
        · have : 64 / 2 ^ i = 2 ^ (6 - i) := by
            have h1 : (64 : Nat) = 2 ^ (6 - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [h1, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
          rw [this, show 2 ^ (6 - i) = 2 ^ (5 - i) * 2 by rw [← Nat.pow_succ]; congr 1; omega]
          simp
        · have hge7 : 7 ≤ i := by omega
          have : 64 < 2 ^ i := by
            have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hge7
            have h2 : (64 : Nat) < 2 ^ 7 := by decide
            omega
          rw [Nat.div_eq_of_lt this]; simp
      rw [h64, Bool.and_false]; simp [hi6]
  by_cases h : 64 ≤ k
  · simp only [h, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have := congrArg (fun x => x.getLsbD 6) heq
    rw [hGet 6 (by decide)] at this; simp [h] at this
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hGet i hi]; simp [h]

private theorem add128_u64_carry (hi lo d : BitVec 64) :
    ((if (!evalOvfPred OvfPred.addU .w64 lo d) = true then hi else hi + 1#64) ++ (lo + d)) =
      (hi ++ lo) + d.zeroExtend 128 := by
  have hOvf : evalOvfPred OvfPred.addU .w64 lo d = decide (2 ^ 64 ≤ lo.toNat + d.toNat) := by
    simp [evalOvfPred, W.bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add (lo + d).isLt,
    BitVec.toNat_add (hi ++ lo), BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add lo.isLt,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans d.isLt (by decide : 2 ^ 64 < 2 ^ 128)), hOvf]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  by_cases hc : 2 ^ 64 ≤ lo.toNat + d.toNat
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlo : (lo.toNat + d.toNat) % 2 ^ 64 = lo.toNat + d.toNat - 2 ^ 64 := by
      have := lo.isLt; have := d.isLt; omega
    rw [hlo]
    by_cases hh : hi.toNat + 1 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hh, Nat.add_mul, Nat.one_mul]
      have hlt : hi.toNat * 2 ^ 64 + lo.toNat + d.toNat < 2 ^ 128 := by
        rw [h128]; have := lo.isLt; have := d.isLt
        have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hmax : hi.toNat = 2 ^ 64 - 1 := by have := hi.isLt; omega
      rw [hmax, show (2 ^ 64 - 1 + 1) % 2 ^ 64 = 0 by decide, Nat.zero_mul, Nat.zero_add]
      have hge : (2 ^ 64 - 1) * 2 ^ 64 + lo.toNat + d.toNat = 2 ^ (64 + 64) + (lo.toNat + d.toNat - 2 ^ 64) := by
        rw [show (64 : Nat) + 64 = 128 from rfl, h128, Nat.sub_mul, Nat.one_mul]; omega
      rw [hge, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := lo.isLt; have := d.isLt; omega)]
  · simp only [hc, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : lo.toNat + d.toNat < 2 ^ 64)]
    have hlt : hi.toNat * 2 ^ 64 + lo.toNat + d.toNat < 2 ^ 128 := by
      rw [h128]
      have hmul : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ (by have := hi.isLt; omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [Nat.mod_eq_of_lt hlt]; omega

private theorem wpBlk_b30 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLe0 : resExp ≤ 0)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 30
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [64, 8, 8, 16]
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · let k : Nat := (4 - resExp).toNat
    have hk4 : 4 ≤ k := by dsimp only [k]; omega
    have hk115 : k ≤ 115 := by dsimp only [k]; omega
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    have hExpToNat : (BitVec.ofInt 32 resExp).toNat = if resExp = 0 then 0 else 2 ^ 32 - (-resExp).toNat := by
      rw [BitVec.toNat_ofInt]
      by_cases h0 : resExp = 0
      · subst h0; decide
      · simp only [h0, ↓reduceIte]
        have h1 : resExp % ((2 ^ 32 : Nat) : Int) = resExp + ((2 ^ 32 : Nat) : Int) := by omega
        rw [h1]; omega
    have hSub4 : BitVec.zeroExtend 64 (4#32 - BitVec.truncate 32 exp64) = BitVec.ofNat 64 k := by
      rw [hTrunc]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, hExpToNat]
      simp only [BitVec.toNat_ofNat]
      dsimp only [k]
      by_cases h0 : resExp = 0 <;> simp [h0] <;> omega
    have hSub5 : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - 5#32)).toNat % 64 = 63 - k % 64 := by
      rw [hTrunc, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, hExpToNat]
      simp only [BitVec.toNat_ofNat]
      dsimp only [k]
      by_cases h0 : resExp = 0 <;> simp [h0] <;> omega
    have hBit6 := bv64_bit6_ne_zero k (by omega)
    rw [hSub4, hSub5, hBit6]
    have hKMod : (BitVec.ofNat 64 k).toNat % 64 = k % 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    rw [hKMod]
    have hShr := shr128_pair sigHi sigLo k (by omega) (by omega)
    dsimp only at hShr
    rw [hSig] at hShr
    let hi' : BitVec 64 := if decide (64 ≤ k) = true then 0#64 else sigHi >>> (k % 64)
    let lo' : BitVec 64 := if decide (64 ≤ k) = true then sigHi >>> (k % 64)
        else (sigHi <<< 1) <<< (63 - k % 64) ||| sigLo >>> (k % 64)
    have hShrEq : hi'.toNat * 2 ^ 64 + lo'.toNat = resSig / 2 ^ k := by
      dsimp only [hi', lo']
      by_cases h : 64 ≤ k <;> simp [h] at hShr ⊢ <;> exact hShr
    have hPack : (hi' ||| signMask) ++ lo' = hwPackF128 sOut resSig resExp := by
      have hDivLt : resSig / 2 ^ k < 2 ^ 112 := by
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr ?_
        have h1 : (2 : Nat) ^ 116 = 2 ^ 112 * 2 ^ 4 := by rw [← Nat.pow_add]
        have h2 : (2 : Nat) ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
        have h3 : 2 ^ 112 * 2 ^ 4 ≤ 2 ^ 112 * 2 ^ k := Nat.mul_le_mul_left _ h2
        omega
      have hHiLt : hi'.toNat < 2 ^ 48 := by
        have h1 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
        omega
      have hHiOr : (hi' ||| signMask).toNat = (if sOut then 2 ^ 63 else 0) + hi'.toNat := by
        rw [hSign]
        cases sOut
        · simp
        · simp only [↓reduceIte]
          have h1 : (0x8000000000000000#64 : BitVec 64).toNat = 1 * 2 ^ 63 := by decide
          rw [BitVec.toNat_or, h1, Nat.or_comm]
          have hlt63 : hi'.toNat < 2 ^ 63 := by
            have : (2 : Nat) ^ 48 < 2 ^ 63 := by decide
            omega
          rw [nat_or_shiftLeft_eq_add hlt63, Nat.one_mul]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add lo'.isLt, hHiOr]
      unfold hwPackF128
      have hNotGt : ¬ (32767 ≤ resExp) := by omega
      simp only [hNotGt, hExpLe0, ↓reduceIte]
      have h127 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
      have hSumEq : ((if sOut then 2 ^ 63 else 0) + hi'.toNat) * 2 ^ 64 + lo'.toNat =
          (if sOut then 1 else 0) * 2 ^ 127 + resSig / 2 ^ k := by
        rw [Nat.add_mul, Nat.add_assoc, hShrEq]
        cases sOut <;> simp [h127]
      rw [hSumEq]
      have hMod : (BitVec.ofNat 128 (resSig / 2 ^ (4 - resExp).toNat)).toNat = resSig / 2 ^ k := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hDivLt (by decide : 2 ^ 112 < 2 ^ 128))
      cases sOut
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, BitVec.zero_or, hMod]
      · simp only [↓reduceIte, Nat.one_mul, BitVec.toNat_or, hMod]
        have hS127 : (1#128 <<< 127 : BitVec 128).toNat = 1 * 2 ^ 127 := by decide
        rw [hS127]
        have hlt127 : resSig / 2 ^ k < 2 ^ 127 := Nat.lt_trans hDivLt (by decide)
        rw [nat_or_shiftLeft_eq_add hlt127, Nat.one_mul]
    change F128ResultEq (f128Add a b) ((hi' ||| signMask) ++ lo')
    rw [hPack]
    exact hRes

private theorem b29_pack_eq_hwPackF128
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpGe1 : 1 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116) :
    let qLo : BitVec 64 := sigLo >>> 3 ||| sigHi <<< 61
    let rgs : BitVec 64 := sigLo &&& 7#64
    let gt4 : BitVec 64 := BitVec.zeroExtend 64 (if rgs.ule 4#64 = true then 0#32 else 1#32)
    let lo1 : BitVec 64 := qLo + gt4
    let hi0 : BitVec 64 := bvInsertBits 48 16 (sigHi >>> 3) exp64 ||| signMask
    let hi1 : BitVec 64 := if (!evalOvfPred OvfPred.addU .w64 qLo gt4) = true then hi0 else hi0 + 1#64
    let tieOdd : BitVec 64 := BitVec.zeroExtend 64 ((if (rgs != 4#64) = true then 0#32 else 1#32) &&& BitVec.truncate 32 lo1)
    ((if (!evalOvfPred OvfPred.addU .w64 tieOdd lo1) = true then hi1 else hi1 + 1#64) ++ (tieOdd + lo1)) =
      hwPackF128 sOut resSig resExp := by
  intro qLo rgs gt4 lo1 hi0 hi1 tieOdd
  have hStep2 : ((if (!evalOvfPred OvfPred.addU .w64 tieOdd lo1) = true then hi1 else hi1 + 1#64) ++ (tieOdd + lo1)) =
      (hi1 ++ lo1) + tieOdd.zeroExtend 128 := by
    have hcomm : tieOdd + lo1 = lo1 + tieOdd := BitVec.add_comm _ _
    have hovf : evalOvfPred OvfPred.addU .w64 tieOdd lo1 = evalOvfPred OvfPred.addU .w64 lo1 tieOdd := by
      simp [evalOvfPred, Nat.add_comm]
    rw [hcomm, hovf]
    exact add128_u64_carry hi1 lo1 tieOdd
  have hStep1 : hi1 ++ lo1 = (hi0 ++ qLo) + gt4.zeroExtend 128 := add128_u64_carry hi0 qLo gt4
  rw [hStep2, hStep1]
  have hShr3 := shr128_pair sigHi sigLo 3 (by decide) (by decide)
  dsimp only at hShr3
  simp only [show ¬ (64 ≤ 3) by decide, ↓reduceIte, show 3 % 64 = 3 from rfl,
    show 63 - 3 = 60 from rfl, hSig] at hShr3
  have hQLoEq : qLo = (sigHi <<< 1) <<< 60 ||| sigLo >>> 3 := by
    dsimp only [qLo]; rw [BitVec.or_comm]
    apply congrArg (· ||| sigLo >>> 3)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft]
    by_cases h61 : i < 61
    · by_cases h60 : i < 60
      · simp [hi, h61, h60]
      · have h0 : i - 60 = 0 := by omega
        simp [hi, h61, h60, h0]
    · have h60 : ¬ (i < 60) := by omega
      have hlt64 : i - 60 < 64 := by omega
      have hge1 : ¬ (i - 60 < 1) := by omega
      have heq : i - 60 - 1 = i - 61 := by omega
      simp [hi, h61, h60, hlt64, hge1, heq]
  have hQPair : (sigHi >>> 3).toNat * 2 ^ 64 + qLo.toNat = resSig / 8 := by
    rw [hQLoEq]; exact hShr3
  have hSigHiBounds : 2 ^ 51 ≤ sigHi.toNat ∧ sigHi.toNat < 2 ^ 52 := by
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have := sigLo.isLt; omega
  have hQHiBounds : 2 ^ 48 ≤ (sigHi >>> 3).toNat ∧ (sigHi >>> 3).toNat < 2 ^ 49 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h51 : (2 : Nat) ^ 51 = 2 ^ 48 * 2 ^ 3 := by rw [← Nat.pow_add]
    have h52 : (2 : Nat) ^ 52 = 2 ^ 49 * 2 ^ 3 := by rw [← Nat.pow_add]
    omega
  have hExpLow16 : ∀ j, j < 16 → exp64.getLsbD j = (BitVec.ofNat 16 resExp.toNat).getLsbD j := by
    intro j hj
    have h1 : exp64.getLsbD j = (exp64.extractLsb' 0 32).getLsbD j := by
      rw [BitVec.getLsbD_extractLsb']; simp [show j < 32 by omega]
    have hOfInt : BitVec.ofInt 32 resExp = BitVec.ofNat 32 resExp.toNat := by
      rw [show resExp = (resExp.toNat : Int) by omega]; rfl
    rw [h1, hExpVal, hOfInt, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hj, show j < 32 by omega]
  have hHi0Nat : hi0.toNat = (if sOut then 2 ^ 63 else 0) + resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48) := by
    have hSubLt : (sigHi >>> 3).toNat - 2 ^ 48 < 2 ^ 48 := by
      have : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hIns : bvInsertBits 48 16 (sigHi >>> 3) exp64 =
        BitVec.ofNat 64 (resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48)) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      rw [bvInsertBits_getLsbD 48 16 _ _ hi64, BitVec.getLsbD_ofNat]
      simp only [hi64, decide_true, Bool.true_and]
      rw [← nat_or_shiftLeft_eq_add hSubLt, Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases h48 : 48 ≤ i
      · have hhi : 48 ≤ i ∧ i < 48 + 16 := ⟨h48, by omega⟩
        simp only [hhi, and_self, ↓reduceIte, decide_true, Bool.true_and]
        have hZero : ((sigHi >>> 3).toNat - 2 ^ 48).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hSubLt (Nat.pow_le_pow_right (by decide : 0 < 2) h48))
        rw [hZero, Bool.or_false, hExpLow16 (i - 48) (by omega), BitVec.getLsbD_ofNat]
        simp [show i - 48 < 16 by omega]
      · simp only [h48, false_and, ↓reduceIte, decide_false, Bool.false_and, Bool.false_or]
        have hEqBit : (sigHi >>> 3).toNat.testBit i = ((sigHi >>> 3).toNat - 2 ^ 48).testBit i := by
          have hdecomp : (sigHi >>> 3).toNat = 1 * 2 ^ 48 ||| ((sigHi >>> 3).toNat - 2 ^ 48) := by
            rw [nat_or_shiftLeft_eq_add hSubLt]; omega
          have hStep : (1 * 2 ^ 48 ||| ((sigHi >>> 3).toNat - 2 ^ 48)).testBit i =
              ((sigHi >>> 3).toNat - 2 ^ 48).testBit i := by
            rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
            simp [show ¬ (48 ≤ i) by omega]
          exact Eq.trans (congrArg (·.testBit i) hdecomp) hStep
        rw [BitVec.getLsbD_eq_getElem hi64, BitVec.getElem_eq_testBit_toNat, hEqBit]
    dsimp only [hi0]
    rw [hIns, hSign]
    have hInsLt : resExp.toNat * 2 ^ 48 + ((sigHi >>> 3).toNat - 2 ^ 48) < 2 ^ 63 := by
      have h1 : (2 : Nat) ^ 63 = 32768 * 2 ^ 48 := by decide
      have h2 : resExp.toNat ≤ 32766 := by omega
      have h3 : resExp.toNat * 2 ^ 48 ≤ 32766 * 2 ^ 48 := Nat.mul_le_mul_right _ h2
      omega
    cases sOut
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, BitVec.toNat_ofNat, Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hInsLt (by decide : 2 ^ 63 < 2 ^ 64))
    · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hInsLt (by decide : 2 ^ 63 < 2 ^ 64))]
      have h1 : (0x8000000000000000 : Nat) % 2 ^ 64 = 1 * 2 ^ 63 := by decide
      rw [h1, Nat.or_comm, nat_or_shiftLeft_eq_add hInsLt, Nat.one_mul, Nat.add_assoc]
  have hBaseNat : (hi0 ++ qLo).toNat =
      (if sOut then 1 else 0) * 2 ^ 127 + resExp.toNat * 2 ^ 112 + (resSig / 8 - 2 ^ 112) := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add qLo.isLt, hHi0Nat]
    have h127 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h112 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hMant : ((sigHi >>> 3).toNat - 2 ^ 48) * 2 ^ 64 + qLo.toNat = resSig / 8 - 2 ^ 112 := by
      rw [Nat.sub_mul, ← h112]; omega
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, hMant, Nat.mul_assoc, ← h112]
    cases sOut <;> simp [h127]
  have hRgsNat : rgs.toNat = resSig % 8 := by
    dsimp only [rgs]
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      nat_and_pow2_sub1, ← hSig]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 61 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    rw [h64, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hRoundNat : gt4.toNat + tieOdd.toNat =
      if resSig % 8 > 4 ∨ (resSig % 8 = 4 ∧ (resSig / 8) % 2 = 1) then 1 else 0 := by
    have hQMod2 : qLo.toNat % 2 = (resSig / 8) % 2 := by
      rw [← hQPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
        ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    have hUle : rgs.ule 4#64 = decide (resSig % 8 ≤ 4) := by
      simp [BitVec.ule, hRgsNat]
    have hNe4 : (rgs != 4#64) = decide (resSig % 8 ≠ 4) := by
      by_cases h4 : resSig % 8 = 4
      · simp only [h4, ne_eq, not_true_eq_false, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [hRgsNat, h4]; rfl
      · simp only [h4, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro heq; apply h4; have := congrArg BitVec.toNat heq; rw [hRgsNat] at this; exact this
    have hGt4 : gt4.toNat = if 4 < resSig % 8 then 1 else 0 := by
      dsimp only [gt4]; rw [hUle]
      by_cases h : resSig % 8 ≤ 4 <;> simp [h, show ¬ (4 < resSig % 8) ↔ resSig % 8 ≤ 4 by omega]
    have hTie : tieOdd.toNat = if resSig % 8 = 4 ∧ (resSig / 8) % 2 = 1 then 1 else 0 := by
      dsimp only [tieOdd]; rw [hNe4]
      by_cases h4 : resSig % 8 = 4
      · simp only [h4, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
        have hGt0 : gt4 = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [hGt4]; simp [h4]
        have hLo1Eq : lo1 = qLo := by dsimp only [lo1]; rw [hGt0, BitVec.add_zero]
        rw [hLo1Eq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_comm, nat_and_pow2_sub1, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        have hMod2 : (qLo.toNat % 2 ^ 32) % 2 = qLo.toNat % 2 := by
          have : (2 : Nat) ^ 32 = 2 ^ 31 * 2 := Nat.pow_succ 2 31
          rw [this, Nat.mod_mul_left_mod]
        rw [show (2 : Nat) ^ 1 = 2 from rfl, hMod2, hQMod2]
        have h2 : (resSig / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt (by omega : (resSig / 8) % 2 < 2 ^ 64)]
        by_cases ho : (resSig / 8) % 2 = 1 <;> simp [ho] <;> omega
      · simp [h4]
    rw [hGt4, hTie]
    by_cases hgt : 4 < resSig % 8
    · have hne : resSig % 8 ≠ 4 := by omega
      simp [hgt, hne]
    · by_cases h4 : resSig % 8 = 4 <;> simp [hgt, h4]
  have hGtZ : (gt4.zeroExtend 128).toNat = gt4.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans gt4.isLt (by decide : 2 ^ 64 < 2 ^ 128))
  have hTieZ : (tieOdd.zeroExtend 128).toNat = tieOdd.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans tieOdd.isLt (by decide : 2 ^ 64 < 2 ^ 128))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, hBaseNat, hGtZ, hTieZ]
  unfold hwPackF128
  have hNotGt : ¬ (32767 ≤ resExp) := by omega
  have hNotLe : ¬ (resExp ≤ 0) := by omega
  simp only [hNotGt, hNotLe, ↓reduceIte, BitVec.toNat_ofNat]
  rw [show (64 : Nat) + 64 = 128 from rfl, Nat.mod_add_mod, Nat.add_assoc _ gt4.toNat tieOdd.toNat, hRoundNat]
  cases sOut <;> simp

private theorem wpBlk_b29 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpGe1 : 1 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 29
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  unfold addf128AfterB0Res
  prog_alloca_split (ab 0) into [80, 8, 8]
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 16
  prog_steps_block
  refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
  prog_steps_block
  rw [BitVec.or_self]
  refine addf128_finish_post_of_reclaim onExit pl ab a b _ _ ?_ ?_
  · refine Entails.trans (sepConj_mono Entails.rfl (sepConj_elim_right _ _)) ?_
    prog_reclaim
  · rw [b29_pack_eq_hwPackF128 sOut resSig resExp exp64 signMask sigHi sigLo
      hExpGe1 hExpLeMax hExpVal hSign hSig hSigLo hSigHi]
    exact hRes

private theorem bv32_ofInt_toInt_small (x : Int) (hLo : -(2 ^ 31 : Int) ≤ x) (hHi : x < (2 ^ 31 : Int)) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wpBlk_b28 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLeMax : resExp ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 28
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  have hToInt : (BitVec.truncate 32 exp64).toInt = resExp := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    rw [hTrunc]; exact bv32_ofInt_toInt_small resExp (by omega) (by omega)
  prog_steps_block
  prog_branch
  · case isTrue hCond =>
    have hLe0 : resExp ≤ 0 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond; exact hCond
    exact wpBlk_b30 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hExpLo hLe0 hExpVal hSign hSig hSigHi hRes
  · case isFalse hCond =>
    have hGe1 : 1 ≤ resExp := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
      rw [h0] at hCond; omega
    exact wpBlk_b29 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hGe1 hExpLeMax hExpVal hSign hSig hSigLo hSigHi hRes

private theorem wpBlk_b26 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (resSig : Nat) (resExp : Int)
    (exp64 signMask sigHi sigLo : BitVec 64)
    (hExpLo : -111 ≤ resExp) (hExpLeMax : resExp ≤ 32767)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 resExp)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = resSig)
    (hSigLo : 2 ^ 115 ≤ resSig) (hSigHi : resSig < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b) (hwPackF128 sOut resSig resExp)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 26
        [.int .w64 exp64, .int .w64 signMask, .int .w64 sigHi, .int .w64 sigLo, .int .w64 (ab 0 + 128#64)] := by
  have hToInt : (BitVec.truncate 32 exp64).toInt = resExp := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 resExp := hExpVal
    rw [hTrunc]; exact bv32_ofInt_toInt_small resExp (by omega) (by omega)
  prog_steps_block
  prog_branch
  · case isTrue hCond =>
    have hLe : resExp ≤ 32766 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have hC : (32766#32 : BitVec 32).toInt = 32766 := by decide
      rw [hC] at hCond; exact hCond
    exact wpBlk_b28 onExit pl ab a b sOut resSig resExp exp64 signMask sigHi sigLo
      hExpLo hLe hExpVal hSign hSig hSigLo hSigHi hRes
  · case isFalse hCond =>
    have hEq : resExp = 32767 := by
      simp only [BitVec.sle, hToInt, decide_eq_true_eq] at hCond
      have hC : (32766#32 : BitVec 32).toInt = 32766 := by decide
      rw [hC] at hCond; omega
    have hInf : hwPackF128 sOut resSig resExp =
        BitVec.ofNat 128 ((if sOut then 1 else 0) * 2 ^ 127 + 0x7fff * 2 ^ 112) := by
      subst hEq; unfold hwPackF128; simp only [show (32767 : Int) ≤ 32767 by omega, ↓reduceIte]
      cases sOut <;> decide
    rw [hInf] at hRes
    exact wpBlk_b27 onExit pl ab a b sOut signMask hSign hRes

private theorem bv32_zext64_trunc (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega]

private theorem add128_pair_toNat (bHi bLo sHi sLo : BitVec 64)
    (hNoOvf : (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) < 2 ^ 128) :
    (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 + (sLo + bLo).toNat =
      (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
  have hOvf : evalOvfPred OvfPred.addU .w64 sLo bLo = decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) := by
    simp [evalOvfPred, W.bits]
  have hAdc : evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo) =
      sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64) := by
    rw [hOvf]; by_cases hc : 2 ^ 64 ≤ sLo.toNat + bLo.toNat <;> simp [hc, evalAdc, W.bits]
  rw [hAdc]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  by_cases hc : 2 ^ 64 ≤ sLo.toNat + bLo.toNat
  · have hLo : (sLo + bLo).toNat = sLo.toNat + bLo.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; have := sLo.isLt; have := bLo.isLt; omega
    have hHiLt : sHi.toNat + bHi.toNat + 1 < 2 ^ 64 := by
      have h1 : (bHi.toNat + sHi.toNat + 1) * 2 ^ 64 ≤ (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have h2 : (bHi.toNat + sHi.toNat + 1) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by rw [← h128]; omega
      have := Nat.lt_of_mul_lt_mul_right h2; omega
    have hHi : (sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64)).toNat =
        sHi.toNat + bHi.toNat + 1 := by
      simp only [hc, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (sHi.toNat + bHi.toNat) % 2 ^ 64 = sHi.toNat + bHi.toNat := Nat.mod_eq_of_lt (by omega)
      rw [h1, show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt hHiLt]
    rw [hHi, hLo, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  · have hLo : (sLo + bLo).toNat = sLo.toNat + bLo.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hHiLt : sHi.toNat + bHi.toNat < 2 ^ 64 := by
      have h1 : (bHi.toNat + sHi.toNat) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by
        rw [Nat.add_mul, ← h128]
        generalize (2 : Nat) ^ 64 = p64 at hNoOvf ⊢; omega
      have := Nat.lt_of_mul_lt_mul_right h1; omega
    have hHi : (sHi + bHi + (if decide (2 ^ 64 ≤ sLo.toNat + bLo.toNat) then 1#64 else 0#64)).toNat =
        sHi.toNat + bHi.toNat := by
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hHiLt
    rw [hHi, hLo, Nat.add_mul]; omega

private theorem sub128_pair_toNat (bHi bLo sHi sLo : BitVec 64)
    (hLe : sHi.toNat * 2 ^ 64 + sLo.toNat ≤ bHi.toNat * 2 ^ 64 + bLo.toNat) :
    (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 + (bLo - sLo).toNat =
      (bHi.toNat * 2 ^ 64 + bLo.toNat) - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
  have hUlt : bLo.ult sLo = decide (bLo.toNat < sLo.toNat) := rfl
  have hSbb : evalSbb .w64 bHi sHi (bLo.ult sLo) =
      bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64) := by
    rw [hUlt]; by_cases hlt : bLo.toNat < sLo.toNat <;> simp [hlt, evalSbb, W.bits]
  rw [hSbb]
  by_cases hlt : bLo.toNat < sLo.toNat
  · have hLo : (bLo - sLo).toNat = 2 ^ 64 + bLo.toNat - sLo.toNat := by
      rw [BitVec.toNat_sub]; have := bLo.isLt; have := sLo.isLt; omega
    have hHiGt : sHi.toNat + 1 ≤ bHi.toNat := by
      by_cases h : bHi.toNat ≤ sHi.toNat
      · have h1 : bHi.toNat * 2 ^ 64 ≤ sHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
        omega
      · omega
    have hHi : (bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64)).toNat =
        bHi.toNat - sHi.toNat - 1 := by
      simp only [hlt, decide_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : (2 ^ 64 - sHi.toNat + bHi.toNat) % 2 ^ 64 = bHi.toNat - sHi.toNat := by
        have := bHi.isLt; have := sHi.isLt; omega
      rw [h1, show (1 : Nat) % 2 ^ 64 = 1 by decide]; have := bHi.isLt; omega
    have hSub : (bHi.toNat - sHi.toNat - 1) * 2 ^ 64 + (2 ^ 64 + bLo.toNat - sLo.toNat) =
        bHi.toNat * 2 ^ 64 + bLo.toNat - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
      have hge1 : (sHi.toNat + 1) * 2 ^ 64 ≤ bHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hHiGt
      rw [Nat.add_mul, Nat.one_mul] at hge1; omega
    rw [hHi, hLo, hSub]
  · have hLo : (bLo - sLo).toNat = bLo.toNat - sLo.toNat := by
      rw [BitVec.toNat_sub]; have := bLo.isLt; have := sLo.isLt; omega
    have hHiGe : sHi.toNat ≤ bHi.toNat := by
      by_cases h : bHi.toNat < sHi.toNat
      · have h1 : (bHi.toNat + 1) * 2 ^ 64 ≤ sHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at h1; have := bLo.isLt; omega
      · omega
    have hHi : (bHi - sHi - (if decide (bLo.toNat < sLo.toNat) then 1#64 else 0#64)).toNat =
        bHi.toNat - sHi.toNat := by
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.toNat_sub]
      have := bHi.isLt; have := sHi.isLt; omega
    have hSub : (bHi.toNat - sHi.toNat) * 2 ^ 64 + (bLo.toNat - sLo.toNat) =
        bHi.toNat * 2 ^ 64 + bLo.toNat - (sHi.toNat * 2 ^ 64 + sLo.toNat) := by
      rw [Nat.sub_mul]
      have hge1 : sHi.toNat * 2 ^ 64 ≤ bHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hHiGe
      omega
    rw [hHi, hLo, hSub]

private theorem b8_carry_pure (sumHi sumLo sLo : BitVec 64) (sum sHw : Nat)
    (hSumPair : sumHi.toNat * 2 ^ 64 + sumLo.toNat = sum)
    (hSMod : sLo.toNat % 2 = sHw % 2)
    (hGe116 : 2 ^ 116 ≤ sum) (hLt117 : sum < 2 ^ 117) :
    ((sumHi >>> 1).toNat * 2 ^ 64 + ((sumLo >>> 1 ||| sumHi <<< 63) ||| (sLo &&& 1#64)).toNat =
      (sum / 2) ||| (sHw % 2)) ∧
    2 ^ 115 ≤ (sum / 2) ||| (sHw % 2) ∧
    (sum / 2) ||| (sHw % 2) < 2 ^ 116 := by
  have hShr1 := shr128_pair sumHi sumLo 1 (by decide) (by decide)
  dsimp only at hShr1
  simp only [show ¬ (64 ≤ 1) by decide, ↓reduceIte, show 1 % 64 = 1 from rfl,
    show 63 - 1 = 62 from rfl] at hShr1
  rw [hSumPair, Nat.pow_one] at hShr1
  have hExtrEq : sumLo >>> 1 ||| sumHi <<< 63 = (sumHi <<< 1) <<< 62 ||| sumLo >>> 1 := by
    rw [BitVec.or_comm]
    apply congrArg (· ||| sumLo >>> 1)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft]
    by_cases h63 : i < 63
    · by_cases h62 : i < 62
      · simp [hi, h63, h62]
      · have h0 : i - 62 = 0 := by omega
        simp [hi, h63, h62, h0]
    · have h62 : ¬ (i < 62) := by omega
      have hlt64 : i - 62 < 64 := by omega
      have hge1 : ¬ (i - 62 < 1) := by omega
      have heq : i - 62 - 1 = i - 63 := by omega
      simp [hi, h63, h62, hlt64, hge1, heq]
  have hDivPair : (sumHi >>> 1).toNat * 2 ^ 64 + (sumLo >>> 1 ||| sumHi <<< 63).toNat = sum / 2 := by
    rw [hExtrEq]; exact hShr1
  have hStickyNat : (sLo &&& 1#64).toNat = sHw % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      nat_and_pow2_sub1, show (2 : Nat) ^ 1 = 2 from rfl, hSMod]
  have hMod2 : ((sumLo >>> 1 ||| sumHi <<< 63).toNat) % 2 = (sum / 2) % 2 := by
    rw [← hDivPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
      ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hOr1 := nat_or_bit0_props ((sumLo >>> 1 ||| sumHi <<< 63).toNat) true
  have hOr2 := nat_or_bit0_props (sum / 2) true
  have hDivLo : 2 ^ 115 ≤ sum / 2 := by
    rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from Nat.pow_succ 2 115] at hGe116; omega
  have hDivHi : sum / 2 < 2 ^ 116 := by
    rw [show (2 : Nat) ^ 117 = 2 ^ 116 * 2 from Nat.pow_succ 2 116] at hLt117; omega
  have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
  have hlt2 : sHw % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_or, hStickyNat]
    by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp1 := hOr1.2.2.2.2 rfl
      have hp2 := hOr2.2.2.2.2 rfl
      simp only [↓reduceIte] at hp1 hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp1.1 (by omega), hp2.1 he, ← Nat.add_assoc, hDivPair]
      · rw [hp1.2 (by omega), hp2.2 (by omega), hDivPair]
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero, Nat.or_zero]; exact hDivPair
  · by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp2 := hOr2.2.2.2.2 rfl; simp only [↓reduceIte] at hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp2.1 he]; omega
      · rw [hp2.2 (by omega)]; omega
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero]; exact hDivLo
  · by_cases ho : sHw % 2 = 1
    · rw [ho]
      have hp2 := hOr2.2.2.2.2 rfl; simp only [↓reduceIte] at hp2
      by_cases he : (sum / 2) % 2 = 0
      · rw [hp2.1 he]; omega
      · rw [hp2.2 (by omega)]; omega
    · have h0 : sHw % 2 = 0 := by omega
      rw [h0, Nat.or_zero]; exact hDivHi

private theorem bv64_bit52_zero_iff (x : BitVec 64) (hx : x.toNat < 2 ^ 53) :
    (x &&& 0x10000000000000#64 == 0#64) = true ↔ x.toNat < 2 ^ 52 := by
  have hMask : (0x10000000000000#64 : BitVec 64) = 1#64 <<< 52 := by decide
  rw [hMask]
  constructor
  · intro hCond
    have hEq0 : x &&& (1#64 <<< 52) = 0#64 := by simpa using hCond
    have hBit52 : x.getLsbD 52 = false := by
      have hget := congrArg (fun v => v.getLsbD 52) hEq0
      rw [BitVec.getLsbD_and, show (1#64 <<< 52 : BitVec 64).getLsbD 52 = true by decide,
        Bool.and_true] at hget
      exact hget
    apply Classical.byContradiction; intro hge
    have h53 : (2 : Nat) ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : x.toNat / 2 ^ 52 = 1 := by omega
    have htb : x.toNat.testBit 52 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    have h2 : x.getLsbD 52 = x.toNat.testBit 52 := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
    rw [hBit52, htb] at h2; cases h2
  · intro hlt
    have hEq0 : x &&& (1#64 <<< 52) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi52 : i = 52
      · subst hi52
        have htb : x.getLsbD 52 = false := by
          rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow hlt
        rw [htb, Bool.false_and]
      · have hm : (1#64 <<< 52 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt' : i < 52
          · simp [hlt']
          · simp [hlt', hi, show i - 52 ≠ 0 by omega]
        rw [hm, Bool.and_false]
    rw [hEq0]; rfl

private theorem bv64_top13_ne_zero_iff (x : BitVec 64) (hx : x.toNat < 2 ^ 52) :
    (x &&& 0xfff8000000000000#64 != 0#64) = true ↔ 2 ^ 51 ≤ x.toNat := by
  constructor
  · intro hBit
    apply Classical.byContradiction; intro hlt
    have hlt51 : x.toNat < 2 ^ 51 := by omega
    have hZero : x &&& 0xfff8000000000000#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h51 : i < 51
      · have hm : (0xfff8000000000000#64 : BitVec 64).getLsbD i = false := by
          have : ∀ k : Fin 51, (0xfff8000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
          exact this ⟨i, h51⟩
        rw [hm, Bool.and_false]
      · have hd : x.getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt51 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hd, Bool.false_and]
    simp [hZero] at hBit
  · intro hGe51
    have h52 : (2 : Nat) ^ 52 = 2 ^ 51 + 2 ^ 51 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : x.toNat / 2 ^ 51 = 1 := by omega
    have htb : x.getLsbD 51 = true := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    have hNe0 : x &&& 0xfff8000000000000#64 ≠ 0#64 := by
      intro h0
      have hget := congrArg (fun v => v.getLsbD 51) h0
      rw [BitVec.getLsbD_and, htb, show (0xfff8000000000000#64 : BitVec 64).getLsbD 51 = true by decide,
        BitVec.getLsbD_zero] at hget
      cases hget
    exact bne_iff_ne.mpr hNe0

private theorem wpBlk_b8 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (sigB8 sHw : Nat) (expB : Int)
    (exp64 signMask bLo bHi sLo sHi : BitVec 64)
    (hExpLo : -111 ≤ expB) (hExpHi : expB ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hB : bHi.toNat * 2 ^ 64 + bLo.toNat = sigB8)
    (hBLo : 2 ^ 115 ≤ sigB8) (hBHi : sigB8 < 2 ^ 116)
    (hS : sHi.toNat * 2 ^ 64 + sLo.toNat = sHw)
    (hSHi : sHw < 2 ^ 116)
    (hRes : F128ResultEq (f128Add a b)
      (if 2 ^ 116 ≤ sigB8 + sHw then
        hwPackF128 sOut (((sigB8 + sHw) / 2) ||| (sHw % 2)) (expB + 1)
       else hwPackF128 sOut (sigB8 + sHw) expB)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 8
        [.int .w64 exp64, .int .w64 signMask, .int .w64 bLo, .int .w64 bHi,
         .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  have hSumLt117 : sigB8 + sHw < 2 ^ 117 := by
    have : (2 : Nat) ^ 117 = 2 ^ 116 + 2 ^ 116 := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hNoOvf : (bHi.toNat * 2 ^ 64 + bLo.toNat) + (sHi.toNat * 2 ^ 64 + sLo.toNat) < 2 ^ 128 := by
    rw [hB, hS]; exact Nat.lt_trans hSumLt117 (by decide)
  have hSumPair := add128_pair_toNat bHi bLo sHi sLo hNoOvf
  rw [hB, hS] at hSumPair
  have hSumHiLt53 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 53 := by
    have h117 : (2 : Nat) ^ 117 = 2 ^ 53 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h1 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 < 2 ^ 53 * 2 ^ 64 := by
      rw [← h117]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ (sLo + bLo).toNat) (hSumPair.symm ▸ hSumLt117)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hBit52Iff := bv64_bit52_zero_iff (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)) hSumHiLt53
  have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
  prog_steps_block
  prog_branch
  · case isTrue hCond =>
    have hLt52 : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 52 :=
      hBit52Iff.mp hCond
    have hLt116 : sigB8 + sHw < 2 ^ 116 := by
      have hmul : ((evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat + 1) * 2 ^ 64 ≤ 2 ^ 52 * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hLt52
      rw [Nat.add_mul, Nat.one_mul, ← h116] at hmul
      have := (sLo + bLo).isLt; omega
    have hNotGe : ¬ (2 ^ 116 ≤ sigB8 + sHw) := by omega
    simp only [hNotGe, ↓reduceIte] at hRes
    exact wpBlk_b26 onExit pl ab a b sOut (sigB8 + sHw) expB exp64 signMask _ _
      hExpLo (by omega) hExpVal hSign hSumPair (by omega) hLt116 hRes
  · case isFalse hCond =>
    prog_steps_block
    have hGe52 : 2 ^ 52 ≤ (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat := by
      by_cases h : (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat < 2 ^ 52
      · exact absurd (hBit52Iff.mpr h) hCond
      · omega
    have hGe116 : 2 ^ 116 ≤ sigB8 + sHw := by
      have hmul : 2 ^ 52 * 2 ^ 64 ≤ (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)).toNat * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hGe52
      rw [← h116] at hmul; omega
    simp only [hGe116, ↓reduceIte] at hRes
    have hSMod : sLo.toNat % 2 = sHw % 2 := by
      rw [← hS, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
        ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    have ⟨hResPair, hResLo, hResHi⟩ := b8_carry_pure
      (evalAdc .w64 sHi bHi (evalOvfPred OvfPred.addU .w64 sLo bLo)) (sLo + bLo) sLo (sigB8 + sHw) sHw
      hSumPair hSMod hGe116 hSumLt117
    have hExpInc : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 + 1#32)).extractLsb' 0 32 =
        BitVec.ofInt 32 (expB + 1) := by
      have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 expB := hExpVal
      rw [bv32_zext64_trunc, hTrunc, show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
    exact wpBlk_b26 onExit pl ab a b sOut (((sigB8 + sHw) / 2) ||| (sHw % 2)) (expB + 1)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 + 1#32)) signMask _ _
      (by omega) (by omega) hExpInc hSign hResPair hResLo hResHi hRes

private theorem b25_norm_pure (diffHi diffLo exp64 : BitVec 64) (diff : Nat) (expB : Int)
    (hDiffPair : diffHi.toNat * 2 ^ 64 + diffLo.toNat = diff)
    (hDiffPos : 0 < diff) (hDiffLt115 : diff < 2 ^ 115)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB) :
    let sh := 115 - Nat.log2 diff
    let sh32 : BitVec 32 :=
      (if (diffHi != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz diffHi))
       else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz diffLo)) + 64#32) - 12#32
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 sh32
    let outHi : BitVec 64 :=
      if (sh64 &&& 64#64 != 0#64) = true then diffLo <<< (sh64.toNat % 64)
      else diffHi <<< (sh64.toNat % 64) ||| diffLo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)
    let outLo : BitVec 64 :=
      if (sh64 &&& 64#64 != 0#64) = true then 0#64 else diffLo <<< (sh64.toNat % 64)
    (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - sh32)).extractLsb' 0 32 = BitVec.ofInt 32 (expB - Int.ofNat sh) ∧
    outHi.toNat * 2 ^ 64 + outLo.toNat = diff * 2 ^ sh ∧
    2 ^ 115 ≤ diff * 2 ^ sh ∧ diff * 2 ^ sh < 2 ^ 116 := by
  intro sh sh32 sh64 outHi outLo
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  have hLogLt115 : Nat.log2 diff < 115 := (Nat.log2_lt hDiffNe).mpr hDiffLt115
  have hSh1 : 1 ≤ sh := by dsimp only [sh]; omega
  have hSh115 : sh ≤ 115 := by dsimp only [sh]; omega
  have hClz := clz128_eq_sub_log2 diffHi diffLo (by rw [hDiffPair]; exact hDiffNe)
  rw [hDiffPair] at hClz
  have hClzHiLe : bvClz diffHi ≤ 64 := by
    by_cases h0 : diffHi = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 diffHi (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hClzLoLe : bvClz diffLo ≤ 64 := by
    by_cases h0 : diffLo = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 diffLo (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hSh64Eq : sh64 = BitVec.ofNat 64 sh := by
    dsimp only [sh64, sh32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
    by_cases hhi0 : diffHi = 0#64
    · simp only [hhi0, ne_eq, not_true_eq_false, ↓reduceIte] at hClz
      simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz diffLo % 2 ^ 64 % 2 ^ 32 = bvClz diffLo := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
    · simp only [hhi0, ne_eq, not_false_eq_true, ↓reduceIte] at hClz
      have hbne : (diffHi != 0#64) = true := bne_iff_ne.mpr hhi0
      simp only [hbne, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz diffHi % 2 ^ 64 % 2 ^ 32 = bvClz diffHi := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
  have hSh32Eq : sh32 = BitVec.ofNat 32 sh := by
    have := congrArg (BitVec.extractLsb' 0 32) hSh64Eq
    rw [bv32_zext64_trunc] at this
    rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hi, show i < 64 by omega]
  have hExpSub : (BitVec.zeroExtend 64 (BitVec.truncate 32 exp64 - sh32)).extractLsb' 0 32 =
      BitVec.ofInt 32 (expB - Int.ofNat sh) := by
    have hTrunc : BitVec.truncate 32 exp64 = BitVec.ofInt 32 expB := hExpVal
    rw [bv32_zext64_trunc, hTrunc, hSh32Eq,
      show BitVec.ofNat 32 sh = BitVec.ofInt 32 (Int.ofNat sh) from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hResLo : 2 ^ 115 ≤ diff * 2 ^ sh := by
    have hge := Nat.log2_self_le hDiffNe
    have h1 : 2 ^ Nat.log2 diff * 2 ^ sh ≤ diff * 2 ^ sh := Nat.mul_le_mul_right _ hge
    rw [← Nat.pow_add, show Nat.log2 diff + sh = 115 by dsimp only [sh]; omega] at h1
    exact h1
  have hResHi : diff * 2 ^ sh < 2 ^ 116 := by
    have hlt := Nat.lt_log2_self (n := diff)
    have h1 : diff * 2 ^ sh < 2 ^ (Nat.log2 diff + 1) * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh)
    rw [← Nat.pow_add, show Nat.log2 diff + 1 + sh = 116 by dsimp only [sh]; omega] at h1
    exact h1
  have hShl := shl128_pair diffHi diffLo sh hSh1 (by omega)
  dsimp only at hShl
  rw [hDiffPair, Nat.mod_eq_of_lt (Nat.lt_trans hResHi (by decide : 2 ^ 116 < 2 ^ 128))] at hShl
  have hNotSh : (BitVec.zeroExtend 64 (~~~(BitVec.ofNat 32 sh))).toNat % 64 = 63 - sh % 64 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
    have hlt64 : 2 ^ 32 - 1 - sh < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  have hShMod : (BitVec.ofNat 64 sh).toNat % 64 = sh % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hBit6 := bv64_bit6_ne_zero sh (by omega)
  refine ⟨hExpSub, ?_, hResLo, hResHi⟩
  dsimp only [outHi, outLo]
  rw [hSh64Eq, hSh32Eq, hBit6, hShMod, hNotSh]
  by_cases h64 : 64 ≤ sh <;> simp [h64] at hShl ⊢ <;> exact hShl

private theorem wpBlk_b18 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (sOut : Bool) (sigB8 sHw : Nat) (expB : Int)
    (exp64 signMask bLo bHi sLo sHi : BitVec 64)
    (hExpLo : -111 ≤ expB) (hExpHi : expB ≤ 32766)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 expB)
    (hSign : signMask = if sOut then 0x8000000000000000#64 else 0#64)
    (hB : bHi.toNat * 2 ^ 64 + bLo.toNat = sigB8)
    (hBLo : 2 ^ 115 ≤ sigB8) (hBHi : sigB8 < 2 ^ 116)
    (hS : sHi.toNat * 2 ^ 64 + sLo.toNat = sHw)
    (hSLe : sHw ≤ sigB8)
    (hResEq : sigB8 = sHw → F128ResultEq (f128Add a b) 0#128)
    (hResLt : sHw < sigB8 →
      let diff := sigB8 - sHw
      let sh := 115 - Nat.log2 diff
      (-111 ≤ expB - Int.ofNat sh) ∧
        F128ResultEq (f128Add a b) (hwPackF128 sOut (diff * 2 ^ sh) (expB - Int.ofNat sh))) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 18
        [.int .w64 exp64, .int .w64 signMask, .int .w64 bLo, .int .w64 bHi,
         .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  have hLePair : sHi.toNat * 2 ^ 64 + sLo.toNat ≤ bHi.toNat * 2 ^ 64 + bLo.toNat := by
    rw [hB, hS]; exact hSLe
  have hDiffPair := sub128_pair_toNat bHi bLo sHi sLo hLePair
  rw [hB, hS] at hDiffPair
  prog_steps_block
  by_cases hEq : sigB8 = sHw
  · have hHiEq : bHi = sHi := by
      apply BitVec.eq_of_toNat_eq; have := bLo.isLt; have := sLo.isLt; omega
    have hLoEq : bLo = sLo := by
      apply BitVec.eq_of_toNat_eq; have : bHi.toNat = sHi.toNat := congrArg BitVec.toNat hHiEq; omega
    simp only [hHiEq, hLoEq, beq_self_eq_true, ↓reduceIte]
    unfold addf128AfterB0Res addf128RoRes
    prog_steps_block
    rw [BitVec.or_self]
    refine addf128_finish_post_of_reclaim onExit pl ab a b 0#128 _ ?_ (hResEq hEq)
    exact addf128AfterB0Res_reclaim pl ab a b
  · have hLt : sHw < sigB8 := by omega
    have hNotBoth : (if (bHi == sHi) = true then (bLo == sLo) else false) = false := by
      by_cases hhi : bHi = sHi
      · have hlo : bLo ≠ sLo := fun h => hEq (by rw [← hB, ← hS, hhi, h])
        simp [hhi, hlo]
      · simp [hhi]
    have hBr : ((if (bHi == sHi) = true then (bLo == sLo) else false) = true) ↔ False := by
      rw [hNotBoth]; decide
    simp only [hBr, ↓reduceIte]
    have ⟨hExpShLo, hResDiff⟩ := hResLt hLt
    let diff := sigB8 - sHw
    have hDiffPos : 0 < diff := by dsimp only [diff]; omega
    have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
    have hDiffLt116 : diff < 2 ^ 116 := by dsimp only [diff]; omega
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hDiffHiLt52 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat < 2 ^ 52 := by
      have h1 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 < 2 ^ 52 * 2 ^ 64 := by
        rw [← h116]; dsimp only [diff] at hDiffLt116; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hTop13 := bv64_top13_ne_zero_iff (evalSbb .w64 bHi sHi (bLo.ult sLo)) hDiffHiLt52
    prog_steps_block
    prog_branch
    · case isTrue hBit =>
      have hGe51 : 2 ^ 51 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat := hTop13.mp hBit
      have hGe115 : 2 ^ 115 ≤ diff := by
        have hmul : 2 ^ 51 * 2 ^ 64 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hGe51
        rw [← h115] at hmul; dsimp only [diff]; omega
      have hSh0 : 115 - Nat.log2 diff = 0 := by
        have hlog : 115 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr hGe115
        omega
      change F128ResultEq (f128Add a b)
        (hwPackF128 sOut (diff * 2 ^ (115 - Nat.log2 diff)) (expB - Int.ofNat (115 - Nat.log2 diff))) at hResDiff
      rw [hSh0, Nat.pow_zero, Nat.mul_one, show Int.ofNat 0 = 0 from rfl, Int.sub_zero] at hResDiff
      exact wpBlk_b26 onExit pl ab a b sOut diff expB exp64 signMask _ _
        hExpLo (by omega) hExpVal hSign hDiffPair hGe115 hDiffLt116 hResDiff
    · case isFalse hBit =>
      have hLt51 : (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat < 2 ^ 51 := by
        by_cases h : 2 ^ 51 ≤ (evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat
        · exact absurd (hTop13.mpr h) hBit
        · omega
      have hLt115 : diff < 2 ^ 115 := by
        have hmul : ((evalSbb .w64 bHi sHi (bLo.ult sLo)).toNat + 1) * 2 ^ 64 ≤ 2 ^ 51 * 2 ^ 64 :=
          Nat.mul_le_mul_right _ hLt51
        rw [Nat.add_mul, Nat.one_mul, ← h115] at hmul
        have := (bLo - sLo).isLt; dsimp only [diff]; omega
      prog_enter
      prog_pure_n 16
      prog_pure_n 15
      prog_steps 1
      have ⟨hExpSub, hShlPair, hResLo, hResHi⟩ := b25_norm_pure
        (evalSbb .w64 bHi sHi (bLo.ult sLo)) (bLo - sLo) exp64 diff expB hDiffPair hDiffPos hLt115 hExpVal
      exact wpBlk_b28 onExit pl ab a b sOut (diff * 2 ^ (115 - Nat.log2 diff))
        (expB - Int.ofNat (115 - Nat.log2 diff)) _ signMask _ _
        hExpShLo (by rw [Int.ofNat_eq_natCast]; omega) hExpSub hSign hShlPair hResLo hResHi hResDiff

private theorem sig116_hi_lo_of_norm (sigHi sigLo : BitVec 64) (sig : Nat)
    (hSig : sigHi.toNat * 2 ^ 64 + sigLo.toNat = sig)
    (hLo : 2 ^ 112 ≤ sig) (hHi : sig < 2 ^ 113) :
    let hiShl3 := sigLo >>> 61 ||| sigHi <<< 3
    let hi116 := hiShl3 ||| 0x8000000000000#64
    let lo116 := sigLo <<< 3
    hi116.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by
  intro hiShl3 hi116 lo116
  have hShl3 := shl128_pair sigHi sigLo 3 (by decide) (by decide)
  dsimp only at hShl3
  simp only [show ¬ (64 ≤ 3) by decide, ↓reduceIte, show 3 % 64 = 3 from rfl,
    show 63 - 3 = 60 from rfl, hSig] at hShl3
  have hLt128 : sig * 2 ^ 3 < 2 ^ 128 := by
    have : (2 : Nat) ^ 113 * 2 ^ 3 < 2 ^ 128 := by decide
    omega
  rw [Nat.mod_eq_of_lt hLt128] at hShl3
  have hHiShlEq : hiShl3 = sigHi <<< 3 ||| (sigLo >>> 1) >>> 60 := by
    dsimp only [hiShl3]; rw [BitVec.or_comm]
    apply congrArg (sigHi <<< 3 ||| ·)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight]
    have h1 : 1 + (60 + i) = 61 + i := by omega
    rw [h1]
  have hBit51 : hiShl3.getLsbD 51 = true := by
    have h115 : (2 : Nat) ^ 115 = 2 ^ 51 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h116 : (2 : Nat) ^ 116 = 2 ^ 52 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hPair : hiShl3.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by rw [hHiShlEq]; exact hShl3
    have hGe115 : 2 ^ 115 ≤ sig * 8 := by
      rw [show (2 : Nat) ^ 115 = 2 ^ 112 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]; omega
    have hLt116 : sig * 8 < 2 ^ 116 := by
      rw [show (2 : Nat) ^ 116 = 2 ^ 113 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]; omega
    have hGe51 : 2 ^ 51 ≤ hiShl3.toNat := by
      have := lo116.isLt
      have h1 : hiShl3.toNat * 2 ^ 64 + 2 ^ 64 > 2 ^ 51 * 2 ^ 64 := by rw [← h115]; omega
      by_cases h : hiShl3.toNat < 2 ^ 51
      · have hmul : (hiShl3.toNat + 1) * 2 ^ 64 ≤ 2 ^ 51 * 2 ^ 64 := Nat.mul_le_mul_right _ h
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · omega
    have hLt52 : hiShl3.toNat < 2 ^ 52 := by
      have h1 : hiShl3.toNat * 2 ^ 64 < 2 ^ 52 * 2 ^ 64 := by rw [← h116]; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have h52 : (2 : Nat) ^ 52 = 2 ^ 51 + 2 ^ 51 := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : hiShl3.toNat / 2 ^ 51 = 1 := by omega
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  have hOrEq : hi116 = hiShl3 := by
    dsimp only [hi116]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_or]
    by_cases hi51 : i = 51
    · subst hi51; rw [hBit51]; simp
    · have hm : (0x8000000000000#64 : BitVec 64).getLsbD i = false := by
        have h1 : (0x8000000000000#64 : BitVec 64) = 1#64 <<< 51 := by decide
        rw [h1, BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < 51
        · simp [hlt]
        · simp [hlt, hi, show i - 51 ≠ 0 by omega]
      rw [hm, Bool.or_false]
  rw [hOrEq, hHiShlEq]; exact hShl3

private theorem sig116_hi_lo_of_mant (mantHi sigLo : BitVec 64) (sig : Nat)
    (hMant : mantHi.toNat < 2 ^ 48)
    (hSig : (2 ^ 48 + mantHi.toNat) * 2 ^ 64 + sigLo.toNat = sig) :
    let hiShl3 := sigLo >>> 61 ||| mantHi <<< 3
    let hi116 := hiShl3 ||| 0x8000000000000#64
    let lo116 := sigLo <<< 3
    hi116.toNat * 2 ^ 64 + lo116.toNat = sig * 8 := by
  intro hiShl3 hi116 lo116
  let fullHi : BitVec 64 := mantHi ||| 0x1000000000000#64
  have hFullNat : fullHi.toNat = 2 ^ 48 + mantHi.toNat := by
    dsimp only [fullHi]
    rw [BitVec.toNat_or, show (0x1000000000000#64 : BitVec 64).toNat = 1 * 2 ^ 48 by decide,
      Nat.or_comm, nat_or_shiftLeft_eq_add hMant, Nat.one_mul]
  have hFullSig : fullHi.toNat * 2 ^ 64 + sigLo.toNat = sig := by rw [hFullNat]; exact hSig
  have hLo : 2 ^ 112 ≤ sig := by
    have h112 : (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
    rw [← hSig, Nat.add_mul, ← h112]; omega
  have hHi : sig < 2 ^ 113 := by
    have h113 : (2 : Nat) ^ 113 = 2 ^ 49 * 2 ^ 64 := by rw [← Nat.pow_add]
    have h49 : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by rw [Nat.pow_succ, Nat.mul_two]
    have hmul : (2 ^ 48 + mantHi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← h113] at hmul
    have := sigLo.isLt; omega
  have hNorm := sig116_hi_lo_of_norm fullHi sigLo sig hFullSig hLo hHi
  have hEqHi : hi116 = (sigLo >>> 61 ||| fullHi <<< 3) ||| 0x8000000000000#64 := by
    dsimp only [hi116, hiShl3, fullHi]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi51 : i = 51
    · subst hi51
      simp
    · by_cases hlt3 : i < 3
      · simp [hlt3]
      · have hm1 : (0x1000000000000#64 : BitVec 64).getLsbD (i - 3) = false := by
          have h1 : (0x1000000000000#64 : BitVec 64) = 1#64 <<< 48 := by decide
          rw [h1, BitVec.getLsbD_shiftLeft]
          by_cases h48 : i - 3 < 48
          · simp [h48]
          · simp [h48, show i - 3 < 64 by omega, show i - 3 - 48 ≠ 0 by omega]
        simp [hlt3, hm1]
  rw [hEqHi]; exact hNorm

private theorem expB_sub_sh_ge_neg111 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hLtHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (qS ||| (if remS ≠ 0 then 1 else 0)) < (normF128 big).1 * 8) :
    let align := ((normF128 big).2 - (normF128 small).2).toNat
    let qS := ((normF128 small).1 * 8) / 2 ^ align
    let remS := ((normF128 small).1 * 8) % 2 ^ align
    let diff := (normF128 big).1 * 8 - (qS ||| (if remS ≠ 0 then 1 else 0))
    (-111 ≤ (normF128 big).2 - Int.ofNat (115 - Nat.log2 diff)) := by
  dsimp only at hLtHw ⊢
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, _, hDvdS, hDvdB, _, _, _⟩
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let diff := sigB * 8 - sHw
  change -111 ≤ expB - Int.ofNat (115 - diff.log2)
  have hDiffPos : 0 < diff := by change sHw < sigB * 8 at hLtHw; dsimp only [diff]; omega
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  by_cases hRem0 : remS = 0
  · have hsHwQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    by_cases hGe4 : 4 ≤ expB
    · rw [Int.ofNat_eq_natCast]; omega
    · have hDvdB8 : 2 ^ (4 - expB).toNat ∣ sigB * 8 := by
        by_cases hb0 : (f128Exp big).toNat = 0
        · have ⟨hExpBLe0, _, hDvdB0⟩ := hB0 hb0
          have h1 : (4 - expB).toNat = (1 - expB).toNat + 3 := by omega
          rw [h1, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.mul_dvd_mul_right hDvdB0 8
        · have hExpBGe1 : 1 ≤ expB := by have := (hBne hb0).1; omega
          refine Nat.dvd_trans (Nat.pow_dvd_pow 2 (show (4 - expB).toNat ≤ 3 by omega)) ?_
          exact Nat.dvd_mul_left 8 sigB
      have hDvdS8 : 2 ^ ((4 - expB).toNat + align) ∣ sigS * 8 := by
        by_cases hS0' : (f128Exp small).toNat = 0
        · have ⟨hExpSLe0, _, hDvdS0⟩ := hS0 hS0'
          have h1 : (4 - expB).toNat + align = (1 - expS).toNat + 3 := by dsimp only [align]; omega
          rw [h1, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
          exact Nat.mul_dvd_mul_right hDvdS0 8
        · have hExpSGe1 : 1 ≤ expS := by have := (hSne hS0').1; omega
          have h1 : (4 - expB).toNat + align ≤ 3 := by dsimp only [align]; omega
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) (Nat.dvd_mul_left 8 sigS)
      have hDvdQ : 2 ^ (4 - expB).toNat ∣ qS := by
        rcases hDvdS8 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        dsimp only [qS]
        rw [hk, Nat.pow_add, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos align)]
      have hDvdDiff : 2 ^ (4 - expB).toNat ∣ diff := by
        dsimp only [diff]; rw [hsHwQ]; exact Nat.dvd_sub hDvdB8 hDvdQ
      have hGePow : 2 ^ (4 - expB).toNat ≤ diff := Nat.le_of_dvd hDiffPos hDvdDiff
      have hLogGe : (4 - expB).toNat ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr hGePow
      rw [Int.ofNat_eq_natCast]; omega
  · -- remS ≠ 0: shiftS + 4 ≤ align, so expB ≥ 2 and diff > 2^114 so sh ≤ 1
    have hAlignGe4 : shiftS + 4 ≤ align := by
      apply Classical.byContradiction; intro hlt
      have hLe : align ≤ shiftS + 3 := by omega
      have hDvd8 : 2 ^ (shiftS + 3) ∣ sigS * 8 := by
        rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
        exact Nat.mul_dvd_mul_right hDvdS 8
      exact hRem0 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hLe) hDvd8))
    have hExpBGe2 : 2 ≤ expB := by
      by_cases hS0' : (f128Exp small).toNat = 0
      · have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
        have := (hS0 hS0').1; dsimp only [align] at hAlignGe4; omega
      · have := (hSne hS0').1; dsimp only [align] at hAlignGe4; omega
    have hPow16 : 16 ≤ 2 ^ align := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hqSLt112 : qS < 2 ^ 112 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : 2 ^ 116 ≤ 2 ^ 112 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 112 * 16 from by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]]
        exact Nat.mul_le_mul_left _ hPow16
      omega
    have hOrProps := nat_or_bit0_props qS true
    have hsHwLt112 : sHw < 2 ^ 112 := by
      have hEven : (2 : Nat) ^ 112 % 2 = 0 := by rw [Nat.pow_succ 2 111, Nat.mul_mod_left]
      dsimp only [sHw]; simp only [ne_eq, hRem0, not_false_eq_true, ↓reduceIte]
      have hp := hOrProps.2.2.2.2 rfl; simp only [↓reduceIte] at hp
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqSLt112
    have hDiffGt114 : 2 ^ 114 < diff := by
      have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
      have h114 : (2 : Nat) ^ 114 = 4 * 2 ^ 112 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      have hpos := Nat.two_pow_pos 112
      dsimp only [diff]; omega
    have hLogGe : 114 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr (Nat.le_of_lt hDiffGt114)
    rw [Int.ofNat_eq_natCast]; omega

private theorem bv64_sign_mask_eq (hi : BitVec 64) :
    hi &&& 0x8000000000000000#64 = if hi.msb then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_and]
  by_cases h63 : i = 63
  · subst h63
    have h1 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
    have h2 : hi.getLsbD 63 = hi.msb := by simp [BitVec.msb_eq_getLsbD_last]
    rw [h1, h2, Bool.and_true]
    cases hi.msb <;> decide
  · have h1 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
      rw [this, BitVec.getLsbD_shiftLeft]
      simp [show i < 63 by omega]
    rw [h1, Bool.and_false]
    cases hi.msb
    · simp
    · simp only [↓reduceIte]; exact h1.symm

private theorem bv64_sign_ne_zero_iff (x : BitVec 64) :
    (x &&& 0x8000000000000000#64 != 0#64) = true ↔ x.msb = true := by
  rw [bv64_sign_mask_eq x]
  cases x.msb <;> decide

private theorem bv64_sign_eq_zero_iff (x : BitVec 64) :
    (x &&& 0x8000000000000000#64 == 0#64) = true ↔ x.msb = false := by
  rw [bv64_sign_mask_eq x]
  cases x.msb <;> decide

private theorem wpBlk_b7 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (exp64 bigHi signXor bigSigLo bigHiShl3 sLo sHi : BitVec 64)
    (hExpVal : exp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : signXor.msb = (big.msb != small.msb))
    (hBig116 : (bigHiShl3 ||| 0x8000000000000#64).toNat * 2 ^ 64 + (bigSigLo <<< 3).toNat = (normF128 big).1 * 8)
    (hSHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      sHi.toNat * 2 ^ 64 + sLo.toNat = (qS ||| (if remS ≠ 0 then 1 else 0))) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 7
        [.int .w64 exp64, .int .w64 bigHi, .int .w64 signXor, .int .w64 bigSigLo,
         .int .w64 bigHiShl3, .int .w64 (ab 0 + 128#64), .int .w64 sLo, .int .w64 sHi] := by
  dsimp only at hSHw
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, hSigSHi, _, _, _, _⟩
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hB115 : 2 ^ 115 ≤ (normF128 big).1 * 8 := by rw [h2115]; omega
  have hB116 : (normF128 big).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
  have hSignMask : bigHi &&& 0x8000000000000000#64 = if big.msb then 0x8000000000000000#64 else 0#64 := by
    rw [bv64_sign_mask_eq, hBigMsb]
  let align := ((normF128 big).2 - (normF128 small).2).toNat
  let qS := ((normF128 small).1 * 8) / 2 ^ align
  let remS := ((normF128 small).1 * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  have hsHwLt116 : sHw < 2 ^ 116 := by
    have hqLt : qS < 2 ^ 116 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [h2116]; omega)
    have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
    have hOr := nat_or_bit0_props qS true
    dsimp only [sHw]
    by_cases hr : remS ≠ 0
    · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
      have hp := hOr.2.2.2.2 rfl; simp only [↓reduceIte] at hp
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqLt
    · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
  prog_steps_block
  prog_branch
  · case isTrue hCond =>
    -- Opposite sign -> b18
    have hOpp : big.msb ≠ small.msb := by
      have h1 := (bv64_sign_ne_zero_iff signXor).mp hCond
      rw [hXorMsb] at h1
      cases hm1 : big.msb <;> cases hm2 : small.msb <;> simp_all
    have hsHwLeB : sHw ≤ (normF128 big).1 * 8 := by
      rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with ⟨_, _, _, hSigLe, _, _, _, _, _⟩
      by_cases ha0 : align = 0
      · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
        have h1 : (normF128 small).1 ≤ (normF128 big).1 := by
          change (normF128 small).1 ≤ (normF128 big).1 * 2 ^ align at hSigLe
          rw [hPow1, Nat.mul_one] at hSigLe; exact hSigLe
        have hqEq : qS = (normF128 small).1 * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
        have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
        dsimp only [sHw]; rw [hqEq, hrEq]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]; omega
      · have h2 : 2 ≤ 2 ^ align := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega); simpa using this
        have hqLt : qS < 2 ^ 115 := by
          refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
          have h1 : (normF128 small).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
          have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
            rw [Nat.pow_succ 2 115]; exact Nat.mul_le_mul_left _ h2
          omega
        have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
        have hOr := nat_or_bit0_props qS true
        have hsLt : sHw < 2 ^ 115 := by
          dsimp only [sHw]
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
            have hp := hOr.2.2.2.2 rfl; simp only [↓reduceIte] at hp
            by_cases he : qS % 2 = 0
            · rw [hp.1 he]; omega
            · rw [hp.2 (by omega)]; exact hqLt
          · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
        omega
    refine wpBlk_b18 onExit pl ab a b big.msb ((normF128 big).1 * 8) sHw (normF128 big).2
      exp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3) (bigHiShl3 ||| 0x8000000000000#64) sLo sHi
      hExpBLo hExpBHi hExpVal hSignMask hBig116 hB115 hB116 hSHw hsHwLeB ?_ ?_
    · intro hEq
      have hCancel := f128Add_cancel_eq_posZero big small hbZ hbI hbN hsZ hsI hsN hle hOpp hAlignLe hEq
      exact f128ResultEq_of_eq (by rw [hAddEq, hCancel])
    · intro hLt
      refine ⟨expB_sub_sh_ge_neg111 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe hLt, ?_⟩
      have hEq := hwPackF128_align_le_127_opp big small hbZ hbI hbN hsZ hsI hsN hle hOpp hAlignLe (Nat.ne_of_gt hLt)
      exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
  · case isFalse hCond =>
    -- Same sign -> b8
    have hSame : big.msb = small.msb := by
      have hF : (signXor &&& 0x8000000000000000#64 != 0#64) = false := by
        cases h : (signXor &&& 0x8000000000000000#64 != 0#64)
        · rfl
        · exact absurd h hCond
      have hMsbF : signXor.msb = false := by
        cases h : signXor.msb
        · rfl
        · have := (bv64_sign_ne_zero_iff signXor).mpr h; rw [this] at hF; cases hF
      rw [hXorMsb] at hMsbF
      cases hm1 : big.msb <;> cases hm2 : small.msb <;> simp_all
    have hEq := hwPackF128_align_le_127_same big small hbZ hbI hbN hsZ hsI hsN hle hSame hAlignLe
    refine wpBlk_b8 onExit pl ab a b big.msb ((normF128 big).1 * 8) sHw (normF128 big).2
      exp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3) (bigHiShl3 ||| 0x8000000000000#64) sLo sHi
      hExpBLo hExpBHi hExpVal hSignMask hBig116 hB115 hB116 hSHw hsHwLt116 ?_
    refine f128ResultEq_of_eq ?_
    rw [hAddEq, ← hEq]
    change (if (normF128 big).1 * 8 + sHw < 2 ^ 116 then
        hwPackF128 big.msb ((normF128 big).1 * 8 + sHw) (normF128 big).2
      else hwPackF128 big.msb (((normF128 big).1 * 8 + sHw) / 2 ||| ((normF128 big).1 * 8 + sHw) % 2) ((normF128 big).2 + 1)) =
      if 2 ^ 116 ≤ (normF128 big).1 * 8 + sHw then
        hwPackF128 big.msb (((normF128 big).1 * 8 + sHw) / 2 ||| sHw % 2) ((normF128 big).2 + 1)
      else hwPackF128 big.msb ((normF128 big).1 * 8 + sHw) (normF128 big).2
    by_cases hc : 2 ^ 116 ≤ (normF128 big).1 * 8 + sHw
    · have hNotLt : ¬ ((normF128 big).1 * 8 + sHw < 2 ^ 116) := by omega
      have hMod2 : ((normF128 big).1 * 8 + sHw) % 2 = sHw % 2 := by omega
      simp only [hc, hNotLt, ↓reduceIte, hMod2]
    · have hLt : (normF128 big).1 * 8 + sHw < 2 ^ 116 := by omega
      simp only [hc, hLt, ↓reduceIte]

private theorem b6_sticky_shr_pure (sHi116 sLo116 : BitVec 64) (align32 : BitVec 32)
    (sigS8 align : Nat)
    (hPair : sHi116.toNat * 2 ^ 64 + sLo116.toNat = sigS8)
    (hAlign1 : 1 ≤ align) (hAlign127 : align ≤ 127)
    (hAlign32 : align32 = BitVec.ofNat 32 align) :
    let align64 : BitVec 64 := BitVec.zeroExtend 64 align32
    let neg32 : BitVec 32 := (0#32 - align32) &&& 127#32
    let neg64 : BitVec 64 := BitVec.zeroExtend 64 neg32
    let qHi : BitVec 64 := if (align64 &&& 64#64 != 0#64) = true then 0#64 else sHi116 >>> (align64.toNat % 64)
    let qLo : BitVec 64 :=
      if (align64 &&& 64#64 != 0#64) = true then sHi116 >>> (align64.toNat % 64)
      else sHi116 <<< 1 <<< ((BitVec.zeroExtend 64 (~~~align32)).toNat % 64) ||| sLo116 >>> (align64.toNat % 64)
    let stLo : BitVec 64 := if (neg64 &&& 64#64 != 0#64) = true then 0#64 else sLo116 <<< (neg64.toNat % 64)
    let stHi : BitVec 64 :=
      if (neg64 &&& 64#64 != 0#64) = true then sLo116 <<< (neg64.toNat % 64)
      else sHi116 <<< (neg64.toNat % 64) ||| sLo116 >>> 1 >>> ((BitVec.zeroExtend 64 (align32 - 1#32)).toNat % 64)
    let sticky : BitVec 64 := BitVec.zeroExtend 64 (if ((stLo ||| stHi) == 0#64) = true then 0#32 else 1#32)
    qHi.toNat * 2 ^ 64 + (qLo ||| sticky).toNat =
      (sigS8 / 2 ^ align) ||| (if sigS8 % 2 ^ align ≠ 0 then 1 else 0) := by
  intro align64 neg32 neg64 qHi qLo stLo stHi sticky
  have hAl64 : align64 = BitVec.ofNat 64 align := by
    dsimp only [align64]; rw [hAlign32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), Nat.mod_eq_of_lt (by omega : align < 2 ^ 64)]
  have hAlMod : align64.toNat % 64 = align % 64 := by
    rw [hAl64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : align < 2 ^ 64)]
  have hAlBit6 : (align64 &&& 64#64 != 0#64) = decide (64 ≤ align) := by
    rw [hAl64]; exact bv64_bit6_ne_zero align (by omega)
  have hNotAl : (BitVec.zeroExtend 64 (~~~align32)).toNat % 64 = 63 - align % 64 := by
    rw [hAlign32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - align < 2 ^ 64)]; omega
  have hNeg64 : neg64 = BitVec.ofNat 64 (128 - align) := by
    dsimp only [neg64, neg32]; rw [hAlign32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (127 : Nat) % 2 ^ 32 = 2 ^ 7 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), show (0 : Nat) % 2 ^ 32 = 0 from rfl, Nat.add_zero]
    have h1 : (2 ^ 32 - align) % 2 ^ 32 = 2 ^ 32 - align := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 ^ 32 - align) % 2 ^ 7 = 128 - align := by
      have : (2 : Nat) ^ 32 - align = (2 ^ 25 - 1) * 2 ^ 7 + (128 - align) := by omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, Nat.mod_eq_of_lt (by omega : 128 - align < 2 ^ 64)]
  have hNegMod : neg64.toNat % 64 = (128 - align) % 64 := by
    rw [hNeg64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 128 - align < 2 ^ 64)]
  have hNegBit6 : (neg64 &&& 64#64 != 0#64) = decide (64 ≤ 128 - align) := by
    rw [hNeg64]; exact bv64_bit6_ne_zero (128 - align) (by omega)
  have hAlSub1 : (BitVec.zeroExtend 64 (align32 - 1#32)).toNat % 64 = (align - 1) % 64 := by
    rw [hAlign32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : align < 2 ^ 32), show (1 : Nat) % 2 ^ 32 = 1 by decide]
    have h1 : (2 ^ 32 - 1 + align) % 2 ^ 32 = align - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : align - 1 < 2 ^ 64)]
  have hShr := shr128_pair sHi116 sLo116 align hAlign1 (by omega)
  dsimp only at hShr; rw [hPair] at hShr
  have hQPair : qHi.toNat * 2 ^ 64 + qLo.toNat = sigS8 / 2 ^ align := by
    dsimp only [qHi, qLo]; rw [hAlBit6, hAlMod, hNotAl]
    by_cases h64 : 64 ≤ align <;> simp [h64] at hShr ⊢ <;> exact hShr
  have hStickyIff := sticky_shl_ne_zero_iff sHi116 sLo116 align hAlign1 hAlign127
  dsimp only at hStickyIff; rw [hPair] at hStickyIff
  have hStEq : (stLo ||| stHi ≠ 0#64) ↔ sigS8 % 2 ^ align ≠ 0 := by
    have h1 : stLo = if 64 ≤ 128 - align then 0#64 else sLo116 <<< ((128 - align) % 64) := by
      dsimp only [stLo]; rw [hNegBit6, hNegMod]; by_cases h : 64 ≤ 128 - align <;> simp [h]
    have h2 : stHi = if 64 ≤ 128 - align then sLo116 <<< ((128 - align) % 64)
        else sHi116 <<< ((128 - align) % 64) ||| (sLo116 >>> 1) >>> ((align - 1) % 64) := by
      dsimp only [stHi]; rw [hNegBit6, hNegMod, hAlSub1]; by_cases h : 64 ≤ 128 - align <;> simp [h]
    rw [h1, h2]; exact hStickyIff
  have hStickyNat : sticky.toNat = if sigS8 % 2 ^ align ≠ 0 then 1 else 0 := by
    dsimp only [sticky]
    by_cases hr : sigS8 % 2 ^ align ≠ 0
    · have hne : stLo ||| stHi ≠ 0#64 := hStEq.mpr hr
      have hbeq : ((stLo ||| stHi) == 0#64) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ne_eq, hr, not_false_eq_true]; decide
    · have heq : stLo ||| stHi = 0#64 := Classical.byContradiction fun h => hr (hStEq.mp h)
      have hbeq : ((stLo ||| stHi) == 0#64) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte, hr]; decide
  have hMod2 : qLo.toNat % 2 = (sigS8 / 2 ^ align) % 2 := by
    rw [← hQPair, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 from Nat.pow_succ 2 63,
      ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hOr1 := nat_or_bit0_props qLo.toNat true
  have hOr2 := nat_or_bit0_props (sigS8 / 2 ^ align) true
  rw [BitVec.toNat_or, hStickyNat]
  by_cases hr : sigS8 % 2 ^ align ≠ 0
  · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
    have hp1 := hOr1.2.2.2.2 rfl
    have hp2 := hOr2.2.2.2.2 rfl
    simp only [↓reduceIte] at hp1 hp2
    by_cases he : (sigS8 / 2 ^ align) % 2 = 0
    · rw [hp1.1 (by omega), hp2.1 he, ← Nat.add_assoc, hQPair]
    · rw [hp1.2 (by omega), hp2.2 (by omega), hQPair]
  · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hQPair

private theorem wpBlk_b4 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (bigExp64 bigHi aHi bHi bigSigLo bigSigHi smallSigLo smallExp64 smallSigHi : BitVec 64)
    (hBigExp : bigExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hSmallExp : smallExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 small).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb))
    (hBig116 : ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (bigSigLo <<< 3).toNat = (normF128 big).1 * 8)
    (hSmall116 : ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (smallSigLo <<< 3).toNat = (normF128 small).1 * 8) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 4
        [.int .w64 bigExp64, .int .w64 bigHi, .int .w64 aHi, .int .w64 bHi,
         .int .w64 bigSigLo, .int .w64 bigSigHi, .int .w64 (ab 0 + 128#64),
         .int .w64 smallSigLo, .int .w64 smallExp64, .int .w64 smallSigHi] := by
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, hExpSHi, _, _⟩
  have hMono := normF128_mono hsZ hsI hsN hbZ hbI hbN hle
  have hExpLe : (normF128 small).2 ≤ (normF128 big).2 := hMono.1
  let align : Nat := ((normF128 big).2 - (normF128 small).2).toNat
  have hAlignLt : align < 40000 := by dsimp only [align]; omega
  have hSubAlign : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = BitVec.ofNat 32 align := by
    have h1 : BitVec.truncate 32 bigExp64 = BitVec.ofInt 32 (normF128 big).2 := hBigExp
    have h2 : BitVec.truncate 32 smallExp64 = BitVec.ofInt 32 (normF128 small).2 := hSmallExp
    rw [h1, h2, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    have h3 : (normF128 big).2 + -(normF128 small).2 = (align : Int) := by dsimp only [align]; omega
    rw [h3]; rfl
  prog_steps_block
  prog_branch
  · case isTrue hEq0 =>
    have hAlign0 : align = 0 := by
      have hEqTrunc : BitVec.truncate 32 bigExp64 = BitVec.truncate 32 smallExp64 := by simpa using hEq0
      have h1 : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = 0#32 := by rw [hEqTrunc, BitVec.sub_self]
      rw [hSubAlign] at h1
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
      rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at h2; exact h2
    have hPow1 : (2 : Nat) ^ align = 1 := by rw [hAlign0]
    have hSHw : ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
        (smallSigLo <<< 3).toNat =
        ((normF128 small).1 * 8) / 2 ^ align ||| (if ((normF128 small).1 * 8) % 2 ^ align ≠ 0 then 1 else 0) := by
      rw [hPow1, Nat.div_one, Nat.mod_one]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]
      exact hSmall116
    exact wpBlk_b7 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (by dsimp only [align] at hAlign0; omega)
      bigExp64 bigHi (bHi ^^^ aHi) bigSigLo (bigSigLo >>> 61 ||| bigSigHi <<< 3)
      (smallSigLo <<< 3) ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64)
      hBigExp hBigMsb hXorMsb hBig116 hSHw
  · case isFalse hNe0 =>
    have hAlignGe1 : 1 ≤ align := by
      by_cases h0 : align = 0
      · exfalso; apply hNe0
        have hSub0 : BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64 = 0#32 := by
          rw [hSubAlign, h0]
        have hEqT : BitVec.truncate 32 bigExp64 = BitVec.truncate 32 smallExp64 := by
          have := congrArg (· + BitVec.truncate 32 smallExp64) hSub0
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at this
          exact this
        simp [hEqT]
      · omega
    prog_steps_block
    prog_branch
    · case isTrue hGt127 =>
      have hAlignGe128 : (normF128 big).2 - (normF128 small).2 ≥ 128 := by
        have h1 : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align) = true := by
          rw [← hSubAlign]; simpa using hGt127
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h1
        rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at h1
        dsimp only [align] at h1; omega
      have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have hB115 : 2 ^ 115 ≤ (normF128 big).1 * 8 := by rw [h2115]; omega
      have hB116 : (normF128 big).1 * 8 < 2 ^ 116 := by rw [h2116]; omega
      have hSignMask : bigHi &&& 0x8000000000000000#64 = if big.msb then 0x8000000000000000#64 else 0#64 := by
        rw [bv64_sign_mask_eq, hBigMsb]
      prog_steps_block
      prog_branch
      · case isTrue _ =>
        have hNoCarry : ¬ (2 ^ 116 ≤ (normF128 big).1 * 8 + 1) := by omega
        have hEq := hwPackF128_align_ge_128_same big small hbZ hbI hbN hsZ hsI hsN hAlignGe128
        refine wpBlk_b8 onExit pl ab a b big.msb ((normF128 big).1 * 8) 1 (normF128 big).2
          bigExp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3)
          ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64) 1#64 0#64
          hExpBLo hExpBHi hBigExp hSignMask hBig116 hB115 hB116 (by decide) (by decide) ?_
        simp only [hNoCarry, ↓reduceIte]
        exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
      · case isFalse _ =>
        have hEq := hwPackF128_align_ge_128_opp big small hbZ hbI hbN hsZ hsI hsN hAlignGe128
        have hDiffGe : 2 ^ 114 < (normF128 big).1 * 8 - 1 := by
          have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
          have hpos : 1 < (2 : Nat) ^ 114 := by decide
          omega
        have hLogGe114 : 114 ≤ Nat.log2 ((normF128 big).1 * 8 - 1) :=
          (Nat.le_log2 (by omega)).mpr (Nat.le_of_lt hDiffGe)
        have hLogLe115 : Nat.log2 ((normF128 big).1 * 8 - 1) ≤ 115 :=
          Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by omega))
        refine wpBlk_b18 onExit pl ab a b big.msb ((normF128 big).1 * 8) 1 (normF128 big).2
          bigExp64 (bigHi &&& 0x8000000000000000#64) (bigSigLo <<< 3)
          ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64) 1#64 0#64
          hExpBLo hExpBHi hBigExp hSignMask hBig116 hB115 hB116 (by decide) (by omega)
          (fun h => by omega) ?_
        intro _
        refine ⟨by rw [Int.ofNat_eq_natCast]; omega, ?_⟩
        by_cases h115 : Nat.log2 ((normF128 big).1 * 8 - 1) = 115
        · have hSh0 : 115 - Nat.log2 ((normF128 big).1 * 8 - 1) = 0 := by omega
          have hGt : 2 ^ 112 < (normF128 big).1 := by
            have hge := Nat.log2_self_le (n := (normF128 big).1 * 8 - 1) (by omega)
            rw [h115, h2115] at hge; omega
          have hNe : (normF128 big).1 ≠ 2 ^ 112 := by omega
          simp only [hNe, ↓reduceIte] at hEq
          rw [hSh0, Nat.pow_zero, Nat.mul_one, show Int.ofNat 0 = 0 from rfl, Int.sub_zero]
          exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
        · have h114 : Nat.log2 ((normF128 big).1 * 8 - 1) = 114 := by omega
          have hSh1 : 115 - Nat.log2 ((normF128 big).1 * 8 - 1) = 1 := by omega
          have hEq2112 : (normF128 big).1 = 2 ^ 112 := by
            have hlt := Nat.lt_log2_self (n := (normF128 big).1 * 8 - 1)
            rw [h114, show (114 : Nat) + 1 = 115 from rfl, h2115] at hlt; omega
          simp only [hEq2112, ↓reduceIte] at hEq
          rw [hSh1, Nat.pow_one, show Int.ofNat 1 = 1 from rfl, hEq2112, ← h2115]
          have hMul2 : (2 ^ 115 - 1) * 2 = 2 ^ 116 - 2 := by
            rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_succ]
          rw [hMul2]
          exact f128ResultEq_of_eq (by rw [hAddEq]; exact hEq.symm)
    · case isFalse hLe127 =>
      have hAlignLe127 : (normF128 big).2 - (normF128 small).2 ≤ 127 := by
        have hF : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align) = false := by
          cases h : (127#32 : BitVec 32).ult (BitVec.ofNat 32 align)
          · rfl
          · exfalso; apply hLe127; rw [hSubAlign]; simpa using h
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hF
        rw [Nat.mod_eq_of_lt (by omega : align < 2 ^ 32)] at hF
        dsimp only [align] at hF; omega
      prog_enter
      prog_pure_n 16
      prog_pure_n 16
      prog_pure_n 17
      prog_steps 2
      have hB6 := b6_sticky_shr_pure
        ((smallSigLo >>> 61 ||| smallSigHi <<< 3) ||| 0x8000000000000#64) (smallSigLo <<< 3)
        (BitVec.truncate 32 bigExp64 - BitVec.truncate 32 smallExp64)
        ((normF128 small).1 * 8) align hSmall116 hAlignGe1 (by dsimp only [align]; omega) hSubAlign
      exact wpBlk_b7 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle hAlignLe127
        bigExp64 bigHi (bHi ^^^ aHi) bigSigLo (bigSigLo >>> 61 ||| bigSigHi <<< 3) _ _
        hBigExp hBigMsb hXorMsb hBig116 hB6

private theorem evalSbbBorrow_special_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let c : BitVec 64 := 0x8001000000000000#64
    evalSbbBorrow .w64 (absHi + c) c (lo.ult 1#64) = true ↔
      (f128IsZero x = true ∨ f128IsInf x = true ∨ f128IsNaN x = true) := by
  have hSp := special_guard_iff x
  dsimp only at hSp ⊢
  rw [← hSp]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (x.extractLsb' 0 64).ult 1#64 = true then (1 : Nat) else 0) =
      (if 1#64 ≤ x.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : 1#64 ≤ x.extractLsb' 0 64
    · have hf : (x.extractLsb' 0 64).ult 1#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (x.extractLsb' 0 64).ult 1#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem evalSbbBorrow_nan_iff (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let absHi := x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    evalSbbBorrow .w64 absHi 0x7fff000000000000#64 (lo.ult 1#64) = true ↔
      f128IsNaN x = false := by
  have hNan := nan_guard_iff x
  dsimp only at hNan ⊢
  rw [← hNan]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (x.extractLsb' 0 64).ult 1#64 = true then (1 : Nat) else 0) =
      (if 1#64 ≤ x.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : 1#64 ≤ x.extractLsb' 0 64
    · have hf : (x.extractLsb' 0 64).ult 1#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (x.extractLsb' 0 64).ult 1#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem evalSbbBorrow_mag_lt_iff (a b : BitVec 128) :
    let absHiA := a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let absHiB := b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64
    let loA := a.extractLsb' 0 64
    let loB := b.extractLsb' 0 64
    evalSbbBorrow .w64 absHiA absHiB (loA.ult loB) = true ↔
      (f128Abs a).toNat < (f128Abs b).toNat := by
  have hMag := mag_lt_iff a b
  dsimp only at hMag ⊢
  rw [← hMag]
  unfold evalSbbBorrow
  simp only [decide_eq_true_eq]
  have hIte : (if (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = true then (1 : Nat) else 0) =
      (if b.extractLsb' 0 64 ≤ a.extractLsb' 0 64 then 0 else 1) := by
    by_cases h : b.extractLsb' 0 64 ≤ a.extractLsb' 0 64
    · have hf : (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; rw [BitVec.le_def] at h; omega
      simp [h, hf]
    · have ht : (a.extractLsb' 0 64).ult (b.extractLsb' 0 64) = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; rw [BitVec.le_def] at h; omega
      simp [h, ht]
  rw [hIte]

private theorem ubfx_48_15_eq_exp (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    ((hi >>> 48) &&& 0x7fff#64) = BitVec.ofNat 64 (f128Exp x).toNat ∧
    BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = BitVec.ofNat 32 (f128Exp x).toNat := by
  have hExp := (f128_decomp x).2.2.2.2.2.2.1
  have hExpNat : (x.extractLsb' 64 64).toNat / 2 ^ 48 % 2 ^ 15 = (f128Exp x).toNat := by
    have := congrArg BitVec.toNat hExp
    simpa [BitVec.extractLsb', Nat.shiftRight_eq_div_pow] using this
  have h1 : ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) = BitVec.ofNat 64 (f128Exp x).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (0x7fff : Nat) % 2 ^ 64 = 2 ^ 15 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 64)),
      Nat.shiftRight_eq_div_pow, hExpNat]
  refine ⟨h1, ?_⟩
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 32))]

private theorem ubfx_exp_eq_zero_of_beq (x : BitVec 128)
    (h : (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) == 0#32) = true) :
    (f128Exp x).toNat = 0 := by
  rw [(ubfx_48_15_eq_exp x).2] at h
  have h1 : BitVec.ofNat 32 (f128Exp x).toNat = 0#32 := beq_iff_eq.mp h
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide : 2 ^ 15 < 2 ^ 32))] at h2
  exact h2

private theorem ubfx_exp_ne_zero_of_not_beq (x : BitVec 128)
    (h : ¬ ((BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) == 0#32) = true)) :
    (f128Exp x).toNat ≠ 0 := by
  intro h0; apply h; rw [(ubfx_48_15_eq_exp x).2, h0]; rfl

private theorem ubfx_exp_ne_zero_of_bne (x : BitVec 128)
    (h : (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) != 0#32) = true) :
    (f128Exp x).toNat ≠ 0 := by
  intro h0; rw [(ubfx_48_15_eq_exp x).2, h0] at h; cases h

private theorem ubfx_exp_eq_zero_of_not_bne (x : BitVec 128)
    (h : ¬ ((BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) != 0#32) = true)) :
    (f128Exp x).toNat = 0 := by
  have hEq : BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) = 0#32 :=
    Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)
  exact ubfx_exp_eq_zero_of_beq x (beq_iff_eq.mpr hEq)

private theorem norm_exp_sig116_of_ne_zero (x : BitVec 128)
    (hxZ : f128IsZero x = false) (hxI : f128IsInf x = false) (hxN : f128IsNaN x = false)
    (heNe0 : (f128Exp x).toNat ≠ 0) :
    ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64).extractLsb' 0 32 = BitVec.ofInt 32 (normF128 x).2 ∧
    (((x.extractLsb' 0 64 >>> 61 ||| (x.extractLsb' 64 64 &&& 0xffffffffffff#64) <<< 3) |||
        0x8000000000000#64).toNat * 2 ^ 64 + (x.extractLsb' 0 64 <<< 3).toNat = (normF128 x).1 * 8) := by
  rcases normF128_props x hxZ hxI hxN with ⟨_, _, _, _, _, hNorm⟩
  rcases hNorm heNe0 with ⟨hExp, hSig⟩
  have hE : ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64).extractLsb' 0 32 = BitVec.ofInt 32 (normF128 x).2 := by
    have hT := (ubfx_48_15_eq_exp x).2
    rw [hExp]; exact hT
  have hMantHiLt : (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat < 2 ^ 48 := by
    rw [(f128_decomp x).2.2.2.2.2.1]
    have hlt : (f128Mant x).toNat < 2 ^ 48 * 2 ^ 64 := (f128Mant x).isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt
  have hSigEq : (2 ^ 48 + (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat) * 2 ^ 64 +
      (x.extractLsb' 0 64).toNat = (normF128 x).1 := by
    rw [Nat.add_mul, (f128_decomp x).2.2.2.2.2.1, (f128_decomp x).2.2.2.2.1, hSig,
      show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by decide, Nat.add_assoc]
    congr 1
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this
  exact ⟨hE, sig116_hi_lo_of_mant (x.extractLsb' 64 64 &&& 0xffffffffffff#64) (x.extractLsb' 0 64)
    (normF128 x).1 hMantHiLt hSigEq⟩

private theorem subnorm_norm_pure (x : BitVec 128)
    (hxZ : f128IsZero x = false) (hxI : f128IsInf x = false) (hxN : f128IsNaN x = false)
    (he0 : (f128Exp x).toNat = 0) :
    let lo := x.extractLsb' 0 64
    let mantHi := x.extractLsb' 64 64 &&& 0xffffffffffff#64
    let sh32 : BitVec 32 :=
      (if (mantHi != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz mantHi))
       else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz lo)) + 64#32) - 15#32
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 sh32
    let outHi : BitVec 64 :=
      if ((sh64 &&& 255#64) &&& 64#64 != 0#64) = true then lo <<< (sh64.toNat % 64)
      else mantHi <<< (sh64.toNat % 64) ||| lo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)
    let outLo : BitVec 64 :=
      if ((sh64 &&& 255#64) &&& 64#64 != 0#64) = true then 0#64 else lo <<< (sh64.toNat % 64)
    (BitVec.zeroExtend 64 (1#32 - BitVec.zeroExtend 32 (BitVec.truncate 8 sh32))).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 ∧
    (BitVec.zeroExtend 64 (1#32 - (sh32 &&& 255#32))).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 ∧
    outHi.toNat * 2 ^ 64 + outLo.toNat = (normF128 x).1 := by
  intro lo mantHi sh32 sh64 outHi outLo
  rcases f128_decomp x with ⟨_, _, _, _, hLoNat, hMantHiNat, _, _, _⟩
  rcases normF128_props x hxZ hxI hxN with ⟨hSigLo, hSigHi, _, _, hSub, _⟩
  have hMantPair : mantHi.toNat * 2 ^ 64 + lo.toNat = (f128Mant x).toNat := by
    dsimp only [mantHi, lo]; rw [hMantHiNat, hLoNat]
    have := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64); rw [Nat.mul_comm] at this; exact this
  have hMantNe : (f128Mant x).toNat ≠ 0 := by
    intro h0
    have hZ : f128IsZero x = true := by
      have hdm : (f128Mant x).toNat = 0 := h0
      have hAbs0 := (f128_decomp x).2.2.2.2.2.2.2.2
      have hAbsHi := (f128_decomp x).2.2.2.1
      unfold f128IsZero; rw [beq_iff_eq, BitVec.toNat_eq, hAbs0, hAbsHi, hLoNat, he0, hdm]; rfl
    rw [hZ] at hxZ; cases hxZ
  have hMantLt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hLogLt : Nat.log2 (f128Mant x).toNat < 112 := (Nat.log2_lt hMantNe).mpr hMantLt
  let sh := 112 - Nat.log2 (f128Mant x).toNat
  have hSh1 : 1 ≤ sh := by dsimp only [sh]; omega
  have hSh112 : sh ≤ 112 := by dsimp only [sh]; omega
  have hNormEq : normF128 x = ((f128Mant x).toNat * 2 ^ sh, 1 - Int.ofNat sh) := by
    unfold normF128; simp only [he0, ↓reduceIte]; rfl
  have hClz := clz128_eq_sub_log2 mantHi lo (by rw [hMantPair]; exact hMantNe)
  rw [hMantPair] at hClz
  have hClzHiLe : bvClz mantHi ≤ 64 := by
    by_cases h0 : mantHi = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 mantHi (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hClzLoLe : bvClz lo ≤ 64 := by
    by_cases h0 : lo = 0#64
    · rw [h0]; decide
    · have := bvClz_eq_sub_log2 lo (fun h => h0 (BitVec.eq_of_toNat_eq h)); omega
  have hSh64Eq : sh64 = BitVec.ofNat 64 sh := by
    dsimp only [sh64, sh32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
    by_cases hhi0 : mantHi = 0#64
    · simp only [hhi0, ne_eq, not_true_eq_false, ↓reduceIte] at hClz
      simp only [hhi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz lo % 2 ^ 64 % 2 ^ 32 = bvClz lo := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
    · simp only [hhi0, ne_eq, not_false_eq_true, ↓reduceIte] at hClz
      have hbne : (mantHi != 0#64) = true := bne_iff_ne.mpr hhi0
      simp only [hbne, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : bvClz mantHi % 2 ^ 64 % 2 ^ 32 = bvClz mantHi := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; dsimp only [sh]; omega
  have hSh32Eq : sh32 = BitVec.ofNat 32 sh := by
    have := congrArg (BitVec.extractLsb' 0 32) hSh64Eq
    rw [bv32_zext64_trunc] at this
    rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hi, show i < 64 by omega]
  have hShMask64 : sh64 &&& 255#64 = BitVec.ofNat 64 sh := by
    rw [hSh64Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 8)]
  have hShUxtb : BitVec.zeroExtend 32 (BitVec.truncate 8 sh32) = BitVec.ofNat 32 sh := by
    rw [hSh32Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hShMask32 : sh32 &&& 255#32 = BitVec.ofNat 32 sh := by
    rw [hSh32Eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (255 : Nat) % 2 ^ 32 = 2 ^ 8 - 1 by decide, nat_and_pow2_sub1,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 8)]
  have hExpSub : (BitVec.zeroExtend 64 (1#32 - BitVec.ofNat 32 sh)).extractLsb' 0 32 =
      BitVec.ofInt 32 (normF128 x).2 := by
    rw [bv32_zext64_trunc, hNormEq]
    dsimp only
    rw [show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
      show BitVec.ofNat 32 sh = BitVec.ofInt 32 (Int.ofNat sh) from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hShl := shl128_pair mantHi lo sh hSh1 (by omega)
  dsimp only at hShl
  have hProdLt : (f128Mant x).toNat * 2 ^ sh < 2 ^ 113 := by
    rw [hNormEq] at hSigHi; exact hSigHi
  rw [hMantPair, Nat.mod_eq_of_lt (Nat.lt_trans hProdLt (by decide : 2 ^ 113 < 2 ^ 128))] at hShl
  have hNotSh : (BitVec.zeroExtend 64 (~~~(BitVec.ofNat 32 sh))).toNat % 64 = 63 - sh % 64 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - sh < 2 ^ 64)]; omega
  have hShMod : (BitVec.ofNat 64 sh).toNat % 64 = sh % 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hBit6 := bv64_bit6_ne_zero sh (by omega)
  refine ⟨by rw [hShUxtb]; exact hExpSub, by rw [hShMask32]; exact hExpSub, ?_⟩
  dsimp only [outHi, outLo]
  rw [hShMask64, hSh64Eq, hSh32Eq, hBit6, hShMod, hNotSh, hNormEq]
  dsimp only
  by_cases h64 : 64 ≤ sh <;> simp [h64] at hShl ⊢ <;> exact hShl

private theorem wpBlk_b16 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hsExp0 : (f128Exp small).toNat = 0)
    (bigExp64 bigHi aHi bHi bigSigLo bigSigHi : BitVec 64)
    (hBigExp : bigExp64.extractLsb' 0 32 = BitVec.ofInt 32 (normF128 big).2)
    (hBigMsb : bigHi.msb = big.msb)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb))
    (hBig116 : ((bigSigLo >>> 61 ||| bigSigHi <<< 3) ||| 0x8000000000000#64).toNat * 2 ^ 64 +
      (bigSigLo <<< 3).toNat = (normF128 big).1 * 8) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 16
        [.int .w64 bigExp64, .int .w64 bigHi, .int .w64 aHi, .int .w64 bHi,
         .int .w64 bigSigLo, .int .w64 bigSigHi, .int .w64 (ab 0 + 128#64),
         .int .w64 (small.extractLsb' 0 64), .int .w64 (small.extractLsb' 64 64 &&& 0xffffffffffff#64)] := by
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 3
  prog_steps 2
  have hNorm := subnorm_norm_pure small hsZ hsI hsN hsExp0
  rcases normF128_props small hsZ hsI hsN with ⟨hSigLo, hSigHi, _, _, _, _⟩
  exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
    bigExp64 bigHi aHi bHi bigSigLo bigSigHi _ _ _
    hBigExp hNorm.1 hBigMsb hXorMsb hBig116 (sig116_hi_lo_of_norm _ _ (normF128 small).1 hNorm.2.2 hSigLo hSigHi)

private theorem wpBlk_b15 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hbExp0 : (f128Exp big).toNat = 0)
    (aHi bHi : BitVec 64)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 15
        [.int .w64 (big.extractLsb' 64 64), .int .w64 aHi, .int .w64 bHi,
         .int .w64 (big.extractLsb' 0 64), .int .w64 (big.extractLsb' 64 64 &&& 0xffffffffffff#64),
         .int .w64 (ab 0 + 128#64), .int .w64 (small.extractLsb' 0 64),
         .int .w64 ((small.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (small.extractLsb' 64 64)] := by
  have hBigMsb : (big.extractLsb' 64 64).msb = big.msb := (f128_decomp big).2.2.1
  have hNormB := subnorm_norm_pure big hbZ hbI hbN hbExp0
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, _, _, _, _⟩
  have hBig116 := sig116_hi_lo_of_norm _ _ (normF128 big).1 hNormB.2.2 hSigBLo hSigBHi
  prog_enter
  prog_pure_n 16
  prog_pure_n 16
  prog_pure_n 8
  prog_steps 2
  prog_branch
  · case isTrue hSmallNe0 =>
    have hS := norm_exp_sig116_of_ne_zero small hsZ hsI hsN (ubfx_exp_ne_zero_of_bne small hSmallNe0)
    exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      _ (big.extractLsb' 64 64) aHi bHi _ _
      (small.extractLsb' 0 64) _ (small.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hNormB.1 hS.1 hBigMsb hXorMsb hBig116 hS.2
  · case isFalse hSmallEq0 =>
    exact wpBlk_b16 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (ubfx_exp_eq_zero_of_not_bne small hSmallEq0)
      _ (big.extractLsb' 64 64) aHi bHi _ _ hNormB.1 hBigMsb hXorMsb hBig116

private theorem wpBlk_b3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b big small : BitVec 128)
    (hAddEq : f128Add a b = f128Add big small)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hbExpNe0 : (f128Exp big).toNat ≠ 0)
    (aHi bHi : BitVec 64)
    (hXorMsb : (bHi ^^^ aHi).msb = (big.msb != small.msb)) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 3
        [.int .w64 ((big.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (big.extractLsb' 64 64), .int .w64 aHi, .int .w64 bHi,
         .int .w64 (big.extractLsb' 0 64), .int .w64 (big.extractLsb' 64 64 &&& 0xffffffffffff#64),
         .int .w64 (ab 0 + 128#64), .int .w64 (small.extractLsb' 0 64),
         .int .w64 ((small.extractLsb' 64 64 >>> 48) &&& 0x7fff#64),
         .int .w64 (small.extractLsb' 64 64)] := by
  have hBigMsb : (big.extractLsb' 64 64).msb = big.msb := (f128_decomp big).2.2.1
  have hB := norm_exp_sig116_of_ne_zero big hbZ hbI hbN hbExpNe0
  prog_enter
  prog_pure_n 5
  prog_steps 2
  by_cases hSmallEq0 : (BitVec.truncate 32 (small.extractLsb' 64 64 >>> 48 &&& 0x7fff#64) == 0#32) = true
  · simp only [hSmallEq0, ↓reduceIte]
    exact wpBlk_b16 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      (ubfx_exp_eq_zero_of_beq small hSmallEq0)
      _ (big.extractLsb' 64 64) aHi bHi
      (big.extractLsb' 0 64) (big.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hB.1 hBigMsb hXorMsb hB.2
  · simp only [hSmallEq0]
    have hS := norm_exp_sig116_of_ne_zero small hsZ hsI hsN (ubfx_exp_ne_zero_of_not_beq small hSmallEq0)
    exact wpBlk_b4 onExit pl ab a b big small hAddEq hbZ hbI hbN hsZ hsI hsN hle
      _ (big.extractLsb' 64 64) aHi bHi
      (big.extractLsb' 0 64) (big.extractLsb' 64 64 &&& 0xffffffffffff#64)
      (small.extractLsb' 0 64) _ (small.extractLsb' 64 64 &&& 0xffffffffffff#64)
      hB.1 hS.1 hBigMsb hXorMsb hB.2 hS.2

private theorem wpBlk_b2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 2
        [.int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  have hSwapIff := evalSbbBorrow_mag_lt_iff a b
  dsimp only at hSwapIff
  prog_enter
  prog_pure_n 16
  prog_pure_n 3
  prog_steps 2
  by_cases hLt : (f128Abs a).toNat < (f128Abs b).toNat
  · have hBor : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64)) = true := hSwapIff.mpr hLt
    have hAddEq : f128Add a b = f128Add b a := f128Add_comm_finite a b haZ haI haN hbZ hbI hbN
    have hle : (f128Abs a).toNat ≤ (f128Abs b).toNat := Nat.le_of_lt hLt
    have hXorMsb : (b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64).msb = (b.msb != a.msb) := by
      rw [BitVec.msb_xor, (f128_decomp b).2.2.1, (f128_decomp a).2.2.1]
    simp only [hBor, ↓reduceIte]
    prog_branch
    · case isTrue hBigExp0 =>
      exact wpBlk_b15 onExit pl ab a b b a hAddEq hbZ hbI hbN haZ haI haN hle
        (ubfx_exp_eq_zero_of_beq b hBigExp0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
    · case isFalse hBigNe0 =>
      exact wpBlk_b3 onExit pl ab a b b a hAddEq hbZ hbI hbN haZ haI haN hle
        (ubfx_exp_ne_zero_of_not_beq b hBigNe0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
  · have hBor : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64)) = false := by
      cases h : evalSbbBorrow .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
          (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
          ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64))
      · rfl
      · exact absurd (hSwapIff.mp h) hLt
    have hle : (f128Abs b).toNat ≤ (f128Abs a).toNat := by omega
    have hXorMsb : (b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64).msb = (a.msb != b.msb) := by
      rw [BitVec.msb_xor, (f128_decomp b).2.2.1, (f128_decomp a).2.2.1]
      cases a.msb <;> cases b.msb <;> rfl
    simp only [hBor, Bool.false_eq_true, ↓reduceIte]
    prog_branch
    · case isTrue hBigExp0 =>
      exact wpBlk_b15 onExit pl ab a b a b rfl haZ haI haN hbZ hbI hbN hle
        (ubfx_exp_eq_zero_of_beq a hBigExp0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb
    · case isFalse hBigNe0 =>
      exact wpBlk_b3 onExit pl ab a b a b rfl haZ haI haN hbZ hbI hbN hle
        (ubfx_exp_ne_zero_of_not_beq a hBigNe0) (a.extractLsb' 64 64) (b.extractLsb' 64 64) hXorMsb

private theorem qnan_hi_lo_eq (x : BitVec 128) :
    ((x.extractLsb' 64 64 ||| 0x800000000000#64) ++ x.extractLsb' 0 64) = x ||| (1#128 <<< 111) := by
  have hMask : (1#128 : BitVec 128) <<< 111 = (0x800000000000#64 : BitVec 64) ++ (0#64 : BitVec 64) := by decide
  rw [hMask]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h64, h2, h3]

private theorem zero_and_hi_lo_eq (a b : BitVec 128) :
    ((b.extractLsb' 64 64 &&& a.extractLsb' 64 64) ++ (b.extractLsb' 0 64 &&& a.extractLsb' 0 64)) = b &&& a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h64, h2, h3]

private theorem inf_opp_eq_iff (a b : BitVec 128) (haI : f128IsInf a = true) :
    b = f128Neg a ↔ (f128IsInf b && (a.msb != b.msb)) = true := by
  unfold f128IsInf at haI ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at haI ⊢
  constructor
  · rintro rfl
    have hNegExp : f128Exp (f128Neg a) = f128Exp a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Exp f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      have h1 : ¬ (112 + i < 64) := by omega
      have h2 : 112 + i - 64 ≠ 63 := by omega
      have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (112 + i - 64) = false := by
        have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ 112 + i - 64) by omega]
      simp [hi, h1, h3]
    have hNegMant : f128Mant (f128Neg a) = f128Mant a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Mant f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      by_cases h64 : i < 64
      · simp [hi, h64]
      · have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (i - 64) = false := by
          have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
          rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ i - 64) by omega]
        simp [hi, h64, h3]
    have hNegMsb : (f128Neg a).msb = !a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      unfold f128Neg
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
      change (a.getLsbD 127 ^^ true) = !a.getLsbD 127
      cases a.getLsbD 127 <;> rfl
    rw [hNegExp, hNegMant, hNegMsb]
    refine ⟨haI, ?_⟩
    cases a.msb <;> rfl
  · rintro ⟨⟨hbE, hbM⟩, hOpp⟩
    have hMsb : b.msb = !a.msb := by cases h1 : a.msb <;> cases h2 : b.msb <;> simp_all
    have hNegExp : f128Exp (f128Neg a) = 0x7fff#15 := by
      rw [← haI.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Exp f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      have h1 : ¬ (112 + i < 64) := by omega
      have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (112 + i - 64) = false := by
        have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
        rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ 112 + i - 64) by omega]
      simp [hi, h1, h3]
    have hNegMant : f128Mant (f128Neg a) = 0#112 := by
      rw [← haI.2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold f128Mant f128Neg
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_append]
      by_cases h64 : i < 64
      · simp [hi, h64]
      · have h3 : (0x8000000000000000#64 : BitVec 64).getLsbD (i - 64) = false := by
          have : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
          rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (63 ≤ i - 64) by omega]
        simp [hi, h64, h3]
    have hNegMsb : (f128Neg a).msb = !a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      unfold f128Neg
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
      change (a.getLsbD 127 ^^ true) = !a.getLsbD 127
      cases a.getLsbD 127 <;> rfl
    rw [← f128_packNat_self b, ← f128_packNat_self (f128Neg a), hbE, hbM, hMsb, hNegExp, hNegMant, hNegMsb]

private theorem wpBlk_b20 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 20
        [.v128 a, .v128 b,
         .int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  prog_steps_block
  prog_branch
  · case isTrue hNotInfA =>
    have haI : f128IsInf a = false := by
      cases h : f128IsInf a
      · rfl
      · have h0 := (inf_guard_iff a).mpr h
        rw [h0] at hNotInfA; cases hNotInfA
    prog_steps_block
    prog_branch
    · case isTrue hInfB =>
      have hbI : f128IsInf b = true := (inf_guard_iff b).mp (beq_iff_eq.mp hInfB)
      exact wpBlk_b12 onExit pl ab a b b (addf128AfterB0Res pl ab a b)
        (addf128AfterB0Res_reclaim pl ab a b) (f128Add_inf_right a b haN hbN haI hbI)
    · case isFalse hNotInfB =>
      have hbI : f128IsInf b = false := by
        cases h : f128IsInf b
        · rfl
        · exfalso; apply hNotInfB; exact beq_iff_eq.mpr ((inf_guard_iff b).mpr h)
      prog_steps_block
      prog_branch
      · case isTrue hZeroA =>
        have haZ : f128IsZero a = true := (zero_guard_iff a).mp (beq_iff_eq.mp hZeroA)
        prog_steps_block
        prog_branch
        · case isTrue hNotZeroB =>
          have hbZ : f128IsZero b = false := by
            cases h : f128IsZero b
            · rfl
            · have h0 := (zero_guard_iff b).mpr h
              rw [h0] at hNotZeroB; cases hNotZeroB
          exact wpBlk_b12 onExit pl ab a b b (addf128AfterB0Res pl ab a b)
            (addf128AfterB0Res_reclaim pl ab a b) (f128Add_zero_left a b haZ hbZ hbI hbN)
        · case isFalse hZeroB =>
          have hbZ : f128IsZero b = true := by
            have h0 : (b.extractLsb' 0 64 ||| (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) = 0#64 :=
              Classical.byContradiction fun hne => hZeroB (bne_iff_ne.mpr hne)
            exact (zero_guard_iff b).mp h0
          unfold addf128AfterB0Res
          prog_alloca_split (ab 0) into [32, 8, 8, 48]
          prog_steps_block
          refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
          prog_steps_block
          rw [zero_and_hi_lo_eq a b, BitVec.or_self]
          refine addf128_finish_post_of_reclaim onExit pl ab a b (b &&& a) _ ?_
            (f128Add_zero_zero a b haZ hbZ)
          prog_reclaim
      · case isFalse hNotZeroA =>
        have haZ : f128IsZero a = false := by
          cases h : f128IsZero a
          · rfl
          · exfalso; apply hNotZeroA; exact beq_iff_eq.mpr ((zero_guard_iff a).mpr h)
        prog_steps_block
        prog_branch
        · case isTrue hNotZeroB =>
          have hbZ : f128IsZero b = false := by
            cases h : f128IsZero b
            · rfl
            · have h0 := (zero_guard_iff b).mpr h
              rw [h0] at hNotZeroB; cases hNotZeroB
          exact wpBlk_b2 onExit pl ab a b haZ haI haN hbZ hbI hbN
        · case isFalse hZeroB =>
          have hbZ : f128IsZero b = true := by
            have h0 : (b.extractLsb' 0 64 ||| (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) = 0#64 :=
              Classical.byContradiction fun hne => hZeroB (bne_iff_ne.mpr hne)
            exact (zero_guard_iff b).mp h0
          prog_steps_block
          rw [BitVec.or_self]
          exact wpBlk_b12 onExit pl ab a b a (addf128AfterB0Res pl ab a b)
            (addf128AfterB0Res_reclaim pl ab a b) (f128Add_zero_right a b haZ haI haN hbZ)
  · case isFalse hInfA =>
    have haI : f128IsInf a = true := by
      have h0 : (a.extractLsb' 0 64 ||| ((a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64)) = 0#64 :=
        Classical.byContradiction fun hne => hInfA (bne_iff_ne.mpr hne)
      exact (inf_guard_iff a).mp h0
    have hInfL := f128Add_inf_left a b haN hbN haI
    prog_steps_block
    prog_branch
    · case isTrue hNotOpp =>
      have hNe : b ≠ f128Neg a := by
        intro heq; have h0 := (opp_eq_iff a b).mpr heq; rw [h0] at hNotOpp; cases hNotOpp
      have hCondF : (f128IsInf b && (a.msb != b.msb)) = false := by
        cases h : (f128IsInf b && (a.msb != b.msb))
        · rfl
        · exact absurd ((inf_opp_eq_iff a b haI).mpr h) hNe
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hInfL
      exact wpBlk_b23 onExit pl ab a b a (addf128AfterB0Res pl ab a b)
        (addf128AfterB0Res_reclaim pl ab a b) hInfL
    · case isFalse hOpp =>
      have hEqNeg : b = f128Neg a := by
        have h0 : ((b.extractLsb' 0 64 ^^^ a.extractLsb' 0 64) |||
            ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) ^^^ 0x8000000000000000#64)) = 0#64 :=
          Classical.byContradiction fun hne => hOpp (bne_iff_ne.mpr hne)
        exact (opp_eq_iff a b).mp h0
      have hCondT : (f128IsInf b && (a.msb != b.msb)) = true := (inf_opp_eq_iff a b haI).mp hEqNeg
      simp only [hCondT, ↓reduceIte] at hInfL
      unfold addf128AfterB0Res addf128RoRes
      prog_steps_block
      exact wpBlk_b23 onExit pl ab a b f128DefaultQNaN _ (by
        have hRec := addf128AfterB0Res_reclaim pl ab a b
        unfold addf128AfterB0Res addf128RoRes at hRec
        exact Entails.trans (by sep_perm) hRec) hInfL

private theorem wpBlk_b10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    addf128AfterB0Res pl ab a b ⊢
      (addf128MidCtx onExit pl ab a b).wpBlk 10
        [.v128 a, .v128 b,
         .int .w64 (a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64),
         .int .w64 (a.extractLsb' 64 64), .int .w64 (b.extractLsb' 64 64),
         .int .w64 (a.extractLsb' 0 64), .int .w64 (b.extractLsb' 0 64),
         .int .w64 (ab 0 + 128#64)] := by
  prog_steps_block
  prog_branch
  · case isTrue hNotNanA =>
    have haN : f128IsNaN a = false := (evalSbbBorrow_nan_iff a).mp hNotNanA
    prog_steps_block
    prog_branch
    · case isTrue hNotNanB =>
      have hbN : f128IsNaN b = false := (evalSbbBorrow_nan_iff b).mp hNotNanB
      exact wpBlk_b20 onExit pl ab a b haN hbN
    · case isFalse hNanB =>
      have hbN : f128IsNaN b = true := by
        cases h : f128IsNaN b
        · exact absurd ((evalSbbBorrow_nan_iff b).mpr h) hNanB
        · rfl
      unfold addf128AfterB0Res
      prog_alloca_split (ab 0) into [16, 8, 8, 64]
      prog_steps_block
      refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
      prog_steps_block
      rw [qnan_hi_lo_eq b, BitVec.or_self]
      refine addf128_finish_post_of_reclaim onExit pl ab a b (b ||| (1#128 <<< 111)) _ ?_
        (f128Add_nan_right a b hbN)
      prog_reclaim
  · case isFalse hNanA =>
    have haN : f128IsNaN a = true := by
      cases h : f128IsNaN a
      · exact absurd ((evalSbbBorrow_nan_iff a).mpr h) hNanA
      · rfl
    unfold addf128AfterB0Res
    prog_alloca_split (ab 0) into [8, 8, 80]
    prog_steps_block
    refine Entails.trans (ptsTo_encodeLE_u64_pair_to_u128 (by bv_omega)) ?_
    prog_steps_block
    rw [qnan_hi_lo_eq a]
    prog_steps_block
    rw [BitVec.or_self]
    refine addf128_finish_post_of_reclaim onExit pl ab a b (a ||| (1#128 <<< 111)) _ ?_
      (f128Add_nan_left a b haN)
    prog_reclaim

private theorem ptsTo_u128_split_pair {addr : BitVec 64} {v : BitVec 128} {R : SepProp} :
    (ptsTo addr .full (Val.encodeLE .w128 (.v128 v)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64)) ∗ R) := by
  have h1 : Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl
  rw [h1]
  exact Entails.trans (sepConj_mono (ptsTo_u128_to_u64_pair addr v) Entails.rfl) (by sep_perm)

private theorem ptsTo_u64_recombine_128 {addr : BitVec 64} {v : BitVec 128} {R : SepProp} :
    (ptsTo addr .full (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (v.extractLsb' 64 64)) ∗ R) ⊢
    (ptsTo addr .full (AsmCore.leBytes128 v) ∗ R) := by
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono (ptsTo_u64_pair_to_u128 addr (v.extractLsb' 0 64) (v.extractLsb' 64 64)) Entails.rfl) ?_)
  rw [(f128_decomp v).1]; exact Entails.rfl

private theorem wpFn_addf128 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    addf128BaseRes pl ab ⊢ (addf128MidCtx onExit pl ab a b).wpFn [.v128 a, .v128 b] := by
  unfold addf128BaseRes
  prog_alloca_split (ab 0) into [96, 16, 16]
  prog_enter
  prog_steps 12
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u128_split_pair (addr := ab 0 + 112#64) (v := a)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u128_split_pair (addr := ab 0 + 96#64) (v := b)) ?_)
  prog_steps 20
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u64_recombine_128 (addr := ab 0 + 112#64) (v := a)) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (ptsTo_u64_recombine_128 (addr := ab 0 + 96#64) (v := b)) ?_)
  refine Entails.trans (by unfold addf128AfterB0Res; sep_perm : _ ⊢ addf128AfterB0Res pl ab a b) ?_
  prog_branch
  · case isTrue hSpecA =>
    exact wpBlk_b10 onExit pl ab a b
  · case isFalse hFinA =>
    have haNotSpec : ¬ (f128IsZero a = true ∨ f128IsInf a = true ∨ f128IsNaN a = true) :=
      fun h => hFinA ((evalSbbBorrow_special_iff a).mpr h)
    have haZ : f128IsZero a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inl h)
    have haI : f128IsInf a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inr (Or.inl h))
    have haN : f128IsNaN a = false := Bool.eq_false_iff.mpr fun h => haNotSpec (Or.inr (Or.inr h))
    prog_steps_block
    prog_branch
    · case isTrue hSpecB =>
      exact wpBlk_b10 onExit pl ab a b
    · case isFalse hFinB =>
      have hbNotSpec : ¬ (f128IsZero b = true ∨ f128IsInf b = true ∨ f128IsNaN b = true) :=
        fun h => hFinB ((evalSbbBorrow_special_iff b).mpr h)
      have hbZ : f128IsZero b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inl h)
      have hbI : f128IsInf b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inr (Or.inl h))
      have hbN : f128IsNaN b = false := Bool.eq_false_iff.mpr fun h => hbNotSpec (Or.inr (Or.inr h))
      exact wpBlk_b2 onExit pl ab a b haZ haI haN hbZ hbI hbN

private theorem addf128_canon_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded addf128CanonAtom pl)
    (hZero : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded cst16QnanCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
  have hVen : ctx ⊢ AtomVeneersLoaded addf128CanonAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_mono Entails.rfl (atomVeneersLoaded_of_noCallRelocs (atom := addf128CanonAtom) (by decide)))
        (sepConj_elim_right _ _))
  have hRo : ctx ⊢ addf128RoRes pl := by
    unfold addf128RoRes
    rw [pers_dup ctx]
    refine sepConj_mono ?_ ?_
    · refine Entails.trans hZero ?_
      rw [← cst16Zero_bytes_eq]
      exact roDataAtomLoaded_noRelocs rfl (by decide)
    · refine Entails.trans hQnan ?_
      rw [← cst16Qnan_bytes_eq]
      exact roDataAtomLoaded_noRelocs rfl (by decide)
  have hSig0 : callConvToCallSig? addf128_cc 144 .sysv =
      some (CallSig.mk [.v 0, .v 1] [.v 0] 144 .sysv) := rfl
  have hLk0 : (addf128EnvCtx pl).callConvs.lookup 0 = some addf128_cc := rfl
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (addf128EnvCtx pl).symAddr →
      envCtx.callsInd = (addf128EnvCtx pl).callsInd →
      envCtx.callConvs = (addf128EnvCtx pl).callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        (addf128EnvCtx pl).callConvs.lookup cId = some c →
        callConvToCallSig? c ((fun _ => 144) s) .sysv = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit ((addf128EnvCtx pl).symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit ((addf128EnvCtx pl).symAddr 2) ctx envCtx addf128_cc 144 .sysv addf128_l2 := by
    intro envCtx hSym _ _ _
    have hLow := addf128_lowerSound onExit pl ctx envCtx hCode hVen
      (by
        intro desc hd
        rw [hSym]
        simp only [addf128_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [addf128EnvCtx, LinkPlacement.resolveTarget])
    exact hLow
  have hRaw : AbiCallOk onExit ((addf128EnvCtx pl).symAddr 2) ctx
      (V4CallSpec.toAbiSpec addf128_cc 144 (addf128V4Spec 0)) .sysv :=
    abiCallOk_of_singleMidFn_noTpidr_ctx (ext := addf128EnvCtx pl) (stackOf := fun _ => 144)
      (sym := 2) (ccId := 0) (cc := addf128_cc) (fn := addf128_l2) (spec := addf128V4Spec 0)
      (fun _ _ _ _ _ hFalse _ _ => False.elim hFalse)
      hLk0 hSig0 hLower
      (fun args => by
        match args with
        | [.v128 a, .v128 b] =>
          simp only [addf128V4Spec]
          refine Entails.trans (sepConj_mono hRo Entails.rfl) ?_
          refine Entails.trans (by sep_perm : (addf128RoRes pl ∗ emp) ⊢ addf128RoRes pl) ?_
          prog_inline
          intro ab _
          exact wpFn_addf128 onExit pl ab a b
        | [] | [.int _ _] | [.bool _] | [.v128 _]
        | .int _ _ :: _ :: _ | .bool _ :: _ :: _
        | .v128 _ :: .int _ _ :: _ | .v128 _ :: .bool _ :: _
        | .v128 _ :: .v128 _ :: _ :: _ =>
          simp only [addf128V4Spec]
          exact Entails.trans (by sep_perm) (pure_elim False.elim))
  exact hRaw.conseq (Nat.le_refl 144) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-! ## 7. Public `AtomTemplate`, Bundled, and Symbol-Address Exports -/

public section

/-- Two-atom `.rodata` constant bundle referenced by `compiler_rt.addf3.add_f128`:
    16-byte `+0.0` (`zeroAtom`) and 16-byte default quiet NaN (`qnanAtom`). -/
structure F128AddRodataBundle where
  zeroAtom : ObjDataAtom
  qnanAtom : ObjDataAtom

/-- Canonical `.rodata` constant bundle from `VerifiedLibraries.Musl.Proofs.F128.Atoms`. -/
@[expose] def F128AddRodataBundle.canon : F128AddRodataBundle where
  zeroAtom := cst16ZeroCanonAtom
  qnanAtom := cst16QnanCanonAtom

/-- Atom-ID map transporting `addf128CanonAtom` and its two `.rodata` atoms to caller atom IDs. -/
@[expose] def F128AddRodataBundle.idMap (b : F128AddRodataBundle) (addf128Id : AtomId)
    (id : AtomId) : AtomId :=
  if id == addf128CanonId then addf128Id
  else if id == cst16ZeroCanonId then b.zeroAtom.id
  else if id == cst16QnanCanonId then b.qnanAtom.id
  else id

/-- Atom-ID map transporting a wrapper atom (`__addtf3` or `__subtf3`) and its `add_f128` target. -/
@[expose] def f128AddWrapperIdMap (wrapCanonId wrapId addf128Id : AtomId) (id : AtomId) : AtomId :=
  if id == wrapCanonId then wrapId
  else if id == addf128CanonId then addf128Id
  else id

/-- Check that both `.rodata` constant atoms match their canonical templates under `idMap`. -/
@[expose] def F128AddRodataBundle.matchesRodata (b : F128AddRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap cst16ZeroCanonAtom b.zeroAtom &&
  matchesRODataAtomTemplate idMap cst16QnanCanonAtom b.qnanAtom

/-- Check that `atom` and the bundle `b` match the canonical `add_f128` code and `.rodata` atoms. -/
@[expose] def F128AddRodataBundle.matchesAddf128 (b : F128AddRodataBundle)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap atom.id
  matchesCodeAtomTemplate idMap addf128CanonAtom atom &&
  b.matchesRodata idMap

/-- Check that `wrapAtom` matches the canonical `__addtf3` wrapper targeting `addf128Id`. -/
@[expose] def matchesAddtf3Wrapper (wrapAtom : CodeAtom) (addf128Id : AtomId) : Bool :=
  matchesCodeAtomTemplate (f128AddWrapperIdMap addtf3CanonId wrapAtom.id addf128Id)
    addtf3CanonAtom wrapAtom

/-- Check that `wrapAtom` matches the canonical `__subtf3` wrapper targeting `addf128Id`. -/
@[expose] def matchesSubtf3Wrapper (wrapAtom : CodeAtom) (addf128Id : AtomId) : Bool :=
  matchesCodeAtomTemplate (f128AddWrapperIdMap subtf3CanonId wrapAtom.id addf128Id)
    subtf3CanonAtom wrapAtom

/-- Check that `wrapAtom`, `implAtom`, and `b` match the complete `__addtf3` bundle. -/
@[expose] def F128AddRodataBundle.matchesAddtf3Bundle (b : F128AddRodataBundle)
    (wrapAtom implAtom : CodeAtom) : Bool :=
  matchesAddtf3Wrapper wrapAtom implAtom.id && b.matchesAddf128 implAtom

/-- Check that `wrapAtom`, `implAtom`, and `b` match the complete `__subtf3` bundle. -/
@[expose] def F128AddRodataBundle.matchesSubtf3Bundle (b : F128AddRodataBundle)
    (wrapAtom implAtom : CodeAtom) : Bool :=
  matchesSubtf3Wrapper wrapAtom implAtom.id && b.matchesAddf128 implAtom

/-- Separation-logic resource asserting both `.rodata` constant atoms in `b` are loaded under `pl`. -/
@[expose] def F128AddRodataBundle.loaded (b : F128AddRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.zeroAtom pl ∗ RODataAtomLoaded b.qnanAtom pl

instance instSepPersistentF128AddRodataBundleLoaded (b : F128AddRodataBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  unfold F128AddRodataBundle.loaded
  infer_instance

/-- End-to-end AAPCS64 contract for any `CodeAtom` matching `compiler_rt.addf3.add_f128` together
    with its matching two-atom `F128AddRodataBundle`. -/
theorem addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (b : F128AddRodataBundle)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddf128 atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx addf128Spec .sysv := by
  unfold F128AddRodataBundle.matchesAddf128 F128AddRodataBundle.matchesRodata at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨hCodeMatch, hZeroMatch, hQnanMatch⟩ := hMatch
  let idMap := b.idMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded addf128CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hZero' : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl' :=
    Entails.trans hRo
      (Entails.trans (sepConj_elim_left _ _)
        (roDataAtomLoaded_of_matchesRODataAtomTemplate hZeroMatch))
  have hQnan' : ctx ⊢ RODataAtomLoaded cst16QnanCanonAtom pl' :=
    Entails.trans hRo
      (Entails.trans (sepConj_elim_right _ _)
        (roDataAtomLoaded_of_matchesRODataAtomTemplate hQnanMatch))
  have hOk := addf128_canon_ok onExit pl' ctx hCode' hZero' hQnan'
  have hAddr : pl'.atomAddr addf128CanonId = pl.atomAddr atom.id := by
    simp [pl', remapAtomPlacement, idMap, F128AddRodataBundle.idMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `addf128_codeAtom_ok`. -/
theorem addf128_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddf128 atom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addf128Spec .sysv := by
  rw [hsym]
  exact addf128_codeAtom_ok onExit pl ctx atom b hCode hRo hMatch

/-- Parametric AAPCS64 contract for any `CodeAtom` matching `__addtf3`, given an `AbiCallOk`
    contract for its `add_f128` tail-call target `addf128Id`. -/
theorem addtf3_of_addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom : CodeAtom) (addf128Id : AtomId)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesAddtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx addtf3Spec .sysv := by
  unfold matchesAddtf3Wrapper at hMatch
  let idMap := f128AddWrapperIdMap addtf3CanonId wrapAtom.id addf128Id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded addtf3CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded addtf3CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch)
  have hAddf128' : AbiCallOk onExit (pl'.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
    have hEq : pl'.atomAddr addf128CanonId = pl.atomAddr addf128Id := by
      have hNe : addf128CanonId ≠ addtf3CanonId := by decide
      simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap, hNe]
    rwa [hEq]
  have hOk := addtf3_canon_of_addf128 onExit pl' ctx hCode' hVen' hAddf128'
  have hAddr : pl'.atomAddr addtf3CanonId = pl.atomAddr wrapAtom.id := by
    simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `addtf3_of_addf128_codeAtom_ok`. -/
theorem addtf3_of_addf128_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom : CodeAtom} {addf128Id : AtomId} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesAddtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addtf3Spec .sysv := by
  rw [hsym]
  exact addtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom addf128Id hCode hVen hAddf128 hMatch

/-- Turnkey bundled AAPCS64 contract for `__addtf3` together with its `add_f128` implementation
    atom and two-atom `F128AddRodataBundle`. -/
theorem addtf3_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom implAtom : CodeAtom) (b : F128AddRodataBundle)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx addtf3Spec .sysv := by
  unfold F128AddRodataBundle.matchesAddtf3Bundle at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hImpl := addf128_codeAtom_ok onExit pl ctx implAtom b hImplCode hRo hMatch.2
  exact addtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom implAtom.id hWrapCode hWrapVen hImpl hMatch.1

/-- Turnkey symbol-address contract for `__addtf3`. -/
theorem addtf3_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom implAtom : CodeAtom}
    {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesAddtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx addtf3Spec .sysv := by
  rw [hsym]
  exact addtf3_codeAtom_ok onExit pl ctx wrapAtom implAtom b hWrapCode hWrapVen hImplCode hRo hMatch

/-- Parametric AAPCS64 contract for any `CodeAtom` matching `__subtf3`, given an `AbiCallOk`
    contract for its `add_f128` tail-call target `addf128Id`. -/
theorem subtf3_of_addf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom : CodeAtom) (addf128Id : AtomId)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesSubtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx subtf3Spec .sysv := by
  unfold matchesSubtf3Wrapper at hMatch
  let idMap := f128AddWrapperIdMap subtf3CanonId wrapAtom.id addf128Id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded subtf3CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded subtf3CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_matchesCodeAtomTemplate hMatch)
  have hAddf128' : AbiCallOk onExit (pl'.atomAddr addf128CanonId) ctx addf128Spec .sysv := by
    have hEq : pl'.atomAddr addf128CanonId = pl.atomAddr addf128Id := by
      have hNe : addf128CanonId ≠ subtf3CanonId := by decide
      simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap, hNe]
    rwa [hEq]
  have hOk := subtf3_canon_of_addf128 onExit pl' ctx hCode' hVen' hAddf128'
  have hAddr : pl'.atomAddr subtf3CanonId = pl.atomAddr wrapAtom.id := by
    simp [pl', remapAtomPlacement, idMap, f128AddWrapperIdMap]
  rwa [hAddr] at hOk

/-- Symbol-address wrapper around `subtf3_of_addf128_codeAtom_ok`. -/
theorem subtf3_of_addf128_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom : CodeAtom} {addf128Id : AtomId} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hAddf128 : AbiCallOk onExit (pl.atomAddr addf128Id) ctx addf128Spec .sysv)
    (hMatch : matchesSubtf3Wrapper wrapAtom addf128Id = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx subtf3Spec .sysv := by
  rw [hsym]
  exact subtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom addf128Id hCode hVen hAddf128 hMatch

/-- Turnkey bundled AAPCS64 contract for `__subtf3` together with its `add_f128` implementation
    atom and two-atom `F128AddRodataBundle`. -/
theorem subtf3_codeAtom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (wrapAtom implAtom : CodeAtom) (b : F128AddRodataBundle)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesSubtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx subtf3Spec .sysv := by
  unfold F128AddRodataBundle.matchesSubtf3Bundle at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hImpl := addf128_codeAtom_ok onExit pl ctx implAtom b hImplCode hRo hMatch.2
  exact subtf3_of_addf128_codeAtom_ok onExit pl ctx wrapAtom implAtom.id hWrapCode hWrapVen hImpl hMatch.1

/-- Turnkey symbol-address contract for `__subtf3`. -/
theorem subtf3_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wrapAtom implAtom : CodeAtom}
    {b : F128AddRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr wrapAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hWrapVen : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hRo : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesSubtf3Bundle wrapAtom implAtom = true) :
    AbiCallOk onExit (pl.symAddr sym) ctx subtf3Spec .sysv := by
  rw [hsym]
  exact subtf3_codeAtom_ok onExit pl ctx wrapAtom implAtom b hWrapCode hWrapVen hImplCode hRo hMatch

end

end VerifiedLibraries.Musl.F128
