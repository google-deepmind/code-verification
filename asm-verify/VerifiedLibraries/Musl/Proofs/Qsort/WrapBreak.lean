/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Pure.Qsort
public import VerifiedLibraries.Musl.Proofs.Qsort.Atoms
public import VerifiedLibraries.Musl.Proofs.Qsort.Defs
import ProofLib.Arm64.V5
import ProofLib.Core.BV.BitOpsEval
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.BreakPatternsV4
import VerifiedLibraries.Musl.Generated.QsortWrapV4

/-!
# ProofLib V5 Proofs for `qsort_wrap` & `pdq.breakPatterns` (`VerifiedLibraries.Musl.Proofs.Qsort.WrapBreak`)

ProofLib V5 proofs for the two zero-relocation helper atoms of stock Zig 0.17.1 / musl `qsort`:
- `qsortWrap` (4 insns, indirect tail-call `br x2`): Tier 0 `MidProg` proof exported as
  `qsortWrap_codeAtom_ok`, `qsortWrap_canon_ok`, `qsortWrap_atom_ok`.
- `breakPatterns` (49 insns, xorshift64 byte-swap loop): Tier 1 `BufReaches` (`Mem2RegPlan.empty`)
  proof exported as `breakPatterns_codeAtom_ok`, `breakPatterns_canon_ok`, `breakPatterns_atom_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.QsortWrapV4
open VerifiedLibraries.Musl.Generated.BreakPatternsV4

/-! ## 1. Template Matchers & `qsortWrap` Proof (Tier 0 `MidProg`) -/

private theorem qsortWrap_noTls : fnUsesTlsBase qsortWrap_l1 = false := by decide

private theorem qsortWrap_matches_canon :
    matchesNoRelocAtom qsortWrapCanonAtom qsortWrapCanonAtom = true := by decide

private theorem qsortWrap_matches_atomOf (ids : QsortIds) :
    matchesNoRelocAtom qsortWrapCanonAtom (qsortWrapAtomOf ids) = true := by
  unfold matchesNoRelocAtom qsortWrapAtomOf
  simp [qsortWrapCanonAtom]

private theorem breakPatterns_matches_canon :
    matchesNoRelocAtom breakPatternsCanonAtom breakPatternsCanonAtom = true := by decide

private theorem breakPatterns_matches_atomOf (ids : QsortIds) :
    matchesNoRelocAtom breakPatternsCanonAtom (breakPatternsAtomOf ids) = true := by
  unfold matchesNoRelocAtom breakPatternsAtomOf
  simp [breakPatternsCanonAtom]

private theorem qsortWrap_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {esPtr cmpAddr : BitVec 64} {dqEs : Dfrac} {cmpRes : SepProp}
    {cur : List α} {i j : Nat}
    (hInd : ext.callsInd cmpAddr 1 (qsortCmpV4Spec E esPtr dqEs cmpRes cur i j))
    (args : List Val) :
    (qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j).pre args ⊢
      wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := qsortWrap_l1, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 args
        ((qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j).post args) := by
  dsimp only [qsortWrapV4Spec]
  refine pure_sepConj_elim_left fun ⟨hArgs, hi, hj, hbnd⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_enter
  prog_steps
  refine ProofLib.V4.Tactics.wpTerm_tailCallInd_erased
    (A := progArch arm64V4Arch .erased
      (MidProg.add MidProg.empty 0 { fn := qsortWrap_l1, cc := 0 })
      ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (tgt := cmpAddr) (spec := qsortCmpV4Spec E esPtr dqEs cmpRes cur i j) (F := emp)
    rfl hInd ?_ ?_
  · show (ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes) ⊢
      ((qsortCmpV4Spec E esPtr dqEs cmpRes cur i j).pre _ ∗ emp)
    rw [sepConj_emp]
    dsimp only [qsortCmpV4Spec, envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_intro_left ⟨rfl, hi, hj, hbnd⟩ (Entails.refl _)
  · intro rets
    show ((qsortCmpV4Spec E esPtr dqEs cmpRes cur i j).post _ rets ∗ emp) ⊢ _
    rw [sepConj_emp]
    exact Entails.refl _

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 Tier-0 `MidProg` proof for `qsort_wrap`
    (`4` insns, `0` relocations, indirect tail-call `br x2`, `stackNeed := max 16 cmpStack`). -/
theorem qsortWrap_codeAtom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (esPtr cmpAddr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j cmpStack : Nat)
    (hcmp : AbiCallOk onExit cmpAddr ctx (qsortCmpSpec E esPtr dqEs cmpRes cur i j cmpStack) .sysv)
    (hMatch : matchesNoRelocAtom qsortWrapCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (qsortWrapSpec E esPtr cmpAddr dqEs cmpRes cur i j cmpStack) .sysv := by
  let ext : Arm64EnvCtx := {
    symAddr := fun _ => pl.atomAddr atom.id
    calls := fun _ _ _ => False
    callsInd := fun tgt ccId sp =>
      tgt = cmpAddr ∧ ccId = 1 ∧ sp = qsortCmpV4Spec E esPtr dqEs cmpRes cur i j
    callConvs := qsortWrap_ccTable
  }
  let stackOf : SymId → Nat := fun _ => max 16 cmpStack
  have hStackEq : qsortWrap_hints.frameSize + (cmpStack - 16) = max 16 cmpStack := by
    change 16 + (cmpStack - 16) = max 16 cmpStack; omega
  have hAbiV4 : AbiCallOk onExit (ext.symAddr 0) ctx
      (V4CallSpec.toAbiSpec qsortWrap_cc (stackOf 0)
        (qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j)) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 0) (ccId := 0) (cc := qsortWrap_cc)
      (sig := CallSig.c 3 1 (max 16 cmpStack) .sysv) (fn := qsortWrap_l1)
      (spec := qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j)
      (by intro _ _ _ _ _ h; cases h)
      (by rfl)
      (by rfl)
      (fun envCtx _ hInd _ _ => by
        have hL := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds
          onExit qsortWrapCanonAtom (constAtomAddrPlacement atom.id pl) ctx
          qsortWrap_ccTable qsortWrap_cc qsortWrap_hints qsortWrap_l1 envCtx
          (cmpStack - 16) (fun _ => 0)
          (by rfl)
          (by intro l hl; exact hl)
          qsortWrap_noTls
          (Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch))
          (Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs (by intro _ h; cases h)))
          qsortWrap_atom_ok
          (by intro _ h; cases h)
          (by intro _ h; cases h)
          (by intro _ _ _ _ h; cases h)
          (hIndCalls := fun desc calleeCc targetPc sp hDesc hLookup hCall => by
            rw [hInd] at hCall
            rcases hCall with ⟨rfl, _, rfl⟩
            simp only [qsortWrap_hints, List.mem_singleton] at hDesc
            subst hDesc
            have hCcEq : calleeCc = qsortCmpCc := by
              have : qsortWrap_ccTable.lookup 1 = some qsortCmpCc := rfl
              rw [this] at hLookup; exact (Option.some.inj hLookup).symm
            subst hCcEq
            refine ⟨cmpStack, CallSig.c 2 1 cmpStack .sysv, ?_, rfl, ?_⟩
            · simp only [qsortWrap_hints, ↓reduceIte]; omega
            · exact fnSpecAt_qsortCmpV4Spec E rfl hcmp)).forget
        simpa only [constAtomAddrPlacement, hStackEq, ext, stackOf] using hL)
      (qsortWrap_wp E ⟨rfl, rfl, rfl⟩)
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec qsortWrap_cc (max 16 cmpStack)
      (qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j))
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hAbiV4
  · change (⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
        rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
        rb.x2 = cmpAddr ∧ i < cur.length ∧ j < cur.length ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
      ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes) ⊢
      (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
          [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
           Val.int .w64 cmpAddr] ∧
        i < cur.length ∧ j < cur.length ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
      ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes)
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hi, hj, hbnd⟩ =>
      pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hi, hj, hbnd⟩ (Entails.refl _)
  · change (∃ₛ ret : BitVec 64,
        ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 ret] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
        ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes) ⊢
      (⌜∀ (hi : i < cur.length) (hj : j < cur.length),
          (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
        ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes)
    refine sepExists_elim fun ret => pure_sepConj_elim_left fun ⟨hRet, hSlt⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hRet
    subst hRet
    exact pure_sepConj_intro_left hSlt (Entails.refl _)

/-- Canonical-atom ProofLib V5 proof for `qsort_wrap`. -/
theorem qsortWrap_canon_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded qsortWrapCanonAtom pl)
    (esPtr cmpAddr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j cmpStack : Nat)
    (hcmp : AbiCallOk onExit cmpAddr ctx (qsortCmpSpec E esPtr dqEs cmpRes cur i j cmpStack) .sysv) :
    AbiCallOk onExit (pl.atomAddr qsortWrapCanonAtom.id) ctx
      (qsortWrapSpec E esPtr cmpAddr dqEs cmpRes cur i j cmpStack) .sysv :=
  qsortWrap_codeAtom_ok E hcode esPtr cmpAddr dqEs cmpRes cur i j cmpStack hcmp qsortWrap_matches_canon

/-- `QsortIds`-parametric ProofLib V5 proof for `qsort_wrap`. -/
theorem qsortWrap_atom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ids : QsortIds}
    (hcode : ctx ⊢ CodeAtomLoaded (qsortWrapAtomOf ids) pl)
    (esPtr cmpAddr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j cmpStack : Nat)
    (hcmp : AbiCallOk onExit cmpAddr ctx (qsortCmpSpec E esPtr dqEs cmpRes cur i j cmpStack) .sysv) :
    AbiCallOk onExit (pl.atomAddr ids.qsortWrap) ctx
      (qsortWrapSpec E esPtr cmpAddr dqEs cmpRes cur i j cmpStack) .sysv :=
  qsortWrap_codeAtom_ok E hcode esPtr cmpAddr dqEs cmpRes cur i j cmpStack hcmp
    (qsortWrap_matches_atomOf ids)

end

/-! ## 2. Pure Helpers for `breakPatterns` -/

private theorem bv64_sub_ofNat_eq {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64)]

private theorem bufCell_read_u64 (base : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    (BufCell.init base dq (leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  have h := BufCell.read_init_zero base dq (leBytes64 v) .w64 (by simp) (by simp)
  rw [show MemW.w64.bytes = 8 from rfl, List.take_of_length_le (by simp)] at h
  simpa [Val.decodeLE, word64OfBytesLE_leBytes64] using h

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = AsmCore.countLeadingZeros v := by
  unfold bvClz AsmCore.countLeadingZeros
  suffices ∀ k, bvClz.go v k = AsmCore.countLeadingZeros.loop v k from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvClz.go AsmCore.countLeadingZeros.loop
    rw [ih]

private theorem bv64_64_getLsbD_ne6 {i : Nat} (hi : i ≠ 6) :
    (64#64 : BitVec 64).getLsbD i = false := by
  change (64 : Nat).testBit i = false
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hgt : 7 ≤ i
  · have hpow : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem breakPatterns_mask_bound {d : Nat} (hd8 : 8 ≤ d) (hd64 : d < 2 ^ 64) :
    let w12 : BitVec 64 :=
      BitVec.zeroExtend 64 (64#32 - BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 d - 1#64))))
    let pow2 : BitVec 64 :=
      if (w12 &&& 65535#64 &&& 64#64 != 0#64) = true then 0#64 else 1#64 <<< (w12.toNat % 64)
    ∀ x : BitVec 64, (x &&& (pow2 - 1#64)).toNat < 2 * d := by
  intro w12 pow2 x
  have hdm1 : BitVec.ofNat 64 d - 1#64 = BitVec.ofNat 64 (d - 1) :=
    bv64_sub_ofNat_eq (by omega) hd64
  have hne : BitVec.ofNat 64 (d - 1) ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d - 1 < 2 ^ 64)] at ht
    omega
  have hc_eq : bvClz (BitVec.ofNat 64 d - 1#64) = AsmCore.countLeadingZeros (BitVec.ofNat 64 (d - 1)) := by
    rw [hdm1, bvClz_eq_countLeadingZeros]
  let c := AsmCore.countLeadingZeros (BitVec.ofNat 64 (d - 1))
  have hc_lt : c < 64 := AtomSep.BV.countLeadingZeros_lt_of_ne_zero hne
  have hpow : 2 ^ (64 - 1 - c) ≤ d - 1 := by
    have h := (AtomSep.BV.countLeadingZeros_pow2_bounds hne).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d - 1 < 2 ^ 64)] at h
    exact h
  have hw12 : w12 = BitVec.ofNat 64 (64 - c) := by
    dsimp only [w12]; rw [hc_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  by_cases hc0 : c = 0
  · have h2_63 : 2 ^ 63 ≤ d - 1 := by simpa [hc0] using hpow
    have hlt := (x &&& (pow2 - 1#64)).isLt
    omega
  · have hs_le : 64 - c ≤ 63 := by omega
    have htest : (w12 &&& 65535#64 &&& 64#64 != 0#64) = false := by
      rw [hw12]
      apply Bool.eq_false_iff.mpr
      intro hne'
      have hne0 : BitVec.ofNat 64 (64 - c) &&& 65535#64 &&& 64#64 ≠ 0#64 := by
        simpa [bne_iff_ne] using hne'
      apply hne0
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi6 : i = 6
      · subst hi6
        have hbit : (BitVec.ofNat 64 (64 - c)).getLsbD 6 = false := by
          change ((64 - c) % 2 ^ 64).testBit 6 = false
          rw [Nat.mod_eq_of_lt (by omega)]
          unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
        rw [hbit]; rfl
      · simp [bv64_64_getLsbD_ne6 hi6]
    have hpow2 : pow2 = BitVec.ofNat 64 (2 ^ (64 - c)) := by
      dsimp only [pow2]
      rw [htest]; simp only [Bool.false_eq_true, ↓reduceIte, hw12]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hmod : (64 - c) % 2 ^ 64 % 64 = 64 - c := by omega
      rw [hmod, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_le; omega)]
    have hmask : pow2 - 1#64 = BitVec.ofNat 64 (2 ^ (64 - c) - 1) := by
      rw [hpow2]
      exact bv64_sub_ofNat_eq (Nat.two_pow_pos (64 - c)) (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_le; omega)
    rw [hmask, and_two_pow_sub_one_toNat x hs_le]
    have hmod_lt : x.toNat % 2 ^ (64 - c) < 2 ^ (64 - c) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2pow : 2 ^ (64 - c) = 2 * 2 ^ (64 - 1 - c) := by
      rw [show 64 - c = (64 - 1 - c) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

private theorem breakPatterns_madd_other_eq64 (esPtr rV : BitVec 64) {elemSize a b : Nat}
    (hab : a ≤ b) (hb : b < 2 ^ 64) (hr : rV.toNat < 2 * (b - a)) :
    esPtr + (rV + BitVec.ofNat 64 a -
      if rV.ult (BitVec.ofNat 64 (b - a)) = true then 0#64 else BitVec.ofNat 64 (b - a)) *
        BitVec.ofNat 64 elemSize =
    esPtr + BitVec.ofNat 64 (elemSize * breakPatternsOther a b rV.toNat) := by
  have _ := hr
  unfold breakPatternsOther
  have hlt_iff : rV.ult (BitVec.ofNat 64 (b - a)) = true ↔ rV.toNat < b - a := by
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrv : BitVec.ofNat 64 rV.toNat = rV := by simp
  by_cases hult : rV.ult (BitVec.ofNat 64 (b - a)) = true
  · have hlt : rV.toNat < b - a := hlt_iff.mp hult
    simp only [hult, hlt, ↓reduceIte, BitVec.sub_zero]
    have hsum : rV + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + rV.toNat) := by
      conv => lhs; rw [← hrv]
      rw [← BitVec.ofNat_add, Nat.add_comm]
    rw [hsum, bv64_mul_ofNat_comm]
  · have hultF : rV.ult (BitVec.ofNat 64 (b - a)) = false := Bool.eq_false_iff.mpr hult
    have hlt : ¬ (rV.toNat < b - a) := fun h => hult (hlt_iff.mpr h)
    simp only [hultF, Bool.false_eq_true, hlt, ↓reduceIte]
    have hdiff : rV + BitVec.ofNat 64 a - BitVec.ofNat 64 (b - a) =
        BitVec.ofNat 64 (a + rV.toNat - (b - a)) := by
      have hadd : BitVec.ofNat 64 (a + rV.toNat - (b - a)) + BitVec.ofNat 64 (b - a) =
          rV + BitVec.ofNat 64 a := by
        rw [← BitVec.ofNat_add, show a + rV.toNat - (b - a) + (b - a) = rV.toNat + a by omega,
          BitVec.ofNat_add, hrv]
      rw [← hadd]; bv_omega
    rw [hdiff, bv64_mul_ofNat_comm]

private theorem elem_off_lt {s r j n : Nat} (hr : r < n) (hj : j < s) : s * r + j < s * n := by
  have hle : s * (r + 1) ≤ s * n := Nat.mul_le_mul_left s hr
  rw [Nat.mul_succ] at hle; omega

private theorem rowsBytes_getElem {α : Type} (E : QsortElem α) (cur : List α)
    {r j : Nat} (hr : r < cur.length) (hj : j < E.elemSize) :
    (E.rowsBytes cur)[E.elemSize * r + j]'(by rw [E.rowsBytes_length]; exact elem_off_lt hr hj) =
      (E.toBytes (cur[r]'hr))[j]'(by rw [E.toBytes_len]; exact hj) := by
  have hread := E.rowsBytes_read_row cur hr
  have hlen : (readSlice (E.rowsBytes cur) (E.elemSize * r) E.elemSize).length = E.elemSize := by
    rw [hread, E.toBytes_len]
  have hj1 : j < (readSlice (E.rowsBytes cur) (E.elemSize * r) E.elemSize).length := by omega
  have hget : (readSlice (E.rowsBytes cur) (E.elemSize * r) E.elemSize)[j]'hj1 =
      (E.toBytes (cur[r]'hr))[j]'(by rw [E.toBytes_len]; exact hj) := by
    simp [hread]
  rw [← hget]
  simp only [readSlice, List.getElem_take, List.getElem_drop]

/-- Invariant for the byte-by-byte swap of rows `idx` and `other` after `k` bytes (`0 ≤ k ≤ E.elemSize`).
    Handles both `idx ≠ other` and `idx = other` uniformly. -/
private def SwapRowPrefix {α : Type} (E : QsortElem α) (cur : List α) (idx other k : Nat)
    (bs : List (BitVec 8)) : Prop :=
  bs.length = E.elemSize * cur.length ∧
  ∀ p < E.elemSize * cur.length,
    bs.getD p 0#8 =
      if p / E.elemSize = idx ∧ p % E.elemSize < k then
        (E.rowsBytes cur).getD (E.elemSize * other + p % E.elemSize) 0#8
      else if p / E.elemSize = other ∧ p % E.elemSize < k then
        (E.rowsBytes cur).getD (E.elemSize * idx + p % E.elemSize) 0#8
      else
        (E.rowsBytes cur).getD p 0#8

private theorem swapRowPrefix_init {α : Type} (E : QsortElem α) (cur : List α) (idx other : Nat) :
    SwapRowPrefix E cur idx other 0 (E.rowsBytes cur) := by
  refine ⟨E.rowsBytes_length cur, fun p _ => ?_⟩
  simp

private theorem swapRowPrefix_getElem_at {α : Type} {E : QsortElem α} {cur : List α}
    {idx other k : Nat} {bs : List (BitVec 8)}
    (hinv : SwapRowPrefix E cur idx other k bs)
    {r : Nat} (hr : r < cur.length) (hk : k < E.elemSize) :
    bs[E.elemSize * r + k]'(by rw [hinv.1]; exact elem_off_lt hr hk) =
      (E.rowsBytes cur)[E.elemSize * r + k]'(by rw [E.rowsBytes_length]; exact elem_off_lt hr hk) := by
  have hlt : E.elemSize * r + k < E.elemSize * cur.length := elem_off_lt hr hk
  have h1 : bs[E.elemSize * r + k]'(by rw [hinv.1]; exact hlt) = bs.getD (E.elemSize * r + k) 0#8 := by
    simp [List.getD_eq_getElem?_getD, hinv.1, hlt]
  have h2 : (E.rowsBytes cur)[E.elemSize * r + k]'(by rw [E.rowsBytes_length]; exact hlt) =
      (E.rowsBytes cur).getD (E.elemSize * r + k) 0#8 := by
    simp [List.getD_eq_getElem?_getD, E.rowsBytes_length, hlt]
  rw [h1, h2, hinv.2 _ hlt]
  have hmod : (E.elemSize * r + k) % E.elemSize = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp [hmod]

private theorem swapRowPrefix_step {α : Type} {E : QsortElem α} {cur : List α}
    {idx other k : Nat} {bs : List (BitVec 8)}
    (hinv : SwapRowPrefix E cur idx other k bs)
    (hidx : idx < cur.length) (hoth : other < cur.length) (hk : k < E.elemSize) :
    let o1 := E.elemSize * idx + k
    let o2 := E.elemSize * other + k
    let b2 := bs[o2]'(by rw [hinv.1]; exact elem_off_lt hoth hk)
    let b1 := bs[o1]'(by rw [hinv.1]; exact elem_off_lt hidx hk)
    SwapRowPrefix E cur idx other (k + 1) ((bs.set o1 b2).set o2 b1) := by
  intro o1 o2 b2 b1
  have ho1 : o1 < E.elemSize * cur.length := elem_off_lt hidx hk
  have ho2 : o2 < E.elemSize * cur.length := elem_off_lt hoth hk
  have hb1 : b1 = (E.rowsBytes cur).getD o1 0#8 := by
    dsimp only [b1, o1]
    rw [swapRowPrefix_getElem_at hinv hidx hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact ho1), Option.getD_some]
  have hb2 : b2 = (E.rowsBytes cur).getD o2 0#8 := by
    dsimp only [b2, o2]
    rw [swapRowPrefix_getElem_at hinv hoth hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact ho2), Option.getD_some]
  have hs_pos : 0 < E.elemSize := by have := E.elemSize_pos; omega
  have hlen' : ((bs.set o1 b2).set o2 b1).length = E.elemSize * cur.length := by
    simp [hinv.1]
  refine ⟨hlen', fun p hp => ?_⟩
  have hdiv_mod : E.elemSize * (p / E.elemSize) + p % E.elemSize = p := Nat.div_add_mod p E.elemSize
  have hp_get : ((bs.set o1 b2).set o2 b1).getD p 0#8 =
      ((bs.set o1 b2).set o2 b1)[p]'(by rw [hlen']; exact hp) := by
    simp [List.getD_eq_getElem?_getD, hlen', hp]
  rw [hp_get, List.getElem_set]
  by_cases hp2 : o2 = p
  · subst hp2
    have hdiv2 : o2 / E.elemSize = other := by
      dsimp only [o2]; rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod2 : o2 % E.elemSize = k := by
      dsimp only [o2]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [↓reduceIte, hb1, hdiv2, hmod2, Nat.lt_succ_self, and_true]
    by_cases hio : other = idx
    · subst hio; simp [o1]
    · simp [hio, o1]
  · simp only [hp2, ↓reduceIte, List.getElem_set]
    by_cases hp1 : o1 = p
    · subst hp1
      have hdiv1 : o1 / E.elemSize = idx := by
        dsimp only [o1]; rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod1 : o1 % E.elemSize = k := by
        dsimp only [o1]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp only [↓reduceIte, hb2, hdiv1, hmod1, Nat.lt_succ_self, and_true, o2]
    · simp only [hp1, ↓reduceIte]
      have hprev : bs[p]'(by rw [hinv.1]; exact hp) = bs.getD p 0#8 := by
        simp [List.getD_eq_getElem?_getD, hinv.1, hp]
      rw [hprev, hinv.2 p hp]
      have hne1 : ¬ (p / E.elemSize = idx ∧ p % E.elemSize = k) := by
        rintro ⟨hd, hm⟩; apply hp1; dsimp only [o1]; rw [← hd, ← hm, hdiv_mod]
      have hne2 : ¬ (p / E.elemSize = other ∧ p % E.elemSize = k) := by
        rintro ⟨hd, hm⟩; apply hp2; dsimp only [o2]; rw [← hd, ← hm, hdiv_mod]
      have hiff1 : (p / E.elemSize = idx ∧ p % E.elemSize < k + 1) ↔
          (p / E.elemSize = idx ∧ p % E.elemSize < k) := by omega
      have hiff2 : (p / E.elemSize = other ∧ p % E.elemSize < k + 1) ↔
          (p / E.elemSize = other ∧ p % E.elemSize < k) := by omega
      simp only [hiff1, hiff2]

private theorem swapRowPrefix_finish {α : Type} {E : QsortElem α} {cur : List α}
    {idx other : Nat} {bs : List (BitVec 8)}
    (hinv : SwapRowPrefix E cur idx other E.elemSize bs)
    (hidx : idx < cur.length) (hoth : other < cur.length) :
    bs = E.rowsBytes (listSwap cur idx other) := by
  have hs_pos : 0 < E.elemSize := by have := E.elemSize_pos; omega
  apply List.ext_getElem
  · rw [hinv.1, E.rowsBytes_length, listSwap_length]
  · intro p hp1 hp2
    have hp : p < E.elemSize * cur.length := by rw [← hinv.1]; exact hp1
    have hmod_lt : p % E.elemSize < E.elemSize := Nat.mod_lt p hs_pos
    have hdiv_lt : p / E.elemSize < cur.length := by
      rcases Nat.lt_or_ge (p / E.elemSize) cur.length with hlt | h1
      · exact hlt
      · exfalso
        have h2 : E.elemSize * cur.length ≤ E.elemSize * (p / E.elemSize) :=
          Nat.mul_le_mul_left E.elemSize h1
        have h3 := Nat.div_add_mod p E.elemSize
        omega
    have hdiv_mod : E.elemSize * (p / E.elemSize) + p % E.elemSize = p := Nat.div_add_mod p E.elemSize
    have hL : bs[p]'hp1 = bs.getD p 0#8 := by simp [List.getD_eq_getElem?_getD, hinv.1, hp]
    rw [hL, hinv.2 p hp]
    have hR : (E.rowsBytes (listSwap cur idx other))[p]'hp2 =
        (E.toBytes ((listSwap cur idx other)[p / E.elemSize]'(by simp [hdiv_lt])))[p % E.elemSize]'
          (by rw [E.toBytes_len]; exact hmod_lt) := by
      have h := rowsBytes_getElem E (listSwap cur idx other) (r := p / E.elemSize)
        (j := p % E.elemSize) (by simp [hdiv_lt]) hmod_lt
      simpa only [hdiv_mod] using h
    rw [hR, listSwap_getElem cur hidx hoth hdiv_lt]
    simp only [hmod_lt, and_true]
    by_cases hdi : p / E.elemSize = idx
    · simp only [hdi, ↓reduceIte]
      by_cases hio : idx = other
      · subst hio
        simp only [↓reduceIte]
        have ho := elem_off_lt hidx hmod_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact ho)]
        exact rowsBytes_getElem E cur hidx hmod_lt
      · simp only [hio, ↓reduceIte]
        have ho := elem_off_lt hoth hmod_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact ho)]
        exact rowsBytes_getElem E cur hoth hmod_lt
    · simp only [hdi, ↓reduceIte]
      by_cases hdo : p / E.elemSize = other
      · simp only [hdo, ↓reduceIte]
        have ho := elem_off_lt hidx hmod_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact ho)]
        exact rowsBytes_getElem E cur hidx hmod_lt
      · simp only [hdo, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [E.rowsBytes_length]; exact hp),
          Option.getD_some]
        have h := rowsBytes_getElem E cur hdiv_lt hmod_lt
        simpa only [hdiv_mod] using h

/-! ## 3. `breakPatterns` Loop & Entry Proofs (Tier 1 `BufReaches`, `Mem2RegPlan.empty`) -/

private theorem breakPatterns_inner_loop {α : Type} (E : QsortElem α)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (esPtr ctxPtr : BitVec 64) (dqCtx : Dfrac) (cur : List α)
    (aV dV midV idxV maskV ptrIdxV seed' : BitVec 64)
    (idx other : Nat) (hidx : idx < cur.length) (hoth : other < cur.length)
    (hlen64 : E.elemSize * cur.length ≤ 2 ^ 64)
    (Stop : StepOutcome → BufMem → Prop)
    (hCont : BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop
      6
      [.int .w64 aV, .int .w64 dV, .int .w64 midV, .int .w64 idxV,
       .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 maskV,
       .int .w64 esPtr, .int .w64 ptrIdxV, .int .w64 seed']
      []
      [.init esPtr .full (E.rowsBytes (listSwap cur idx other)),
       .init ctxPtr dqCtx (leBytes64 esPtr),
       .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))]) :
    ∀ (rem k : Nat) (bs : List (BitVec 8)),
      rem + k = E.elemSize →
      1 ≤ rem →
      SwapRowPrefix E cur idx other k bs →
      BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop
        5
        [.int .w64 aV, .int .w64 dV, .int .w64 midV, .int .w64 idxV,
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 maskV,
         .int .w64 esPtr, .int .w64 ptrIdxV, .int .w64 seed',
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * other + k)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idx + k)),
         .int .w64 (BitVec.ofNat 64 rem)]
        []
        [.init esPtr .full bs,
         .init ctxPtr dqCtx (leBytes64 esPtr),
         .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 _; omega
  | succ rem' ih =>
    intro k bs hSum _ hInv
    have hk : k < E.elemSize := by omega
    have hBsLen : bs.length ≤ 2 ^ 64 := by rw [hInv.1]; exact hlen64
    have ho1 : E.elemSize * idx + k < bs.length := by rw [hInv.1]; exact elem_off_lt hidx hk
    have ho2 : E.elemSize * other + k < bs.length := by rw [hInv.1]; exact elem_off_lt hoth hk
    let b2 := bs[E.elemSize * other + k]'ho2
    let b1 := bs[E.elemSize * idx + k]'ho1
    let bs1 := bs.set (E.elemSize * idx + k) b2
    let bs2 := bs1.set (E.elemSize * other + k) b1
    have hInvNext : SwapRowPrefix E cur idx other (k + 1) bs2 :=
      swapRowPrefix_step hInv hidx hoth hk
    buf_enter
    buf_load 0
    · exact BufCell.read_init_w8 esPtr .full bs (E.elemSize * other + k) hBsLen ho2
    buf_load 0
    · exact BufCell.read_init_w8 esPtr .full bs (E.elemSize * idx + k) hBsLen ho1
    buf_pure 4
    buf_store 0
    · exact BufCell.write_init_w8 esPtr bs (E.elemSize * idx + k) b2 hBsLen ho1
    buf_pure 2
    buf_store 0
    · exact BufCell.write_init_w8 esPtr bs1 (E.elemSize * other + k) b1
        (by simp [bs1, hBsLen]) (by simp [bs1, ho2])
    buf_pure 2
    have hRemSub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' :=
      bv64_sub_ofNat_eq (by omega) (by have := E.elemSize_lt; omega)
    have hRemLt : rem' < 2 ^ 64 := by have := E.elemSize_lt; omega
    have hP1 : esPtr + BitVec.ofNat 64 (E.elemSize * idx + k) + 1#64 =
        esPtr + BitVec.ofNat 64 (E.elemSize * idx + (k + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hP2 : esPtr + BitVec.ofNat 64 (E.elemSize * other + k) + 1#64 =
        esPtr + BitVec.ofNat 64 (E.elemSize * other + (k + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [hRemSub, hP1, hP2]
    cases rem' with
    | zero =>
      have hNe1 : (BitVec.ofNat 64 (0 + 1) != 1#64) = false := by decide
      rw [hNe1]
      buf_branch
      · contradiction
      · have hEq : bs2 = E.rowsBytes (listSwap cur idx other) := by
          have hkEnd : k + 1 = E.elemSize := by omega
          rw [hkEnd] at hInvNext
          exact swapRowPrefix_finish hInvNext hidx hoth
        simpa only [bs2, bs1, b1, b2, hEq, List.singleton_append] using hCont
    | succ r =>
      have hNe1 : (BitVec.ofNat 64 (r + 1 + 1) != 1#64) = true := by
        apply bne_iff_ne.mpr
        intro h1
        have ht := congrArg BitVec.toNat h1
        have hlt2 : r + 1 + 1 < 2 ^ 64 := by have := E.elemSize_lt; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at ht
        omega
      rw [hNe1]
      buf_branch
      · exact ih (k + 1) bs2 (by omega) (by omega) hInvNext
      · contradiction

private theorem breakPatterns_outer_step {α : Type} (E : QsortElem α)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (esPtr ctxPtr : BitVec 64) (dqCtx : Dfrac)
    (a b mid idx : Nat) (cur : List α) (maskV seed : BitVec 64)
    (hab : a ≤ b) (hb64 : b < 2 ^ 64) (hIdxLt : idx < cur.length)
    (hbCur : b ≤ cur.length) (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hMask : ∀ x : BitVec 64, (x &&& maskV).toNat < 2 * (b - a))
    (Stop : StepOutcome → BufMem → Prop)
    (hCont :
      BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop
        6
        [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 (b - a)),
         .int .w64 (BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 maskV,
         .int .w64 esPtr, .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idx)),
         .int .w64 (xorshift64Step seed)]
        []
        [.init esPtr .full (E.rowsBytes (listSwap cur idx (breakPatternsOther a b (xorshift64Step seed &&& maskV).toNat))),
         .init ctxPtr dqCtx (leBytes64 esPtr),
         .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))]) :
    BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64 Stop
      4
      [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 (b - a)),
       .int .w64 (BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 maskV,
       .int .w64 esPtr, .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idx)),
       .int .w64 seed]
      []
      [.init esPtr .full (E.rowsBytes cur),
       .init ctxPtr dqCtx (leBytes64 esPtr),
       .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))] := by
  let seed' := xorshift64Step seed
  let rV := seed' &&& maskV
  let other := breakPatternsOther a b rV.toNat
  have hrBnd : rV.toNat < 2 * (b - a) := hMask seed'
  have hOthBnd : a ≤ other ∧ other < b := breakPatternsOther_bounds hrBnd
  have hOthLt : other < cur.length := by omega
  buf_enter
  buf_pure 24
  buf_br
  have hPtrOth :
      esPtr + (rV + BitVec.ofNat 64 a -
        if rV.ult (BitVec.ofNat 64 (b - a)) = true then 0#64 else BitVec.ofNat 64 (b - a)) *
          BitVec.ofNat 64 E.elemSize =
      esPtr + BitVec.ofNat 64 (E.elemSize * other) :=
    breakPatterns_madd_other_eq64 esPtr rV hab hb64 hrBnd
  simp only [show seed ^^^ seed <<< 13 ^^^ (seed ^^^ seed <<< 13) >>> 7 ^^^
    (seed ^^^ seed <<< 13 ^^^ (seed ^^^ seed <<< 13) >>> 7) <<< 17 = seed' from rfl]
  rw [show esPtr + ((seed' &&& maskV) + BitVec.ofNat 64 a -
        if (seed' &&& maskV).ult (BitVec.ofNat 64 (b - a)) = true then 0#64 else BitVec.ofNat 64 (b - a)) *
          BitVec.ofNat 64 E.elemSize =
      esPtr + BitVec.ofNat 64 (E.elemSize * other + 0) by simpa [rV] using hPtrOth]
  rw [show esPtr + BitVec.ofNat 64 (E.elemSize * idx) =
      esPtr + BitVec.ofNat 64 (E.elemSize * idx + 0) by simp]
  refine breakPatterns_inner_loop E symAddr ab esPtr ctxPtr dqCtx cur
    (BitVec.ofNat 64 a) (BitVec.ofNat 64 (b - a)) (BitVec.ofNat 64 mid)
    (BitVec.ofNat 64 idx) maskV (esPtr + BitVec.ofNat 64 (E.elemSize * idx + 0)) seed'
    idx other hIdxLt hOthLt (by omega) Stop ?_ E.elemSize 0 (E.rowsBytes cur) (by omega) E.elemSize_pos
    (swapRowPrefix_init E cur idx other)
  simpa only [Nat.add_zero] using hCont

private theorem breakPatterns_outer_loop {α : Type} (E : QsortElem α)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (esPtr ctxPtr : BitVec 64) (dqCtx : Dfrac)
    (a b mid : Nat) (hab : a ≤ b) (hb64 : b < 2 ^ 64)
    (hMidHi : mid + 4 ≤ b)
    (maskV : BitVec 64) (hMask : ∀ x : BitVec 64, (x &&& maskV).toNat < 2 * (b - a)) :
    ∀ (n idx : Nat) (cur : List α) (seed : BitVec 64),
      a ≤ idx → idx + n = mid + 1 →
      b ≤ cur.length →
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 →
      ∃ cur' : List α, SlicePerm cur cur' a b ∧
        BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64
          (fun out m' =>
            (∃ nrs, out = .ret [] nrs) ∧
            m' = [.init esPtr .full (E.rowsBytes cur'),
                  .init ctxPtr dqCtx (leBytes64 esPtr),
                  .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))])
          4
          [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 (b - a)),
           .int .w64 (BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 idx),
           .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 maskV,
           .int .w64 esPtr, .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * idx)),
           .int .w64 seed]
          []
          [.init esPtr .full (E.rowsBytes cur),
           .init ctxPtr dqCtx (leBytes64 esPtr),
           .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))] := by
  intro n
  induction n with
  | zero =>
    intro idx cur seed hIdxLo hIdxEq hbCur hbnd
    let seed' := xorshift64Step seed
    let other := breakPatternsOther a b (seed' &&& maskV).toNat
    have hOthBnd := breakPatternsOther_bounds (hMask seed')
    let cur1 := listSwap cur idx other
    refine ⟨cur1, SlicePerm.of_listSwap hIdxLo (by omega) hOthBnd.1 hOthBnd.2 hbCur, ?_⟩
    refine breakPatterns_outer_step E symAddr ab esPtr ctxPtr dqCtx a b mid idx cur maskV seed
      hab hb64 (by omega) hbCur hbnd hMask _ ?_
    buf_enter; buf_pure 8
    have hUleF : (BitVec.ofNat 64 idx).ule (BitVec.ofNat 64 mid) = false :=
      Bool.eq_false_iff.mpr (fun h => by
        rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega)
    rw [hUleF]; buf_branch
    · contradiction
    · buf_enter; buf_br; buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
  | succ n' ih =>
    intro idx cur seed hIdxLo hIdxEq hbCur hbnd
    let seed' := xorshift64Step seed
    let other := breakPatternsOther a b (seed' &&& maskV).toNat
    have hOthBnd := breakPatternsOther_bounds (hMask seed')
    let cur1 := listSwap cur idx other
    have hSp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap hIdxLo (by omega) hOthBnd.1 hOthBnd.2 hbCur
    obtain ⟨cur', hSp2, hRest⟩ := ih (idx + 1) cur1 seed' (by omega) (by omega)
      (by simpa [cur1] using hbCur) (by simpa [cur1] using hbnd)
    refine ⟨cur', hSp1.trans hSp2, ?_⟩
    refine breakPatterns_outer_step E symAddr ab esPtr ctxPtr dqCtx a b mid idx cur maskV seed
      hab hb64 (by omega) hbCur hbnd hMask _ ?_
    buf_enter; buf_pure 8
    have hUleT : (BitVec.ofNat 64 idx).ule (BitVec.ofNat 64 mid) = true := by
      rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hIdxAdd : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
      (BitVec.ofNat_add idx 1).symm
    have hPtrAdd : esPtr + BitVec.ofNat 64 (E.elemSize * idx) + BitVec.ofNat 64 E.elemSize =
        esPtr + BitVec.ofNat 64 (E.elemSize * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    rw [hUleT, hIdxAdd, hPtrAdd]; buf_branch
    · exact hRest
    · contradiction

private theorem breakPatterns_bufReaches {α : Type} (E : QsortElem α)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (esPtr ctxPtr : BitVec 64) (dqCtx : Dfrac) (cur : List α) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ cur.length) (hlen : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64) :
    ∃ cur' : List α, SlicePerm cur cur' a b ∧
      BufReaches (promoteFn breakPatterns_l2 Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' =>
          (∃ nrs, out = .ret [] nrs) ∧
          m' = [.init esPtr .full (E.rowsBytes cur'),
                .init ctxPtr dqCtx (leBytes64 esPtr),
                .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))])
        breakPatterns_l2.entry
        [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 ctxPtr]
        (initRegs Mem2RegPlan.empty)
        [.init esPtr .full (E.rowsBytes cur),
         .init ctxPtr dqCtx (leBytes64 esPtr),
         .init (ctxPtr + 8#64) dqCtx (leBytes64 (BitVec.ofNat 64 E.elemSize))] := by
  have hb64 : b < 2 ^ 64 := by omega
  have hDiff : BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) :=
    bv64_sub_ofNat_eq hab hb64
  by_cases hlt8 : b - a < 8
  · refine ⟨cur, SlicePerm.refl cur a b, ?_⟩
    buf_enter
    buf_pure 8
    have hUle : (BitVec.ofNat 64 b - BitVec.ofNat 64 a).ule 7#64 = true := by
      rw [hDiff, BitVec.ule_iff_le, BitVec.le_def]; simp; omega
    rw [hUle]
    buf_branch
    · buf_enter; buf_ret; exact ⟨⟨[], rfl⟩, rfl⟩
    · contradiction
  · have h8 : 8 ≤ b - a := by omega
    let mid := a + 2 * ((b - a) / 4)
    have hMidBnd : a + 4 ≤ mid ∧ mid + 4 ≤ b := breakPatterns_mid_bounds h8
    let w12 : BitVec 64 :=
      BitVec.zeroExtend 64 (64#32 - BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 (b - a) - 1#64))))
    let pow2 : BitVec 64 :=
      if (w12 &&& 65535#64 &&& 64#64 != 0#64) = true then 0#64 else 1#64 <<< (w12.toNat % 64)
    let maskV : BitVec 64 := pow2 - 1#64
    have hMask : ∀ x : BitVec 64, (x &&& maskV).toNat < 2 * (b - a) :=
      breakPatterns_mask_bound h8 (by omega)
    obtain ⟨cur', hSp, hLoop⟩ := breakPatterns_outer_loop E symAddr ab esPtr ctxPtr dqCtx
      a b mid hab hb64 hMidBnd.2 maskV hMask
      2 (mid - 1) cur (BitVec.ofNat 64 (b - a)) (by omega) (by omega) hb hbnd
    refine ⟨cur', hSp, ?_⟩
    buf_enter
    buf_pure 8
    have hUle : (BitVec.ofNat 64 b - BitVec.ofNat 64 a).ule 7#64 = false := by
      rw [hDiff]
      exact Bool.eq_false_iff.mpr (fun h => by rw [BitVec.ule_iff_le, BitVec.le_def] at h; simp at h; omega)
    rw [hUle]
    buf_branch
    · contradiction
    · buf_enter
      buf_pure 16
      have hMid : BitVec.ofNat 64 a + (BitVec.ofNat 64 b - BitVec.ofNat 64 a) >>> 2 <<< 1 =
          BitVec.ofNat 64 mid := by
        rw [hDiff]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have : (b - a) / 2 ^ 2 * 2 ^ 1 = 2 * ((b - a) / 4) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : 2 * ((b - a) / 4) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64)]
      have hMidM1 : BitVec.ofNat 64 mid - 1#64 = BitVec.ofNat 64 (mid - 1) :=
        bv64_sub_ofNat_eq (by omega) (by omega)
      have hMidP1 : BitVec.ofNat 64 mid + 1#64 = BitVec.ofNat 64 (mid + 1) :=
        (BitVec.ofNat_add mid 1).symm
      have hMidUlt : ((BitVec.ofNat 64 mid + 1#64).ult (BitVec.ofNat 64 mid - 1#64)) = false := by
        rw [hMidP1, hMidM1]
        exact Bool.eq_false_iff.mpr (fun h => by
          rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega)
      rw [hMid, hMidUlt]
      buf_branch
      · contradiction
      · buf_enter
        buf_pure 16
        buf_load 2
        · exact bufCell_read_u64 (ctxPtr + 8#64) dqCtx (BitVec.ofNat 64 E.elemSize)
        buf_pure 16
        have hSzEq0 : (BitVec.ofNat 64 E.elemSize == 0#64) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h0
          have ht := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt E.elemSize_lt] at ht
          have := E.elemSize_pos; omega
        rw [hSzEq0]
        buf_branch
        · contradiction
        · buf_enter
          buf_load 1
          · exact bufCell_read_u64 ctxPtr dqCtx esPtr
          buf_pure 16
          buf_br
          rw [hDiff, hMidM1, BitVec.ofNat_mul] at *
          simpa only [BitVec.ofNat_mul, maskV, pow2, w12] using hLoop

/-! ## 4. Public `breakPatterns` Exports -/

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 Tier-1 (`BufReaches`) proof for `pdq.breakPatterns`
    (`49` insns, `0` relocations, `stackNeed := 16`). -/
theorem breakPatterns_codeAtom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac)
    (cur : List α) (a b : Nat)
    (hMatch : matchesNoRelocAtom breakPatternsCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (breakPatternsSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b) .sysv := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := breakPatterns_ccTable
  }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      breakPatterns_cc 16 .sysv breakPatterns_l2 := by
    have hL := breakPatterns_lowerSound onExit (constAtomAddrPlacement atom.id pl) ctx envCtx
      (Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch))
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
    simpa only [constAtomAddrPlacement, breakPatterns_hints] using hL
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty breakPatterns_l2) rfl (Nat.le_refl _) hLower
    (breakPatternsV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b)
    (fun rb => by
      change (⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
          a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
          esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
        ptsTo esPtr .full (E.rowsBytes cur) ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
        (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
            [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b), Val.int .w64 ctxPtr] ∧
          a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
          esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
        ptsTo esPtr .full (E.rowsBytes cur) ∗
        QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hab, hb, hlen, hbnd⟩ =>
        pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hab, hb, hlen, hbnd⟩ (Entails.refl _))
    (fun _ _ => by
      change (∃ₛ cur' : List α,
          ⌜([] : List Val) = [] ∧ SlicePerm cur cur' a b⌝ ∗
          ptsTo esPtr .full (E.rowsBytes cur') ∗
          QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx) ⊢
        (∃ₛ cur' : List α,
          ⌜SlicePerm cur cur' a b⌝ ∗
          ptsTo esPtr .full (E.rowsBytes cur') ∗
          QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx)
      refine sepExists_mono fun cur' => ?_
      refine pure_sepConj_elim_left fun ⟨_, hSp⟩ =>
        pure_sepConj_intro_left hSp (Entails.refl _))
    (fun args ab => by
      dsimp only [breakPatternsV4Spec]
      refine pure_sepConj_elim_left fun ⟨hArgs, hab, hb, hlen, hbnd⟩ => ?_
      subst hArgs
      obtain ⟨cur', hSp, hReach⟩ := breakPatterns_bufReaches E envCtx.symAddr ab esPtr ctxPtr dqCtx
        cur a b hab hb hlen hbnd
      refine bufWitness_intro (F := ptsToU64 (ctxPtr + 16#64) dqCtx wrapAddr ∗
          ptsToU64 (ctxPtr + 24#64) dqCtx cmpAddr) hReach ?_ ?_
      · simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, QsortCtxStructOwn, ptsToU64]
        sep_perm
      · refine Entails.trans ?_ (sepExists_intro _ cur')
        refine pure_sepConj_intro_left ⟨rfl, hSp⟩ ?_
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, QsortCtxStructOwn, ptsToU64]
        sep_perm)

/-- Canonical-atom ProofLib V5 proof for `pdq.breakPatterns`. -/
theorem breakPatterns_canon_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded breakPatternsCanonAtom pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac)
    (cur : List α) (a b : Nat) :
    AbiCallOk onExit (pl.atomAddr breakPatternsCanonAtom.id) ctx
      (breakPatternsSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b) .sysv :=
  breakPatterns_codeAtom_ok E hcode esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b
    breakPatterns_matches_canon

/-- `QsortIds`-parametric ProofLib V5 proof for `pdq.breakPatterns`. -/
theorem breakPatterns_atom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ids : QsortIds}
    (hcode : ctx ⊢ CodeAtomLoaded (breakPatternsAtomOf ids) pl)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac)
    (cur : List α) (a b : Nat) :
    AbiCallOk onExit (pl.atomAddr ids.breakPatterns) ctx
      (breakPatternsSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b) .sysv :=
  breakPatterns_codeAtom_ok E hcode esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b
    (breakPatterns_matches_atomOf ids)

end

end VerifiedLibraries.Musl
