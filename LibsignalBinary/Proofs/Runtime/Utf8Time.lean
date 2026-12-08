/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.Utf8Step
import GeneratedLean.VDec.SysTimeAddDecomp
import GeneratedLean.VDec.SysTimeDurationSinceDecomp
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# UTF-8 Validation & `SystemTime` Proofs (`LibsignalBinary.Proofs.Runtime.Utf8Time`)

Proves `0-sorry` contracts for `core::str::converts::from_utf8`, `Timespec::sub_timespec`
(`Ok` and full `Ok`/`Err`), `SystemTime::duration_since` (`Ok` and full `Ok`/`Err`), and
`<SystemTime as Add<Duration>>::add`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Utf8Time

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved CodeAtomLoaded StackBelow regsOwn ptsTo ptsToUninit ptsToU32 ptsToU64
  ptsTo_append ptsToUninit_add pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open GeneratedLean.VDec.SysTimeAddDecomp (
  sysTimeAddMachCFG sysTimeAddHints sysTimeAddIR sysTimeAdd_decompiled sysTimeAdd_all64
  sysTimeAdd_extractPure sysTimeAddPure sysTimeAddPureBlk0 sysTimeAddPureBlk1
  sysTimeAddPureBlk2 sysTimeAddPureBlk3 sysTimeAddPureBlk4 sysTimeAddPure_eq_some
)
open GeneratedLean.VDec.SysTimeDurationSinceDecomp (
  sysTimeDurationSinceMachCFG sysTimeDurationSinceHints sysTimeDurationSinceIR
  sysTimeDurationSince_decompiled sysTimeDurationSince_all64
)
open LibsignalBinary.Generated.Runtime (
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom
  rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom
  rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
  cst16_off30Atom
)
open LibsignalBinary.Proofs.Runtime.Defs (
  fromUtf8Sym durationSinceSym systemTimeAddSym fromUtf8Spec TimespecVal subTimespecDiff
  subTimespecPure TimespecMemOwn DurationResultOwn subTimespecOkSpec subTimespecSpec
  durationSinceOkSpec durationSinceSpec systemTimeAddPure systemTimeAddSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open VDec.Extract (regionsOwn liftFnAtom_extractPure_pairRel_sound abiCallOk_of_purePairRel_spec_conseq)
open VDec.IR (CalleeEnv IRReaches wpOps wpOps_call1 conditionHolds_CC_subPState_toNat)
open VDec.Lift (abiCallSpec abiCallSpecLocs calleeEnvOfList calleeAbiEnv_1 calleeEntryOk_abi_atom
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack liftFnAtom_abi_locs_sound)

/-! ## 1. Pure Arithmetic, Condition-Flag, and SIMD Helpers -/

@[simp]
private theorem truncate32_zeroExtend64 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v :=
  AtomSep.truncate32_zeroExtend64 v

private theorem conditionHolds_VS_addPState_eq_false {x y : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < (2 ^ 63 : Int)) :
    ConditionHolds .VS (AtomSep.addPState x y) = false := by
  dsimp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hfst : (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x + y := AtomSep.AddWithCarry_add_fst x y
  rw [hfst, BitVec.zero_add]
  have hssum : (y.signExtend 65 + x.signExtend 65).toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65),
        BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65),
        Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; omega
  have hres : (x + y).toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, hssum, hres]; exact bne_self_eq_false _

private theorem toInt_eq_toNat_of_lt_pow63 {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [show ¬ (2 * x.toNat ≥ 2 ^ 64) by omega]

private theorem conditionHolds_VC_addPState_eq_true {x y : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < (2 ^ 63 : Int)) :
    ConditionHolds .VC (AtomSep.addPState x y) = true := by
  change (!(ConditionHolds .VS (AtomSep.addPState x y))) = true
  rw [conditionHolds_VS_addPState_eq_false hlo hhi]; rfl

private theorem conditionHolds_PL_subPState_zero {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    ConditionHolds .PL (AtomSep.subPState x 0#64) = true := by
  have hfst := AtomSep.AddWithCarry_sub_fst x 0#64
  dsimp only [ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry] at hfst ⊢
  rw [hfst, BitVec.sub_zero, BitVec.msb_eq_toInt, toInt_eq_toNat_of_lt_pow63 h]; simp

private theorem timespec_ge_cset_bit0 (tSelf tOther : TimespecVal) :
    (BitVec.truncate 32
       (if (tSelf.sec == tOther.sec) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (if decide (tSelf.nsec < tOther.nsec) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
             else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
        else
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (if BitVec.slt tSelf.sec tOther.sec = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
             else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))).getLsbD 0 =
      decide (tOther.sec.toInt < tSelf.sec.toInt ∨
        (tSelf.sec = tOther.sec ∧ tOther.nsec.toNat ≤ tSelf.nsec.toNat)) := by
  by_cases hsec : tSelf.sec = tOther.sec
  · simp only [hsec, beq_self_eq_true, ↓reduceIte, Int.lt_irrefl, false_or, true_and, BitVec.lt_def]
    by_cases hn : tSelf.nsec.toNat < tOther.nsec.toNat
    · simp [hn, show ¬ (tOther.nsec.toNat ≤ tSelf.nsec.toNat) by omega]
    · simp [hn, show tOther.nsec.toNat ≤ tSelf.nsec.toNat by omega]
  · have hslt : BitVec.slt tSelf.sec tOther.sec = decide (¬ (tOther.sec.toInt < tSelf.sec.toInt)) := by
      rw [BitVec.slt_eq_decide]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      have hne : tSelf.sec.toInt ≠ tOther.sec.toInt := fun he => hsec (BitVec.eq_of_toInt_eq he); omega
    simp only [beq_eq_false_iff_ne.mpr hsec, Bool.false_eq_true, ↓reduceIte, hslt, hsec, false_and, or_false]
    by_cases hlt : tOther.sec.toInt < tSelf.sec.toInt <;> simp [hlt]

private theorem sub_sec_eq_ofNat_diff {s1 s2 : BitVec 64}
    (hge : 0 ≤ s1.toInt - s2.toInt) (hhi : s1.toInt - s2.toInt < (2 ^ 64 : Int)) :
    (0#64 - s2) + s1 = BitVec.ofNat 64 (s1.toInt - s2.toInt).toNat := by
  rw [BitVec.zero_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_sub]
  have hs1 : s1.toInt = if s1.toNat < 2 ^ 63 then (s1.toNat : Int) else (s1.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hs2 : s2.toInt = if s2.toNat < 2 ^ 63 then (s2.toNat : Int) else (s2.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have := s1.isLt; have := s2.isLt; split at hs1 <;> split at hs2 <;> omega

private theorem sub_sec_borrow_eq_ofNat_diff {s1 s2 : BitVec 64}
    (hgt : 1 ≤ s1.toInt - s2.toInt) (hhi : s1.toInt - s2.toInt < (2 ^ 64 : Int)) :
    (~~~s2) + s1 = BitVec.ofNat 64 (s1.toInt - s2.toInt - 1).toNat := by
  have hnot : ~~~s2 = (0#64 - s2) - 1#64 := by
    apply BitVec.eq_of_toNat_eq; have := s2.isLt; simp only [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hnot, BitVec.sub_eq_add_neg _ 1#64, BitVec.add_assoc, BitVec.add_comm (-1#64) s1, ← BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg, sub_sec_eq_ofNat_diff (by omega) hhi]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (s1.toInt - s2.toInt).toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (s1.toInt - s2.toInt - 1).toNat < 2 ^ 64)]; omega

private theorem leBytes128_eor_cst16_off30 (secs : BitVec 64) :
    leBytes128 ((secs ++ 0#64) ^^^ word128OfBytesLE cst16_off30Atom.bytes 0) =
      leBytes64 1#64 ++ leBytes64 secs := by
  rw [show word128OfBytesLE cst16_off30Atom.bytes 0 = (0#64 : BitVec 64) ++ 1#64 from by decide,
      show ((secs ++ (0#64 : BitVec 64)) ^^^ ((0#64 : BitVec 64) ++ 1#64)) = secs ++ (1#64 : BitVec 64) from by
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
        by_cases h : i < 64 <;> simp [h]]
  exact AtomSep.Pure.leBytes128_append secs 1#64

/-! ## 2. `<SystemTime as Add<Duration>>::add` (`systemTimeAddSpec`, VDec `PureReg`) -/

theorem system_time_add_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (t : TimespecVal) (durSecs : BitVec 64) (durNanos : BitVec 32)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr systemTimeAddSym) ctx (systemTimeAddSpec t durSecs durNanos) := by
  rw [hpl.sym_system_time_add]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  let carry : Int := if t.nsec.toNat + durNanos.toNat < 1000000000 then 0 else 1
  let preP : MachineRegs → Prop := fun rb =>
    rb.x0 = t.sec ∧ rb.x1.truncate 32 = t.nsec ∧ rb.x2 = durSecs ∧ rb.x3.truncate 32 = durNanos ∧
    t.WellFormed ∧ durNanos.toNat < 1000000000 ∧ durSecs.toNat < 2 ^ 63 ∧
    t.sec.toInt + (durSecs.toNat : Int) + carry < 2 ^ 63
  let out := systemTimeAddPure t durSecs durNanos
  let retRel : MachineRegs → BitVec 64 → BitVec 64 → Prop := fun _ r0 r1 => r0 = out.sec ∧ r1.truncate 32 = out.nsec
  have hpure := liftFnAtom_extractPure_pairRel_sound (onExit := onExit) (pl := pl) (ctx := ctx)
    rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
    sysTimeAddMachCFG sysTimeAddHints sysTimeAddIR { fn := sysTimeAddIR, maxFuel := 6 } 4
    preP (fun _ => []) retRel hcode sysTimeAdd_decompiled sysTimeAdd_all64 rfl rfl rfl sysTimeAdd_extractPure {}
    (fun rb ⟨hx0, hx1, hx2, hx3, hwf, hdn_lt, hds_lt, hsum_lt⟩ => by
      have hcarry_nn : 0 ≤ carry := by dsimp [carry]; split <;> omega
      have hdur_int : durSecs.toInt = (durSecs.toNat : Int) := toInt_eq_toNat_of_lt_pow63 hds_lt
      have ht_lo : -(2 ^ 63 : Int) ≤ t.sec.toInt := by simpa using BitVec.le_toInt t.sec
      have hadd_nanos_nat : (durNanos + t.nsec).toNat = t.nsec.toNat + durNanos.toNat := by
        unfold TimespecVal.WellFormed at hwf; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨out.sec, out.nsec.zeroExtend 64, ?_, rfl, truncate32_zeroExtend64 _⟩
      change VDec.Extract.evalPure { fn := sysTimeAddIR, maxFuel := 6 } _ [] [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] = _
      refine sysTimeAddPure_eq_some _ _ _ _ _ _ ?_
      dsimp only [sysTimeAddPure, sysTimeAddPureBlk0]
      rw [hx0, hx2, conditionHolds_VC_addPState_eq_true (by omega) (by omega), conditionHolds_PL_subPState_zero hds_lt]
      simp only [↓reduceIte, show ((0x0#32 ^^^ 0x0#32).zeroExtend 64).getLsbD 0 = false from rfl, Bool.false_eq_true,
        sysTimeAddPureBlk1, hx1, hx3, show ((0xca00#32 &&& 0xffff#32) ||| 0x3b9a0000#32 : BitVec 32) = 1000000000#32 from by decide,
        conditionHolds_CC_subPState_toNat, hadd_nanos_nat, show (1000000000#32 : BitVec 32).toNat = 1000000000 from rfl]
      by_cases hlt : t.nsec.toNat + durNanos.toNat < 1000000000
      · simp only [hlt, decide_true, ↓reduceIte, sysTimeAddPureBlk4, out, systemTimeAddPure]
        congr 2; congr 1; apply BitVec.eq_of_toNat_eq; rw [hadd_nanos_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · have hcarry1 : carry = 1 := by dsimp [carry]; simp [hlt]
        have hsum1_int : (t.sec + durSecs).toInt = t.sec.toInt + durSecs.toInt := by
          rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
        have h1_int : (1#64 : BitVec 64).toInt = 1 := rfl
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [sysTimeAddPureBlk2]
        rw [conditionHolds_VS_addPState_eq_false (x := t.sec + durSecs) (y := 1#64) (by omega) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, sysTimeAddPureBlk3, sysTimeAddPureBlk4, out, systemTimeAddPure,
          hlt, truncate32_zeroExtend64,
          show ((0x3600#32 &&& 0xffff#32) ||| 0xc4650000#32 : BitVec 32) = -1000000000#32 from by decide]
        have hnsec : (durNanos + t.nsec) + (-1000000000#32) =
            BitVec.ofNat 32 (t.nsec.toNat + durNanos.toNat - 1000000000) := by
          rw [← BitVec.sub_eq_add_neg]; apply BitVec.eq_of_toNat_eq
          have hge_bv : 1000000000#32 ≤ durNanos + t.nsec := by rw [BitVec.le_def, hadd_nanos_nat]; change 1000000000 ≤ _; omega
          rw [BitVec.toNat_sub_of_le hge_bv, hadd_nanos_nat, show (1000000000#32 : BitVec 32).toNat = 1000000000 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold TimespecVal.WellFormed at hwf; omega)]
        rw [hnsec])
  refine abiCallOk_of_purePairRel_spec_conseq (Nat.le_refl 0) (fun rb => ?_) (fun _ _ => ?_) hpure
  · dsimp only [systemTimeAddSpec, regionsOwn, preP, carry]; sep_cancel
  · dsimp only [systemTimeAddSpec, regionsOwn, retRel, out]; sep_cancel

/-! ## 3. `Timespec::sub_timespec` (`subTimespecOkSpec` & `subTimespecSpec`) -/

private theorem split_sret_pair64 (sretPtr tag secs : BitVec 64) :
    ptsTo sretPtr .full (leBytes64 tag ++ leBytes64 secs) ⊢
      ptsToU64 sretPtr .full tag ∗ ptsToU64 (sretPtr + 8#64) .full secs := by
  rw [ptsTo_append (by simp)]; exact Entails.rfl

private theorem join_sret_pair64 (sp : BitVec 64) (tag secs : BitVec 64) :
    (ptsToU64 sp .full tag ∗ ptsToU64 (sp + 8#64) .full secs) ⊢
      ptsTo sp .full (leBytes64 tag ++ leBytes64 secs) := by
  unfold ptsToU64
  rw [show sp + 8#64 = sp + BitVec.ofNat 64 (leBytes64 tag).length from rfl, ← ptsTo_append (by simp)]
  exact Entails.rfl

private def subTimespecSpecCore (stackNeed : Nat) (sretPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (tSelf tOther : TimespecVal) (P : Prop)
    (res : (BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = otherPtr ∧ tSelf.WellFormed ∧ tOther.WellFormed ∧ P⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗ TimespecMemOwn otherPtr dqOther tOther ∗ ptsToUninit sretPtr 24
  post := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗ TimespecMemOwn otherPtr dqOther tOther ∗ DurationResultOwn sretPtr res

private theorem sub_timespec_ok_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (tSelf tOther : TimespecVal) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      ctx (subTimespecSpecCore 64 sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther
        (tSelf.Ge tOther ∧ tSelf.sec.toInt - tOther.sec.toInt < (2 ^ 64 - 1 : Int))
        (.inl (subTimespecDiff tSelf tOther))) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [subTimespecSpecCore, TimespecMemOwn]
  apply Reaches.assert_pure
    (φ := rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = otherPtr ∧
      tSelf.WellFormed ∧ tOther.WellFormed ∧ tSelf.Ge tOther ∧
      tSelf.sec.toInt - tOther.sec.toInt < (2 ^ 64 - 1 : Int)) (by sep_frame)
  rintro ⟨rfl, rfl, rfl, hwf_self, hwf_other, hge, hdiff_lt⟩
  unfold TimespecVal.WellFormed at hwf_self hwf_other
  sym_stack_alloc 64; sym_steps 14; sym_branch hbr_err
  · exfalso
    have hbit := timespec_ge_cset_bit0 tSelf tOther
    unfold TimespecVal.Ge at hge; rw [decide_eq_true hge] at hbit; rw [hbit] at hbr_err; simp at hbr_err
  · sym_steps 10
    have h1e9 : BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 51712#64) &&& 18446744069414649855#64 ||| 999948288#64) =
        1000000000#32 := by decide
    sym_branch hbr_w8_lo
    · sym_steps 5; dsimp only [DurationResultOwn, subTimespecDiff]
      by_cases hle_nsec : tOther.nsec.toNat ≤ tSelf.nsec.toNat
      · have hge_sec : 0 ≤ tSelf.sec.toInt - tOther.sec.toInt := by
          unfold TimespecVal.Ge at hge; rcases hge with h | ⟨h, _⟩
          · omega
          · rw [h]; omega
        have hnanos_eq : tSelf.nsec - tOther.nsec = BitVec.ofNat 32 (tSelf.nsec.toNat - tOther.nsec.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle_nsec), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hle_nsec, ↓reduceIte, decide_eq_false (by simp [BitVec.lt_def]; omega : ¬ tSelf.nsec < tOther.nsec),
          decide_eq_true (BitVec.le_def.mpr hle_nsec), Bool.false_eq_true, truncate32_zeroExtend64]
        rw [sub_sec_eq_ofNat_diff hge_sec (by omega), hnanos_eq]
        sep_rw [split_sret_pair64 rb.x0 0#64 (BitVec.ofNat 64 (tSelf.sec.toInt - tOther.sec.toInt).toNat)]
        sym_stack_free; sym_ret
      · have hgt_sec : 1 ≤ tSelf.sec.toInt - tOther.sec.toInt := by
          unfold TimespecVal.Ge at hge; rcases hge with h | ⟨_, hn⟩
          · omega
          · exact absurd hn hle_nsec
        have hnanos_eq : (tSelf.nsec + 1000000000#32) - tOther.nsec =
            BitVec.ofNat 32 (tSelf.nsec.toNat + 1000000000 - tOther.nsec.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hle_sum : tOther.nsec ≤ tSelf.nsec + 1000000000#32 := by
            rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [BitVec.toNat_sub_of_le hle_sum, BitVec.toNat_add,
              show (1000000000#32 : BitVec 32).toNat = 1000000000 from rfl,
              Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hle_nsec, ↓reduceIte, decide_eq_true (BitVec.lt_def.mpr (by omega : tSelf.nsec.toNat < tOther.nsec.toNat)),
          decide_eq_false (by simp [BitVec.le_def]; omega : ¬ tOther.nsec ≤ tSelf.nsec), Bool.false_eq_true,
          truncate32_zeroExtend64, h1e9]
        rw [sub_sec_borrow_eq_ofNat_diff hgt_sec (by omega), hnanos_eq]
        sep_rw [split_sret_pair64 rb.x0 0#64 (BitVec.ofNat 64 (tSelf.sec.toInt - tOther.sec.toInt - 1).toNat)]
        sym_stack_free; sym_ret
    · exfalso; rw [h1e9] at hbr_w8_lo; simp only [decide_eq_false_iff_not, BitVec.lt_def] at hbr_w8_lo
      have h1e9_nat : (1000000000#32 : BitVec 32).toNat = 1000000000 := rfl
      by_cases hlt_n : tSelf.nsec.toNat < tOther.nsec.toNat
      · simp only [hlt_n, decide_true, ↓reduceIte, truncate32_zeroExtend64] at hbr_w8_lo
        have hle_sum : tOther.nsec ≤ tSelf.nsec + 1000000000#32 := by
          rw [BitVec.le_def, BitVec.toNat_add, h1e9_nat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [BitVec.toNat_sub_of_le hle_sum, BitVec.toNat_add, h1e9_nat, Nat.mod_eq_of_lt (by omega)] at hbr_w8_lo; omega
      · simp only [hlt_n, decide_false, Bool.false_eq_true, ↓reduceIte, truncate32_zeroExtend64] at hbr_w8_lo
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1e9_nat] at hbr_w8_lo; omega

theorem sub_timespec_ok_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (tSelf tOther : TimespecVal) (_hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      ctx (subTimespecOkSpec sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther) := by
  refine AbiCallOk.conseq (Nat.le_refl 64) (fun rb => ?_) (fun _ _ => ?_)
    (sub_timespec_ok_core sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hctx)
  · dsimp only [subTimespecOkSpec, subTimespecSpecCore]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, _, _, _, _, _, _, _, hwf1, hwf2, hge, hdiff⟩ =>
      pure_sepConj_intro_left ⟨hx0, hx1, hx2, hwf1, hwf2, hge, hdiff⟩ Entails.rfl
  · exact Entails.rfl

private theorem reaches_bind_regs_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

private theorem exec_abi_at_entry {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P F : SepProp} [SepPersistent ctx] (rb : MachineRegs) (cap : Nat)
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap) (hok : AbiCallOk onExit entry ctx spec)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ F)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit rb.x30 (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ F) post) :
    Reaches onExit entry P post := by
  have h1 : P ⊢ ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ (ctx ∗ F)) :=
    Entails.trans hpre (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_cancel))
  refine Reaches.mono_pre h1 (ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ F) (hok rb cap hsp hcap)) ?_)
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun rb' => ?_
  have hpure : ((⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗ (ctx ∗ F)) ⊢
      (⌜CalleeSavedPreserved rb rb'⌝ ∗ (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ F)) := by sep_cancel
  exact Reaches.mono_pre hpure (Reaches.pure_left (hcont rb'))

private theorem sub_timespec_full_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (tSelf tOther : TimespecVal) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      ctx (subTimespecSpecCore 128 sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther
        (Int.natAbs (tSelf.sec.toInt - tOther.sec.toInt) < 2 ^ 64 - 1) (subTimespecPure tSelf tOther)) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hcst_al := hpl.cst16_off30_align; have hcst_bd := hpl.cst16_off30_bound
  by_cases hge : tSelf.Ge tOther
  · refine AbiCallOk.conseq (by decide : 64 ≤ 128) (fun rb => ?_) (fun _ _ => ?_)
      (sub_timespec_ok_core (onExit := onExit) sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hctx)
    · dsimp only [subTimespecSpecCore]
      exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hwf1, hwf2, habs⟩ =>
        pure_sepConj_intro_left ⟨hx0, hx1, hx2, hwf1, hwf2, hge, by omega⟩ Entails.rfl
    · dsimp only [subTimespecSpecCore, subTimespecPure]
      have hge' : tOther.sec.toInt < tSelf.sec.toInt ∨ (tSelf.sec = tOther.sec ∧ tOther.nsec.toNat ≤ tSelf.nsec.toNat) := hge
      simp only [hge', ↓reduceIte]; exact Entails.rfl
  · have hge_swap : tOther.Ge tSelf := by
      unfold TimespecVal.Ge at hge ⊢
      by_cases hsec : tSelf.sec = tOther.sec
      · right; exact ⟨hsec.symm, by have : ¬ (tOther.nsec.toNat ≤ tSelf.nsec.toNat) := fun h => hge (.inr ⟨hsec, h⟩); omega⟩
      · left; have : tSelf.sec.toInt ≠ tOther.sec.toInt := fun h => hsec (BitVec.eq_of_toInt_eq h)
        have : ¬ (tOther.sec.toInt < tSelf.sec.toInt) := fun h => hge (.inl h); omega
    apply AbiCallOk.of_exact_stack; intro rb hsp_al
    dsimp only [subTimespecSpecCore, TimespecMemOwn]
    apply Reaches.assert_pure
      (φ := 128 ≤ rb.sp.toNat ∧ rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = otherPtr ∧
        tSelf.WellFormed ∧ tOther.WellFormed ∧ Int.natAbs (tSelf.sec.toInt - tOther.sec.toInt) < 2 ^ 64 - 1)
      (by unfold StackBelow; sep_frame)
    rintro ⟨hsp128, rfl, rfl, rfl, hwf_self, hwf_other, habs⟩
    sym_stack_alloc 64; sym_steps 14; sym_branch hbr_err
    · sym_steps 4; sym_step
      let sp' := rb.sp - 64#64
      have hsp'_al16 : sp'.toNat % 16 = 0 := by
        rw [show sp'.toNat = rb.sp.toNat - 64 from BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 64 ≤ _; omega))]; omega
      have hcarve_sp : ptsToUninit (rb.sp - 64#64) 32 ⊢ ptsToUninit (rb.sp - 64#64) 24 ∗ ptsToUninit ((rb.sp - 64#64) + 24#64) 8 := by
        show ptsToUninit (rb.sp - 64#64) (24 + 8) ⊢ _; rw [ptsToUninit_add (by decide)]; exact Entails.rfl
      sep_rw [hcarve_sp]; rw [BitVec.add_zero]
      refine reaches_bind_regs_pre (by sep_frame; exact Entails.rfl) fun rbCall hrbCall => ?_
      refine exec_abi_at_entry rbCall 64 (by subst hrbCall; exact hsp'_al16) (Nat.le_refl 64)
        (sub_timespec_ok_core (onExit := onExit) sp' rb.x2 rb.x1 dqOther dqSelf tOther tSelf hctx)
        (F := ptsToUninit (sp' + 24#64) 8 ∗ ptsTo (sp' + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo (sp' + 48#64) .full (leBytes64 rb.x19) ∗ ptsToUninit (sp' + 56#64) 8 ∗ ptsToUninit rb.x0 24)
        ?_ fun rbMid hcsMid => ?_
      · subst hrbCall; dsimp only [subTimespecSpecCore, TimespecMemOwn]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hwf_other, hwf_self, hge_swap, by omega⟩ Entails.rfl)))))
        sep_cancel
      · subst hrbCall; dsimp only [subTimespecSpecCore, TimespecMemOwn, DurationResultOwn, ptsToU32]
        sep_rw [join_sret_pair64 sp' 0#64 (subTimespecDiff tOther tSelf).1]
        have hsp_mid : rbMid.sp = sp' := hcsMid.sp_eq; have hx19_mid : rbMid.x19 = rb.x0 := hcsMid.x19_eq
        sym_step; rw [hsp_mid, hx19_mid]; sym_step
        apply Reaches.with_ctx_ptsTo_discarded hcst; sym_step; apply Reaches.drop_discarded_after_regs; sym_steps 4
        rw [leBytes128_eor_cst16_off30]; sep_rw [split_sret_pair64 rb.x0 1#64 (subTimespecDiff tOther tSelf).1]
        dsimp only [subTimespecPure, DurationResultOwn]
        have hge_prop : ¬ (tOther.sec.toInt < tSelf.sec.toInt ∨ (tSelf.sec = tOther.sec ∧ tOther.nsec.toNat ≤ tSelf.nsec.toNat)) := hge
        simp only [hge_prop, ↓reduceIte]; sym_steps 3; dsimp only [sp'] at *; rw [BitVec.sub_add_cancel]; sym_stack_free
        rw [hcsMid.x20_eq, hcsMid.x21_eq, hcsMid.x22_eq, hcsMid.x23_eq, hcsMid.x24_eq,
            hcsMid.x25_eq, hcsMid.x26_eq, hcsMid.x27_eq, hcsMid.x28_eq]
        have hd8 := hcsMid.d8_eq; have hd9 := hcsMid.d9_eq; have hd10 := hcsMid.d10_eq; have hd11 := hcsMid.d11_eq
        have hd12 := hcsMid.d12_eq; have hd13 := hcsMid.d13_eq; have hd14 := hcsMid.d14_eq; have hd15 := hcsMid.d15_eq
        sym_ret
    · exfalso; have hbit := timespec_ge_cset_bit0 tSelf tOther
      unfold TimespecVal.Ge at hge; rw [decide_eq_false hge] at hbit; rw [hbit] at hbr_err; simp at hbr_err

theorem sub_timespec_full_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (tSelf tOther : TimespecVal) (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      ctx (subTimespecSpec sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther) := by
  refine AbiCallOk.conseq (Nat.le_refl 128) (fun rb => ?_) (fun _ _ => ?_)
    (sub_timespec_full_core sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hpl hctx hcst)
  · dsimp only [subTimespecSpec, subTimespecSpecCore]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, _, _, _, _, _, _, _, hwf1, hwf2, habs⟩ =>
      pure_sepConj_intro_left ⟨hx0, hx1, hx2, hwf1, hwf2, habs⟩ Entails.rfl
  · exact Entails.rfl

/-! ## 4. `SystemTime::duration_since` (`durationSinceOkSpec` & `durationSinceSpec`, VDec `Monadic`) -/

private theorem uninit_step (a : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit (a + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (a + BitVec.ofNat 64 off) m ∗ ptsToUninit (a + BitVec.ofNat 64 (off + m)) n) := by
  rw [← AtomSep.atomAddr_add_off_add a off m]; exact ptsToUninit_add h

private theorem split_alloca48 (a : BitVec 64) :
    ptsToUninit a 48 ⊢ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 4 ∗ ptsToUninit (a + 12#64) 4 ∗
      ptsToUninit (a + 16#64) 24 ∗ ptsToUninit (a + 40#64) 8 := by
  rw [ptsToUninit_add (m := 8) (n := 40) (by decide), uninit_step a 8 4 36 (by decide),
      uninit_step a 12 4 32 (by decide), uninit_step a 16 24 8 (by decide)]; sep_cancel

private theorem join_alloca48 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 4 ∗ ptsToUninit (a + 12#64) 4 ∗
      ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 4 ∗ ptsToUninit (a + 36#64) 4 ∗
      ptsToUninit (a + 40#64) 8) ⊢ ptsToUninit a 48 := by
  rw [ptsToUninit_add (m := 8) (n := 40) (by decide), uninit_step a 8 4 36 (by decide),
      uninit_step a 12 4 32 (by decide), uninit_step a 16 16 16 (by decide),
      uninit_step a 32 4 12 (by decide), uninit_step a 36 4 8 (by decide)]; sep_cancel

private theorem split_sret24 (s : BitVec 64) :
    ptsToUninit s 24 ⊢ ptsToUninit s 16 ∗ ptsToUninit (s + 16#64) 4 ∗ ptsToUninit (s + 20#64) 4 := by
  rw [ptsToUninit_add (m := 16) (n := 8) (by decide), uninit_step s 16 4 4 (by decide)]; sep_cancel

private theorem packEntryLocVals_cons_i64 {rb0 rb : MachineRegs} {idx : BitVec 5}
    {locs : List (VDec.Lift.Loc × VDec.IR.Ty)} {args : List VDec.IR.Val}
    (h : VDec.Lift.packEntryLocVals rb0 ((.gpr idx, .i64) :: locs) args = some rb) :
    ∃ v vrest, args = .i64 v :: vrest ∧
      VDec.Lift.packEntryLocVals (rb0.writeReg64 (.gpr idx) v) locs vrest = some rb := by
  rcases args with _ | ⟨v, vrest⟩; · simp [VDec.Lift.packEntryLocVals] at h
  cases v with | i64 x => exact ⟨x, vrest, rfl, h⟩ | _ => simp [VDec.Lift.packEntryLocVals] at h

private theorem bupd_pair {A B A' B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj A' B')

private theorem reclaim_alloca48_bupd (a : BitVec 64) (t0 : TimespecVal) (bs16 : List (BitVec 8))
    (n1 : BitVec 32) (hbs16 : bs16.length = 16) :
    (TimespecMemOwn a .full t0 ∗ ptsToUninit (a + 12#64) 4 ∗ ptsTo (a + 16#64) .full bs16 ∗
     ptsTo (a + 32#64) .full (leBytes32 n1) ∗ ptsToUninit (a + 36#64) 4 ∗ ptsToUninit (a + 40#64) 8) ⊢
      |==> ptsToUninit a 48 := by
  dsimp only [TimespecMemOwn, ptsToU64, ptsToU32]
  refine Entails.trans (bupd_pair (bupd_pair (AtomSep.ptsTo_uninit_of_full _ _) (AtomSep.ptsTo_uninit_of_full _ _))
    (bupd_pair (AtomSep.bupd_intro _) (bupd_pair (by simpa [hbs16] using AtomSep.ptsTo_uninit_of_full (a + 16#64) bs16)
      (bupd_pair (AtomSep.ptsTo_uninit_of_full _ _) (AtomSep.bupd_intro _))))) ?_
  exact AtomSep.bupd_mono (Entails.trans (by sep_cancel) (join_alloca48 a))

private theorem duration_since_vdec_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mcs : Nat) (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac) (tSelf tEarlier : TimespecVal)
    (P : Prop) (res : (BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hsub : ∀ sp' o', AbiCallOk onExit
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      ctx (subTimespecSpecCore mcs sp' selfPtr o' dqSelf .full tSelf tEarlier P res)) :
    AbiCallOk onExit (pl.symAddr durationSinceSym) ctx
      { stackNeed := 80 + mcs
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ rb.x1 = tEarlier.sec ∧ rb.x2.truncate 32 = tEarlier.nsec ∧
            rb.x8 = sretPtr ∧ tSelf.WellFormed ∧ tEarlier.WellFormed ∧ P⌝ ∗
          TimespecMemOwn selfPtr dqSelf tSelf ∗ ptsToUninit sretPtr 24
        post := fun _ _ => TimespecMemOwn selfPtr dqSelf tSelf ∗ DurationResultOwn sretPtr res } := by
  rw [hpl.sym_duration_since]
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  let hints := { sysTimeDurationSinceHints with layout := { sysTimeDurationSinceHints.layout with maxCalleeStack := mcs } }
  let locs : List (VDec.Lift.Loc × VDec.IR.Ty) := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)]
  let callees : CalleeEnv := calleeEnvOfList pl sysTimeDurationSinceMachCFG.symSigs
    [fun s => ∃ sp' o', s = abiCallSpec 3 1 (subTimespecSpecCore mcs sp' selfPtr o' dqSelf .full tSelf tEarlier P res)]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom
      pl ctx mcs sysTimeDurationSinceMachCFG.symSigs callees := by
    refine calleeAbiEnv_1 (calleeEntryOk_abi_atom rfl (fun r hr hkind htgt => ?_) ?_)
    · rw [show r.offset = 0x2c by revert r hr hkind htgt; decide]; exact hpl.ven_duration_since_sub
    · rintro _ ⟨sp', o', rfl⟩; exact ⟨_, rfl, {}, Nat.le_refl mcs, hsub sp' o'⟩
  refine liftFnAtom_abi_locs_sound rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom
    sysTimeDurationSinceMachCFG hints sysTimeDurationSinceIR callees _ locs 0
    hcode (checkFnDecompiled_withMaxCalleeStack mcs sysTimeDurationSince_decompiled)
    (allBlockIn64_withMaxCalleeStack mcs sysTimeDurationSince_all64) rfl rfl (by decide) rfl rfl {} hcallees ?_
  intro allocaBase args
  cases hpack : VDec.Lift.packEntryLocVals {} locs args with
  | none =>
    refine IRReaches.step rfl (wpOps.conseq (Q := ⌜False⌝ ∗ AtomSep.emp) ?_ (wpOps.pure_left (P := AtomSep.emp) False.elim))
    dsimp only [abiCallSpecLocs, VDec.Lift.abiCallPreLocs]; rw [hpack]
    exact Entails.trans (pure_sepConj_elim_left False.elim) (AtomSep.pure_elim False.elim)
  | some rb0 =>
    rcases packEntryLocVals_cons_i64 hpack with ⟨a8, r1, rfl, h1⟩
    rcases packEntryLocVals_cons_i64 h1 with ⟨a0, r2, rfl, h2⟩
    rcases packEntryLocVals_cons_i64 h2 with ⟨a1, r3, rfl, h3⟩
    rcases packEntryLocVals_cons_i64 h3 with ⟨a2, _ | _, rfl, h4⟩
    · dsimp only [abiCallSpecLocs, VDec.Lift.abiCallPreLocs, VDec.Lift.packEntryLocVals, Option.elim, VDec.IR.allocasUninit, locs]
      ir_enter; ir_pure_left hpre
      have ⟨hx0, hx1, hx2, hx8, hwf1, hwf2, hP⟩ :
          a0 = selfPtr ∧ a1 = tEarlier.sec ∧ a2.truncate 32 = tEarlier.nsec ∧ a8 = sretPtr ∧
          tSelf.WellFormed ∧ tEarlier.WellFormed ∧ P := by
        simpa [MachineRegs.writeReg64, MachineRegs.writeGpr] using hpre
      subst hx0 hx1 hx8
      ir_conseq (TimespecMemOwn a0 dqSelf tSelf ∗ ptsToUninit a8 24 ∗ ptsToUninit (allocaBase 0) 8 ∗
          ptsToUninit (allocaBase 0 + 8#64) 4 ∗ ptsToUninit (allocaBase 0 + 12#64) 4 ∗
          ptsToUninit (allocaBase 0 + 16#64) 24 ∗ ptsToUninit (allocaBase 0 + 40#64) 8)
      · exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (split_alloca48 (allocaBase 0)))) (by sep_cancel)
      refine VDec.IR.wpOps_store64_uninit (by sep_frame; exact Entails.rfl) ?_; ir_pure
      refine wpOps.step (K := fun e' P' => wpOps _ _ _ e' P' _) ⟨_, Or.inl (by sep_frame; exact Entails.rfl), ?_⟩ (fun _ _ h => h)
      ir_pure
      refine wpOps_call1 (spec := abiCallSpec 3 1
        (subTimespecSpecCore mcs (allocaBase 0 + 16#64) a0 (allocaBase 0) dqSelf .full tSelf tEarlier P res))
        (R := ptsToUninit a8 24 ∗ ptsToUninit (allocaBase 0 + 12#64) 4 ∗ ptsToUninit (allocaBase 0 + 40#64) 8)
        ⟨allocaBase 0 + 16#64, allocaBase 0, rfl⟩ ?_ ?_
      · ir_abi_simp; dsimp only [subTimespecSpecCore, TimespecMemOwn, ptsToU64, ptsToU32, VDec.IR.encodeStoreVal]; rw [hx2]
        exact Entails.trans (by sep_cancel)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hwf1, hwf2, hP⟩ Entails.rfl))
      · intro r0; ir_abi_simp; dsimp only [subTimespecSpecCore]
        have ⟨tag, secs, nanos, hres⟩ : ∃ tag secs nanos, ∀ p, DurationResultOwn p res =
            (ptsToU64 p .full tag ∗ ptsToU64 (p + 8#64) .full secs ∗ ptsToU32 (p + 16#64) .full nanos ∗ ptsToUninit (p + 20#64) 4) := by
          rcases res with ⟨s, n⟩ | ⟨s, n⟩
          · exact ⟨0#64, s, n, fun _ => rfl⟩
          · exact ⟨1#64, s, n, fun _ => rfl⟩
        rw [hres (allocaBase 0 + 16#64)]; dsimp only [ptsToU32]
        ir_conseq (ptsTo (allocaBase 0 + 16#64) .full (leBytes64 tag ++ leBytes64 secs) ∗
          ptsToU32 (allocaBase 0 + 32#64) .full nanos ∗ ptsToUninit (allocaBase 0 + 36#64) 4 ∗
          TimespecMemOwn (allocaBase 0) .full tEarlier ∗ ptsToUninit (allocaBase 0 + 12#64) 4 ∗
          ptsToUninit (allocaBase 0 + 40#64) 8 ∗ TimespecMemOwn a0 dqSelf tSelf ∗
          ptsToUninit a8 16 ∗ ptsToUninit (a8 + 16#64) 4 ∗ ptsToUninit (a8 + 20#64) 4)
        · rw [AtomSep.atomAddr_add_off_add (allocaBase 0) 16 16, AtomSep.atomAddr_add_off_add (allocaBase 0) 16 20]
          refine Entails.trans (Q := (ptsToU64 (allocaBase 0 + 16#64) .full tag ∗ ptsToU64 (allocaBase 0 + 16#64 + 8#64) .full secs) ∗
            ptsToUninit a8 24 ∗ (ptsTo (allocaBase 0 + 32#64) .full (leBytes32 nanos) ∗ ptsToUninit (allocaBase 0 + 36#64) 4 ∗
              TimespecMemOwn (allocaBase 0) .full tEarlier ∗ ptsToUninit (allocaBase 0 + 12#64) 4 ∗
              ptsToUninit (allocaBase 0 + 40#64) 8 ∗ TimespecMemOwn a0 dqSelf tSelf)) (by sep_cancel) ?_
          exact Entails.trans (sepConj_mono (join_sret_pair64 (allocaBase 0 + 16#64) tag secs)
            (sepConj_mono (split_sret24 a8) Entails.rfl)) (by sep_cancel)
        repeat ir_step_mem
        refine VDec.IR.wpOps_bupd (Q := (TimespecMemOwn a0 dqSelf tSelf ∗ DurationResultOwn a8 res) ∗
            ptsToUninit (allocaBase 0) 48) ?_ ?_
        · rw [hres a8]; dsimp only [ptsToU64, ptsToU32, VDec.IR.encodeStoreVal]
          rw [show word128OfBytesLE (leBytes64 tag ++ leBytes64 secs) 0 = secs ++ tag from by
            rw [← AtomSep.Pure.leBytes128_append, AtomSep.Pure.word128OfBytesLE_leBytes128], AtomSep.Pure.leBytes128_append]
          refine Entails.trans (sepConj_mono_left _ (split_sret_pair64 a8 tag secs)) ?_
          refine Entails.trans (Q := (TimespecMemOwn a0 dqSelf tSelf ∗
              (ptsTo a8 .full (leBytes64 tag) ∗ ptsTo (a8 + 8#64) .full (leBytes64 secs) ∗
               ptsTo (a8 + 16#64) .full (leBytes32 nanos) ∗ ptsToUninit (a8 + 20#64) 4)) ∗
              (TimespecMemOwn (allocaBase 0) .full tEarlier ∗ ptsToUninit (allocaBase 0 + 12#64) 4 ∗
               ptsTo (allocaBase 0 + 16#64) .full (leBytes64 tag ++ leBytes64 secs) ∗
               ptsTo (allocaBase 0 + 32#64) .full (leBytes32 nanos) ∗ ptsToUninit (allocaBase 0 + 36#64) 4 ∗
               ptsToUninit (allocaBase 0 + 40#64) 8)) (by sep_cancel) ?_
          exact Entails.trans (sepConj_mono_right _ (reclaim_alloca48_bupd (allocaBase 0) _ _ _ (by simp)))
            (AtomSep.bupd_frame_l _ _)
        · apply wpOps.nil
          change (TimespecMemOwn a0 dqSelf tSelf ∗ DurationResultOwn a8 res) ∗ ptsToUninit (allocaBase 0) 48 ⊢
            (TimespecMemOwn a0 dqSelf tSelf ∗ DurationResultOwn a8 res) ∗ ptsToUninit (allocaBase 0) 48 ∗ AtomSep.emp
          sep_cancel
    · simp [VDec.Lift.packEntryLocVals] at h4

theorem duration_since_ok_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac) (tSelf tEarlier : TimespecVal)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr durationSinceSym) ctx
      (durationSinceOkSpec selfPtr sretPtr dqSelf tSelf tEarlier) := by
  refine AbiCallOk.conseq (by decide : 80 + 64 ≤ 144) (fun rb => ?_) (fun _ _ => ?_)
    (duration_since_vdec_core 64 selfPtr sretPtr dqSelf tSelf tEarlier
      (tSelf.Ge tEarlier ∧ tSelf.sec.toInt - tEarlier.sec.toInt < (2 ^ 64 - 1 : Int))
      (.inl (subTimespecDiff tSelf tEarlier)) hpl hctx
      (fun sp' o' => sub_timespec_ok_core sp' selfPtr o' dqSelf .full tSelf tEarlier hctx))
  · dsimp only [durationSinceOkSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx8, _, _, _, _, _, _, hwf1, hwf2, hge, hdiff⟩ =>
      pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx8, hwf1, hwf2, hge, hdiff⟩ Entails.rfl
  · exact Entails.rfl

theorem duration_since_full_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac) (tSelf tEarlier : TimespecVal)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes) :
    AbiCallOk onExit (pl.symAddr durationSinceSym) ctx
      (durationSinceSpec selfPtr sretPtr dqSelf tSelf tEarlier) := by
  refine AbiCallOk.conseq (by decide : 80 + 128 ≤ 208) (fun rb => ?_) (fun _ _ => ?_)
    (duration_since_vdec_core 128 selfPtr sretPtr dqSelf tSelf tEarlier
      (Int.natAbs (tSelf.sec.toInt - tEarlier.sec.toInt) < 2 ^ 64 - 1)
      (subTimespecPure tSelf tEarlier) hpl hctx
      (fun sp' o' => sub_timespec_full_core sp' selfPtr o' dqSelf .full tSelf tEarlier hpl hctx hcst))
  · dsimp only [durationSinceSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx8, _, _, _, _, _, _, hwf1, hwf2, habs⟩ =>
      pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx8, hwf1, hwf2, habs⟩ Entails.rfl
  · exact Entails.rfl

/-! ## 5. `core::str::converts::from_utf8` (`fromUtf8Spec`) -/

theorem from_utf8_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs) :=
  from_utf8_sym_ok slicePtr sretPtr dq bs hpl hctx

end LibsignalBinary.Proofs.Runtime.Utf8Time
