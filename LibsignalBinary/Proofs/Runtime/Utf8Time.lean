/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8
import GeneratedLean.VDec.RuntimeV5SystemTimeAddDecomp
import GeneratedLean.VDec.RuntimeV5DurationSinceDecomp
import ProofLib.Arm64.V5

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
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded StackBelow regsOwn ptsTo ptsToUninit
  ptsToU32 ptsToU64 ptsTo_append ptsToUninit_add pers_dup sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists_sepConj_left sepExists_elim sepExists_intro sepOr_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (AtomId LinkPlacement pullPlacement0)
open GeneratedLean.VDec.RuntimeV5SystemTimeAddDecomp (
  rtSystemTimeAdd_ccTable rtSystemTimeAdd_hints rtSystemTimeAdd_l2
  rtSystemTimeAdd_lowerSoundWith_liveVeneers
)
open GeneratedLean.VDec.RuntimeV5DurationSinceDecomp (
  rtDurationSince_cc rtDurationSince_ccTable rtDurationSince_hints rtDurationSince_l2
  rtDurationSince_lowerSoundWith
)
open LibsignalBinary.Generated.Runtime (
  rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom
  rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom
  rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
  cst16_off30Atom
)
open LibsignalBinary.Proofs.Runtime.Defs (
  fromUtf8Sym durationSinceSym systemTimeAddSym isUtf8Cont utf8StepChar utf8ValidateAux
  utf8Validate FromUtf8ResultOwn fromUtf8Spec TimespecVal subTimespecDiff
  subTimespecPure TimespecMemOwn DurationResultOwn subTimespecOkSpec subTimespecSpec
  durationSinceOkSpec durationSinceSpec systemTimeAddPure systemTimeAddSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. Pure Arithmetic, Condition-Flag, and SIMD Helpers -/

@[simp]
private theorem truncate32_zeroExtend64 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v :=
  AtomSep.truncate32_zeroExtend64 v

private theorem toInt_eq_toNat_of_lt_pow63 {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [show ¬ (2 * x.toNat ≥ 2 ^ 64) by omega]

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

/-! ## 2. `<SystemTime as Add<Duration>>::add` (`systemTimeAddSpec`, ProofLib V5) -/

theorem system_time_add_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (t : TimespecVal) (durSecs : BitVec 64) (durNanos : BitVec 32)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr systemTimeAddSym) ctx (systemTimeAddSpec t durSecs durNanos) := by
  rw [hpl.sym_system_time_add]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom pl :=
    Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded
      rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
      rtSystemTimeAdd_hints pl := by
    refine Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr hkind ⟨b, hb, hdead, hlo, hhi⟩
    exfalso; revert r hr hkind b hb hdead hlo hhi; decide +kernel
  let carry : Int := if t.nsec.toNat + durNanos.toNat < 1000000000 then 0 else 1
  let out := systemTimeAddPure t durSecs durNanos
  let preFn : List (BitVec 64) → SepProp := fun xs => match xs with
    | [x0, x1, x2, x3] =>
      ⌜x0 = t.sec ∧ x1.truncate 32 = t.nsec ∧ x2 = durSecs ∧ x3.truncate 32 = durNanos ∧
        t.WellFormed ∧ durNanos.toNat < 1000000000 ∧ durSecs.toNat < 2 ^ 63 ∧
        t.sec.toInt + (durSecs.toNat : Int) + carry < 2 ^ 63⌝
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0, r1] => ⌜r0 = out.sec ∧ r1.truncate 32 = out.nsec⌝
    | _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := rtSystemTimeAdd_ccTable) (flavor := .sysv)
    0 0 4 2 rtSystemTimeAdd_l2 [] 0 preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ _ =>
      rtSystemTimeAdd_lowerSoundWith_liveVeneers onExit pl ctx envCtx hcode hven)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
        dsimp only [preFn, postFn]
        rw [AtomSep.sepConj_comm]
        refine pure_sepConj_elim_left ?_
        rintro ⟨rfl, hx1, rfl, hx3, hwf, hdn_lt, hds_lt, hsum_lt⟩
        prog_inline; intro ab _
        prog_steps_block
        have hcarry_nn : 0 ≤ carry := by dsimp [carry]; split <;> omega
        have hdur_int : x2.toInt = (x2.toNat : Int) := toInt_eq_toNat_of_lt_pow63 hds_lt
        have ht_lo : -(2 ^ 63 : Int) ≤ t.sec.toInt := by simpa using BitVec.le_toInt t.sec
        have hsle0 : (0#64).sle x2 = true := by
          rw [BitVec.sle_eq_decide]; simp [hdur_int]
        have hovf1 : evalOvfPred .addS .w64 t.sec x2 = false := by
          dsimp only [evalOvfPred, W.bits]; simp [decide_eq_false_iff_not]; omega
        simp only [hsle0, hovf1, Bool.not_false, ↓reduceIte, BitVec.xor_self,
          show (BitVec.zeroExtend 64 (0#32) &&& 1#64 != 0#64) = false from rfl, Bool.false_eq_true]
        prog_steps_block
        rw [hx1, hx3]
        have hadd_nanos_nat : (durNanos + t.nsec).toNat = t.nsec.toNat + durNanos.toNat := by
          unfold TimespecVal.WellFormed at hwf; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hult : (durNanos + t.nsec).ult 1000000000#32 = decide (t.nsec.toNat + durNanos.toNat < 1000000000) := by
          simp [BitVec.ult, hadd_nanos_nat]
        rw [hult]
        by_cases hlt : t.nsec.toNat + durNanos.toNat < 1000000000
        · simp only [hlt, decide_true, ↓reduceIte]
          prog_steps_block
          dsimp only [matchGprList, out, systemTimeAddPure]
          simp only [hlt, ↓reduceIte]
          refine Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp) (AtomSep.pure_intro ⟨trivial, ?_⟩)
          rw [truncate32_zeroExtend64]
          apply BitVec.eq_of_toNat_eq; rw [hadd_nanos_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        · have hcarry1 : carry = 1 := by dsimp [carry]; simp [hlt]
          have hsum1_int : (t.sec + x2).toInt = t.sec.toInt + x2.toInt := by
            rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
          have h1_int : (1#64 : BitVec 64).toInt = 1 := rfl
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hovf2 : evalOvfPred .addS .w64 (t.sec + x2) 1#64 = false := by
            dsimp only [evalOvfPred, W.bits]; rw [hsum1_int, h1_int]; simp [decide_eq_false_iff_not]; omega
          simp only [hovf2, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          dsimp only [matchGprList, out, systemTimeAddPure]
          simp only [hlt, ↓reduceIte]
          refine Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp) (AtomSep.pure_intro ⟨trivial, ?_⟩)
          rw [truncate32_zeroExtend64]
          have hnsec : (durNanos + t.nsec) + 3294967296#32 =
              BitVec.ofNat 32 (t.nsec.toNat + durNanos.toNat - 1000000000) := by
            rw [show (3294967296#32 : BitVec 32) = -1000000000#32 from by decide +kernel, ← BitVec.sub_eq_add_neg]
            apply BitVec.eq_of_toNat_eq
            have hge_bv : 1000000000#32 ≤ durNanos + t.nsec := by rw [BitVec.le_def, hadd_nanos_nat]; change 1000000000 ≤ _; omega
            rw [BitVec.toNat_sub_of_le hge_bv, hadd_nanos_nat,
              show (1000000000#32 : BitVec 32).toNat = 1000000000 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold TimespecVal.WellFormed at hwf; omega)]
          simpa using hnsec)
    (hEntryCc := by decide +kernel) (hStack := Nat.le_refl 0)
    (hNodup := by simp) (hSelfNotIn := by simp)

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

/-! ## 4. `SystemTime::duration_since` (`durationSinceOkSpec` & `durationSinceSpec`, ProofLib V5) -/

private theorem uninit_step (a : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit (a + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (a + BitVec.ofNat 64 off) m ∗ ptsToUninit (a + BitVec.ofNat 64 (off + m)) n) := by
  rw [← AtomSep.atomAddr_add_off_add a off m]; exact ptsToUninit_add h

private theorem split_sret24 (s : BitVec 64) :
    ptsToUninit s 24 ⊢ ptsToUninit s 16 ∗ ptsToUninit (s + 16#64) 4 ∗ ptsToUninit (s + 20#64) 4 := by
  rw [ptsToUninit_add (m := 16) (n := 8) (by decide), uninit_step s 16 4 4 (by decide)]; sep_cancel

private def subTimespecPolySpec (stackNeed : Nat) (selfPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (tSelf tOther : TimespecVal) (P : Prop)
    (res : (BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x1 = selfPtr ∧ tSelf.WellFormed ∧ tOther.WellFormed ∧ P⌝ ∗
    TimespecMemOwn selfPtr dqSelf tSelf ∗ TimespecMemOwn rb.x2 dqOther tOther ∗ ptsToUninit rb.x0 24
  post := fun rb _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗ TimespecMemOwn rb.x2 dqOther tOther ∗ DurationResultOwn rb.x0 res

private theorem sub_timespec_poly_of_core {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {selfPtr : BitVec 64} {dqSelf dqOther : Dfrac}
    {tSelf tOther : TimespecVal} {P : Prop} {res : (BitVec 64 × BitVec 32) ⊕ (BitVec 64 × BitVec 32)}
    (hsub : ∀ sp' o', AbiCallOk onExit entry ctx
      (subTimespecSpecCore stackNeed sp' selfPtr o' dqSelf dqOther tSelf tOther P res)) :
    AbiCallOk onExit entry ctx (subTimespecPolySpec stackNeed selfPtr dqSelf dqOther tSelf tOther P res) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have h1 := (AbiCallOk.def_iff.mp (hsub rb.x0 rb.x2)) rb cap hsp hcap
  refine Reaches.mono_pre ?_ h1
  dsimp only [subTimespecPolySpec, subTimespecSpecCore]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_elim_left fun ⟨hx1, hwf1, hwf2, hP⟩ =>
    pure_sepConj_intro_left ⟨rfl, hx1, rfl, hwf1, hwf2, hP⟩ Entails.rfl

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom pl := by
    refine Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs ?_)
    intro r hr hkind
    rw [show r.offset = 0x2c by revert r hr hkind; decide +kernel]
    exact hpl.ven_duration_since_sub
  let subPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [sp', s', o'] =>
      ⌜s' = selfPtr ∧ tSelf.WellFormed ∧ tEarlier.WellFormed ∧ P⌝ ∗
      TimespecMemOwn selfPtr dqSelf tSelf ∗
      ptsTo o' .full (leBytes64 tEarlier.sec) ∗ ptsTo (o' + 8#64) .full (leBytes32 tEarlier.nsec) ∗
      ptsToUninit sp' 24
    | _ => ⌜False⌝
  let subPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs => match xs, rs with
    | [sp', _, o'], [_] =>
      TimespecMemOwn selfPtr dqSelf tSelf ∗ TimespecMemOwn o' .full tEarlier ∗ DurationResultOwn sp' res
    | _, _ => ⌜False⌝
  let subCallee : Arm64ExtCallee onExit ctx rtDurationSince_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 3 1
      (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
      subPre subPost
      (fun rb => by
        dsimp only [subPre, subTimespecPolySpec, TimespecMemOwn, ptsToU64, ptsToU32]
        rw [show aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] from rfl]
        dsimp only; sep_cancel)
      (fun _ _ => Entails.rfl)
      (sub_timespec_poly_of_core hsub) (hCc := by decide +kernel)
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = selfPtr ∧ x1 = tEarlier.sec ∧ x2.truncate 32 = tEarlier.nsec ∧ sret = sretPtr ∧
        tSelf.WellFormed ∧ tEarlier.WellFormed ∧ P⌝ ∗
      TimespecMemOwn selfPtr dqSelf tSelf ∗ ptsToUninit sretPtr 24
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    TimespecMemOwn selfPtr dqSelf tSelf ∗ DurationResultOwn sretPtr res
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := rtDurationSince_ccTable) (flavor := .sysv)
    1 0 3 (cc := rtDurationSince_cc) rtDurationSince_l2 [subCallee] (80 + mcs) preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx hSa _ _ hEnvCalls =>
      rtDurationSince_lowerSoundWith onExit pl ctx envCtx mcs
        (Arm64ExtCallee.stackOf 1 (80 + mcs) [subCallee] ·.sym) hcode hven
        (fun d hd => by
          have hd0 : d.sym = 0 := by revert d hd; decide +kernel
          simp [hd0, Arm64ExtCallee.stackOf, subCallee, Arm64ExtCallee.ofAbiCallOk, subTimespecPolySpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          have h1 : d.flavor = .sysv := by revert d hd; decide +kernel
          have h2 : d.sym = 0 := by revert d hd; decide +kernel
          have h3 : d.target = .atom rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id 0 := by
            revert d hd; decide +kernel
          have h4 : d.addend = 0 := by revert d hd; decide +kernel
          rw [h1, h2, h3, h4]
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, subCallee, Arm64ExtCallee.ofAbiCallOk]⟩)))
    (fun sret xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only [preFn, postFn]
        rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left ?_
        rintro ⟨rfl, rfl, hx2, rfl, hwf1, hwf2, hP⟩
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 4, 4, 24, 8]
        prog_steps_block
        rw [hx2]; simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
        prog_ext_call! => r0
        have ⟨tag, secs, nanos, hres⟩ : ∃ tag secs nanos, ∀ p, DurationResultOwn p res =
            (ptsToU64 p .full tag ∗ ptsToU64 (p + 8#64) .full secs ∗ ptsToU32 (p + 16#64) .full nanos ∗ ptsToUninit (p + 20#64) 4) := by
          rcases res with ⟨s, n⟩ | ⟨s, n⟩
          · exact ⟨0#64, s, n, fun _ => rfl⟩
          · exact ⟨1#64, s, n, fun _ => rfl⟩
        rw [hres (ab 0 + 16#64)]
        rw [AtomSep.atomAddr_add_off_add (ab 0) 16 16, AtomSep.atomAddr_add_off_add (ab 0) 16 20]
        have hjoin16 : (ptsToU64 (ab 0 + 16#64) .full tag ∗ ptsToU64 (ab 0 + 16#64 + 8#64) .full secs) ⊢
            ptsTo (ab 0 + 16#64) .full (leBytes128 (secs ++ tag)) := by
          rw [AtomSep.Pure.leBytes128_append]; exact join_sret_pair64 (ab 0 + 16#64) tag secs
        refine Entails.trans (Q := ptsTo (ab 0 + 16#64) .full (leBytes128 (secs ++ tag)) ∗
          ptsToU32 (ab 0 + 32#64) .full nanos ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
          TimespecMemOwn (ab 0) .full tEarlier ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
          ptsToUninit (ab 0 + 40#64) 8 ∗ TimespecMemOwn x0 dqSelf tSelf ∗
          ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 4 ∗ ptsToUninit (sret + 20#64) 4 ∗
          ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝) ?_ ?_
        · refine Entails.trans (Q := (ptsToU64 (ab 0 + 16#64) .full tag ∗ ptsToU64 (ab 0 + 16#64 + 8#64) .full secs) ∗
            ptsToUninit sret 24 ∗ (ptsToU32 (ab 0 + 32#64) .full nanos ∗ ptsToUninit (ab 0 + 36#64) 4 ∗
            TimespecMemOwn (ab 0) .full tEarlier ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
            ptsToUninit (ab 0 + 40#64) 8 ∗ TimespecMemOwn x0 dqSelf tSelf ∗
            ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝)) (by sep_cancel) ?_
          exact Entails.trans (sepConj_mono hjoin16 (sepConj_mono (split_sret24 sret) Entails.rfl)) (by sep_cancel)
        prog_steps_block
        rw [hres sret]
        simp only [Val.encodeLE, Val.asInt, Val.as128, ↓reduceDIte]
        rw [AtomSep.Pure.leBytes128_append]
        refine Entails.trans (sepConj_mono_left _ (split_sret_pair64 sret tag secs)) ?_
        dsimp only [TimespecMemOwn, ptsToU32, ptsToU64, matchGprList]
        prog_reclaim; sep_perm)
    (hEntryCc := by decide +kernel) (hSig := by rfl) (hStack := Nat.le_refl _)
    (hNodup := by simp [subCallee, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [subCallee, Arm64ExtCallee.ofAbiCallOk])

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

private theorem isUtf8Cont_eq_isCont (b : BitVec 8) :
    isUtf8Cont b = VerifiedLibraries.RustStd.Pure.isCont b := by
  unfold isUtf8Cont VerifiedLibraries.RustStd.Pure.isCont
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  by_cases h1 : 128 ≤ b.toNat <;> by_cases h2 : b.toNat ≤ 191 <;> simp [h1, h2]

private theorem utf8ValidateAux_eq_none_iff_isUtf8 :
    ∀ (n : Nat) (bs : List (BitVec 8)) (idx : Nat),
      bs.length ≤ n →
      (utf8ValidateAux idx bs = none ↔ VerifiedLibraries.RustStd.Pure.isUtf8 bs = true)
  | 0, [], _, _ => by unfold utf8ValidateAux VerifiedLibraries.RustStd.Pure.isUtf8; simp
  | 0, _ :: _, _, h => by simp at h
  | n + 1, [], _, _ => by unfold utf8ValidateAux VerifiedLibraries.RustStd.Pure.isUtf8; simp
  | n + 1, b0 :: r1, idx, hlen => by
    have hlt : r1.length ≤ n := by simp at hlen; omega
    conv => lhs; unfold utf8ValidateAux
    conv => rhs; unfold VerifiedLibraries.RustStd.Pure.isUtf8
    by_cases h7f : b0.toNat < 0x80
    · have hle7f : b0 ≤ 0x7f#8 := by
        rw [BitVec.le_def]; change b0.toNat ≤ 127; omega
      simp only [utf8StepChar, h7f, hle7f, ↓reduceIte]
      exact utf8ValidateAux_eq_none_iff_isUtf8 n r1 (idx + 1) hlt
    · have hle7f : ¬(b0 ≤ 0x7f#8) := by
        rw [BitVec.le_def]; change ¬(b0.toNat ≤ 127); omega
      simp only [hle7f, ↓reduceIte]
      rcases r1 with _ | ⟨b1, r2⟩
      · have hstep : ∃ e, utf8StepChar [b0] = .inr e := by
          unfold utf8StepChar; simp only [h7f, ↓reduceIte]
          repeat (first | exact ⟨_, rfl⟩ | split)
        rcases hstep with ⟨e, he⟩; rw [he]; simp
      · have hlt2 : r2.length ≤ n := by simp at hlt; omega
        by_cases hc2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
        · have hcond : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
            change 194 ≤ b0.toNat ∧ b0.toNat ≤ 223; omega
          simp only [utf8StepChar, h7f, hc2, and_self, ↓reduceIte, hcond, isUtf8Cont_eq_isCont]
          cases VerifiedLibraries.RustStd.Pure.isCont b1
          · simp
          · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
            exact utf8ValidateAux_eq_none_iff_isUtf8 n r2 (idx + 2) hlt2
        · have hcond : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def]
            change ¬(194 ≤ b0.toNat) ∨ ¬(b0.toNat ≤ 223); omega
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          rcases r2 with _ | ⟨b2, r3⟩
          · have hstep : ∃ e, utf8StepChar [b0, b1] = .inr e := by
              unfold utf8StepChar; simp only [h7f, hc2, ↓reduceIte]
              repeat (first | exact ⟨_, rfl⟩ | split)
            rcases hstep with ⟨e, he⟩; rw [he]; simp
          · have hlt3 : r3.length ≤ n := by simp at hlt2; omega
            by_cases he0 : b0.toNat = 0xE0
            · have hbe0 : (b0 == 0xe0#8) = true := by
                rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using he0)
              have hb1_iff : (0xa0#8 ≤ b1 && VerifiedLibraries.RustStd.Pure.isCont b1) =
                  decide (0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) := by
                rw [← isUtf8Cont_eq_isCont]; unfold isUtf8Cont
                simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                by_cases h1 : 160 ≤ b1.toNat <;> by_cases h2 : b1.toNat ≤ 191 <;>
                  simp [h1, h2, show 160 ≤ b1.toNat → 128 ≤ b1.toNat by omega]
              simp only [utf8StepChar, he0, ↓reduceIte, hbe0, hb1_iff, isUtf8Cont_eq_isCont]
              by_cases hb1 : 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
              · simp only [hb1, and_self, decide_true, Bool.true_and, ↓reduceIte]
                cases VerifiedLibraries.RustStd.Pure.isCont b2
                · simp
                · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                  exact utf8ValidateAux_eq_none_iff_isUtf8 n r3 (idx + 3) hlt3
              · simp [hb1]
            · have hbe0 : (b0 == 0xe0#8) = false := by
                rw [beq_eq_false_iff_ne]; intro h; exact he0 (by simpa using congrArg BitVec.toNat h)
              simp only [hbe0, Bool.false_eq_true, ↓reduceIte]
              by_cases hed : b0.toNat = 0xED
              · have hbed : (b0 == 0xed#8) = true := by
                  rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using hed)
                have hb1_iff : (VerifiedLibraries.RustStd.Pure.isCont b1 && b1 ≤ 0x9f#8) =
                    decide (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F) := by
                  rw [← isUtf8Cont_eq_isCont]; unfold isUtf8Cont
                  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                  by_cases h1 : 128 ≤ b1.toNat <;> by_cases h2 : b1.toNat ≤ 159 <;>
                    simp [h1, h2, show b1.toNat ≤ 159 → b1.toNat ≤ 191 by omega]
                simp only [utf8StepChar, hed, ↓reduceIte, hbed,
                  hb1_iff, isUtf8Cont_eq_isCont]
                by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F
                · simp only [hb1, and_self, decide_true, Bool.true_and, ↓reduceIte]
                  cases VerifiedLibraries.RustStd.Pure.isCont b2
                  · simp
                  · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                    exact utf8ValidateAux_eq_none_iff_isUtf8 n r3 (idx + 3) hlt3
                · simp [hb1]
              · have hbed : (b0 == 0xed#8) = false := by
                  rw [beq_eq_false_iff_ne]; intro h; exact hed (by simpa using congrArg BitVec.toNat h)
                simp only [hbed, Bool.false_eq_true, ↓reduceIte]
                by_cases hmid : (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC) ∨
                    (0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
                · have hbmid : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
                    change 225 ≤ b0.toNat ∧ b0.toNat ≤ 239; omega
                  simp only [utf8StepChar, h7f, hc2, he0, hmid, ↓reduceIte, hbmid,
                    isUtf8Cont_eq_isCont]
                  cases VerifiedLibraries.RustStd.Pure.isCont b1
                  · simp
                  · cases VerifiedLibraries.RustStd.Pure.isCont b2
                    · simp
                    · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                      exact utf8ValidateAux_eq_none_iff_isUtf8 n r3 (idx + 3) hlt3
                · have hbmid : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def]
                    change ¬(225 ≤ b0.toNat) ∨ ¬(b0.toNat ≤ 239); omega
                  simp only [hbmid, Bool.false_eq_true, ↓reduceIte]
                  rcases r3 with _ | ⟨b3, r4⟩
                  · have hstep : ∃ e, utf8StepChar [b0, b1, b2] = .inr e := by
                      unfold utf8StepChar; simp only [h7f, hc2, he0, hmid, hed, ↓reduceIte]
                      repeat (first | exact ⟨_, rfl⟩ | split)
                    rcases hstep with ⟨e, he⟩; rw [he]; simp
                  · have hlt4 : r4.length ≤ n := by simp at hlt3; omega
                    by_cases hf0 : b0.toNat = 0xF0
                    · have hbf0 : (b0 == 0xf0#8) = true := by
                        rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using hf0)
                      have hb1_iff : (0x90#8 ≤ b1 && VerifiedLibraries.RustStd.Pure.isCont b1) =
                          decide (0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) := by
                        rw [← isUtf8Cont_eq_isCont]; unfold isUtf8Cont
                        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                        by_cases h1 : 144 ≤ b1.toNat <;> by_cases h2 : b1.toNat ≤ 191 <;>
                          simp [h1, h2, show 144 ≤ b1.toNat → 128 ≤ b1.toNat by omega]
                      simp only [utf8StepChar, hf0, ↓reduceIte, hbf0, hb1_iff, isUtf8Cont_eq_isCont]
                      by_cases hb1 : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF
                      · simp only [hb1, and_self, decide_true, Bool.true_and, ↓reduceIte]
                        cases VerifiedLibraries.RustStd.Pure.isCont b2
                        · simp
                        · cases VerifiedLibraries.RustStd.Pure.isCont b3
                          · simp
                          · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                            exact utf8ValidateAux_eq_none_iff_isUtf8 n r4 (idx + 4) hlt4
                      · simp [hb1]
                    · have hbf0 : (b0 == 0xf0#8) = false := by
                        rw [beq_eq_false_iff_ne]; intro h; exact hf0 (by simpa using congrArg BitVec.toNat h)
                      simp only [hbf0, Bool.false_eq_true, ↓reduceIte]
                      by_cases hf4 : b0.toNat = 0xF4
                      · have hbf4 : (b0 == 0xf4#8) = true := by
                          rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using hf4)
                        have hb1_iff : (VerifiedLibraries.RustStd.Pure.isCont b1 && b1 ≤ 0x8f#8) =
                            decide (0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F) := by
                          rw [← isUtf8Cont_eq_isCont]; unfold isUtf8Cont
                          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                          by_cases h1 : 128 ≤ b1.toNat <;> by_cases h2 : b1.toNat ≤ 143 <;>
                            simp [h1, h2, show b1.toNat ≤ 143 → b1.toNat ≤ 191 by omega]
                        simp only [utf8StepChar, hf4, ↓reduceIte, hbf4, hb1_iff, isUtf8Cont_eq_isCont]
                        by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F
                        · simp only [hb1, and_self, decide_true, Bool.true_and, ↓reduceIte]
                          cases VerifiedLibraries.RustStd.Pure.isCont b2
                          · simp
                          · cases VerifiedLibraries.RustStd.Pure.isCont b3
                            · simp
                            · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                              exact utf8ValidateAux_eq_none_iff_isUtf8 n r4 (idx + 4) hlt4
                        · simp [hb1]
                      · have hbf4 : (b0 == 0xf4#8) = false := by
                          rw [beq_eq_false_iff_ne]; intro h; exact hf4 (by simpa using congrArg BitVec.toNat h)
                        simp only [hbf4, Bool.false_eq_true, ↓reduceIte]
                        by_cases hf13 : 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3
                        · have hbf13 : (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = true := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
                            change 241 ≤ b0.toNat ∧ b0.toNat ≤ 243; omega
                          simp only [utf8StepChar, h7f, hc2, he0, hmid, hed, hf0, hf13,
                            ↓reduceIte, hbf13, isUtf8Cont_eq_isCont]
                          cases VerifiedLibraries.RustStd.Pure.isCont b1
                          · simp
                          · cases VerifiedLibraries.RustStd.Pure.isCont b2
                            · simp
                            · cases VerifiedLibraries.RustStd.Pure.isCont b3
                              · simp
                              · simp only [List.drop_succ_cons, List.drop_zero, Bool.true_and]
                                exact utf8ValidateAux_eq_none_iff_isUtf8 n r4 (idx + 4) hlt4
                        · have hbf13 : (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = false := by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def]
                            change ¬(241 ≤ b0.toNat) ∨ ¬(b0.toNat ≤ 243); omega
                          simp [utf8StepChar, h7f, hc2, he0, hmid, hed, hf0, hf13, hf4, hbf13]

private theorem utf8Validate_eq_none_iff_isUtf8 (bs : List (BitVec 8)) :
    utf8Validate bs = none ↔ VerifiedLibraries.RustStd.Pure.isUtf8 bs = true :=
  utf8ValidateAux_eq_none_iff_isUtf8 bs.length bs 0 (Nat.le_refl _)

private theorem utf8RetAt_to_fromUtf8ResultOwn (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) :
    VerifiedLibraries.RustStd.Utf8RetAt sretPtr slicePtr bs ⊢
      FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs) := by
  unfold VerifiedLibraries.RustStd.Utf8RetAt
  refine sepOr_elim ?_ ?_
  · refine pure_sepConj_elim_left fun hok => ?_
    rw [(utf8Validate_eq_none_iff_isUtf8 bs).mpr hok]
    dsimp only [FromUtf8ResultOwn]
    have hpair : ptsTo (sretPtr + 8#64) .full
        (AsmCore.leBytes64 slicePtr ++ AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)) =
        (ptsToU64 (sretPtr + 8#64) .full slicePtr ∗
         ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
      dsimp only [ptsToU64]
      have hlen : (AsmCore.leBytes64 slicePtr).length = 8 := by simp [AsmCore.leBytes64]
      have h16 : (AsmCore.leBytes64 slicePtr).length +
          (AsmCore.leBytes64 (BitVec.ofNat 64 bs.length)).length ≤ 2 ^ 64 := by
        simp [AsmCore.leBytes64]
      rw [ptsTo_append h16, hlen, BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]
    rw [hpair]
    exact Entails.rfl
  · refine sepExists_elim fun idx => pure_sepConj_elim_left fun herr => ?_
    have hfalse : VerifiedLibraries.RustStd.Pure.isUtf8 bs = false := herr.isUtf8_false
    cases hval : utf8Validate bs with
    | none =>
      have htrue := (utf8Validate_eq_none_iff_isUtf8 bs).mp hval
      rw [hfalse] at htrue; cases htrue
    | some _ =>
      dsimp only [FromUtf8ResultOwn]
      exact sepExists_intro
        (fun v => ptsToU64 sretPtr .full 1#64 ∗
          ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 v) ∗
          ptsToUninit (sretPtr + 16#64) 8) idx

private def fromUtf8IdMap (id : AtomId) : AtomId :=
  if id = VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id then
    rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
  else if id = VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id then
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id
  else
    id

theorem from_utf8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs) := by
  let pl' := pullPlacement0 pl fromUtf8IdMap id
  have hcode : CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ⊢
      CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl' :=
    CodeAtomLoaded.retag0 (hbytes := rfl)
  have hro : RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ⊢
      RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl' :=
    RODataAtomLoaded.retag0 (hbytes := rfl)
  have hctxPair : ctx ⊢
      CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl' ∗
      RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl' := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
    refine sepConj_mono ?_ ?_
    · exact Entails.trans hctx (Entails.trans (by unfold RuntimeLoadedCtx; sep_cancel) hcode)
    · exact Entails.trans hctx (Entails.trans (by unfold RuntimeLoadedCtx; sep_cancel) hro)
  have hbase := AbiCallOk.mono_ctx hctxPair
    (VerifiedLibraries.RustStd.fromUtf8_atom_ok onExit pl' slicePtr dq bs)
  have haddr : pl'.atomAddr VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id =
      pl.symAddr fromUtf8Sym := by
    simpa [pl', pullPlacement0, fromUtf8IdMap] using hpl.sym_from_utf8.symm
  rw [haddr] at hbase
  rw [AbiCallOk.def_iff] at hbase ⊢
  intro rb cap hsp hcap
  dsimp only [fromUtf8Spec]
  refine Reaches.conseq (by sep_perm :
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = sretPtr ∧
        slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 63⌝ ∗ ptsTo slicePtr dq bs ∗ ptsToUninit sretPtr 24) ⊢
    ⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = sretPtr ∧
      slicePtr ≠ 0#64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo slicePtr dq bs ∗ ptsToUninit sretPtr 24))
    (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, _hsnz, hsbnd, _hrnz, _hral, hrbnd, hlen63⟩ => ?_
  refine Reaches.conseq ?_ (fun _ => ?_) (hbase rb cap hsp (Nat.zero_le cap))
  · dsimp only [VerifiedLibraries.RustStd.fromUtf8Spec]
    rw [hx8]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hlen63, hx0, hx1, hsbnd, hrbnd⟩ Entails.rfl))))
    sep_perm
  · dsimp only [VerifiedLibraries.RustStd.fromUtf8Spec]
    rw [hx8]
    exact sepConj_mono_right _ (sepExists_elim fun rb' =>
      Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (utf8RetAt_to_fromUtf8ResultOwn sretPtr slicePtr bs)))))
        (sepExists_intro
          (fun rb' => ⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗ ptsTo slicePtr dq bs ∗
            FromUtf8ResultOwn sretPtr slicePtr bs.length (utf8Validate bs)) rb'))

theorem from_utf8_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs) :=
  from_utf8_sym_ok slicePtr sretPtr dq bs hpl hctx

end LibsignalBinary.Proofs.Runtime.Utf8Time
