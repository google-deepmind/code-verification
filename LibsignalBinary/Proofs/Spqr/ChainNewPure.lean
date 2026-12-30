/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public meta import Lean
public meta import ProofLib.Arm64.SymExec.Stepper

/-!
# SPQR v1.6.0 `Chain::new` / `Chain::add_epoch` Shared Pure & Packing Lemmas (`LibsignalBinary.Proofs.Spqr.ChainNewPure`)

Provides reusable 96-byte HKDF output splitting (`split_bytes96_as_u128x6`), 112-byte
`ChainEpochOwn` packing (`pack_new_chainEpochDirOwn`, `pack_new_chainEpochOwn`), and
`CalleeSavedPreserved` helper automation for `ChainNewCore` and `ChainAddEpoch` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainNewPure

open Arm64
open AtomSep (
  Dfrac SepProp Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left ptsTo_append ptsTo_nil ptsToUninit_zero
)
open AtomSep.Pure (leBytes128_word128OfBytesLE)
open CryptoVerification.LibsignalSpqrV1 (
  Direction KeyHistory ChainEpochDirection ChainEpoch Chain
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  add_ofNat_bound addr_add_nat_add
)

/-- Preserves callee-saved SIMD registers `d8..d15` across calls. -/
abbrev SimdPreserved (rb0 rb : AtomSep.MachineRegs) : Prop :=
  AtomSep.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd }

theorem SimdPreserved.of_cs {rb0 rb rb' : AtomSep.MachineRegs}
    (h0 : SimdPreserved rb0 rb) (hcs : AtomSep.CalleeSavedPreserved rb rb') :
    SimdPreserved rb0 rb' :=
  { d8_eq := hcs.d8_eq.trans h0.d8_eq
    d9_eq := hcs.d9_eq.trans h0.d9_eq
    d10_eq := hcs.d10_eq.trans h0.d10_eq
    d11_eq := hcs.d11_eq.trans h0.d11_eq
    d12_eq := hcs.d12_eq.trans h0.d12_eq
    d13_eq := hcs.d13_eq.trans h0.d13_eq
    d14_eq := hcs.d14_eq.trans h0.d14_eq
    d15_eq := hcs.d15_eq.trans h0.d15_eq }

syntax (name := byCsPreservedNewTac) "by_cs_preserved" : tactic

@[tactic byCsPreservedNewTac]
meta def evalByCsPreservedNew : Lean.Elab.Tactic.Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := (← Lean.Meta.whnf (← Lean.instantiateMVars (← g.getType))).cleanupAnnotations
    if !tgt.isAppOfArity ``AtomSep.CalleeSavedPreserved 2 then
      Lean.Meta.throwTacticEx `by_cs_preserved g m!"not CalleeSavedPreserved"
    try
      g.assign (← AtomSep.SymExecImpl.proveCalleeSavedPreserved (tgt.getArg! 0) (tgt.getArg! 1))
      Lean.Elab.Tactic.replaceMainGoal []
    catch _ =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| (
        run_tac
          Lean.Elab.Tactic.liftMetaTactic1 fun mvarId => do
            let mut toClear : Array Lean.FVarId := #[]
            for ldecl? in (← Lean.MonadLCtx.getLCtx).decls.toArray.reverse do
              if let some ldecl := ldecl? then
                if !ldecl.isImplementationDetail then
                  let ty := (← Lean.Meta.whnf (← Lean.instantiateMVars ldecl.type)).cleanupAnnotations
                  if ldecl.hasValue then
                    if !ty.isConstOf ``AtomSep.MachineRegs then
                      toClear := toClear.push ldecl.fvarId
                  else
                    if !ty.isAppOfArity ``AtomSep.CalleeSavedPreserved 2 then
                      toClear := toClear.push ldecl.fvarId
            mvarId.tryClearMany toClear
        refine {
          d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
          d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_
        }
        all_goals (
          repeat (cases ‹AtomSep.CalleeSavedPreserved _ _›)
          dsimp +zetaDelta only at *
          simp_all +zetaDelta only []))))

theorem split_bytes96_as_u128x6 {bs : List (BitVec 8)} (hlen : bs.length = 96) :
    bs =
      (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      ((leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ++
        (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))) ∧
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs.take 32 ∧
    leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) =
      (bs.drop 32).take 32 ∧
    leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) =
      (bs.drop 64).take 32 := by
  have h01 : leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) =
      bs.take 32 := by
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, ← List.take_add]
  have h23 : leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) =
      (bs.drop 32).take 32 := by
    have h48 : (bs.drop 48).take 16 = ((bs.drop 32).drop 16).take 16 := by rw [List.drop_drop]
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      h48, ← List.take_add]
  have h45 : leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80) =
      (bs.drop 64).take 32 := by
    have h80 : (bs.drop 80).take 16 = ((bs.drop 64).drop 16).take 16 := by rw [List.drop_drop]
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      h80, ← List.take_add]
  refine ⟨?_, h01, h23, h45⟩
  rw [h01, h23, h45]
  have hd64 : (bs.drop 64).take 32 = bs.drop 64 := List.take_of_length_le (by simp [hlen])
  have hd32 : (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 := by
    have h64 : bs.drop 64 = (bs.drop 32).drop 32 := by rw [List.drop_drop]
    rw [h64, List.take_append_drop]
  rw [hd64, hd32, List.take_append_drop]

theorem leBytes128_word128_u64x2 (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) =
      leBytes64 a ++ leBytes64 b := by
  rw [leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]

theorem cst16_f0_split :
    leBytes128 0x0000000000000048_0000000000000020#128 =
      leBytes64 32#64 ++ leBytes64 72#64 := by decide

theorem madd_112_eq (bufPtr : BitVec 64) {k : Nat} (hk : k * 112 < 2 ^ 64) :
    bufPtr + BitVec.ofNat 64 k * 112#64 = bufPtr + BitVec.ofNat 64 (k * 112) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hk' : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h112 : (112#64 : BitVec 64).toNat = 112 := rfl
  rw [BitVec.toNat_mul, hk', h112, Nat.mod_eq_of_lt hk,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- Packs one freshly initialized 56-byte `ChainEpochDirection` (`next` of length `32`, empty `prev`
with capacity `72`, `ctr = 0#32`). -/
theorem pack_new_chainEpochDirOwn (block : BitVec 64 → Nat → SepProp)
    (dirPtr pNext pPrev : BitVec 64) (nextBs pad : List (BitVec 8))
    (hdir_bnd : dirPtr.toNat + 0x38 ≤ 2 ^ 64)
    (hnext_len : nextBs.length = 32)
    (hpad_len : pad.length = 4)
    (hpNext_ne : pNext ≠ 0#64) (hpNext_bnd : pNext.toNat + 32 ≤ 2 ^ 64)
    (hpPrev_ne : pPrev ≠ 0#64) (hpPrev_bnd : pPrev.toNat + 72 ≤ 2 ^ 64) :
    (ptsTo dirPtr .full (leBytes64 32#64 ++ leBytes64 pNext) ∗
      ptsTo (dirPtr + 0x10#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      ptsTo (dirPtr + 0x20#64) .full (leBytes64 pPrev ++ leBytes64 0#64) ∗
      ptsToU32 (dirPtr + 0x30#64) .full 0#32 ∗
      ptsTo (dirPtr + 0x34#64) .full pad ∗
      ptsTo pNext .full nextBs ∗
      block pNext 32 ∗
      ptsToUninit pPrev 72 ∗
      block pPrev 72) ⊢
      ChainEpochDirOwn block dirPtr .full (ChainEpochDirection.new nextBs) := by
  rw [cst16_f0_split,
    ptsTo_append (by simp),
    show BitVec.ofNat 64 (leBytes64 32#64).length = 8#64 from rfl,
    ptsTo_append (by simp),
    show dirPtr + 0x10#64 + BitVec.ofNat 64 (leBytes64 32#64).length = dirPtr + 0x18#64 from
      addr_add_nat_add dirPtr 16 8,
    ptsTo_append (by simp),
    show dirPtr + 0x20#64 + BitVec.ofNat 64 (leBytes64 pPrev).length = dirPtr + 0x28#64 from
      addr_add_nat_add dirPtr 32 8]
  unfold ChainEpochDirOwn ChainEpochDirection.new KeyHistory.new SpqrByteVecOwn
  apply Entails.trans _ (sepExists_intro _ pad)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hdir_bnd, hpad_len⟩ Entails.rfl)
  have hdr_next_bnd : dirPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hdr_prev_bnd : (dirPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)
  have hnext_phi : dirPtr.toNat + 24 ≤ 2 ^ 64 ∧ nextBs.length ≤ 32 ∧ 32 < 2 ^ 63 ∧
      pNext ≠ 0#64 ∧ pNext.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hdr_next_bnd, by omega, by decide, hpNext_ne, hpNext_bnd⟩
  have hprev_phi : (dirPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ 72 ∧
      72 < 2 ^ 63 ∧ pPrev ≠ 0#64 ∧ pPrev.toNat + 72 ≤ 2 ^ 64 :=
    ⟨hdr_prev_bnd, by simp, by decide, hpPrev_ne, hpPrev_bnd⟩
  have hnext_intro :
      (ptsToU64 dirPtr .full 32#64 ∗
        ptsToU64 (dirPtr + 8#64) .full pNext ∗
        ptsToU64 (dirPtr + 16#64) .full 32#64 ∗
        ptsTo pNext .full nextBs ∗
        block pNext 32) ⊢
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜dirPtr.toNat + 24 ≤ 2 ^ 64 ∧ nextBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 nextBs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full nextBs ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 nextBs.length) (cap - nextBs.length) ∗
              block bufPtr cap
            else emp))) := by
    apply Entails.trans _ (sepExists_intro _ 32)
    apply Entails.trans _ (sepExists_intro _ pNext)
    refine Entails.trans ?_ (pure_sepConj_intro_left hnext_phi Entails.rfl)
    simp only [hnext_len, show ¬ (32 = 0) by decide, ite_false, ite_true, Nat.sub_self,
      ptsToUninit_zero, AtomSep.emp_sepConj]
    sep_perm
  have hprev_intro :
      (ptsToU64 (dirPtr + 0x18#64) .full 72#64 ∗
        ptsToU64 (dirPtr + 0x20#64) .full pPrev ∗
        ptsToU64 (dirPtr + 0x28#64) .full 0#64 ∗
        ptsToUninit pPrev 72 ∗
        block pPrev 72) ⊢
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(dirPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ cap ∧
          cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (dirPtr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dirPtr + 0x18#64 + 8#64) .full bufPtr ∗
        ptsToU64 (dirPtr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full [] ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                (cap - ([] : List (BitVec 8)).length) ∗
              block bufPtr cap
            else emp))) := by
    apply Entails.trans _ (sepExists_intro _ 72)
    apply Entails.trans _ (sepExists_intro _ pPrev)
    refine Entails.trans ?_ (pure_sepConj_intro_left hprev_phi Entails.rfl)
    simp only [List.length_nil, show ¬ (72 = 0) by decide, ite_false, ite_true, Nat.sub_zero,
      ptsTo_nil, BitVec.add_zero, AtomSep.emp_sepConj,
      show dirPtr + 0x18#64 + 8#64 = dirPtr + 0x20#64 from addr_add_nat_add dirPtr 24 8,
      show dirPtr + 0x18#64 + 16#64 = dirPtr + 0x28#64 from addr_add_nat_add dirPtr 24 16]
    sep_perm
  refine Entails.trans ?_ (sepConj_mono hnext_intro (sepConj_mono_left _ hprev_intro))
  sep_perm

/-- Packs a freshly initialized 112-byte `ChainEpoch` slot (`0x140..0x15c` in `Chain::new` and
`0x190..0x1ac` in `Chain::add_epoch`) into `ChainEpochOwn`. -/
theorem pack_new_chainEpochOwn (block : BitVec 64 → Nat → SepProp)
    (slotPtr pNextS pPrevS pNextR pPrevR : BitVec 64)
    (genr8r padS padR : List (BitVec 8)) (dir : Direction)
    (hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hgen_len : genr8r.length = 96)
    (hpadS : padS.length = 4) (hpadR : padR.length = 4)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64) :
    (ptsTo slotPtr .full (leBytes64 32#64 ++ leBytes64 pNextS) ∗
      ptsTo (slotPtr + 0x10#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      ptsTo (slotPtr + 0x20#64) .full (leBytes64 pPrevS ++ leBytes64 0#64) ∗
      ptsToU32 (slotPtr + 0x30#64) .full 0#32 ∗
      ptsTo (slotPtr + 0x34#64) .full padS ∗
      ptsTo pNextS .full (Chain.cedForDirection genr8r dir).next ∗
      block pNextS 32 ∗
      ptsToUninit pPrevS 72 ∗
      block pPrevS 72 ∗
      ptsTo (slotPtr + 0x38#64) .full (leBytes64 32#64 ++ leBytes64 pNextR) ∗
      ptsTo (slotPtr + 0x48#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
      ptsTo (slotPtr + 0x58#64) .full (leBytes64 pPrevR ++ leBytes64 0#64) ∗
      ptsToU32 (slotPtr + 0x68#64) .full 0#32 ∗
      ptsTo (slotPtr + 0x6c#64) .full padR ∗
      ptsTo pNextR .full (Chain.cedForDirection genr8r dir.switch).next ∗
      block pNextR 32 ∗
      ptsToUninit pPrevR 72 ∗
      block pPrevR 72) ⊢
      ChainEpochOwn block slotPtr .full
        { send := Chain.cedForDirection genr8r dir
          recv := Chain.cedForDirection genr8r dir.switch } := by
  have hlenS : (Chain.cedForDirection genr8r dir).next.length = 32 := by
    cases dir <;> simp [Chain.cedForDirection, ChainEpochDirection.new, hgen_len]
  have hlenR : (Chain.cedForDirection genr8r dir.switch).next.length = 32 := by
    cases dir <;> simp [Direction.switch, Chain.cedForDirection, ChainEpochDirection.new, hgen_len]
  have hcedS_eq :
      ChainEpochDirection.new (Chain.cedForDirection genr8r dir).next =
        Chain.cedForDirection genr8r dir := by
    cases dir <;> rfl
  have hcedR_eq :
      ChainEpochDirection.new (Chain.cedForDirection genr8r dir.switch).next =
        Chain.cedForDirection genr8r dir.switch := by
    cases dir <;> rfl
  have hsend := pack_new_chainEpochDirOwn block slotPtr pNextS pPrevS
    (Chain.cedForDirection genr8r dir).next padS
    (by omega) hlenS hpadS hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd
  have hrecv_bnd : (slotPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 56) (n2 := 56) hslot_bnd
  have hrecv := pack_new_chainEpochDirOwn block (slotPtr + 0x38#64) pNextR pPrevR
    (Chain.cedForDirection genr8r dir.switch).next padR
    hrecv_bnd hlenR hpadR hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  rw [hcedS_eq] at hsend
  rw [hcedR_eq] at hrecv
  simp only [
    show slotPtr + 0x38#64 + 0x10#64 = slotPtr + 0x48#64 from addr_add_nat_add slotPtr 56 16,
    show slotPtr + 0x38#64 + 0x20#64 = slotPtr + 0x58#64 from addr_add_nat_add slotPtr 56 32,
    show slotPtr + 0x38#64 + 0x30#64 = slotPtr + 0x68#64 from addr_add_nat_add slotPtr 56 48,
    show slotPtr + 0x38#64 + 0x34#64 = slotPtr + 0x6c#64 from addr_add_nat_add slotPtr 56 52]
    at hrecv
  unfold ChainEpochOwn
  refine Entails.trans ?_ (pure_sepConj_intro_left hslot_bnd (sepConj_mono_left _ hsend))
  refine Entails.trans ?_ (sepConj_mono_right _ hrecv)
  sep_perm

end LibsignalBinary.Proofs.Spqr.ChainNewPure
