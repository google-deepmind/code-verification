/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import GeneratedLean.VDec.RtMemcmpDecomp
import GeneratedLean.VDec.RtStrlenDecomp
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.IR.BV
import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr

/-!
# `memcmp`, `bcmp`, and `strlen` Proofs (`LibsignalBinary.Proofs.Runtime.MemcmpStrlen`)

Verifies the 3 musl comparison/string code atoms in `GeneratedLean.RuntimeAtoms`
([LibsignalBinary](../../../README.md)) via `VDec.Extract`:
1. `memcmpAtom` (`memcmp_atom_ok`, `memcmp_sym_ok`) and `bcmpAtom` (`bcmp_atom_ok`, `bcmp_sym_ok`)
   against `bcmpSpec`.
2. Pure Mycroft 64-bit word-zero mask characterization (`mycroftZeroMask_eq_zero_iff`).
3. `strlenAtom` (`strlen_atom_ok`, `strlen_sym_ok`) against `strlenPaddedSpec` over
   `cstrPaddedPtsTo` (`7 ≤ pad.length`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.MemcmpStrlen

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded ptsTo ptsTo_append ptsTo_agree pure_elim pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right step_atom_tail_jump26
  conditionHolds_EQ_subPState)
open AtomSep.ObjLink (LinkPlacement)
open GeneratedLean.VDec.RtMemcmpDecomp (rtMemcmpMachCFG rtMemcmpHints rtMemcmpIR
  rtMemcmp_decompiled rtMemcmp_all64 rtMemcmp_noAllocas rtMemcmpPureFuel
  rtMemcmpPureFuelBlk0_succ rtMemcmpPureFuelBlk1 rtMemcmpPureFuelBlk1_succ
  rtMemcmpPureFuelBlk2_succ rtMemcmpPureFuelBlk3_succ rtMemcmpPureFuelBlk4_succ
  rtMemcmpPureFuelBlk5_succ rtMemcmpPureFuel_eq_some)
open GeneratedLean.VDec.RtStrlenDecomp (rtStrlenMachCFG rtStrlenHints rtStrlenIR
  rtStrlen_decompiled rtStrlen_all64 rtStrlen_noAllocas rtStrlenPureFuel
  rtStrlenPureFuelBlk0_succ rtStrlenPureFuelBlk1 rtStrlenPureFuelBlk1_succ
  rtStrlenPureFuelBlk2_succ rtStrlenPureFuelBlk3_succ rtStrlenPureFuelBlk4_succ
  rtStrlenBlk5Step rtStrlenPureFuelBlk5 rtStrlenPureFuelBlk6 rtStrlenPureFuelBlk6_succ
  rtStrlenPureFuelBlk7 rtStrlenPureFuelBlk7_succ rtStrlenPureFuelBlk8_succ
  rtStrlenPureFuelBlk9_succ rtStrlenPureFuel_eq_some)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom strlenAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec cstrPaddedPtsTo strlenPaddedSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open VDec.Extract (ReadRegion regionsOwn readMemRegions sepRegionsToMem
  liftFnAtom_pure_sound abiCallOk_of_pure_spec_conseq)
open VDec.IR (conditionHolds_EQ_logicalPState_decide conditionHolds_NE_logicalPState_decide)

/-! ## 1. Pure BitVec & Memory-Read Helpers -/

private theorem u8_eq_of_zext32_eq {a b : BitVec 8} (h : a.zeroExtend 32 = b.zeroExtend 32) : a = b := by
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at ht
  have := a.isLt; have := b.isLt; exact BitVec.eq_of_toNat_eq (by omega)

private theorem readMemRegions_head_b8 (base : BitVec 64) (bs : List (BitVec 8))
    (rest : List ReadRegion) {k : Nat} (hk : k < bs.length) (hk64 : k < 2 ^ 64) :
    readMemRegions ((base, bs) :: rest) (base + BitVec.ofNat 64 k) .B8 = some [bs[k]'hk] := by
  have hoff : (base + BitVec.ofNat 64 k - base).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  simp only [readMemRegions, MemWidth.bytes, hoff, show k + 1 ≤ bs.length from hk, decide_true, ↓reduceIte,
    AtomSep.Pure.readSlice]
  congr 1; rw [List.drop_eq_getElem_cons hk]; rfl

private theorem readMemRegions_singleton_x64 (base : BitVec 64) (bs : List (BitVec 8))
    {k : Nat} (hk8 : k + 8 ≤ bs.length) (hk64 : k < 2 ^ 64) :
    readMemRegions [(base, bs)] (base + BitVec.ofNat 64 k) .X64 = some (AtomSep.Pure.readSlice bs k 8) := by
  have hoff : (base + BitVec.ofNat 64 k - base).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  simp only [readMemRegions, MemWidth.bytes, hoff, hk8, decide_true, ↓reduceIte]

private theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) {k : Nat} (hk8 : k + 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs k 8) 0 = word64OfBytesLE bs k := by
  rw [show AtomSep.Pure.readSlice bs k 8 = leBytes64 (word64OfBytesLE bs k) from
    (AtomSep.Pure.leBytes64_word64OfBytesLE hk8).symm, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem ptsTo_extract_byte {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k < bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs ⊢ ptsTo (p + BitVec.ofNat 64 k) dq [bs[k]'hk] ∗
      (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k + 1#64) dq (bs.drop (k + 1))) := by
  have hlist : bs = bs.take k ++ ([bs[k]'hk] ++ bs.drop (k + 1)) := by
    have hdrop : bs.drop k = [bs[k]'hk] ++ bs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [← hdrop, List.take_append_drop]
  conv => lhs; rw [hlist]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega), ptsTo_append (by simp; omega)]
  sep_cancel

private theorem ptsTo_overlap_agree (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (h1 : bs1.length ≤ 2 ^ 64) (h2 : bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      ⌜∀ (j : Nat) (hj : j < bs1.length) (i : Nat) (hi : i < bs2.length),
        p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 i → bs1[j]'hj = bs2[i]'hi⌝ ∗
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
  by_cases hφ : ∀ (j : Nat) (hj : j < bs1.length) (i : Nat) (hi : i < bs2.length),
      p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 i → bs1[j]'hj = bs2[i]'hi
  · exact pure_sepConj_intro_left hφ Entails.rfl
  · rcases Classical.not_forall.mp hφ with ⟨j, hφ⟩; rcases Classical.not_forall.mp hφ with ⟨hj, hφ⟩
    rcases Classical.not_forall.mp hφ with ⟨i, hφ⟩; rcases Classical.not_forall.mp hφ with ⟨hi, hφ⟩
    rcases Classical.not_imp.mp hφ with ⟨haddr, hne⟩
    refine Entails.trans (AtomSep.sepConj_mono (ptsTo_extract_byte hj h1) (ptsTo_extract_byte hi h2)) ?_
    rw [haddr]
    refine Entails.trans (Q := (ptsTo (p2 + BitVec.ofNat 64 i) dq1 [bs1[j]'hj] ∗
        ptsTo (p2 + BitVec.ofNat 64 i) dq2 [bs2[i]'hi]) ∗
        ((ptsTo p1 dq1 (bs1.take j) ∗ ptsTo (p2 + BitVec.ofNat 64 i + 1#64) dq1 (bs1.drop (j + 1))) ∗
         (ptsTo p2 dq2 (bs2.take i) ∗ ptsTo (p2 + BitVec.ofNat 64 i + 1#64) dq2 (bs2.drop (i + 1)))))
      (by sep_cancel) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_agree (by rfl))) ?_
    exact pure_sepConj_elim_left fun heq => absurd (List.cons.inj heq).1 hne

/-! ## 2. `memcmp` & `bcmp` (`bcmpSpec`) -/

private def memcmpRet : List (BitVec 8) → List (BitVec 8) → BitVec 64
  | b1 :: t1, b2 :: t2 => if b1 = b2 then memcmpRet t1 t2 else (b1.zeroExtend 32 - b2.zeroExtend 32).zeroExtend 64
  | _, _ => 0#64

private theorem memcmpRet_trunc32_eq_zero_iff :
    ∀ {bs1 bs2 : List (BitVec 8)}, bs1.length = bs2.length → ((memcmpRet bs1 bs2).truncate 32 = 0#32 ↔ bs1 = bs2)
  | [], [], _ => by simp [memcmpRet]
  | b1 :: t1, b2 :: t2, hlen => by
      dsimp only [memcmpRet]
      by_cases hb : b1 = b2
      · subst hb; simp only [↓reduceIte, List.cons.injEq, true_and]
        exact memcmpRet_trunc32_eq_zero_iff (Nat.succ.inj hlen)
      · simp only [hb, ↓reduceIte, List.cons.injEq, false_and, iff_false]
        rw [AtomSep.truncate32_zeroExtend64]; intro hz
        have heq := congrArg (· + b2.zeroExtend 32) hz
        simp only [BitVec.sub_add_cancel, BitVec.zero_add] at heq
        exact hb (u8_eq_of_zext32_eq heq)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private theorem readMemRegions_second_b8 (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hagree : ∀ (j : Nat) (hj : j < bs1.length) (i : Nat) (hi : i < bs2.length),
      p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 i → bs1[j]'hj = bs2[i]'hi)
    {k : Nat} (hk : k < bs2.length) (hk64 : k < 2 ^ 64) :
    readMemRegions [(p1, bs1), (p2, bs2)] (p2 + BitVec.ofNat 64 k) .B8 = some [bs2[k]'hk] := by
  by_cases hhit : (p2 + BitVec.ofNat 64 k - p1).toNat + 1 ≤ bs1.length
  · dsimp only [readMemRegions, MemWidth.bytes]
    simp only [hhit, decide_true, ↓reduceIte, AtomSep.Pure.readSlice]
    let j := (p2 + BitVec.ofNat 64 k - p1).toNat
    have hj : j < bs1.length := by omega
    have haddr : p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 k := by
      rw [show BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 k - p1 from by
        dsimp only [j]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], BitVec.add_comm, BitVec.sub_add_cancel]
    change some (List.take 1 (List.drop j bs1)) = some [bs2[k]'hk]
    rw [List.drop_eq_getElem_cons hj]; simp [hagree j hj k hk haddr]
  · rw [show readMemRegions [(p1, bs1), (p2, bs2)] (p2 + BitVec.ofNat 64 k) .B8 =
        readMemRegions [(p2, bs2)] (p2 + BitVec.ofNat 64 k) .B8 from by
      conv => lhs; unfold readMemRegions
      simp only [MemWidth.bytes, hhit, decide_false, Bool.false_eq_true, ↓reduceIte]]
    exact readMemRegions_head_b8 p2 bs2 [] hk hk64

private theorem rtMemcmpPureFuelBlk1_eval (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) (htot : bs1.length < 2 ^ 64)
    (hagree : ∀ (j : Nat) (hj : j < bs1.length) (i : Nat) (hi : i < bs2.length),
      p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 i → bs1[j]'hj = bs2[i]'hi) :
    ∀ (rem k fuel : Nat), k + rem = bs1.length → 2 * rem + 3 ≤ fuel →
      rtMemcmpPureFuelBlk1 [(p1, bs1), (p2, bs2)] fuel
        (BitVec.ofNat 64 k) (BitVec.ofNat 64 bs1.length) p1 (p2 - 1#64) =
      some (memcmpRet (bs1.drop k) (bs2.drop k))
  | 0, k, fuel, hsum, hfuel => by
      have hk : k = bs1.length := by omega
      subst hk
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
      rw [rtMemcmpPureFuelBlk1_succ, conditionHolds_EQ_subPState]
      simp only [beq_self_eq_true, ↓reduceIte, rtMemcmpPureFuelBlk4_succ, rtMemcmpPureFuelBlk5_succ]
      rw [List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le (by omega)]; rfl
  | rem + 1, k, fuel, hsum, hfuel => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have hk1 : k < bs1.length := by omega
      have hk2 : k < bs2.length := by omega
      have hk64 : k < 2 ^ 64 := by omega
      have hne : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 bs1.length := fun heq => by
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt htot] at ht; omega
      rw [rtMemcmpPureFuelBlk1_succ, conditionHolds_EQ_subPState, beq_eq_false_iff_ne.mpr hne]
      simp only [Bool.false_eq_true, ↓reduceIte, rtMemcmpPureFuelBlk2_succ]
      rw [readMemRegions_head_b8 p1 bs1 [(p2, bs2)] hk1 hk64]; dsimp only [Bind.bind, Option.bind, List.headD]
      rw [show (p2 - 1#64) + (BitVec.ofNat 64 k + 1#64) = p2 + BitVec.ofNat 64 k from by
            rw [BitVec.add_comm (BitVec.ofNat 64 k) 1#64, ← BitVec.add_assoc, BitVec.sub_add_cancel],
          readMemRegions_second_b8 p1 p2 bs1 bs2 hagree hk2 hk64]
      dsimp only [Bind.bind, Option.bind, List.headD]
      simp only [conditionHolds_EQ_subPState]
      rw [List.drop_eq_getElem_cons hk1, List.drop_eq_getElem_cons hk2]; dsimp only [memcmpRet]
      by_cases hb : bs1[k]'hk1 = bs2[k]'hk2
      · simp only [hb, beq_self_eq_true, ↓reduceIte]
        rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
        exact rtMemcmpPureFuelBlk1_eval p1 p2 bs1 bs2 hlen htot hagree rem (k + 1) f (by omega) (by omega)
      · have hne32 : (bs1[k]'hk1).zeroExtend 32 ≠ (bs2[k]'hk2).zeroExtend 32 := fun h => hb (u8_eq_of_zext32_eq h)
        simp only [hb, ↓reduceIte, beq_eq_false_iff_ne.mpr hne32, Bool.false_eq_true]
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
        simp only [rtMemcmpPureFuelBlk3_succ, rtMemcmpPureFuelBlk5_succ, AtomSep.truncate32_zeroExtend64]

/-- `memcmpAtom` satisfies `bcmpSpec p1 p2 dq1 dq2 bs1 bs2`. -/
theorem memcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  by_cases hlen : bs1.length = bs2.length
  · let preP : MachineRegs → Prop := fun rb =>
      rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64 ∧
      (∀ (j : Nat) (hj : j < bs1.length) (i : Nat) (hi : i < bs2.length),
        p1 + BitVec.ofNat 64 j = p2 + BitVec.ofNat 64 i → bs1[j]'hj = bs2[i]'hi)
    have hpure := liftFnAtom_pure_sound (onExit := onExit) (pl := pl) (ctx := ctx)
      memcmpAtom rtMemcmpMachCFG rtMemcmpHints rtMemcmpIR 3
      preP (fun _ => [(p1, dq1, bs1), (p2, dq2, bs2)]) (fun _ => memcmpRet bs1 bs2)
      (fun _ => 2 * bs1.length + 4) hcode rtMemcmp_decompiled rtMemcmp_all64 rfl rfl rfl {}
      (fun rb ⟨hx0, hx1, hx2, _, _, hagree⟩ => by
        have htot : bs1.length < 2 ^ 64 := by have := rb.x2.isLt; omega
        have hx2_eq : rb.x2 = BitVec.ofNat 64 bs1.length := by rw [← hx2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        change VDec.Extract.evalPureFuel rtMemcmpIR _ [(p1, bs1), (p2, bs2)]
          (2 * bs1.length + 4) rtMemcmpIR.entry [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] = _
        rw [hx0, hx1, hx2_eq]; refine rtMemcmpPureFuel_eq_some _ _ _ _ _ _ ?_
        dsimp only [rtMemcmpPureFuel]; rw [rtMemcmpPureFuelBlk0_succ]
        simpa using rtMemcmpPureFuelBlk1_eval p1 p2 bs1 bs2 hlen htot hagree bs1.length 0
          (2 * bs1.length + 3) (Nat.zero_add _) (Nat.le_refl _))
      (by decide) rtMemcmp_noAllocas
    refine abiCallOk_of_pure_spec_conseq (Nat.le_refl 0) (fun rb => ?_) (fun _ rb' => ?_) hpure
    · dsimp only [bcmpSpec, regionsOwn, preP]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, hb1, hb2⟩ =>
        Entails.trans (ptsTo_overlap_agree p1 p2 dq1 dq2 bs1 bs2 (by omega) (by omega))
          (pure_sepConj_elim_left fun hagree => pure_sepConj_intro_left ⟨hx0, hx1, hx2, hb1, hb2, hagree⟩ (by sep_cancel))
    · dsimp only [bcmpSpec, regionsOwn]
      exact pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_intro_left (by rw [hx0]; exact memcmpRet_trunc32_eq_zero_iff hlen) (by sep_cancel)
  · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [bcmpSpec]
    apply AtomSep.Reaches.assert_pure
      (φ := rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
        bs1.length = bs2.length ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨_, _, _, h, _, _⟩; exact absurd h hlen

theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_memcmp]; exact memcmp_atom_ok hcode p1 p2 dq1 dq2 bs1 bs2

/-- `bcmpAtom` (1-instruction `b memcmp` tail-call) satisfies `bcmpSpec` given `memcmp`. -/
theorem bcmp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hpl : RuntimePlacement pl) (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :
    AbiCallOk onExit (pl.atomAddr bcmpAtom.id) ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  rw [show pl.atomAddr bcmpAtom.id = pl.atomAddr bcmpAtom.id + BitVec.ofNat 64 0 by simp]
  refine step_atom_tail_jump26 hbcmp rfl rfl rfl rfl (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_bcmp]; exact hmemcmp

theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hbcmp : ctx ⊢ CodeAtomLoaded bcmpAtom pl)
    (hmemcmp : ctx ⊢ CodeAtomLoaded memcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; exact bcmp_atom_ok hpl hbcmp (memcmp_sym_ok hpl hmemcmp p1 p2 dq1 dq2 bs1 bs2)

/-! ## 3. Pure Mycroft Word-Zero Mask Characterization -/

/-- Mycroft 64-bit zero-byte test mask `((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64`. -/
@[expose] def mycroftZeroMask (w : BitVec 64) : BitVec 64 :=
  ((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64

private theorem c01_byte_eq_one : ∀ k : Fin 8, (0x0101010101010101#64 : BitVec 64).toNat / 2 ^ (8 * k.val) % 256 = 1 := by
  decide

private theorem c80_bit_mod7 {idx : Nat} (hidx : idx < 64)
    (h : (0x8080808080808080#64 : BitVec 64).getLsbD idx = true) : idx % 8 = 7 := by
  have h16 : ∀ r : Fin 16, (0x8080#16 : BitVec 16).getLsbD r.val = true → r.val % 8 = 7 := by decide
  rw [show (0x8080808080808080#64 : BitVec 64) = ((0x8080#16 ++ 0x8080#16) ++ (0x8080#16 ++ 0x8080#16)) from rfl] at h
  by_cases h32 : idx < 32 <;> simp only [BitVec.getLsbD_append, h32, ↓reduceIte] at h
  · by_cases h16' : idx < 16 <;> simp only [h16', ↓reduceIte] at h
    · exact h16 ⟨idx, h16'⟩ h
    · have := h16 ⟨idx - 16, by omega⟩ h; dsimp only at this; omega
  · by_cases h16' : idx - 32 < 16 <;> simp only [h16', ↓reduceIte] at h
    · have := h16 ⟨idx - 32, h16'⟩ h; dsimp only at this; omega
    · have := h16 ⟨idx - 32 - 16, by omega⟩ h; dsimp only at this; omega

private theorem nat_div_sub_of_mod_le {a b d : Nat} (hd : 0 < d) (hab : b ≤ a) (hmod : b % d ≤ a % d) :
    (a - b) / d = a / d - b / d := by
  have h1 := Nat.div_add_mod a d; have h2 := Nat.div_add_mod b d
  have hmul := Nat.mul_le_mul_left d (Nat.div_le_div_right (c := d) hab)
  have hsub : a - b = d * (a / d - b / d) + (a % d - b % d) := by rw [Nat.mul_sub_left_distrib]; omega
  have hrem_lt : a % d - b % d < d := by have := Nat.mod_lt a hd; omega
  rw [hsub, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem extractLsb'_byte_pos {w : BitVec 64} {k : Nat} (hne : w.extractLsb' (8 * k) 8 ≠ 0#8) :
    1 ≤ w.toNat / 2 ^ (8 * k) % 256 := by
  apply Classical.byContradiction; intro h; apply hne; apply BitVec.eq_of_toNat_eq
  unfold BitVec.extractLsb'; rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change w.toNat / 2 ^ (8 * k) % 256 = 0; omega

private theorem mycroft_prefix_ge (w : BitVec 64) (hall : ∀ i < 8, w.extractLsb' (8 * i) 8 ≠ 0#8) :
    ∀ k ≤ 8, (0x0101010101010101#64 : BitVec 64).toNat % 2 ^ (8 * k) ≤ w.toNat % 2 ^ (8 * k)
  | 0, _ => by simp
  | k + 1, hk => by
      have hih := mycroft_prefix_ge w hall k (by omega)
      have hbk := extractLsb'_byte_pos (hall k (by omega))
      have hsplit (x : Nat) : x % (2 ^ (8 * k) * 256) = x % 2 ^ (8 * k) + 2 ^ (8 * k) * (x / 2 ^ (8 * k) % 256) := by
        have hd : 0 < 2 ^ (8 * k) := Nat.pow_pos (by omega)
        have h1 := Nat.div_add_mod x (2 ^ (8 * k)); have h2 := Nat.div_add_mod (x / 2 ^ (8 * k)) 256
        have h3 : x = 2 ^ (8 * k) * 256 * (x / 2 ^ (8 * k) / 256) +
            (x % 2 ^ (8 * k) + 2 ^ (8 * k) * (x / 2 ^ (8 * k) % 256)) := by
          calc x = 2 ^ (8 * k) * (x / 2 ^ (8 * k)) + x % 2 ^ (8 * k) := h1.symm
            _ = 2 ^ (8 * k) * (256 * (x / 2 ^ (8 * k) / 256) + x / 2 ^ (8 * k) % 256) + x % 2 ^ (8 * k) := by rw [h2]
            _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
        have hlt : x % 2 ^ (8 * k) + 2 ^ (8 * k) * (x / 2 ^ (8 * k) % 256) < 2 ^ (8 * k) * 256 := by
          have hm := Nat.mod_lt x hd; have hle := Nat.mul_le_mul_left (2 ^ (8 * k)) (by omega : x / 2 ^ (8 * k) % 256 ≤ 255); omega
        conv => lhs; rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [show 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 by rw [Nat.mul_succ, Nat.pow_add],
          hsplit, hsplit, c01_byte_eq_one ⟨k, by omega⟩]
      have := Nat.mul_le_mul_left (2 ^ (8 * k)) hbk; omega

/-- Exact characterization of the Mycroft 64-bit zero-byte mask used in musl `strlen`:
the mask is `0#64` if and only if every byte lane `0 ≤ i < 8` of `w` is nonzero. -/
theorem mycroftZeroMask_eq_zero_iff (w : BitVec 64) :
    mycroftZeroMask w = 0#64 ↔ ∀ i < 8, w.extractLsb' (8 * i) 8 ≠ 0#8 := by
  constructor
  · intro h i hi
    exact VerifiedLibraries.RustStd.Pure.swar_no_zero_byte
      (by rw [VerifiedLibraries.RustStd.Pure.not_swarMask_eq, BitVec.and_comm]; exact h) i hi
  · intro hall; apply BitVec.eq_of_getLsbD_eq; intro idx hidx
    simp only [mycroftZeroMask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    cases h80 : (0x8080808080808080#64 : BitVec 64).getLsbD idx
    · simp
    · have hmod7 : idx % 8 = 7 := c80_bit_mod7 hidx h80
      let k := idx / 8
      have hk : k < 8 := by omega
      have hidx_eq : idx = 8 * k + 7 := by omega
      cases hwbit : w.getLsbD idx
      · simp only [Bool.not_false, Bool.and_true, Bool.eq_false_iff, hidx, decide_true]
        have hge64 : (0x0101010101010101#64 : BitVec 64).toNat ≤ w.toNat := by
          have h8 := mycroft_prefix_ge w hall 8 (Nat.le_refl _)
          simpa [Nat.mod_eq_of_lt w.isLt, Nat.mod_eq_of_lt (by decide : (0x0101010101010101#64 : BitVec 64).toNat < 2 ^ 64)] using h8
        have hc01 : (0x0101010101010101#64 : BitVec 64).toNat / 2 ^ (8 * k) % 256 = 1 :=
          c01_byte_eq_one ⟨k, hk⟩
        have hbk_pos := extractLsb'_byte_pos (hall k hk)
        have hbk_lt128 : w.toNat / 2 ^ (8 * k) % 256 < 128 := by
          have htb : w.toNat.testBit (8 * k + 7) = false := by
            rw [← BitVec.getElem_eq_testBit_toNat (h := by omega), ← BitVec.getLsbD_eq_getElem (h := by omega), ← hidx_eq]; exact hwbit
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, Nat.pow_add, ← Nat.div_div_eq_div_mul] at htb
          change ¬ (w.toNat / 2 ^ (8 * k) / 128 % 2 = 1) at htb; omega
        have hsub_byte : (w - 0x0101010101010101#64).toNat / 2 ^ (8 * k) % 256 < 128 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge64),
              nat_div_sub_of_mod_le (Nat.pow_pos (by omega : 0 < 2)) hge64 (mycroft_prefix_ge w hall k (by omega))]
          have hdiv_le := Nat.div_le_div_right (c := 2 ^ (8 * k)) hge64
          have hq1 := Nat.div_add_mod (w.toNat / 2 ^ (8 * k)) 256
          have hq2 := Nat.div_add_mod ((0x0101010101010101#64 : BitVec 64).toNat / 2 ^ (8 * k)) 256
          have hqle := Nat.div_le_div_right (c := 256) hdiv_le
          have hdiff : w.toNat / 2 ^ (8 * k) - (0x0101010101010101#64 : BitVec 64).toNat / 2 ^ (8 * k) =
              256 * (w.toNat / 2 ^ (8 * k) / 256 - (0x0101010101010101#64 : BitVec 64).toNat / 2 ^ (8 * k) / 256) +
              (w.toNat / 2 ^ (8 * k) % 256 - 1) := by omega
          rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        intro htrue
        have htb : (w - 0x0101010101010101#64).toNat.testBit (8 * k + 7) = true := by
          rw [← BitVec.getElem_eq_testBit_toNat (h := by omega), ← BitVec.getLsbD_eq_getElem (h := by omega), ← hidx_eq]; exact htrue
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, Nat.pow_add, ← Nat.div_div_eq_div_mul] at htb
        change (w - 0x0101010101010101#64).toNat / 2 ^ (8 * k) / 128 % 2 = 1 at htb; omega
      · simp

/-! ## 4. `strlen` (`strlenPaddedSpec`) -/

private theorem alu_mycroft_eq (w : BitVec 64) :
    ((w + 0xfefefefefefefeff#64) &&& ~~~w) &&& 0x8080808080808080#64 = mycroftZeroMask w := by
  rw [show (0xfefefefefefefeff#64 : BitVec 64) = -0x0101010101010101#64 from by decide, ← BitVec.sub_eq_add_neg]; rfl

private theorem full_byte_ne_zero {s pad : List (BitVec 8)} {k : Nat} (h0 : 0#8 ∉ s) (hk : k < s.length) :
    (s ++ [0#8] ++ pad)[k]'(by simp; omega) ≠ 0#8 := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]
  intro hz; exact h0 (hz ▸ List.getElem_mem hk)

private theorem full_byte_at_end {s pad : List (BitVec 8)} : (s ++ [0#8] ++ pad)[s.length]'(by simp) = 0#8 := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]; simp

private theorem step8_le_of_mycroft_zero {s pad : List (BitVec 8)} {k : Nat}
    (hk : k ≤ s.length) (hpad : 7 ≤ pad.length)
    (hz : mycroftZeroMask (word64OfBytesLE (s ++ [0#8] ++ pad) k) = 0#64) : k + 8 ≤ s.length := by
  apply Classical.byContradiction; intro hlt
  have hne := (mycroftZeroMask_eq_zero_iff _).mp hz (s.length - k) (by omega)
  rw [VerifiedLibraries.RustStd.Pure.word64OfBytesLE_extract_byte (by simp; omega) (by omega)] at hne
  simp only [show k + (s.length - k) = s.length by omega, full_byte_at_end] at hne; exact hne rfl

private theorem rtStrlenPureFuelBlk7_eval (ptr : BitVec 64) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64) :
    ∀ (rem k fuel : Nat), k + rem = s.length → 2 * rem + 2 ≤ fuel →
      rtStrlenPureFuelBlk7 [(ptr, s ++ [0#8] ++ pad)] fuel (ptr + BitVec.ofNat 64 k) ptr =
        some (BitVec.ofNat 64 s.length)
  | 0, k, fuel, hsum, hfuel => by
      have hk : k = s.length := by omega
      subst hk; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [rtStrlenPureFuelBlk7_succ, readMemRegions_head_b8 ptr (s ++ [0#8] ++ pad) [] (by simp) (by omega)]
      dsimp only [Bind.bind, Option.bind, List.headD]; rw [full_byte_at_end]
      simp only [show (0#8 : BitVec 8).zeroExtend 32 = 0#32 from rfl, beq_self_eq_true, ↓reduceIte,
        rtStrlenPureFuelBlk9_succ]
      rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  | rem + 1, k, fuel, hsum, hfuel => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have hne : ((s ++ [0#8] ++ pad)[k]'(by simp; omega)).zeroExtend 32 ≠ 0#32 := fun h =>
        full_byte_ne_zero (pad := pad) h0 (by omega) (u8_eq_of_zext32_eq h)
      rw [rtStrlenPureFuelBlk7_succ, readMemRegions_head_b8 ptr (s ++ [0#8] ++ pad) [] (by simp; omega) (by omega)]
      dsimp only [Bind.bind, Option.bind, List.headD]
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, rtStrlenPureFuelBlk8_succ]
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact rtStrlenPureFuelBlk7_eval ptr s pad h0 hbnd rem (k + 1) f (by omega) (by omega)

private theorem opt_bind_some {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl

private theorem rtStrlenBlk5Step_eval {mem : List ReadRegion}
    {kt : BitVec 64 → BitVec 64 → Option (BitVec 64)}
    {kf : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)}
    {p0 p2 : BitVec 64} {bs : List (BitVec 8)}
    (hread : readMemRegions mem p0 .X64 = some bs) {w : BitVec 64} (hw : word64OfBytesLE bs 0 = w) :
    rtStrlenBlk5Step mem kt kf p0 0xfefefefefefefeff#64 p2 =
      if mycroftZeroMask w ≠ 0#64 then kt p0 p2 else kf p0 0xfefefefefefefeff#64 p2 := by
  unfold rtStrlenBlk5Step; rw [hread, opt_bind_some, hw]
  have hc : ConditionHolds .NE (AtomSep.logicalPState
      (((w + 0xfefefefefefefeff#64) &&& ~~~w) &&& 0x8080808080808080#64)) = decide (mycroftZeroMask w ≠ 0#64) := by
    rw [alu_mycroft_eq, conditionHolds_NE_logicalPState_decide]
  by_cases hnz : mycroftZeroMask w ≠ 0#64
  · rw [decide_eq_true hnz] at hc; simp only [hc, ↓reduceIte, ite_eq_left_iff.mpr fun h => absurd hnz h]
  · rw [decide_eq_false hnz] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff.mpr fun h => absurd h hnz]

private theorem rtStrlenPureFuelBlk5_eval (ptr : BitVec 64) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hpad : 7 ≤ pad.length) (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (w k fuel : Nat) (hk : k ≤ s.length) (hw : s.length < k + 8 * w)
    (hfuel : 2 * w + 2 * (s.length - k) + 3 ≤ fuel) :
    rtStrlenPureFuelBlk5 [(ptr, s ++ [0#8] ++ pad)] fuel (ptr + BitVec.ofNat 64 k) 0xfefefefefefefeff#64 ptr =
      some (BitVec.ofNat 64 s.length) := by
  induction w generalizing k fuel with
  | zero => omega
  | succ w ih =>
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
      have hk8 : k + 8 ≤ (s ++ [0#8] ++ pad).length := by simp; omega
      change rtStrlenBlk5Step [(ptr, s ++ [0#8] ++ pad)] (rtStrlenPureFuelBlk7 [(ptr, s ++ [0#8] ++ pad)] f1)
        (rtStrlenPureFuelBlk6 [(ptr, s ++ [0#8] ++ pad)] f1) (ptr + BitVec.ofNat 64 k) 0xfefefefefefefeff#64 ptr = _
      rw [rtStrlenBlk5Step_eval (readMemRegions_singleton_x64 ptr (s ++ [0#8] ++ pad) hk8 (by omega))
        (word64OfBytesLE_readSlice _ hk8)]
      by_cases hnz : mycroftZeroMask (word64OfBytesLE (s ++ [0#8] ++ pad) k) ≠ 0#64
      · rw [ite_eq_left_iff.mpr fun h => absurd hnz h]
        exact rtStrlenPureFuelBlk7_eval ptr s pad h0 hbnd (s.length - k) k f1 (by omega) (by omega)
      · rw [ite_eq_right_iff.mpr fun h => absurd h hnz]
        have hk8_s : k + 8 ≤ s.length := step8_le_of_mycroft_zero hk hpad (Classical.byContradiction hnz)
        obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
        rw [rtStrlenPureFuelBlk6_succ, BitVec.add_assoc,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        exact ih (k + 8) f2 hk8_s (by omega) (by omega)

private theorem rtStrlenPureFuelBlk1_eval (ptr : BitVec 64) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hpad : 7 ≤ pad.length) (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64)
    (rem k fuel : Nat) (hsum : k + rem = s.length) (hfuel : 4 * rem + 2 * (s.length + 1) + 6 ≤ fuel) :
    rtStrlenPureFuelBlk1 [(ptr, s ++ [0#8] ++ pad)] fuel (ptr + BitVec.ofNat 64 k) ptr =
      some (BitVec.ofNat 64 s.length) := by
  induction rem generalizing k fuel with
  | zero | succ rem' ih =>
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
    rw [rtStrlenPureFuelBlk1_succ, conditionHolds_EQ_logicalPState_decide]
    by_cases hal : (ptr + BitVec.ofNat 64 k) &&& 7#64 = 0#64
    · simp only [hal, decide_true, ↓reduceIte]
      obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
      rw [rtStrlenPureFuelBlk4_succ,
          show (((0x0#64 ||| 0xfefefefefefefefe#64) &&& 0xffffffffffff0000#64) ||| 0xfeff#64 : BitVec 64) =
            0xfefefefefefefeff#64 from by decide]
      exact rtStrlenPureFuelBlk5_eval ptr s pad h0 hpad hbnd (s.length + 1) k f2 (by omega) (by omega) (by omega)
    · simp only [hal, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
      rw [rtStrlenPureFuelBlk2_succ, readMemRegions_head_b8 ptr (s ++ [0#8] ++ pad) [] (by simp; omega) (by omega)]
      dsimp only [Bind.bind, Option.bind, List.headD]
      first
      | (have hk : k = s.length := by omega
         subst hk; rw [full_byte_at_end]
         simp only [show (0#8 : BitVec 8).zeroExtend 32 = 0#32 from rfl, beq_self_eq_true, ↓reduceIte,
           rtStrlenPureFuelBlk9_succ]
         rw [BitVec.add_comm ptr, BitVec.add_sub_cancel])
      | (have hne : ((s ++ [0#8] ++ pad)[k]'(by simp; omega)).zeroExtend 32 ≠ 0#32 := fun h =>
           full_byte_ne_zero (pad := pad) h0 (by omega) (u8_eq_of_zext32_eq h)
         simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, rtStrlenPureFuelBlk3_succ]
         rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
         exact ih (k + 1) f3 (by omega) (by omega))

/-- `strlenAtom` satisfies `strlenPaddedSpec ptr dq s pad`. -/
theorem strlen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl) (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx (strlenPaddedSpec ptr dq s pad) := by
  by_cases hwf : ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64
  · rcases hwf with ⟨hnz, h0, hpad, hbnd⟩
    have hpure := liftFnAtom_pure_sound (onExit := onExit) (pl := pl) (ctx := ctx)
      strlenAtom rtStrlenMachCFG rtStrlenHints rtStrlenIR 1
      (fun rb => rb.x0 = ptr) (fun _ => [(ptr, dq, s ++ [0#8] ++ pad)]) (fun _ => BitVec.ofNat 64 s.length)
      (fun _ => 6 * s.length + 9) hcode rtStrlen_decompiled rtStrlen_all64 rfl rfl rfl {}
      (fun rb hx0 => by
        change VDec.Extract.evalPureFuel rtStrlenIR _ [(ptr, s ++ [0#8] ++ pad)]
          (6 * s.length + 9) rtStrlenIR.entry [.i64 rb.x0] = _
        rw [hx0]; refine rtStrlenPureFuel_eq_some _ _ _ _ ?_
        dsimp only [rtStrlenPureFuel]
        rw [rtStrlenPureFuelBlk0_succ, show 0x0#64 ||| ptr = ptr + BitVec.ofNat 64 0 by simp]
        exact rtStrlenPureFuelBlk1_eval ptr s pad h0 hpad hbnd s.length 0 (6 * s.length + 8) (Nat.zero_add _) (by omega))
      (by decide) rtStrlen_noAllocas
    refine abiCallOk_of_pure_spec_conseq (Nat.le_refl 0) (fun rb => ?_) (fun _ _ => ?_) hpure
    · dsimp only [strlenPaddedSpec, cstrPaddedPtsTo, regionsOwn]
      exact pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left hx0 (by sep_cancel)
    · dsimp only [strlenPaddedSpec, cstrPaddedPtsTo, regionsOwn]
      exact pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_intro_left hx0 (pure_sepConj_intro_left ⟨hnz, h0, hpad, hbnd⟩ (by sep_cancel))
  · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [strlenPaddedSpec, cstrPaddedPtsTo]
    apply AtomSep.Reaches.assert_pure
      (φ := ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64) (by sep_frame)
    exact fun h => absurd h hwf

theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) := by
  rw [hpl.sym_strlen]; exact strlen_atom_ok hcode ptr dq s pad

/-! ## 5. `RuntimeLoadedCtx` Turnkey Corollaries -/

theorem memcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) p1 p2 dq1 dq2 bs1 bs2

theorem bcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) p1 p2 dq1 dq2 bs1 bs2

theorem strlen_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad) :=
  strlen_sym_ok hpl (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel)) ptr dq s pad

end LibsignalBinary.Proofs.Runtime.MemcmpStrlen
