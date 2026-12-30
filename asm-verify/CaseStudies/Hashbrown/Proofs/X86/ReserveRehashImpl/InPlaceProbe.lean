/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
public import CaseStudies.Hashbrown.Proofs.X86.RehashInPlacePure16

/-!
# Path A (`rehash_in_place`) Probe & Epilogue Helpers (`ReserveRehash.InPlaceProbe`)

Proves the in-place epilogue (`45 -> 46`), probe-to-relocate transition (`32 -> 33`),
and inner probe loop (`37 -> 38 -> 39 -> 32`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-! ## 5. Path A (`rehash_in_place`): Relocation Loop & Conversion (Blocks `4..6, 26..45`) -/

public theorem ssubOverflow_zero_eight (b : BitVec 8) :
    decide ((0#8 : BitVec 8).toInt - b.toInt < -((2 ^ (8 - 1) : Nat) : Int) ∨
      ((2 ^ (8 - 1) : Nat) : Int) ≤ (0#8 : BitVec 8).toInt - b.toInt) = (b == Pure.TAG_DELETED) := by
  have hAll : ∀ x : BitVec 8,
      decide ((0#8 : BitVec 8).toInt - x.toInt < -((2 ^ (8 - 1) : Nat) : Int) ∨
        ((2 ^ (8 - 1) : Nat) : Int) ≤ (0#8 : BitVec 8).toInt - x.toInt) = (x == Pure.TAG_DELETED) := by decide
  exact hAll b

public theorem not_shl4_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    ctrl + ((~~~BitVec.ofNat 64 i) <<< 4) = bucketSlotAddr ctrl i := by
  unfold bucketSlotAddr
  have hNot : ~~~BitVec.ofNat 64 i = -(BitVec.ofNat 64 i + 1#64) := by bv_omega
  have hMul16 : ∀ x : BitVec 64, x <<< 4 = x * 16#64 := fun x => by bv_omega
  rw [hNot, hMul16]
  have hOfNat : BitVec.ofNat 64 (16 * (i + 1)) = (BitVec.ofNat 64 i + 1#64) * 16#64 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.mul_comm]
  rw [hOfNat]; bv_omega

public theorem sub_shl4_sub16_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    (ctrl - (BitVec.ofNat 64 i <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl i := by
  unfold bucketSlotAddr
  have hMul16 : BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 i * 16#64 := by bv_omega
  have hOfNat : BitVec.ofNat 64 (16 * (i + 1)) = (BitVec.ofNat 64 i + 1#64) * 16#64 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.mul_comm]
  rw [hMul16, hOfNat]; bv_omega

public theorem neg_shl4_add_sub16_eq_slotAddr (ctrl : BitVec 64) (i : Nat) :
    (ctrl + -(BitVec.ofNat 64 i <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl i := by
  rw [← sub_shl4_sub16_eq_slotAddr ctrl i]; bv_omega

public theorem is_in_same_group16_of_masked {kPow step lane i newI : Nat} {h1 : BitVec 64}
    (hk4 : 4 ≤ kPow) (hk30 : kPow ≤ 30) (hLane16 : lane < 16) (hiLt : i < 2 ^ kPow)
    (hNewI : newI = (probeGroupPos16 h1 (2 ^ kPow) step + lane) % 2 ^ kPow)
    (hSame : ((((BitVec.ofNat 64 i - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) ^^^
               (BitVec.ofNat 64 newI - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1)))) &&&
              BitVec.ofNat 64 (2 ^ kPow - 1)).toNat < 16)) :
    ∃ lI < 16, (probeGroupPos16 h1 (2 ^ kPow) step + lI) % 2 ^ kPow = i := by
  apply is_in_same_group16 hk4 hk30 hLane16 hiLt hNewI
  have hEq : (((BitVec.ofNat 64 i - h1) ^^^ (BitVec.ofNat 64 newI - h1)) &&& BitVec.ofNat 64 (2 ^ kPow - 1)) =
      (((BitVec.ofNat 64 i - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) ^^^
        (BitVec.ofNat 64 newI - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1)))) &&&
       BitVec.ofNat 64 (2 ^ kPow - 1)) := by
    have hModSub : ∀ a : BitVec 64,
        (a - (h1 &&& BitVec.ofNat 64 (2 ^ kPow - 1))) &&& BitVec.ofNat 64 (2 ^ kPow - 1) =
        (a - h1) &&& BitVec.ofNat 64 (2 ^ kPow - 1) := by
      intro a
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hPos : 1 ≤ 2 ^ kPow := Nat.pow_pos (by omega)
      have hMaskToNat : (BitVec.ofNat 64 (2 ^ kPow - 1)).toNat = 2 ^ kPow - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hAndMod : ∀ x : BitVec 64, (x &&& BitVec.ofNat 64 (2 ^ kPow - 1)).toNat = x.toNat % 2 ^ kPow := by
        intro x; rw [BitVec.toNat_and, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod]
      apply BitVec.eq_of_toNat_eq
      rw [hAndMod, hAndMod, BitVec.toNat_sub, BitVec.toNat_sub, hAndMod]
      have hDvd : 2 ^ kPow ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hDvd, Nat.mod_mod_of_dvd _ hDvd]
      have hDiv : 2 ^ 64 = (2 ^ (64 - kPow)) * 2 ^ kPow := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hStep1 : (2 ^ 64 - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow =
          (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow := by
        have hP : 2 ^ kPow ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        have hRemLt : h1.toNat % 2 ^ kPow < 2 ^ kPow := Nat.mod_lt _ (by omega)
        have hEq1 : 2 ^ 64 - h1.toNat % 2 ^ kPow + a.toNat =
            (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) + (2 ^ (64 - kPow) - 1) * 2 ^ kPow := by
          have hGe1 : 1 ≤ 2 ^ (64 - kPow) := Nat.pow_pos (by omega)
          have hSub : (2 ^ (64 - kPow) - 1) * 2 ^ kPow + 2 ^ kPow = 2 ^ 64 := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (by rw [← hDiv]; exact hP), ← hDiv]
          omega
        rw [hEq1, Nat.add_mul_mod_self_right]
      have hStep2 : (2 ^ 64 - h1.toNat + a.toNat) % 2 ^ kPow =
          (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) % 2 ^ kPow := by
        have h1Lt : h1.toNat < 2 ^ 64 := h1.isLt
        have hQ : h1.toNat = (h1.toNat / 2 ^ kPow) * 2 ^ kPow + h1.toNat % 2 ^ kPow := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod h1.toNat (2 ^ kPow)).symm
        have hRemLt : h1.toNat % 2 ^ kPow < 2 ^ kPow := Nat.mod_lt _ (by omega)
        have hQLe : h1.toNat / 2 ^ kPow + 1 ≤ 2 ^ (64 - kPow) := by
          have : (h1.toNat / 2 ^ kPow) * 2 ^ kPow < 2 ^ (64 - kPow) * 2 ^ kPow := by omega
          have hLt := Nat.lt_of_mul_lt_mul_right this
          omega
        have hEq2 : 2 ^ 64 - h1.toNat + a.toNat =
            (2 ^ kPow - h1.toNat % 2 ^ kPow + a.toNat) +
            (2 ^ (64 - kPow) - (h1.toNat / 2 ^ kPow + 1)) * 2 ^ kPow := by
          have hSub : (2 ^ (64 - kPow) - (h1.toNat / 2 ^ kPow + 1)) * 2 ^ kPow +
              (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = 2 ^ 64 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hQLe, ← hDiv]
          have hExpand : (h1.toNat / 2 ^ kPow + 1) * 2 ^ kPow = (h1.toNat / 2 ^ kPow) * 2 ^ kPow + 2 ^ kPow := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hEq2, Nat.add_mul_mod_self_right]
      rw [hStep1, hStep2]
    have hXorAnd : ∀ a b c : BitVec 64, (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
      intro a b c; apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD idx <;> cases b.getLsbD idx <;> cases c.getLsbD idx <;> rfl
    rw [hXorAnd, hXorAnd, hModSub, hModSub]
  rw [hEq]; exact hSame

public theorem list_take_one_drop {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]'hi] := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp at hj2; omega
    subst hj0; simp

/-- Path A exit (Block `45 -> 46 -> 47`): stores `growthLeft = fullCapacity - items` and returns `-1`. -/
public theorem rrInPlaceBlk45_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries slots : List Pure.BucketEntry} {ctrlBytes : List (BitVec 8)} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (_hOldLen : oldEntries.length = 2 ^ kOld)
    (hNotResize : reserveRehashWillResize oldEntries = false)
    (hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld)
    (hItemsEq : hOld.items.toNat = m.length)
    (hItemsLtCap : m.length < fullCapacity (2 ^ kOld))
    (hMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64)
    (hFinish : RehashInPlaceInv16 kOld (2 ^ kOld) ctrlBytes slots m) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
    TableBucketsOwn hOld.ctrl slots ∗
    X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 45
        [.int .w64 mapPtr, .int .w64 hOld.items, .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld)))] := by
  intro Post PostB
  have hFin := rehashInPlaceInv16_finish hFinish
  rcases hFin with ⟨hCtrlEq, hNoDel, hSw, hRef⟩
  have hSlotsLen : slots.length = 2 ^ kOld := hFinish.2.2.2.2.1
  have hSlotsNe : slots ≠ [] := by
    intro h; rw [h] at hSlotsLen; simp at hSlotsLen
    have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
  have hNotEmp : slots.isEmpty = false := by
    cases slots with | nil => exact False.elim (hSlotsNe rfl) | cons _ _ => rfl
  have hCapLe30 : fullCapacity (2 ^ kOld) ≤ 2 ^ 30 := by
    rw [fullCapacity_pow2_eq hkOld2]
    split
    · decide
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : kOld - 3 ≤ 27)
      have : 7 * 2 ^ 27 ≤ 2 ^ 30 := by decide
      omega
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  let grNew : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kOld)) - hOld.items
  have hGrToNat : grNew.toNat = fullCapacity (2 ^ kOld) - m.length := by
    simp only [grNew, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ kOld) < 2 ^ 64), hItemsEq]
    have : 2 ^ 64 - m.length + fullCapacity (2 ^ kOld) = (fullCapacity (2 ^ kOld) - m.length) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  dsimp only [rawMapHdrOwn]
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits]
  refine X86.Entails.trans ?_ (rrBlk46_47_ok (PostB := PostB))
  dsimp only [PostB, X86.ptsToU64]
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0) 24 ∗ _) ?_
  refine X86.sepConj_mono X86.Entails.rfl ?_
  dsimp only [Post, reserveRehashOneV4Spec]
  let h₁ : RawMapHdr := { hOld with growthLeft := grNew }
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slots)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
  have hPostBud : reserveRehashPostLiveUsed M oldEntries liveUsed = liveUsed := by
    simp [reserveRehashPostLiveUsed, hNotResize]
  rw [hPostBud]
  refine X86.pure_sepConj_intro_left ?_ ?_
  · exact ⟨rfl, by omega, hSlotsNe, by dsimp only [h₁]; omega, hNoDel, hMapNe, hMapAlign, hMapBound,
      by simpa [h₁, hGrToNat, hItemsEq] using hSw, hRef⟩
  · simp only [TableBackingOwn, hNotEmp, Bool.false_eq_true, ↓reduceIte, hSlotsLen, h₁, rawMapHdrOwn, hCtrlEq, X86.ptsToU64]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ∗
       X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 hOld.bucketMask) ∗
       X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 grNew) ∗
       X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
      (M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       TableBucketsOwn hOld.ctrl slots ∗
       X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (slots.map Pure.BucketEntry.ctrlByte))) ∗
      M.Pool netBudget liveUsed 1 sc) ?_
    refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono ?_ X86.Entails.rfl)
    refine X86.pure_sepConj_intro_left ⟨hMaskEq, hBaseNe, hBaseAlign, hCtrlNat, hBaseVa, hBase64⟩ X86.Entails.rfl

/-- Path A probe hit resolution (Blocks `32 -> (39 ->) 33`): resolves `ctz pm` into a valid
    special slot `newI < 2^kOld` (falling back to aligned group 0 at Block 39 on pad-wrap when
    `2^kOld < 16`) and delivers it to `Cont33`. -/
public theorem rrInPlaceBlk32_to_33_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap fxState hash : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {kOld i step : Nat} {pm : BitVec 64}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hCLen : ctrlBytes.length = 2 ^ kOld)
    (_hStepLt : step < 2 ^ kOld)
    (_hNoSpecBefore : ∀ s < step, ∀ l < 16,
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_DELETED)
    (hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true)
    (hPmEq : pm = _root_.X86.computePmovmskbAux
      (AsmCore.word128OfBytesLE
        (((mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes).drop
            (probeGroupPos16 hash (2 ^ kOld) step)).take 16) 0) 16 0#64)
    (hPmNe0 : pm ≠ 0#64)
    (hCont33 : ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
      lane < 16 →
      (ctrlBytes[newI]'(hCLen ▸ hNewLt)).getLsbD 7 = true →
      (2 ^ kOld < 16 ∨ (probeGroupPos16 hash (2 ^ kOld) step + lane) % 2 ^ kOld = newI) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 32
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
         .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
         .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 pm, .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step)),
         .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 fullCap, .int .w64 ctrl] := by
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
    rw [hCLen]; exact pow2_ge_four_cases hkOld2
  let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
  have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
    simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
  have hPmLt : pm.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
  have hCtzSpec := bvCtz_mask16_spec hPmNe0 hPmLt
  dsimp only at hCtzSpec
  rcases hCtzSpec with ⟨hLaneLt16, hPmBitOn, _⟩
  let lane : Nat := bvCtz (pm.truncate 32)
  let pos := probeGroupPos16 hash (2 ^ kOld) step
  have hPosLt : pos < 2 ^ kOld := probeGroupPos16_lt hash hPosB step
  let cand := (pos + lane) % 2 ^ kOld
  have hCandLt : cand < 2 ^ kOld := Nat.mod_lt _ hPosB
  have hCandBv : (((BitVec.ofNat 32 (bvCtz (pm.truncate 32))).zeroExtend 64 + BitVec.ofNat 64 pos) &&&
      BitVec.ofNat 64 (2 ^ kOld - 1)) = BitVec.ofNat 64 cand := by
    have hZext : (BitVec.ofNat 32 (bvCtz (pm.truncate 32))).zeroExtend 64 = BitVec.ofNat 64 lane := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, lane,
        Nat.mod_eq_of_lt (by omega : bvCtz (pm.truncate 32) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : bvCtz (pm.truncate 32) < 2 ^ 64)]
    rw [hZext, BitVec.add_comm, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos + lane < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cand < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod]
  -- Step Block 32: load `mbs[cand]`, check `(0#8).sle mbs[cand]` (pad-wrap vs valid special byte).
  dsimp only [pos] at hCandBv
  wp_erased_enter_l2
  repeat' wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hNe32 := (mask16_trunc32_ne_zero_iff hPmLt).mpr hPmNe0
    rwa [BitVec.and_self] at hNe32) ?_
  repeat' wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
    (base := ctrl) (idx := cand) (bs := mbs)
    (by simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, Val.as64, evalUnOp, W.bits, hCandBv])
    (by simp only [MemW.bytes, hMbsLen]; omega) ?_
  have hSliceAt : (mbs.drop cand).take 1 = [ctrlBytes[cand]'(hCLen ▸ hCandLt)] := by
    have hTake1 : (mbs.drop cand).take 1 = [mbs[cand]'(by omega)] :=
      list_take_one_drop mbs (by omega)
    rw [hTake1]
    congr 1
    have hM := mirrorCtrlBytes16_raw_getElem hbOld (hCLen ▸ hCandLt) (by omega : 0 < 16)
    simp only [hCLen, Nat.add_zero] at hM
    rw [hM]
    unfold rawGroupLaneByte16
    simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ cand ∧ cand < 16) by omega,
      ↓reduceIte, Nat.mod_eq_of_lt hCandLt, List.getElem?_eq_getElem (hCLen ▸ hCandLt),
      Option.getD_some]
  have hDec8 : Val.decodeLE .w8 ((mbs.drop cand).take 1) = .int .w8 (ctrlBytes[cand]'(hCLen ▸ hCandLt)) := by
    rw [hSliceAt]; rfl
  simp only [MemW.bytes]
  rw [hDec8]
  change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
  prog_steps_block
  wp_erased_term
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    L2.cmpPredInvert, evalCmpPred, evalUnOp, W.bits, hCandBv, sle_zero_iff_not_getLsbD7]
  -- Evaluate what `pm` bit `lane` tells us about `rawGroupLaneByte16 ctrlBytes pos lane`:
  have hLaneSpec : (rawGroupLaneByte16 ctrlBytes pos lane).getLsbD 7 = true := by
    have hSliceLen : ((mbs.drop pos).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hG := matchEmptyOrDeletedMask16_getLsbD hSliceLen (i := lane) (by omega)
    rw [← hPmEq] at hG
    have hLaneLt16' : lane < 16 := hLaneLt16
    simp only [hLaneLt16', ↓reduceDIte] at hG
    rw [hPmBitOn] at hG
    have hElem := mirrorCtrlBytes16_raw_slice16_getElem hbOld (hCLen ▸ hPosLt) hLaneLt16
    simp only [hCLen] at hElem
    rw [← hElem]
    exact hG.symm
  by_cases hCandMsb : (ctrlBytes[cand]'(hCLen ▸ hCandLt)).getLsbD 7 = true
  · -- Valid special slot at `cand`: go directly to Block 33!
    simp only [hCandMsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hCont33 cand lane hCandLt hLaneLt16 hCandMsb (Or.inr rfl)
  · -- Pad-wrap hit! Must have `2 ^ kOld < 16`; step Block 39 (aligned load at `ctrl + 0`, `pmovmskb`, `ctz`)!
    have hSmall : 2 ^ kOld < 16 := by
      by_cases hGe16 : 16 ≤ 2 ^ kOld
      · exfalso
        have hEqRaw : rawGroupLaneByte16 ctrlBytes pos lane = ctrlBytes[cand]'(hCLen ▸ hCandLt) := by
          unfold rawGroupLaneByte16
          simp only [hCLen, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ pos + lane ∧ pos + lane < 16) by omega,
            ↓reduceIte, show (pos + lane) % 2 ^ kOld = cand from rfl,
            List.getElem?_eq_getElem (hCLen ▸ hCandLt), Option.getD_some]
        rw [hEqRaw] at hLaneSpec; exact hCandMsb hLaneSpec
      · omega
    have hCandMsbF : (ctrlBytes[cand]'(by omega)).getLsbD 7 = false := by
      cases h : (ctrlBytes[cand]'(by omega)).getLsbD 7
      · rfl
      · exact False.elim (hCandMsb h)
    simp only [hCandMsbF, Bool.not_false, ↓reduceIte]
    -- Block 39: aligned load 16B at `ctrl + 0`, `pmovmskb`, `ctz` -> Block 33!
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hCtrlAlign0, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := 0) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, BitVec.add_zero])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec39 : Val.decodeLE .w128 ((mbs.drop 0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec39]
    suffices hGen39 : ∀ (pm39 : BitVec 64),
        pm39 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ F ⊢ _ by
      exact hGen39 _ rfl
    intro pm39 hPm39Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0)]) (out := .int .w64 pm39)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm39Eq.symm)) ?_
    have hSlice39Len : ((mbs.drop 0).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm39Lt : pm39.toNat < 2 ^ 16 := by rw [hPm39Eq]; exact pmovmskb_lt_65536 _
    rcases hHasSpec0 with ⟨j0, hj0Lt, hj0Spec⟩
    have hPm39BitJ0 : pm39.getLsbD j0 = true := by
      have hG := matchEmptyOrDeletedMask16_getLsbD hSlice39Len (i := j0) (by omega)
      rw [← hPm39Eq] at hG
      simp only [show j0 < 16 by omega, ↓reduceDIte] at hG
      have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := 0) (lane := j0) (by omega) (by omega)
      simp only [hCLen] at hEl
      rw [hG, hEl]
      unfold rawGroupLaneByte16
      simp only [hCLen, Nat.zero_add, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ j0 ∧ j0 < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hj0Lt, List.getElem?_eq_getElem (by omega : j0 < ctrlBytes.length),
        Option.getD_some]
      exact hj0Spec
    have hPm39Ne0 : pm39 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPm39BitJ0; cases hPm39BitJ0
    have hCtz39Spec := bvCtz_mask16_spec hPm39Ne0 hPm39Lt
    dsimp only at hCtz39Spec
    rcases hCtz39Spec with ⟨hL39Lt16, hL39On, hL39Min⟩
    let l39 : Nat := bvCtz (pm39.truncate 32)
    have hL39LtB : l39 < 2 ^ kOld := by
      by_cases hGe : 2 ^ kOld ≤ l39
      · have := hL39Min j0 (by omega); rw [hPm39BitJ0] at this; cases this
      · omega
    have hL39Spec : (ctrlBytes[l39]'(hCLen ▸ hL39LtB)).getLsbD 7 = true := by
      have hG := matchEmptyOrDeletedMask16_getLsbD hSlice39Len (i := l39) (by omega)
      rw [← hPm39Eq] at hG
      have hL39Lt16' : l39 < 16 := hL39Lt16
      simp only [hL39Lt16', ↓reduceDIte] at hG
      have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := 0) (lane := l39) (by omega) hL39Lt16
      simp only [hCLen] at hEl
      rw [hL39On] at hG
      rw [hEl] at hG
      unfold rawGroupLaneByte16 at hG
      simp only [hCLen, Nat.zero_add, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ l39 ∧ l39 < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hL39LtB, List.getElem?_eq_getElem (hCLen ▸ hL39LtB),
        Option.getD_some] at hG
      exact hG.symm
    have hZext39 : (BitVec.ofNat 32 l39).zeroExtend 64 = BitVec.ofNat 64 l39 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : l39 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : l39 < 2 ^ 64)]
    clear hPm39Eq hDec39
    change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hNe32 := (mask16_trunc32_ne_zero_iff hPm39Lt).mpr hPm39Ne0
      rwa [BitVec.and_self] at hNe32) ?_
    prog_steps_block 1; prog_term
    dsimp only [l39] at hZext39
    simp only [hZext39]
    exact hCont33 l39 l39 hL39LtB hL39Lt16 hL39Spec (Or.inl hSmall)

/-- Path A quadratic probe loop (Blocks `37 -> 38 -> 37 / 32`). -/
public theorem rrInPlaceProbeLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap fxState hash : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {kOld i targetStep : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hCLen : ctrlBytes.length = 2 ^ kOld)
    (hTargetLt : targetStep < 2 ^ kOld)
    (hNoSpecBefore : ∀ s < targetStep, ∀ l < 16,
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) s) l ≠ Pure.TAG_DELETED)
    (hHasTarget : ∃ l < 16,
      (rawGroupLaneByte16 ctrlBytes (probeGroupPos16 hash (2 ^ kOld) targetStep) l).getLsbD 7 = true)
    (hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true)
    (hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
      (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true →
      ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED)
    (hCont33 : ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
      lane < 16 →
      (ctrlBytes[newI]'(hCLen ▸ hNewLt)).getLsbD 7 = true →
      (2 ^ kOld < 16 ∨ (probeGroupPos16 hash (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (rem step : Nat),
      step < targetStep → targetStep - step = rem →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 37
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 fxState, .int .w64 (hash &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step)),
           .int .w64 (BitVec.ofNat 64 ((step + 1) * 16)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl] := by
  intro rem
  induction rem with
  | zero => intro step hlt hrem; omega
  | succ rem' ih =>
    intro step hlt hrem
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 35 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h30_35 : 32 * 2 ^ 30 = 2 ^ 35 := by decide
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let nextPos := probeGroupPos16 hash (2 ^ kOld) (step + 1)
    have hNextPosLt : nextPos < 2 ^ kOld := probeGroupPos16_lt hash hPosB (step + 1)
    have hStepPos :
        ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kOld) step) +
          BitVec.ofNat 64 ((step + 1) * 16)) &&& BitVec.ofNat 64 (2 ^ kOld - 1)) =
        BitVec.ofNat 64 nextPos := by
      have h16Add : BitVec.ofNat 64 ((step + 1) * 16) = BitVec.ofNat 64 (16 * step) + 16#64 := by
        rw [show (step + 1) * 16 = 16 * step + 16 by omega, BitVec.ofNat_add]
      rw [h16Add, ← BitVec.add_assoc]
      exact probeGroupPos16_succ_bv hash hkOld2 hkOld30 (by omega)
    have hStrideNext : BitVec.ofNat 64 ((step + 1) * 16) + 16#64 = BitVec.ofNat 64 ((step + 1 + 1) * 16) := by
      rw [Nat.add_mul (step + 1) 1 16, Nat.one_mul, BitVec.ofNat_add]
    -- Step Block 37: unaligned load 16B at `ctrl + nextPos`, `pmovmskb`, check `!= 0`!
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := nextPos) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, hStepPos])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec37 : Val.decodeLE .w128 ((mbs.drop nextPos).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec37]
    suffices hGen37 : ∀ (pm37 : BitVec 64),
        pm37 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ F ⊢ _ by
      exact hGen37 _ rfl
    intro pm37 hPm37Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop nextPos).take 16) 0)]) (out := .int .w64 pm37)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm37Eq.symm)) ?_
    have hSlice37Len : ((mbs.drop nextPos).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm37Lt : pm37.toNat < 2 ^ 16 := by rw [hPm37Eq]; exact pmovmskb_lt_65536 _
    clear hDec37
    change (X86.ptsTo ctrl .full mbs ∗ F) ⊢ _
    prog_steps_block
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits, BitVec.and_self]
    by_cases hHit : step + 1 = targetStep
    · -- Hit targetStep: `pm37 != 0`, branch to Block 32!
      subst hHit
      rcases hHasTarget with ⟨lT, hlT16, hSpecT⟩
      have hPmBitT : pm37.getLsbD lT = true := by
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice37Len (i := lT) (by omega)
        rw [← hPm37Eq] at hG
        simp only [hlT16, ↓reduceDIte] at hG
        have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := nextPos) (lane := lT) (by omega) hlT16
        simp only [hCLen] at hEl
        rw [hG, hEl]; exact hSpecT
      have hPmNe0 : pm37 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPmBitT; cases hPmBitT
      have hCondT : (pm37.truncate 32 != 0#32) = true := by
        rw [bne_iff_ne]; intro h0; apply hPmNe0; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : pm37.toNat < 2 ^ 32)] at this
        exact this
      simp only [hCondT, ↓reduceIte, hStepPos]
      exact rrInPlaceBlk32_to_33_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasSpec0
        hPm37Eq hPmNe0 hCont33
    · -- Still before targetStep: all 16 lanes non-special (`pm37 = 0`), step Block 38 -> Block 37!
      have hPmEq0 : pm37 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_zero]
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice37Len (i := j) hj
        rw [← hPm37Eq] at hG
        rw [hG]
        split
        · rename_i hj16
          have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := nextPos) (lane := j) (by omega) hj16
          simp only [hCLen] at hEl
          rw [hEl]
          have hNS : rawGroupLaneByte16 ctrlBytes nextPos j ≠ Pure.TAG_EMPTY ∧
              rawGroupLaneByte16 ctrlBytes nextPos j ≠ Pure.TAG_DELETED :=
            hNoSpecBefore (step + 1) (by omega) j hj16
          cases hb7 : (rawGroupLaneByte16 ctrlBytes nextPos j).getLsbD 7
          · rfl
          · exfalso
            unfold rawGroupLaneByte16 at hb7 hNS
            simp only [hCLen] at hb7 hNS
            split at hb7
            · rename_i hPad; simp only [hPad] at hNS; exact hNS.1 rfl
            · rename_i hNotPad
              simp only [hNotPad, ↓reduceIte] at hNS
              have hModLt : (nextPos + j) % 2 ^ kOld < 2 ^ kOld := Nat.mod_lt _ hPosB
              simp only [List.getElem?_eq_getElem (by omega : (nextPos + j) % 2 ^ kOld < ctrlBytes.length),
                Option.getD_some] at hb7 hNS
              rcases hSpecOnly ((nextPos + j) % 2 ^ kOld) hModLt hb7 with hE | hD
              · exact hNS.1 hE
              · exact hNS.2 hD
        · rfl
      have hCondF : (pm37.truncate 32 != 0#32) = false := by rw [hPmEq0]; rfl
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte, hStepPos, hStrideNext]
      prog_steps_block
      exact ih (step + 1) (by omega) (by omega)


end CaseStudies.Hashbrown.X86
