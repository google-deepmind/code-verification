/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.ResizeProbe

/-!
# Path B (`resize`) Scan & Migration Loop (`ReserveRehash.ResizeScan`)

Proves `rrResizeScanLoop_ok` covering the outer+inner rehash loop
(`15 -> 16/17 -> 18 -> 22/23/19/25 -> 20 -> 15/21 -> 48`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-- Path B outer+inner rehash loop (Blocks 15 -> 16/17 -> 18 -> 22/23/19/25 -> 20 -> 15/21 -> 48). -/
public theorem rrResizeScanLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr newBase newCtrl : BitVec 64}
    {oldEntries : List Pure.BucketEntry} {hOld : RawMapHdr} {m : CliMap}
    {netBudget liveUsed kOld kNew : Nat} {sc : Bool}
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30) (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hOldItemsEq : hOld.items.toNat = oldEntries.countP Pure.BucketEntry.isFull)
    (hOldCtrlAlign : hOld.ctrl.toNat % 16 = 0)
    (hOldMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hOldBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hOldBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hOldCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hOldBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hOldBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64)
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hNewBaseNe : newBase ≠ 0#64) (hNewBaseAlign : newBase.toNat % 16 = 0)
    (hNewCtrlEq : newCtrl = newBase + BitVec.ofNat 64 (16 * 2 ^ kNew))
    (hNewBaseVa : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hNewBase64 : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ 2 ^ 64)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hNewUsedLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
    let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
    let postUsedMid := liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))
    ∀ (remItems base newGr newIt : Nat) (newEntries : List Pure.BucketEntry) (maskV : BitVec 64),
      1 ≤ remItems →
      remItems + newIt = hOld.items.toNat →
      newGr + newIt = fullCapacity (2 ^ kNew) →
      base < 2 ^ kOld →
      base % 16 = 0 →
      ResizeScanInv16 oldEntries newEntries base remItems newGr newIt (maskV.truncate 16) →
      X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl oldEntries ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
      M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
      TableBucketsOwn newCtrl newEntries ∗
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
      M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 15
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (hOld.ctrl + BitVec.ofNat 64 base), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 hOld.ctrl, .int .w64 maskV,
           .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
  intro Post PostB newFullCap newMask postUsedMid remItems
  have hNewCtrlAlign : newCtrl.toNat % 16 = 0 := by
    have ⟨_, _, hSum⟩ := tableAllocBytes16_no_overflow hkNew30
    rw [hNewCtrlEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + 16 * 2 ^ kNew < 2 ^ 64)]
    omega
  have hOldNotEmp : oldEntries.isEmpty = false := by
    cases oldEntries with
    | nil => simp at hOldLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
    | cons _ _ => rfl
  have hOldNodup : (oldEntries.filterMap Pure.BucketEntry.key?).Nodup := by
    rcases hOldInv with ⟨hNil, _, _⟩ | ⟨_, _, _, _, _, _, hNd, _⟩
    · simp [hNil] at hOldNotEmp
    · exact hNd
  have hOldBacking :
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl oldEntries ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
      TableBackingOwn M.Block hOld oldEntries := by
    simp only [TableBackingOwn, hOldNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen]
    exact X86.pure_sepConj_intro_left
      ⟨hOldMaskEq, hOldBaseNe, hOldBaseAlign, hOldCtrlNat, hOldBaseVa, hOldBase64⟩ X86.Entails.rfl
  induction remItems with
  | zero => intro _ _ _ _ _ hPos; omega
  | succ remItems' ih =>
    intro base newGr newIt newEntries maskV _ hRemSum hGrSum hBaseLt hBaseMod16 hScan
    -- Step from Block 18 (given nonempty `maskV'`) through probe + Block 20 -> Block 15/21 -> 48!
    have hBlk18 : ∀ (b18 : Nat) (m18 : BitVec 64),
        b18 < 2 ^ kOld →
        b18 % 16 = 0 →
        m18.truncate 16 ≠ 0#16 →
        ResizeScanInv16 oldEntries newEntries b18 (remItems' + 1) newGr newIt (m18.truncate 16) →
        X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 18
            [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 b18),
             .int .w64 (hOld.ctrl + BitVec.ofNat 64 b18), .int .w64 mapPtr,
             .int .w64 (BitVec.ofNat 64 (remItems' + 1)), .int .w64 hOld.ctrl, .int .w64 m18,
             .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
      intro b18 m18 hb18Lt hb18Mod16 hm18Ne0 hScan18
      have hNewSw : SwissTableInv16 newEntries newGr newIt := hScan18.2.2.2.2.1
      have hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0 := hScan18.2.2.2.1
      have hNewLen : newEntries.length = 2 ^ kNew := by
        have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
        rcases hNewSw with ⟨hNil, hGr0, hIt0⟩ | ⟨k', _, _, hLk', hSum', _, _, _⟩
        · have hCapPos : 0 < fullCapacity (2 ^ kNew) := by
            rw [fullCapacity_pow2_eq hkNew2]
            split
            · omega
            · have := Nat.pow_pos (a := 2) (n := kNew - 3) (by omega); omega
          omega
        · have h1 : fullCapacity (2 ^ k') = fullCapacity (2 ^ kNew) := by omega
          have hEqK : k' = kNew := by
            by_cases hk'2 : k' = 2
            · subst hk'2
              by_cases hkn2 : kNew = 2
              · exact hkn2.symm
              · rw [fullCapacity_pow2_eq (by omega : 2 ≤ 2), fullCapacity_pow2_eq hkNew2] at h1
                simp only [↓reduceIte, hkn2] at h1
                have hP : 1 ≤ 2 ^ (kNew - 3) := Nat.pow_pos (by omega)
                omega
            · by_cases hkn2 : kNew = 2
              · subst hkn2
                rw [fullCapacity_pow2_eq (by omega : 2 ≤ k'), fullCapacity_pow2_eq (by omega : 2 ≤ 2)] at h1
                simp only [↓reduceIte, hk'2] at h1
                have hP : 1 ≤ 2 ^ (k' - 3) := Nat.pow_pos (by omega)
                omega
              · rw [fullCapacity_pow2_eq (by omega : 2 ≤ k'), fullCapacity_pow2_eq hkNew2] at h1
                simp only [hk'2, hkn2, ↓reduceIte] at h1
                have hEqP : 2 ^ (k' - 3) = 2 ^ (kNew - 3) := by omega
                have hInj := (Nat.pow_right_inj (by omega : 1 < 2)).mp hEqP
                omega
          rw [hLk', hEqK]
      have hNewGrPos : 0 < newGr := by omega
      have hCtz := bvCtz32_of_low16_ne_zero hm18Ne0
      let lane := bvCtz (m18.truncate 32)
      have hLane16 : lane < 16 := hCtz.1
      have hLaneOn : (m18.truncate 16).getLsbD lane = true := hCtz.2.1
      have hOldSlot : b18 + lane < oldEntries.length ∧
          ∃ k v, oldEntries[b18 + lane]? = some (Pure.BucketEntry.full k v) :=
        hScan18.1 lane hLane16 hLaneOn
      rcases hOldSlot with ⟨hIdxOldLt, k, v, hOldAtIdx⟩
      let idxOld := b18 + lane
      have hIdxOldEq : oldEntries[idxOld]'hIdxOldLt = Pure.BucketEntry.full k v := by
        rw [List.getElem?_eq_getElem hIdxOldLt] at hOldAtIdx; exact Option.some.inj hOldAtIdx
      have hIdxOld30 : idxOld < 2 ^ 30 := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hkOld30; omega
      have hIdxOldBv : (BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18 = BitVec.ofNat 64 idxOld := by
        apply BitVec.eq_of_toNat_eq
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : b18 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : lane + b18 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idxOld < 2 ^ 64)]
        omega
      -- Focus `oldEntries[idxOld] = .full k v` via `tableBucketsOwn_focus_ro`!
      refine X86.Entails.trans (by sep_perm : _ ⊢ TableBucketsOwn hOld.ctrl oldEntries ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_focus_ro hOld.ctrl oldEntries hIdxOldLt) X86.Entails.rfl) ?_
      rw [hIdxOldEq]; dsimp only [BucketSlotOwn]
      let OldRest := BucketSlotOwn (bucketSlotAddr hOld.ctrl idxOld) (Pure.BucketEntry.full k v) -∗ TableBucketsOwn hOld.ctrl oldEntries
      -- Step Block 18 pure ops up to `.load .w64` of `k` at `bucketSlotAddr hOld.ctrl idxOld`
      prog_steps_block 3
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
        simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ↓reduceDIte, W.bits, bne_iff_ne]
        intro h0; apply hm18Ne0
        have := congrArg (BitVec.truncate 16) h0
        simpa [BitVec.truncate, BitVec.setWidth_setWidth_of_le] using this) ?_
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, W.bits]
      have hKeyAddr : (hOld.ctrl - (((BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18) <<< 4)) +
          0xfffffffffffffff0#64 = bucketSlotAddr hOld.ctrl idxOld := by
        rw [hIdxOldBv]; exact bucketSlotAddr_x86_key hOld.ctrl hIdxOld30
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w64)
        (base := bucketSlotAddr hOld.ctrl idxOld) (idx := 0) (bs := AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, BitVec.add_zero]
          exact hKeyAddr)
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      rw [val_decodeLE_w64_leBytes64_fst]
      -- Step Block 18 fxHash + initial group load at `newCtrl + pos0`
      prog_steps_block
      simp only [
        W.bits]
      let h1 := Pure.fxHash k
      have hHashEq : ((k * Pure.FX_SEED) >>> 32) ^^^ (k * Pure.FX_SEED) = h1 := by
        rw [BitVec.mul_comm k Pure.FX_SEED]; exact x86_fxHash_eq k
      let newMbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
      have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
        rw [hNewLen]; exact pow2_ge_four_cases hkNew2
      have hNewMbsLen : newMbs.length = 2 ^ kNew + 16 := by
        simpa [newMbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
      have hPow2NewPos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
      have hPos0Bv : (h1 &&& newMask) = BitVec.ofNat 64 (probeGroupPos16 h1 (2 ^ kNew) 0) := by
        apply BitVec.eq_of_toNat_eq
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hP0 := probeGroupPos16_zero h1 (k := kNew) (by omega)
        have hP0Lt := probeGroupPos16_lt h1 hPow2NewPos 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : probeGroupPos16 h1 (2 ^ kNew) 0 < 2 ^ 64)]
        exact hP0
      have hPos0Lt : probeGroupPos16 h1 (2 ^ kNew) 0 < 2 ^ kNew := probeGroupPos16_lt h1 hPow2NewPos 0
      -- Put `X86.ptsTo newCtrl .full newMbs` in front for `.load .w128`
      change (X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo newCtrl .full newMbs ∗ _) ?_
      refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
        (base := newCtrl) (idx := probeGroupPos16 h1 (2 ^ kNew) 0) (bs := newMbs)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, Bool.false_eq_true, ↓reduceIte, evalBinOp,
            show (32#8 : BitVec 8).toNat = 32 from rfl,
            show (32#64 : BitVec 64).toNat % 64 = 32 from rfl]
          rw [hHashEq, hPos0Bv])
        (by simp only [MemW.bytes, hNewMbsLen]; omega) ?_
      have hSlice0Len : ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16).length = 16 := by
        simp only [List.length_take, List.length_drop, hNewMbsLen]
        exact Nat.min_eq_left (by omega)
      have hDec128 : Val.decodeLE .w128 ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) =
          .v128 (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0) := rfl
      simp only [MemW.bytes]
      rw [hDec128]
      suffices hGen0 : ∀ (pm0 : BitVec 64),
          pm0 = _root_.X86.computePmovmskbAux
            (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0) 16 0#64 →
          X86.ptsTo newCtrl .full newMbs ∗ _ ⊢ _ by
        exact hGen0 _ rfl
      intro pm0 hPm0Eq
      refine wpOps_isaRaw_eval (A := x86V4Arch)
        (vs := [.v128 (AsmCore.word128OfBytesLE ((newMbs.drop (probeGroupPos16 h1 (2 ^ kNew) 0)).take 16) 0)])
        (out := .int .w64 pm0)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm0Eq.symm)) ?_
      have hPm0Lt16 : pm0.toNat < 2 ^ 16 := by rw [hPm0Eq]; exact pmovmskb_lt_65536 _
      have hPm0Bits : ∀ l < 16, pm0.getLsbD l =
          (groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) 0) l).getLsbD 7 := by
        intro l hl
        have h1' := matchEmptyOrDeletedMask16_getLsbD hSlice0Len (i := l) (by omega)
        simp only [hl, ↓reduceDIte] at h1'
        have h2' := mirrorCtrlBytes16_slice16_getElem hbNew (pos := probeGroupPos16 h1 (2 ^ kNew) 0)
          (lane := l) (by rw [hNewLen]; exact hPos0Lt) hl
        simp only [hNewLen] at h2'
        rw [hPm0Eq, h1', h2']
      clear hPm0Eq hSlice0Len hDec128
      prog_steps_block
      simp only [
        W.bits,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, evalBinOp,
        show (32#8 : BitVec 8).toNat = 32 from rfl,
        show (32#64 : BitVec 64).toNat % 64 = 32 from rfl]
      rw [hHashEq, hPos0Bv]
      -- Continuation at Block 20 once we have an empty `dstIdx < 2^kNew`!
      -- Note `r9` is `oldSlotEnd` and `r10` is `k * FX_SEED` (`fxState`)!
      have hBlk20 : ∀ (dstIdx step pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
          newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
          (2 ^ kNew < 16 ∨
            (step < 2 ^ kNew ∧ pLane < 16 ∧
             (probeGroupPos16 h1 (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
             ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
          X86.ptsTo newCtrl .full newMbs ∗
          (X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗
           OldRest ∗
           X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
           X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
           X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
           rawMapHdrOwn mapPtr .full hOld ∗
           M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
           X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
           M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
           TableBucketsOwn newCtrl newEntries ∗
           M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ⊢
            wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
              [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 b18),
               .int .w64 (hOld.ctrl + BitVec.ofNat 64 b18), .int .w64 (BitVec.ofNat 64 dstIdx),
               .int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (remItems' + 1)), .int .w64 hOld.ctrl,
               .int .w64 m18,
               .int .w64 (hOld.ctrl - (((BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 b18) <<< 4)),
               .int .w64 (k * Pure.FX_SEED),
               .int .w64 newMask, .int .w64 hOld.bucketMask, .int .w64 newCtrl] := by
        intro dstIdx step pLane hDstLt hDstEmp hProbeNew
        let eFull := Pure.BucketEntry.full k v
        let newEntries' := newEntries.set dstIdx eFull
        let mOff := mirrorWriteOffset16 (2 ^ kNew) dstIdx
        have hMOffLt : mOff < 2 ^ kNew + 16 := by
          dsimp only [mOff, mirrorWriteOffset16]
          have := Nat.mod_lt (dstIdx + 2 ^ kNew - 16 % 2 ^ kNew) hPow2NewPos; omega
        have hH2Eq : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
          rw [BitVec.mul_comm k Pure.FX_SEED]; exact x86_h2Tag_eq k
        -- Step Block 20 through the first `.store .w8` at `newCtrl + dstIdx` up to the mirror `.store .w8`
        prog_steps_block
        have hStore1 :
            List.take dstIdx newMbs ++
              [BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
                W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat))] ++
              List.drop (dstIdx + 1) newMbs =
            newMbs.set dstIdx eFull.ctrlByte := by
          have hb : BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
              W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat)) = eFull.ctrlByte := by
            simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
              show (0x39#8 : BitVec 8).toNat = 57 from rfl,
              show (57#64 : BitVec 64).toNat % 64 = 57 from rfl, hH2Eq, eFull, Pure.BucketEntry.ctrlByte]
          rw [hb]
          apply List.ext_getElem (by rw [List.length_append, List.length_append, List.length_take,
            List.length_singleton, List.length_drop, List.length_set]; rw [hNewMbsLen] at *; omega)
          intro i hi1 hi2
          rw [List.getElem_set]
          by_cases hlt : i < dstIdx
          · rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
            simp [Nat.ne_of_gt hlt]
          · by_cases heq : i = dstIdx
            · subst i
              rw [List.getElem_append_left (by simp [List.length_take]; omega),
                List.getElem_append_right (by simp [List.length_take]; omega)]
              simp [Nat.min_eq_left (by rw [hNewMbsLen]; omega : dstIdx ≤ newMbs.length)]
            · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
              simp only [Nat.min_eq_left (by rw [hNewMbsLen]; omega : dstIdx ≤ newMbs.length),
                List.length_append, List.length_take, List.length_singleton,
                show dstIdx + 1 + (i - (dstIdx + 1)) = i by omega, ite_eq_right (Ne.symm heq)]
        change (X86.ptsTo newCtrl .full (List.take dstIdx newMbs ++
            [BitVec.truncate 8 (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr)
              W.w64 (k * Pure.FX_SEED) (BitVec.ofNat 64 (57#8).toNat))] ++
            List.drop (dstIdx + 1) newMbs) ∗ _) ⊢ _
        rw [hStore1]
        have hPrevPos := prevGroupPos16_eq hkNew2 hkNew30 hDstLt
        refine wpOps_store_slice_u8_erased (A := x86V4Arch)
          (base := newCtrl) (bs := newMbs.set dstIdx eFull.ctrlByte) (off := mOff) (b := eFull.ctrlByte)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]
            have hMOffBv : BitVec.ofNat 64 mOff = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kNew) dstIdx) + 16#64 := by
              dsimp only [mOff, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
            rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPos])
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, W.bits,
                Bool.false_eq_true, ↓reduceIte,
                show (0x39#8 : BitVec 8).toNat = 57 from rfl,
                show (57#64 : BitVec 64).toNat % 64 = 57 from rfl,
                hH2Eq, eFull, Pure.BucketEntry.ctrlByte, Val.encodeLE, Val.asInt, ↓reduceDIte])
          (by rw [List.length_set, hNewMbsLen]; omega) ?_
        have hMbsSet : (newMbs.set dstIdx eFull.ctrlByte).set mOff eFull.ctrlByte =
            mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte) := by
          simpa [newMbs, mOff, newEntries', hNewLen] using
            mirrorCtrlBytes16_set_ctrl (entries := newEntries) (idx := dstIdx) (e' := eFull) hbNew (by rw [hNewLen]; exact hDstLt)
        rw [hMbsSet]
        change (X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗ _) ⊢ _
        prog_steps_block
        -- Restore `TableBucketsOwn hOld.ctrl oldEntries` via `OldRest`!
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (OldRest ∗ X86.ptsTo (bucketSlotAddr hOld.ctrl idxOld) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_elim X86.Entails.rfl) X86.Entails.rfl) ?_
        -- Focus `newEntries[dstIdx] = .empty` (`ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16`)!
        refine X86.Entails.trans (by sep_perm : _ ⊢ TableBucketsOwn newCtrl newEntries ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono
          (tableBucketsOwn_focus newCtrl newEntries (by rw [hNewLen]; exact hDstLt)) X86.Entails.rfl) ?_
        have hEmpSlot : BucketSlotOwn (bucketSlotAddr newCtrl dstIdx) .empty =
            X86.ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16 := rfl
        rw [hDstEmp, hEmpSlot]
        let NewRest := ∀ₛ e' : Pure.BucketEntry,
          BucketSlotOwn (bucketSlotAddr newCtrl dstIdx) e' -∗ TableBucketsOwn newCtrl (newEntries.set dstIdx e')
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (bucketSlotAddr newCtrl dstIdx) 16 ∗ _) ?_
        repeat' wp_erased_pure
        have hDst30 : dstIdx < 2 ^ 30 := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hkNew30; omega
        have hDstAddr : (newCtrl + -(BitVec.ofNat 64 dstIdx <<< 4)) + 0xfffffffffffffff0#64 =
            bucketSlotAddr newCtrl dstIdx := by
          have hSub : newCtrl + -(BitVec.ofNat 64 dstIdx <<< 4) = newCtrl - (BitVec.ofNat 64 dstIdx <<< 4) := by
            bv_omega
          rw [hSub]; exact bucketSlotAddr_x86_key newCtrl hDst30
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w128)
          (a := bucketSlotAddr newCtrl dstIdx)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, 
              Option.getD_some, Val.as64]
            exact hDstAddr) ?_
        have hEncKv : Val.encodeLE .w128 (Val.decodeLE .w128 (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) =
            AsmCore.leBytes64 k ++ AsmCore.leBytes64 v :=
          Val.encodeLE_decodeLE .w128 (by simp [AsmCore.leBytes64, MemW.bytes])
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, hEncKv]
        -- Restore `TableBucketsOwn newCtrl newEntries'`!
        change (X86.ptsTo (bucketSlotAddr newCtrl dstIdx) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (NewRest ∗ X86.ptsTo (bucketSlotAddr newCtrl dstIdx) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono
          (X86.Entails.trans (X86.sepConj_mono (X86.sepForall_elim _ eFull) X86.Entails.rfl)
            (X86.sepImp_elim X86.Entails.rfl)) X86.Entails.rfl) ?_
        -- Finish Block 20 pure ops and branch on `remItems' != 0`!
        prog_steps_block
        simp only [
          W.bits,
          L2.cmpPredInvert, evalCmpPred]
        have hRemSub : BitVec.ofNat 64 (remItems' + 1) - 1#64 = BitVec.ofNat 64 remItems' := by
          have hPow30 : 2 ^ 30 = 1073741824 := by decide
          have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
          have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
          have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : remItems' + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : remItems' < 2 ^ 64)]
          have hEq : 2 ^ 64 - 1 + (remItems' + 1) = remItems' + 2 ^ 64 := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hRemSub]
        have hScanNext := (resizeScanInv16_step hScan18 hOldNodup hNewGrPos hLane16 hLaneOn hOldAtIdx
          (by rw [hNewLen]; exact hDstLt) hDstEmp
          (by simpa [hNewLen, h1] using hProbeNew) hCtz.2.2).2
        have hNextMask16 :
            ((((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64).truncate 16) =
              (m18.truncate 16) &&& ((m18.truncate 16) - 1#16) := blsr32_low16_eq hm18Ne0
        rcases remItems' with _ | remItems''
        · -- `remItems' = 0`: branch to Block 21 -> Block 48 -> `rrResizeBlk48_49_ok`!
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hFin := resizeScanInv16_finish hScanNext hOldRef
          have hNewItEq : newIt + 1 = hOld.items.toNat := by omega
          have hNewGrEq : newGr - 1 = fullCapacity (2 ^ kNew) - hOld.items.toNat := by omega
          have hNewSwFin : SwissTableInv16 newEntries' (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat := by
            simpa [hNewItEq, hNewGrEq] using hFin.1
          have hNewNoDelFin : newEntries'.countP Pure.BucketEntry.isDeleted = 0 := hScanNext.2.2.2.1
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            rawMapHdrOwn mapPtr .full hOld ∗
            (M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
             TableBucketsOwn hOld.ctrl oldEntries ∗
             X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte))) ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries' ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ?_
          refine X86.Entails.trans
            (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
              (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
                (X86.sepConj_mono hOldBacking X86.Entails.rfl))))) ?_
          exact rrResizeBlk48_49_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInv hkNew2 hkNew30
            (by rw [List.length_set, hNewLen]) hNextBuckets hWillResize hNewNoDelFin hNewSwFin hFin.2.2
            hOldItemsLtCap hNewBaseNe hNewBaseAlign hNewCtrlEq hNewBaseVa hNewBase64 hLiveLe hNewUsedLe
        · -- `remItems' = remItems'' + 1 > 0`: loop back to Block 15 via `ih`!
          have hRemNe0 : (BitVec.ofNat 64 (remItems'' + 1) != 0#64) = true := by
            rw [bne_iff_ne]
            intro h0
            have hPow30 : 2 ^ 30 = 1073741824 := by decide
            have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
            have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
            have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
            have hTo := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : remItems'' + 1 < 2 ^ 64)] at hTo
            omega
          simp only [hRemNe0, ↓reduceIte]
          have hScanIH : ResizeScanInv16 oldEntries newEntries' b18 (remItems'' + 1) (newGr - 1) (newIt + 1)
              ((((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64).truncate 16) := by
            rw [hNextMask16]; exact hScanNext
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            rawMapHdrOwn mapPtr .full hOld ∗
            M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
            TableBucketsOwn hOld.ctrl oldEntries ∗
            X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries' ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc) ?_
          exact ih b18 (newGr - 1) (newIt + 1) newEntries'
            (((m18 + 0xffffffffffffffff#64).truncate 32 &&& m18.truncate 32).zeroExtend 64)
            (by omega) (by omega) (by omega) hb18Lt hb18Mod16 hScanIH
      -- Now dispatch Block 18 on `pm0 == 0` (Block 22 -> Block 23 loop) vs `pm0 != 0` (Block 19)!
      by_cases hPm0 : pm0 = 0#64
      · have hCondT : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32) = true :=
          (mask16_trunc32_and_self_eq_zero_iff hPm0Lt16).mpr hPm0
        simp only [hCondT, ↓reduceIte]
        have hNewNe : newEntries ≠ [] := by
          intro hN; rw [hN] at hNewLen; simp at hNewLen; omega
        obtain ⟨sMax, hsMaxLt, hPriorMax, hEmpMax⟩ :=
          probe_first_empty16_exists hNewSw hNewNe hNewNoDel h1
        rw [hNewLen] at hsMaxLt hPriorMax hEmpMax
        have hNoEmp0 : ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 h1 (2 ^ kNew) 0) l ≠ Pure.TAG_EMPTY := by
          intro l hl hEq
          have hb := hPm0Bits l hl
          rw [hPm0, BitVec.getLsbD_zero, hEq] at hb; simp [Pure.TAG_EMPTY] at hb
        have hsMaxPos : 1 ≤ sMax := by
          rcases Nat.eq_zero_or_pos sMax with h0 | hp
          · exfalso; subst h0; rcases hEmpMax with ⟨l, hl, hEq⟩; exact hNoEmp0 l hl hEq
          · exact hp
        -- Step Block 22 (`r15 = 16#64`) -> Block 23 (`rrResizeProbeLoop_ok`)!
        prog_steps_block
        exact rrResizeProbeLoop_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
          hsMaxLt hEmpMax hBlk20 sMax 0 (by omega) hsMaxPos
          (fun s hs l hl => (Nat.eq_zero_of_le_zero hs) ▸ hNoEmp0 l hl)
      · have hCondF : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32) = false := by
          cases h : ((pm0.truncate 32 &&& pm0.truncate 32) == 0#32)
          · rfl
          · exact absurd ((mask16_trunc32_and_self_eq_zero_iff hPm0Lt16).mp h) hPm0
        simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
        exact rrResizeBlk19_to_20_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
          hPow2NewPos (fun s hs => by omega) hPm0 hPm0Lt16
          (fun l hl hOn => by rw [← hPm0Bits l hl]; exact hOn)
          (fun dstIdx pLane hDstLt hDstEmp hPr => hBlk20 dstIdx 0 pLane hDstLt hDstEmp hPr)
    -- Step Block 15 (`test r8w, r8w`): nonzero -> Block 18; zero -> Block 16 -> Block 17 (`rrResizeBlk17_ok`)!
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, W.bits,
      L2.cmpPredInvert, evalCmpPred, ↓reduceDIte]
    by_cases hm0 : maskV.truncate 16 = 0#16
    · have hCondF : ((maskV.truncate 16 &&& maskV.truncate 16) != 0#16) = false := by
        rw [hm0]; rfl
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      -- Block 16 -> Block 17
      prog_steps_block
      have hRemG : base + 16 * ((2 ^ kOld - base) / 16) = 2 ^ kOld := by
        have hDvd : 16 ∣ 2 ^ kOld := by
          have hGe16 : 16 ≤ 2 ^ kOld := by
            have := resizeScanInv16_next_base_lt (hm0 ▸ hScan) (by omega)
            omega
          have hk4 : 4 ≤ kOld := by
            by_cases h2 : kOld = 2
            · subst h2; simp at hGe16
            · by_cases h3 : kOld = 3
              · subst h3; simp at hGe16
              · omega
          refine ⟨2 ^ (kOld - 4), ?_⟩
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le hk4]
        rcases hDvd with ⟨q, hq⟩; omega
      let F17 :=
        X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
        M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc
      refine X86.Entails.trans (by dsimp only [F17]; sep_perm : _ ⊢
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F17) ?_
      rw [hOldMaskEq]
      exact rrResizeBlk17_ok (F := F17) hkOld2 hkOld30 hOldLen hOldCtrlAlign (by omega)
        (fun b18 m18 hb18Lt hb18Mod hm18Ne hS18 => by
          rw [← hOldMaskEq]
          refine X86.Entails.trans ?_ (hBlk18 b18 m18 hb18Lt hb18Mod hm18Ne hS18)
          dsimp only [F17]; sep_perm)
        ((2 ^ kOld - base) / 16) base hRemG hBaseMod16 (hm0 ▸ hScan)
    · have hCondT : ((maskV.truncate 16 &&& maskV.truncate 16) != 0#16) = true := by
        rw [BitVec.and_self, bne_iff_ne]; exact hm0
      simp only [hCondT, ↓reduceIte]
      exact hBlk18 base maskV hBaseLt hBaseMod16 hm0 hScan


end CaseStudies.Hashbrown.X86
