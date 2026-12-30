/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.ResizeProbe
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.ResizeScan

/-!
# Path B (`resize`) Allocation & Entry (`ReserveRehash.ResizePath`)

Proves `rrResizeBlk10_ok` (allocation, `memset`, scan init) and `rrResizePath_ok`
(capacity calculation and entry at Block 2).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-- Path B allocation, memset, and scan-init (Blocks 10 -> 12 -> 13 -> 14/48). -/
private theorem rrResizeBlk10_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr raxV rsiV rdiV r8V r9V : BitVec 64} {rdxV : Val}
    {oldEntries : List Pure.BucketEntry} {hOld : RawMapHdr} {m : CliMap}
    {netBudget liveUsed kNew : Nat} {sc : Bool}
    (hNoShimCall : envCtx.calls 2 ccSysv6 rustNoAllocShimV4Spec)
    (hAllocCall : ∀ sz al nb lu lt sc', envCtx.calls 3 ccSysv6 (rustAllocV4Spec M sz al nb lu lt sc'))
    (hMemsetCall : ∀ dst b n, envCtx.calls 4 ccSysv6 (memsetUninitV4Spec dst b n))
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hBudgetOk : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    X86.ptsToUninit (ab 0) 8 ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 10
        [.int .w64 raxV, rdxV, .int .w64 (BitVec.ofNat 64 (2 ^ kNew)),
         .int .w64 rsiV, .int .w64 rdiV, .int .w64 r8V, .int .w64 r9V,
         .int .w64 hOld.bucketMask] := by
  intro Post PostB
  let req := tableAllocBytes16 (2 ^ kNew)
  have hReqDecomp := tableAllocBytes16_no_overflow hkNew30
  have hPow30 : 2 ^ 30 = 1073741824 := by decide
  have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
  have hGe4 : 4 ≤ 2 ^ kNew := show 2 ^ 2 ≤ 2 ^ kNew from Nat.pow_le_pow_right (by omega) hkNew2
  have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hMax7f : (0x7ffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 63 - 16 := by decide
  have hPow63 : 2 ^ 36 < 2 ^ 63 - 16 := by
    have h36 : 2 ^ 36 = 68719476736 := by decide
    have h63 : 2 ^ 63 = 9223372036854775808 := by decide
    omega
  have hShl16 : BitVec.ofNat 64 (2 ^ kNew) <<< 4 = BitVec.ofNat 64 (16 * 2 ^ kNew) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
      Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
  have hAdd16 : BitVec.ofNat 64 (2 ^ kNew) + 16#64 = BitVec.ofNat 64 (2 ^ kNew + 16) := by
    rw [BitVec.ofNat_add]
  have hReqBv : BitVec.ofNat 64 (2 ^ kNew + 16) + BitVec.ofNat 64 (16 * 2 ^ kNew) = BitVec.ofNat 64 req := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hNoAddU : BitVec.uaddOverflow (BitVec.ofNat 64 (2 ^ kNew + 16)) (BitVec.ofNat 64 (16 * 2 ^ kNew)) = false := by
    rw [BitVec.uaddOverflow, decide_eq_false_iff_not]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kNew + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64)]
    omega
  have hNotUlt : (0x7ffffffffffffff0#64 : BitVec 64).ult (BitVec.ofNat 64 req) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, hMax7f, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)]
    omega
  have hNoOvf : evalOvfPred .addU W.w64 (BitVec.ofNat 64 (2 ^ kNew + 16)) (BitVec.ofNat 64 (16 * 2 ^ kNew)) = false := by
    dsimp only [evalOvfPred, W.bits]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kNew + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64), decide_eq_false_iff_not]
    omega
  -- Step Block 10 -> Block 12!
  prog_steps_block
  simp only [
    W.bits,
    L2.cmpPredInvert, evalCmpPred, hAdd16, hShl16, hReqBv,
    hNotUlt, hNoOvf, Bool.false_eq_true, ↓reduceIte]
  simp only [show (BitVec.truncate 8 (0#64 : BitVec 64) ||| BitVec.truncate 8 (0#64 : BitVec 64) == 0#8) = true by decide,
    ↓reduceIte]
  -- Block 12: split `ptsToUninit (ab 0) 8`, store `.w32`, call 2 (`no_alloc_shim`), call 3 (`__rust_alloc`)!
  rw [rrAlloca8_split4 (ab 0)]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsToUninit (ab 0) 4 ∗
    (X86.ptsToUninit (ab 0 + 4#64) 4 ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
     X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
     rawMapHdrOwn mapPtr .full hOld ∗
     TableBackingOwn M.Block hOld oldEntries ∗
     M.Pool netBudget liveUsed (liveTableCount oldEntries) sc)) ?_
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt]
  -- `.call 2` (`__rust_no_alloc_shim_is_unstable_v2`)
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := rustNoAllocShimV4Spec)
    (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ∗
          X86.ptsToUninit (ab 0 + 4#64) 4 ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
          X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          TableBackingOwn M.Block hOld oldEntries ∗
          M.Pool netBudget liveUsed (liveTableCount oldEntries) sc)
    hNoShimCall
    (by dsimp only [rustNoAllocShimV4Spec]; change _ ⊢ (X86.emp ∗ _); sep_perm)
    (fun rets => by
      dsimp only [rustNoAllocShimV4Spec]
      apply X86.pure_sepConj_elim_left; rintro ⟨_, rfl⟩
      prog_steps_block
      -- `.call 3` (`__rust_alloc(req, 16)`)
      have hReqNat : (BitVec.ofNat 64 req).toNat = req := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hNewSwissReq : IsSwissTableReq16 req := ⟨kNew, hkNew2, hkNew30, rfl⟩
      have hLt2 : liveTableCount oldEntries < 2 := by
        unfold liveTableCount; split <;> omega
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := rustAllocV4Spec M (BitVec.ofNat 64 req) 16#64 netBudget liveUsed (liveTableCount oldEntries) sc)
        (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (r9V.truncate 32)) ∗
              X86.ptsToUninit (ab 0 + 4#64) 4 ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
              rawMapHdrOwn mapPtr .full hOld ∗
              TableBackingOwn M.Block hOld oldEntries)
        (hAllocCall (BitVec.ofNat 64 req) 16#64 netBudget liveUsed (liveTableCount oldEntries) sc)
        (by
          dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, rustAllocV4Spec]
          rw [hReqNat]
          change _ ⊢ ((⌜_⌝ ∗ M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ∗ _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ∗ _) ?_
          refine X86.sepConj_mono (X86.pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, hNewSwissReq, hLt2, hBudgetOk⟩
            X86.Entails.rfl) (by sep_perm))
        (fun rets3 => by
          change (_ ∗ _) ⊢ _
          dsimp only [rustAllocV4Spec]
          rw [hReqNat]
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
          refine X86.sepExists_elim fun newBase => ?_
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
          apply X86.pure_sepConj_elim_left
          rintro ⟨rfl, hNewBaseNe, hNewBaseAlign, hNewBaseVa, hNewBase64⟩
          prog_steps_block
          have hBaseNe0 : (newBase &&& newBase == 0#64) = false := by
            rw [BitVec.and_self, beq_eq_false_iff_ne]; exact hNewBaseNe
          simp only [hBaseNe0, Bool.false_eq_true, ↓reduceIte]
          -- Block 13! Compute `newFullCap`, absorb 4-byte `ptsTo` + 4-byte `ptsToUninit` into `ptsToUninit (ab 0) 8` at `.store .w64`!
          let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
          let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
          let newCtrl : BitVec 64 := newBase + BitVec.ofNat 64 (16 * 2 ^ kNew)
          have hNewMaskCalc : BitVec.ofNat 64 (2 ^ kNew) + 0xffffffffffffffff#64 = newMask := by
            apply BitVec.eq_of_toNat_eq
            have hFF : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
            dsimp only [newMask]
            rw [BitVec.toNat_add, hFF, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
            have hEq : 2 ^ kNew + (2 ^ 64 - 1) = (2 ^ kNew - 1) + 2 ^ 64 := by omega
            rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hFullCapCalc :
              (if (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = true then newMask
               else (BitVec.ofNat 64 (2 ^ kNew) &&& 0xfffffffffffffff8#64) - (BitVec.ofNat 64 (2 ^ kNew) >>> 3)) =
                newFullCap := by
            have hFC := fullCapacity16_x86_mask hkNew2 hkNew30
            have hB : newMask + 1#64 = BitVec.ofNat 64 (2 ^ kNew) := by
              apply BitVec.eq_of_toNat_eq
              dsimp only [newMask]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
                Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kNew),
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64)]
            have hUltEq : (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = decide (2 ^ kNew < 9) := by
              rw [BitVec.ult, BitVec.toNat_ofNat, show (9#64 : BitVec 64).toNat = 9 from rfl,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64)]
            have hLt8 : (BitVec.ofNat 64 (2 ^ kNew)).ult 9#64 = (newMask.ult 8#64) := by
              rw [hUltEq, BitVec.ult, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
              by_cases h : 2 ^ kNew < 9 <;> simp [h] <;> omega
            rw [hLt8]
            have hFC' :
                (if newMask.ult 8#64 = true then newMask
                 else ((newMask + 1#64) &&& 0xfffffffffffffff8#64) - ((newMask + 1#64) >>> 3)) =
                newFullCap := by
              simpa [BitVec.lt_def, BitVec.ult, newMask, newFullCap] using hFC
            rw [hB] at hFC'
            exact hFC'
          -- Step Block 13 pure + undef ops and `.store .w64` at `ab 0 + 0`!
          prog_steps_block
          -- Split `ptsToUninit newBase req` into buckets (`16 * 2^kNew`) + ctrl (`2^kNew + 16`)!
          have hSplitNew : X86.ptsToUninit newBase req ⊢
              TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
              X86.ptsToUninit newCtrl (2 ^ kNew + 16) := by
            rw [show req = 16 * 2 ^ kNew + (2 ^ kNew + 16) from hReqDecomp.2.2.symm,
              X86.ptsToUninit_add (by omega)]
            have hSubCtrl : newCtrl - BitVec.ofNat 64 (16 * 2 ^ kNew) = newBase := by
              dsimp only [newCtrl]; bv_omega
            refine X86.sepConj_mono ?_ X86.Entails.rfl
            unfold TableBucketsOwn
            rw [List.length_replicate, ← hSubCtrl]
            exact tableBucketsPrefixOwn_of_uninit newCtrl (2 ^ kNew) (2 ^ kNew) (by omega)
          simp only [W.bits, Bool.false_eq_true, ↓reduceIte,
            show (3#8 : BitVec 8).toNat = 3 from rfl,
            show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl,
            hNewMaskCalc, hFullCapCalc]
          refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit newBase req ∗ _) ?_
          refine X86.Entails.trans (X86.sepConj_mono hSplitNew X86.Entails.rfl) ?_
          refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
            (spec := memsetUninitV4Spec newCtrl Pure.TAG_EMPTY (2 ^ kNew + 16))
              (F := TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    TableBackingOwn M.Block hOld oldEntries ∗
                    M.Block newBase req ∗
                    M.Pool netBudget (liveUsed + M.cost req) (liveTableCount oldEntries + 1) sc)
              (hMemsetCall newCtrl Pure.TAG_EMPTY (2 ^ kNew + 16))
              (by
                dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, memsetUninitV4Spec]
                change _ ⊢ ((⌜_⌝ ∗ X86.ptsToUninit newCtrl (2 ^ kNew + 16)) ∗ _)
                refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit newCtrl (2 ^ kNew + 16) ∗ _) ?_
                have hkNewLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
                refine X86.sepConj_mono (X86.pure_sepConj_intro_left
                  ⟨rfl, rfl, by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hkNewLe30 16) (by decide))]⟩
                  X86.Entails.rfl) (by sep_perm))
              (fun rets4 => by
                dsimp only [memsetUninitV4Spec]
                change ((⌜_⌝ ∗ X86.ptsTo newCtrl .full (List.replicate (2 ^ kNew + 16) Pure.TAG_EMPTY)) ∗ _) ⊢ _
                have hRepMirror : List.replicate (2 ^ kNew + 16) Pure.TAG_EMPTY =
                    mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte) := by
                  rw [List.map_replicate, Pure.BucketEntry.ctrlByte]
                  exact (mirrorCtrlBytes16_replicate_empty (pow2_ge_four_cases hkNew2)).symm
                rw [hRepMirror]
                refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rets4 = [.int .w64 newCtrl]⌝ ∗ _) ?_
                apply X86.pure_sepConj_elim_left; rintro rfl
                -- Step Block 13 tail: load `mapPtr` from `ab 0 + 16`, load `oldCtrl` from `mapPtr + 0`, load `oldItems` from `ab 0 + 8`!
                dsimp only [rawMapHdrOwn]
                prog_steps_block
                by_cases hIt0 : hOld.items = 0#64
                · -- `oldItems = 0`: jump directly to Block 48 (`rrResizeBlk48_49_ok`)!
                  simp only [hIt0, beq_self_eq_true, ↓reduceIte]
                  have hIt0Nat : hOld.items.toNat = 0 := by rw [hIt0]; rfl
                  have hM0 : m = [] := SwissTableInv16_clear_empty_items (hIt0Nat ▸ hOldInv) hOldRef
                  have hNewSw0 : SwissTableInv16 (List.replicate (2 ^ kNew) Pure.BucketEntry.empty)
                      (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat := by
                    rw [hIt0Nat, Nat.sub_zero]; exact SwissTableInv16_replicate_empty hkNew2 hkNew30
                  have hNewRef0 : Pure.RefinesAssocMap (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) m := by
                    rw [hM0]; exact RefinesAssocMap_replicate_empty (2 ^ kNew)
                  have hNewNoDel0 : (List.replicate (2 ^ kNew) Pure.BucketEntry.empty).countP Pure.BucketEntry.isDeleted = 0 := by
                    simp [Pure.BucketEntry.isDeleted]
                  refine X86.Entails.trans (by
                    dsimp only [rawMapHdrOwn, req]; rw [hIt0]; sep_perm : _ ⊢
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    TableBackingOwn M.Block hOld oldEntries ∗
                    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
                    TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte)) ∗
                    M.Pool netBudget (liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))) (liveTableCount oldEntries + 1) sc) ?_
                  exact rrResizeBlk48_49_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInv hkNew2 hkNew30
                    (List.length_replicate) hNextBuckets hWillResize hNewNoDel0 hNewSw0 hNewRef0
                    hOldItemsLtCap hNewBaseNe hNewBaseAlign rfl hNewBaseVa hNewBase64 hLiveLe hBudgetOk
                · -- `oldItems != 0`: jump to Block 14 -> Block 15 (`rrResizeScanLoop_ok`)!
                  have hItNeF : (hOld.items == 0#64) = false := beq_false_of_ne hIt0
                  simp only [hItNeF, Bool.false_eq_true, ↓reduceIte]
                  have hItPos : 0 < hOld.items.toNat := Classical.byContradiction fun h0 => by
                    apply hIt0; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
                  have hOldInvKeep := hOldInv
                  rcases hOldInv with ⟨rfl, _, hItNil⟩ | ⟨kOld, hkOld2, hkOld30, hOldLenK, hOldItemsEq, hOldCnt, _, _⟩
                  · omega
                  have hOldNotEmp : oldEntries.isEmpty = false := by
                    cases oldEntries with
                    | nil => simp at hOldLenK; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
                    | cons _ _ => rfl
                  simp only [TableBackingOwn, hOldNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLenK]
                  refine X86.Entails.trans (by sep_perm : _ ⊢
                    ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧
                      hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64 ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0 ∧
                      hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat ∧
                      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64⌝ ∗ _) ?_
                  apply X86.pure_sepConj_elim_left
                  rintro ⟨hOldMaskEq, hOldBaseNe, hOldBaseAlign, hOldCtrlNat, hOldBaseVa, hOldBase64⟩
                  have hOldCtrlAlign : hOld.ctrl.toNat % 16 = 0 := by omega
                  have hOldAlign0 : (hOld.ctrl &&& 15#64) = 0#64 := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
                      Nat.and_two_pow_sub_one_eq_mod _ 4]; exact hOldCtrlAlign
                  let oldMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
                  have hbOld : oldEntries.length = 4 ∨ oldEntries.length = 8 ∨ 16 ≤ oldEntries.length := by
                    rw [hOldLenK]; exact pow2_ge_four_cases hkOld2
                  have hOldMbsLen : oldMbs.length = 2 ^ kOld + 16 := by
                    simpa [oldMbs, hOldLenK] using mirrorCtrlBytes16_length (List.length_map _) hbOld
                  -- Step Block 14: aligned load 16 bytes at `hOld.ctrl + 0`, `pmovmskb`, `~mask`, load `oldItems`!
                  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full oldMbs ∗ _) ?_
                  prog_steps_block 3
                  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
                  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
                      hOldAlign0, beq_self_eq_true]
                  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
                    (base := hOld.ctrl) (idx := 0) (bs := oldMbs)
                    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                          Option.getD_some, Val.as64, BitVec.add_zero])
                    (by simp only [MemW.bytes, hOldMbsLen]; omega) ?_
                  have hDec14 : Val.decodeLE .w128 ((oldMbs.drop 0).take 16) =
                      .v128 (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0) := rfl
                  simp only [MemW.bytes]
                  rw [hDec14]
                  suffices hGen14 : ∀ (pm14 : BitVec 64),
                      pm14 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0) 16 0#64 →
                      X86.ptsTo hOld.ctrl .full oldMbs ∗ _ ⊢ _ by
                    exact hGen14 _ rfl
                  intro pm14 hPm14Eq
                  refine wpOps_isaRaw_eval (A := x86V4Arch)
                    (vs := [.v128 (AsmCore.word128OfBytesLE ((oldMbs.drop 0).take 16) 0)]) (out := .int .w64 pm14)
                    rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm14Eq.symm)) ?_
                  have hMask14Bits : ∀ l < 16,
                      (((~~~pm14.truncate 32).zeroExtend 64).truncate 16).getLsbD l = true ↔
                        (l < oldEntries.length ∧ ∃ k v, oldEntries[l]? = some (Pure.BucketEntry.full k v)) := by
                    intro l hl
                    have hG := groupFullMask16_getLsbD hkOld2 hOldLenK (by omega : 0 < oldEntries.length) rfl
                    have hGl := hG l hl
                    have hBit : (((~~~pm14.truncate 32).zeroExtend 64).truncate 16).getLsbD l =
                        (~~~pm14.truncate 16).getLsbD l := by
                      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, hl,
                        show l < 32 by omega, show l < 64 by omega, decide_true, Bool.true_and]
                    rw [hBit, hPm14Eq]
                    simpa [oldMbs, hOldLenK] using hGl
                  clear hPm14Eq hDec14
                  change (X86.ptsTo hOld.ctrl .full oldMbs ∗ _) ⊢ _
                  prog_steps_block
                  have hScanInit := resizeScanInv16_init hOldInvKeep hkOld2 hOldLenK hkNew2 hkNew30 hMask14Bits
                  have hItemsOfNat : BitVec.ofNat 64 hOld.items.toNat = hOld.items :=
                    BitVec.eq_of_toNat_eq (by simp)
                  refine X86.Entails.trans (by
                    dsimp only [rawMapHdrOwn, req]; sep_perm : _ ⊢
                    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
                    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
                    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
                    rawMapHdrOwn mapPtr .full hOld ∗
                    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
                    TableBucketsOwn hOld.ctrl oldEntries ∗
                    X86.ptsTo hOld.ctrl .full oldMbs ∗
                    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
                    TableBucketsOwn newCtrl (List.replicate (2 ^ kNew) Pure.BucketEntry.empty) ∗
                    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) ((List.replicate (2 ^ kNew) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte)) ∗
                    M.Pool netBudget (liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))) (liveTableCount oldEntries + 1) sc) ?_
                  simpa [hItemsOfNat, Pure.FX_SEED, BitVec.add_zero] using
                    rrResizeScanLoop_ok hDeallocCall hMapNe hMapAlign hMapBound hOldInvKeep hkOld2 hkOld30 hOldLenK
                      hOldRef hOldItemsEq hOldCtrlAlign hOldMaskEq hOldBaseNe hOldBaseAlign hOldCtrlNat hOldBaseVa hOldBase64
                      hkNew2 hkNew30 hNextBuckets hWillResize hOldItemsLtCap hNewBaseNe hNewBaseAlign rfl hNewBaseVa hNewBase64
                      hLiveLe hBudgetOk
                      hOld.items.toNat 0 (fullCapacity (2 ^ kNew)) 0 (List.replicate (2 ^ kNew) Pure.BucketEntry.empty)
                      ((~~~pm14.truncate 32).zeroExtend 64)
                      (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) rfl hScanInit)))

private theorem capacityToBuckets_small_pow2 {c : Nat} (hPos : 0 < c) (hLt15 : c < 15) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 4 ∧ capacityToBuckets c = 2 ^ k ∧ c ≤ fullCapacity (2 ^ k) := by
  have hAll : ∀ m : Fin 15, 0 < m.val →
      (capacityToBuckets m.val = 4 ∧ m.val ≤ fullCapacity 4) ∨
      (capacityToBuckets m.val = 8 ∧ m.val ≤ fullCapacity 8) ∨
      (capacityToBuckets m.val = 16 ∧ m.val ≤ fullCapacity 16) := by decide
  rcases hAll ⟨c, hLt15⟩ hPos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨2, by omega, by omega, h1, h2⟩
  · exact ⟨3, by omega, by omega, h1, h2⟩
  · exact ⟨4, by omega, by omega, h1, h2⟩

private theorem bit8_64_ge32 {i : Nat} (hi : i < 64) (hge : ¬(i < 32)) :
    (8#64 : BitVec 64).getLsbD i = false := by
  have hAll : ∀ j : Fin 64, ¬(j.val < 32) → (8#64 : BitVec 64).getLsbD j.val = false := by decide
  exact hAll ⟨i, hi⟩ hge

private theorem bv_sub_one_of_add_one {a b : BitVec 64} (h : a + 1#64 = b) : a = b - 1#64 := by
  rw [← h, BitVec.add_sub_cancel]

private theorem magic_const_toNat :
    (0x2492492492492493#64 : BitVec 64).toNat = 0x2492492492492493 := by
  have h232 : 2 ^ 32 = 4294967296 := by decide
  have h264 : 2 ^ 64 = 18446744073709551616 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add, h232]
  rw [BitVec.toNat_ofNat, h264, Nat.mod_eq_of_lt (by omega)]

private theorem rrBlk8_shl3 {newCap : Nat} (hLt : newCap < 2 ^ 30) :
    BitVec.ofNat 64 newCap <<< 3 = BitVec.ofNat 64 (8 * newCap) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h30_33 : 8 * 2 ^ 30 = 2 ^ 33 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64),
    Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64)]

private theorem rrBlk8_div7_step {x mulHiN : Nat} (hx : x < 2 ^ 33) (hmul : mulHiN ≤ x) :
    (((BitVec.ofNat 64 x - BitVec.ofNat 64 mulHiN) >>> 1) + BitVec.ofNat 64 mulHiN) >>> 2 =
    BitVec.ofNat 64 ((((x - mulHiN) / 2) + mulHiN) / 4) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hSubBv : BitVec.ofNat 64 x - BitVec.ofNat 64 mulHiN = BitVec.ofNat 64 (x - mulHiN) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mulHiN < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x - mulHiN < 2 ^ 64)]
    have : 2 ^ 64 - mulHiN + x = (x - mulHiN) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hShr1 : BitVec.ofNat 64 (x - mulHiN) >>> 1 = BitVec.ofNat 64 ((x - mulHiN) / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hAddBv : BitVec.ofNat 64 ((x - mulHiN) / 2) + BitVec.ofNat 64 mulHiN =
      BitVec.ofNat 64 ((x - mulHiN) / 2 + mulHiN) := by rw [← BitVec.ofNat_add]
  have hShr2 : BitVec.ofNat 64 ((x - mulHiN) / 2 + mulHiN) >>> 2 =
      BitVec.ofNat 64 (((x - mulHiN) / 2 + mulHiN) / 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [hSubBv, hShr1, hAddBv, hShr2]

/-- Part 1 of Block 8 arithmetic: `(8 * newCap) / 7` via magic multiplier `0x2492492492492493`. -/
private theorem rrBlk8_div7 {newCap : Nat} (hNewCapLe : newCap ≤ 7 * 2 ^ 27) :
    (((BitVec.ofNat 64 newCap <<< 3 -
        BitVec.ofNat 64 ((BitVec.ofNat 64 newCap <<< 3).toNat * (0x2492492492492493#64 : BitVec 64).toNat / 2 ^ 64)) >>> 1) +
      BitVec.ofNat 64 ((BitVec.ofNat 64 newCap <<< 3).toNat * (0x2492492492492493#64 : BitVec 64).toNat / 2 ^ 64)) >>> 2 =
    BitVec.ofNat 64 ((8 * newCap) / 7) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h7_30 : 7 * 2 ^ 27 < 2 ^ 30 := by decide
  have h30_33 : 8 * 2 ^ 30 = 2 ^ 33 := by decide
  have hShl3 := rrBlk8_shl3 (newCap := newCap) (by omega)
  have hToNat8 : (BitVec.ofNat 64 (8 * newCap)).toNat = 8 * newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * newCap < 2 ^ 64)]
  rw [hShl3, hToNat8, magic_const_toNat]
  have hMulHiLe : (8 * newCap * 0x2492492492492493) / 2 ^ 64 ≤ 8 * newCap := by
    have h232 : 2 ^ 32 = 4294967296 := by decide
    have h264 : 2 ^ 64 = 18446744073709551616 := by
      rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add, h232]
    have hM : 0x2492492492492493 ≤ 2 ^ 64 := by rw [h264]; omega
    have hMul := Nat.mul_le_mul_left (8 * newCap) hM
    rw [Nat.mul_comm (8 * newCap) (2 ^ 64)] at hMul
    exact Nat.div_le_of_le_mul hMul
  rw [rrBlk8_div7_step (by omega) hMulHiLe, magic_div7_eq (x := 8 * newCap) (by omega)]

/-- Part 2 of Block 8 arithmetic: `bsr` + `0xffffffffffffffff >>> ~bsr = 2^kNew - 1`. -/
private theorem rrBlk8_bsr {qNat kNew : Nat} (fallback : BitVec 64)
    (hqGe2 : 2 ≤ qNat) (hqLt : qNat < 2 ^ 33)
    (hkNew5 : 5 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hLo : 2 ^ (kNew - 1) ≤ qNat - 1) (hHi : qNat - 1 < 2 ^ kNew) :
    (0xffffffffffffffff#64 : BitVec 64) >>>
      ((BitVec.zeroExtend 64
          (~~~BitVec.truncate 32
              (if (BitVec.ofNat 64 qNat == 1#64) = true then fallback
               else 63#64 - BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 qNat - 1#64))))).toNat % 64) =
    BitVec.ofNat 64 (2 ^ kNew - 1) := by
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hDiv7Sub1 : BitVec.ofNat 64 qNat - 1#64 = BitVec.ofNat 64 (qNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : qNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : qNat - 1 < 2 ^ 64)]
    have : 2 ^ 64 - 1 + qNat = (qNat - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hDiv7Ne1 : (BitVec.ofNat 64 qNat == 1#64) = false := by
    have hNe : BitVec.ofNat 64 qNat ≠ 1#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl] at this
      omega
    simp [hNe]
  have hyNatToNat : (BitVec.ofNat 64 (qNat - 1)).toNat = qNat - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBsr := bsr64_shift_pow2 (y := BitVec.ofNat 64 (qNat - 1)) (h := kNew - 1)
    (by omega) (by omega)
    (by rw [hyNatToNat]; exact hLo)
    (by rw [hyNatToNat, Nat.sub_add_cancel (by omega)]; exact hHi)
  dsimp only at hBsr
  rw [Nat.sub_add_cancel (by omega)] at hBsr
  have hAnd63 : ∀ cl : BitVec 64,
      (0xffffffffffffffff#64 : BitVec 64) >>> (cl.toNat % 64) =
      (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64) := by
    intro cl
    have hEqShift : (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64) =
        (0xffffffffffffffff#64 : BitVec 64) >>> (cl &&& 63#64).toNat := rfl
    rw [hEqShift]; congr 1
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 63 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 6]
  rw [hDiv7Ne1, ite_eq_right Bool.false_ne_true, hDiv7Sub1, hAnd63, bv_sub_one_of_add_one hBsr]
  have hPowPos : 1 ≤ 2 ^ kNew := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
  have hPow30 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ kNew < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ kNew - 1 < 2 ^ 64)]
  have : 2 ^ 64 - 1 + 2 ^ kNew = (2 ^ kNew - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Resize path entry (Blocks `2 -> 3/7/8/9 -> 10`): spills `mapPtr` and `hOld.items` to stack
    alloca, computes `newCap = max (oldFullCap + 1) (oldItems + 1)` and `2 ^ kNew =
    capacityToBuckets newCap`, then enters `rrResizeBlk10_ok`. -/
public theorem rrResizePath_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr fallib oldBucketsBv rcx32 : BitVec 64} {rdxV : Val}
    {hOld : RawMapHdr} {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    (hNoShimCall : envCtx.calls 2 ccSysv6 rustNoAllocShimV4Spec)
    (hAllocCall : ∀ sz al nb lu lt sc', envCtx.calls 3 ccSysv6 (rustAllocV4Spec M sz al nb lu lt sc'))
    (hMemsetCall : ∀ dst b n, envCtx.calls 4 ccSysv6 (memsetUninitV4Spec dst b n))
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hLenLe29 : oldEntries.length ≤ 2 ^ 29)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hBudgetOk : liveUsed + M.cost (tableAllocBytes16 (reserveRehashNextBuckets oldEntries)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let oldFullCap : Nat := fullCapacity oldEntries.length
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed (liveTableCount oldEntries) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 2
        [.int .w64 fallib, rdxV, .int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (hOld.items + 1#64), .int .w64 mapPtr, .int .w64 oldBucketsBv,
         .int .w64 rcx32, .int .w64 hOld.bucketMask, .int .w64 (BitVec.ofNat 64 oldFullCap)] := by
  intro Post PostB oldFullCap
  have hPow64 : 2 ^ 33 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h7_27 : 7 * 2 ^ 27 < 2 ^ 33 := by omega
  have h7_26 : 7 * 2 ^ 26 = 469762048 := by omega
  have h7_27_val : 7 * 2 ^ 27 = 939524096 := by omega
  -- Establish `hOldItemsEq`, `hOldCapLe`, `newCap = oldFullCap + 1 ≤ 7 * 2 ^ 27`, and `reserveRehashNextBuckets`.
  have hCapBounds :
      hOld.items.toNat = oldEntries.countP Pure.BucketEntry.isFull ∧
      hOld.items.toNat ≤ oldFullCap ∧
      oldFullCap + 1 ≤ 7 * 2 ^ 27 ∧
      reserveRehashNextBuckets oldEntries = capacityToBuckets (oldFullCap + 1) := by
    rcases hOldInv with ⟨rfl, _, hIt0⟩ | ⟨kOld, hkOld2, hkOld30, hLen, hItEq, hCnt, _, _⟩
    · refine ⟨by simpa using hIt0, by simp [oldFullCap, hIt0], by simp [oldFullCap, fullCapacity], ?_⟩
      simp [reserveRehashNextBuckets, oldFullCap, fullCapacity, capacityToBuckets]
    · have hNotEmp : oldEntries.isEmpty = false := by
        cases oldEntries with
        | nil => simp at hLen; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
        | cons _ _ => rfl
      have hHalfLt : fullCapacity oldEntries.length / 2 < oldEntries.countP Pure.BucketEntry.isFull + 1 := by
        simp only [reserveRehashWillResize, hNotEmp, Bool.false_or, decide_eq_true_eq] at hWillResize
        exact hWillResize
      have hkOld29 : kOld ≤ 29 := by
        by_cases h30 : kOld = 30
        · subst h30
          rw [hLen] at hLenLe29
          have h29lt30 : 2 ^ 29 < 2 ^ 30 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        · omega
      have hOldCapEq : oldFullCap = fullCapacity (2 ^ kOld) := by simp [oldFullCap, hLen]
      have hOldCapLe : oldFullCap ≤ 7 * 2 ^ 26 := by
        rw [hOldCapEq, fullCapacity_pow2_eq hkOld2]
        split
        · omega
        · have hPowLe : 2 ^ (kOld - 3) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      refine ⟨hItEq, by omega, by omega, ?_⟩
      simp only [reserveRehashNextBuckets, hNotEmp, ↓reduceIte,
        show ¬(oldEntries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity oldEntries.length / 2) by omega]
      exact congrArg capacityToBuckets (Nat.max_eq_left (by omega))
  rcases hCapBounds with ⟨hItEq, hItLeCap, hNewCapLe, hNextEq⟩
  let newCap : Nat := oldFullCap + 1
  have hNewCapPos : 0 < newCap := by omega
  have hOldCapAdd1 : BitVec.ofNat 64 oldFullCap + 1#64 = BitVec.ofNat 64 newCap := by
    rw [← BitVec.ofNat_add]
  have hItemsAdd1 : hOld.items + 1#64 = BitVec.ofNat 64 (hOld.items.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hOld.items.toNat + 1 < 2 ^ 64)]
  -- Split `ab 0` into `ab 0` (8B) + `ab 0 + 8` (8B) + `ab 0 + 16` (8B).
  rw [rrAlloca24_split (ab 0)]
  wp_erased_enter_l2
  repeat' wp_erased_pure
  -- Store `mapPtr` at `ab 0 + 16`
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 16#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0 + 16#64)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  repeat' wp_erased_pure
  -- Store `hOld.items` at `ab 0 + 8`
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0 + 8#64)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗ _) ⊢ _
  prog_steps_block
  wp_erased_term
  -- Collapse the `select` choosing `max (oldFullCap + 1) (hOld.items + 1) = BitVec.ofNat 64 newCap`.
  have hNewCapSel :
      (if (BitVec.ofNat 64 oldFullCap + 1#64).ule (hOld.items + 1#64) = true
       then hOld.items + 1#64 else BitVec.ofNat 64 oldFullCap + 1#64) = BitVec.ofNat 64 newCap := by
    rw [hOldCapAdd1, hItemsAdd1]
    by_cases hUle : (BitVec.ofNat 64 newCap).ule (BitVec.ofNat 64 (hOld.items.toNat + 1)) = true
    · rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hOld.items.toNat + 1 < 2 ^ 64)] at hUle
      simp only [show (BitVec.ofNat 64 newCap).ule (BitVec.ofNat 64 (hOld.items.toNat + 1)) = true by
        rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hUle, ↓reduceIte]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · simp only [hUle]; rfl
  simp only [hNewCapSel, L2.cmpPredInvert, evalCmpPred]
  -- Now branch on `newCap ≥ 15` (`15#64 ≤ newCap`, i.e., `uge` -> Block 7 if `15 ≤ newCap`, Block 3 if `newCap < 15`).
  have hUge15 : (BitVec.ofNat 64 newCap).ule 15#64 = decide (newCap ≤ 15) := by
    rw [BitVec.ule]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  have hUlt15 : (BitVec.ofNat 64 newCap).ult 15#64 = decide (newCap < 15) := by
    rw [BitVec.ult]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  have hUge15' : (15#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = decide (15 ≤ newCap) := by
    rw [BitVec.ule]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64),
      show (15#64 : BitVec 64).toNat = 15 from rfl]
  simp only [hUge15']
  by_cases hLt15 : newCap < 15
  · -- Small capacity (`newCap < 15`): Block 3 -> Block 10!
    simp only [show ¬(15 ≤ newCap) by omega, decide_false, 
      Bool.false_eq_true, ↓reduceIte]
    rcases capacityToBuckets_small_pow2 hNewCapPos hLt15 with ⟨kNew, hkNew2, hkNew4, hCapPow, hCapLe⟩
    have hNextPow : reserveRehashNextBuckets oldEntries = 2 ^ kNew := hNextEq.trans hCapPow
    have hNewCapToNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSmall := capacityToBuckets_small_x86 (c := BitVec.ofNat 64 newCap) (by omega) (by omega)
    dsimp only at hSmall
    rw [hNewCapToNat, hCapPow] at hSmall
    have hSmallIte :
        (if (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = true
         then ((((BitVec.ofNat 64 newCap).truncate 32 &&& 8#32).zeroExtend 64) + 8#64)
         else 4#64) = BitVec.ofNat 64 (2 ^ kNew) := by
      have hAnd8 : (((BitVec.ofNat 64 newCap).truncate 32 &&& 8#32).zeroExtend 64) =
          ((BitVec.ofNat 64 newCap).truncate 32).zeroExtend 64 &&& 8#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
        by_cases hi32 : i < 32
        · simp only [hi32, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hi]
        · simp [hi32, bit8_64_ge32 hi hi32]
      rw [hAnd8]
      by_cases hLt4 : BitVec.ofNat 64 newCap < 4#64
      · have hUleF : (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = false := by
          rw [BitVec.ule, decide_eq_false_iff_not]
          have : (BitVec.ofNat 64 newCap).toNat < (4#64 : BitVec 64).toNat := hLt4; omega
        simp only [hUleF, Bool.false_eq_true, ↓reduceIte]
        simpa [hLt4] using hSmall
      · have hUleT : (4#64 : BitVec 64).ule (BitVec.ofNat 64 newCap) = true := by
          rw [BitVec.ule, decide_eq_true_eq]
          have : ¬((BitVec.ofNat 64 newCap).toNat < (4#64 : BitVec 64).toNat) := hLt4; omega
        simp only [hUleT, ↓reduceIte]
        simpa [hLt4] using hSmall
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits, L2.cmpPredInvert, evalCmpPred, hSmallIte]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 8 ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      TableBackingOwn M.Block hOld oldEntries ∗
      M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ?_
    exact rrResizeBlk10_ok hNoShimCall hAllocCall hMemsetCall hDeallocCall
      hMapNe hMapAlign hMapBound hOldInv hOldRef hkNew2 (by omega) hNextPow hWillResize
      (by omega) hLiveLe (by simpa [hNextPow] using hBudgetOk)
  · -- Large capacity (`15 ≤ newCap ≤ 7 * 2 ^ 27`): Block 7 -> Block 8 -> Block 9 -> Block 10!
    simp only [show 15 ≤ newCap by omega, decide_true, ↓reduceIte]
    rcases capacityToBuckets_large_pow2 (by omega) hNewCapLe with
      ⟨kNew, hkNew5, hkNew30, hCapPow, hCapLe, hLo, hHi⟩
    have hNextPow : reserveRehashNextBuckets oldEntries = 2 ^ kNew := hNextEq.trans hCapPow
    -- Block 7 -> Block 8
    prog_steps_block
    have hUlt7 : ((0x1ffffffffffffffe#64 + 1#64 : BitVec 64).ult (BitVec.ofNat 64 newCap)) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]
      have hMax : (0x1ffffffffffffffe#64 + 1#64 : BitVec 64).toNat = 0x1fffffffffffffff := rfl
      rw [hMax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [L2.cmpPredInvert, evalCmpPred, hUlt7, Bool.false_eq_true, ↓reduceIte]
    -- Block 8: compute `8 * newCap / 7 - 1`, `bsr`, `0xffffffffffffffff >>> (~bsr)` -> Block 9 -> Block 10!
    have hDiv7Eq := rrBlk8_div7 (newCap := newCap) hNewCapLe
    have hBsrEq := fun fb => rrBlk8_bsr (qNat := (8 * newCap) / 7) fb (by omega) (by omega) hkNew5 hkNew30 hLo hHi
    prog_steps_block
    simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, L2.cmpPredInvert, evalCmpPred,
      
      
      show (2#8 : BitVec 8).toNat = 2 from rfl,
      show (2#64 : BitVec 64).toNat % 64 = 2 from rfl]
    rw [hDiv7Eq, hBsrEq]
    have hNoOv8 : ((0xffffffffffffffe#64 : BitVec 64).ult (BitVec.ofNat 64 (2 ^ kNew - 1))) = false := by
      have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
      have h30Lt : 2 ^ 30 < 0xffffffffffffffe := by omega
      have h30Lt64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hMax8 : (0xffffffffffffffe#64 : BitVec 64).toNat = 0xffffffffffffffe := rfl
      rw [BitVec.ult, decide_eq_false_iff_not, hMax8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hNoOv8, Bool.false_eq_true, ↓reduceIte]
    -- Block 9: increment `BitVec.ofNat 64 (2 ^ kNew - 1)` by `1#64` -> `BitVec.ofNat 64 (2 ^ kNew)` -> Block 10!
    prog_steps_block
    have hInc9 : BitVec.ofNat 64 (2 ^ kNew - 1) + 1#64 = BitVec.ofNat 64 (2 ^ kNew) := by
      have hPowPos : 1 ≤ 2 ^ kNew := Nat.pow_pos (by omega)
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hPowPos]
    rw [hInc9]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 8 ∗
      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
      X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      TableBackingOwn M.Block hOld oldEntries ∗
      M.Pool netBudget liveUsed (liveTableCount oldEntries) sc) ?_
    exact rrResizeBlk10_ok hNoShimCall hAllocCall hMemsetCall hDeallocCall
      hMapNe hMapAlign hMapBound hOldInv hOldRef (by omega) hkNew30 hNextPow hWillResize
      (by omega) hLiveLe (by simpa [hNextPow] using hBudgetOk)


end CaseStudies.Hashbrown.X86
