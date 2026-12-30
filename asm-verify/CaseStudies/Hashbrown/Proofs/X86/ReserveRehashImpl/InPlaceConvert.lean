/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
import CaseStudies.Hashbrown.Proofs.X86.RehashInPlacePure16
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.InPlaceRelocate

/-!
# Path A (`rehash_in_place`) Control-Byte Conversion (`ReserveRehash.InPlaceConvert`)

Proves SIMD control-byte conversion (`pcmpgtb` + `por`), mirror `memmove` (`30`),
and Path A entry (`rrInPlaceConvert_ok`, Blocks `4..6, 26..30`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

private theorem cst16_off0_word128 :
    AsmCore.word128OfBytesLE cst16_off0Atom.bytes 0 = broadcastByte16 Pure.TAG_DELETED := by
  decide

private theorem cst16_off0_len : cst16_off0Atom.bytes.length = 16 := rfl

private theorem list_replace_slice_conv16 (bs : List (BitVec 8)) (off : Nat) (hBnd : off + 16 ≤ bs.length) :
    (bs.take off).map convertSpecialCtrlByte ++
      ((bs.drop off).take 16).map convertSpecialCtrlByte ++
      bs.drop (off + 16) =
    (bs.take (off + 16)).map convertSpecialCtrlByte ++ bs.drop (off + 16) := by
  rw [← List.map_append]
  congr 2
  have hTakeSplit : bs.take (off + 16) = bs.take off ++ (bs.drop off).take 16 := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.getElem_take, List.getElem_append, List.length_take, Nat.min_eq_left (by omega : off ≤ bs.length)]
    by_cases hj : j < off
    · simp [hj]
    · simp only [hj, ↓reduceDIte, List.getElem_drop]
      congr 1; omega
  exact hTakeSplit.symm

/-- Path A Block 30: disjoint `memmove` mirroring converted control bytes into the trailing mirror
    region, followed by entering the relocation scan loop `rrInPlaceBlk42_ok` at `i = 0`. -/
private theorem rrInPlaceBlk30_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr rcxV rcx32 : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMemmoveCall : ∀ dst src dstOld srcBs, envCtx.calls 6 ccSysv6 (memmoveDisjointV4Spec dst src dstOld srcBs))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hNotResize : reserveRehashWillResize oldEntries = false)
    (hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld)
    (hItemsEq : hOld.items.toNat = m.length)
    (hItemsLtCap : m.length < fullCapacity (2 ^ kOld))
    (hCtrlAlign0 : (hOld.ctrl &&& 15#64) = 0#64)
    (hMaskEq : hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1))
    (hBaseNe : hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64)
    (hBaseAlign : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0)
    (hCtrlNat : hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld)
    (hBaseVa : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hBase64 : (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let origMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
    let prefLen := max (2 ^ kOld) 16
    let convMbs := (origMbs.take prefLen).map convertSpecialCtrlByte ++ origMbs.drop prefLen
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
    TableBucketsOwn hOld.ctrl oldEntries ∗
    X86.ptsTo hOld.ctrl .full convMbs ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 30
        [.int .w64 rcxV, .int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
  intro Post PostB origMbs prefLen convMbs
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hPrimLen : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 2 ^ kOld := by simp [hOldLen]
  have hbOld : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 4 ∨
      (oldEntries.map Pure.BucketEntry.ctrlByte).length = 8 ∨
      16 ≤ (oldEntries.map Pure.BucketEntry.ctrlByte).length := by
    rw [hPrimLen]; exact pow2_ge_four_cases hkOld2
  have hOrigLen : origMbs.length = 2 ^ kOld + 16 := by
    simpa [origMbs, hPrimLen] using mirrorCtrlBytes16_length rfl hbOld
  let copyLen := min (2 ^ kOld) 16
  have hSumLen : prefLen + copyLen = 2 ^ kOld + 16 := by dsimp only [prefLen, copyLen]; omega
  let convPrefix := (origMbs.take prefLen).map convertSpecialCtrlByte
  have hConvPrefLen : convPrefix.length = prefLen := by
    simp only [convPrefix, List.length_map, List.length_take, hOrigLen]; exact Nat.min_eq_left (by omega)
  let tailOld := origMbs.drop prefLen
  have hTailLen : tailOld.length = copyLen := by
    simp only [tailOld, List.length_drop, hOrigLen]; omega
  have hCopyLePref : copyLen ≤ prefLen := by dsimp only [prefLen, copyLen]; omega
  -- Split `convMbs` into `srcBs (copyLen)` ++ `midBs (prefLen - copyLen)` ++ `tailOld (copyLen)`!
  let srcBs := convPrefix.take copyLen
  let midBs := convPrefix.drop copyLen
  have hSrcLen : srcBs.length = copyLen := by
    simp only [srcBs, List.length_take, hConvPrefLen]; exact Nat.min_eq_left hCopyLePref
  have hMidLen : midBs.length = prefLen - copyLen := by
    simp only [midBs, List.length_drop, hConvPrefLen]
  have hConvSplit : convMbs = srcBs ++ midBs ++ tailOld := by
    change convPrefix ++ tailOld = convPrefix.take copyLen ++ convPrefix.drop copyLen ++ tailOld
    rw [List.take_append_drop]
  have hPtsSplit : X86.ptsTo hOld.ctrl .full convMbs =
      (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full tailOld) := by
    rw [hConvSplit, List.append_assoc,
      X86.ptsTo_append (by simp only [List.length_append, hSrcLen, hMidLen, hTailLen]; omega),
      X86.ptsTo_append (by simp only [hMidLen, hTailLen]; omega),
      hSrcLen, hMidLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      show copyLen + (prefLen - copyLen) = prefLen by omega]
  have hPtsJoin :
      (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) =
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) := by
    have hEq := convertSpecial16_mirror_eq hkOld2 hPrimLen
    dsimp only at hEq
    rw [← hEq]
    change (X86.ptsTo hOld.ctrl .full srcBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
       X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) =
      X86.ptsTo hOld.ctrl .full (convPrefix ++ srcBs)
    have hPrefSplit : convPrefix = srcBs ++ midBs := (List.take_append_drop copyLen convPrefix).symm
    rw [hPrefSplit, List.append_assoc,
      X86.ptsTo_append (by simp only [List.length_append, hSrcLen, hMidLen]; omega),
      X86.ptsTo_append (by simp only [hMidLen, hSrcLen]; omega),
      hSrcLen, hMidLen, BitVec.add_assoc, ← BitVec.ofNat_add,
      show copyLen + (prefLen - copyLen) = prefLen by omega]
  have hSelCopyBv :
      (if (BitVec.ofNat 64 (2 ^ kOld)).ult 16#64 = true then
        BitVec.ofNat 64 (2 ^ kOld) else 16#64) =
      BitVec.ofNat 64 copyLen := by
    have hUlt : BitVec.ult (BitVec.ofNat 64 (2 ^ kOld)) 16#64 = decide (2 ^ kOld < 16) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
        show (16#64 : BitVec 64).toNat = 16 from rfl]
    rw [hUlt]
    rcases pow2_ge_four_cases hkOld2 with h4 | h8 | h16
    · simp [copyLen, h4]
    · simp [copyLen, h8]
    · simp [copyLen, show ¬(2 ^ kOld < 16) by omega, Nat.min_eq_right h16]
  have hSelPrefBv :
      (if evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w64 (BitVec.ofNat 64 (2 ^ kOld)) 17#64 = true then
        BitVec.ofNat 64 (2 ^ kOld) else 16#64) =
      BitVec.ofNat 64 prefLen := by
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits]
    have hUge : BitVec.ule 17#64 (BitVec.ofNat 64 (2 ^ kOld)) = decide (17 ≤ 2 ^ kOld) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
        show (17#64 : BitVec 64).toNat = 17 from rfl]
    simp only [hUge, decide_eq_true_eq]
    rcases pow2_ge_four_cases hkOld2 with h4 | h8 | h16
    · simp [prefLen, h4]
    · simp [prefLen, h8]
    · by_cases hEq16 : 2 ^ kOld = 16
      · simp [prefLen, hEq16]
      · have hGe17 : 17 ≤ 2 ^ kOld := by omega
        simp [prefLen, hGe17, Nat.max_eq_left h16]
  rw [hPtsSplit]
  -- Step Block 30 up to `.call 6` (`memmove(ctrl + prefLen, ctrl, copyLen)`)!
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := memmoveDisjointV4Spec (hOld.ctrl + BitVec.ofNat 64 prefLen) hOld.ctrl tailOld srcBs)
    (F := X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          M.Pool netBudget liveUsed 1 sc)
    (hMemmoveCall _ _ _ _) ?_ ?_
  · dsimp only [memmoveDisjointV4Spec, envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, argAt, Val.asInt, Val.as64, ↓reduceDIte,
      L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil]
    rw [hSelCopyBv, hSelPrefBv]
    have hCopyToNat : (BitVec.ofNat 64 copyLen).toNat = copyLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : copyLen < 2 ^ 64)]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full tailOld ∗ X86.ptsTo hOld.ctrl .full srcBs) ∗ _) ?_
    refine X86.sepConj_mono ?_ (by sep_perm)
    exact X86.pure_sepConj_intro_left
      ⟨BitVec.add_comm (BitVec.ofNat 64 prefLen) hOld.ctrl, rfl, by rw [hCopyToNat, hSrcLen], by rw [hTailLen, hSrcLen]⟩
      X86.Entails.rfl
  · intro rets
    dsimp only [memmoveDisjointV4Spec]
    change ((⌜rets = [.int .w64 (hOld.ctrl + BitVec.ofNat 64 prefLen)]⌝ ∗
      X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs ∗
      X86.ptsTo hOld.ctrl .full srcBs) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜rets = [.int .w64 (hOld.ctrl + BitVec.ofNat 64 prefLen)]⌝ ∗
       (X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs ∗
        X86.ptsTo hOld.ctrl .full srcBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
        X86.ptsToUninit (ab 0) 24 ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Pool netBudget liveUsed 1 sc))) ?_
    refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo hOld.ctrl .full srcBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 copyLen) .full midBs ∗
        X86.ptsTo (hOld.ctrl + BitVec.ofNat 64 prefLen) .full srcBs) ∗
       (X86.ptsToUninit (ab 0) 24 ∗
        rawMapHdrOwn mapPtr .full hOld ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗
        M.Pool netBudget liveUsed 1 sc))) ?_
    rw [hPtsJoin]
    prog_steps_block 1; prog_term
    have hInvInit := rehashInPlaceInv16_init hOldInv hOldRef hkOld2 hkOld30 hOldLen
    refine X86.Entails.trans (by sep_perm : _ ⊢
      TableBucketsOwn hOld.ctrl oldEntries ∗
      (X86.ptsToUninit (ab 0) 24 ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       X86.ptsTo hOld.ctrl .full
         (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) ∗
       M.Pool netBudget liveUsed 1 sc)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_stripDeleted hOld.ctrl oldEntries) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl (oldEntries.map stripDeletedSlot) ∗
      X86.ptsTo hOld.ctrl .full
        (mirrorCtrlBytes16 (2 ^ kOld) ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)) ∗
      M.Pool netBudget liveUsed 1 sc) ?_
    exact rrInPlaceBlk42_ok hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hNotResize hNextEq
      hItemsEq hItemsLtCap hCtrlAlign0 hMaskEq hBaseNe hBaseAlign hCtrlNat hBaseVa hBase64
      (2 ^ kOld) 0 ((oldEntries.map Pure.BucketEntry.ctrlByte).map convertSpecialCtrlByte)
      (oldEntries.map stripDeletedSlot) hPosB (by omega) hInvInit

/-- Path A Block 27 2×-unrolled 32-byte SSE2 conversion loop for `kOld ≥ 5` (`2^kOld ≥ 32`),
    followed by Block 28 (`nGroups &&& 1 == 0`, always true) and Block 30 (`rrInPlaceBlk30_ok`). -/
private theorem rrInPlaceBlk27Loop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV rcx32 fullCap : BitVec 64}
    {origMbs : List (BitVec 8)} {kOld : Nat}
    (hkOld5 : 5 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hOrigLen : origMbs.length = 2 ^ kOld + 16)
    (hCont30 : ∀ rcxV,
      X86.ptsTo ctrl .full ((origMbs.take (2 ^ kOld)).map convertSpecialCtrlByte ++ origMbs.drop (2 ^ kOld)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 30
          [.int .w64 rcxV, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (remPairs donePairs : Nat),
      0 < remPairs →
      32 * (donePairs + remPairs) = 2 ^ kOld →
      X86.ptsTo ctrl .full ((origMbs.take (32 * donePairs)).map convertSpecialCtrlByte ++ origMbs.drop (32 * donePairs)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 27
          [.int .w64 (BitVec.ofNat 64 (2 ^ (kOld - 4))),
           .int .w64 (BitVec.ofNat 64 (32 * donePairs)),
           .int .w64 (BitVec.ofNat 64 (2 * remPairs)),
           .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld)), .int .w64 rcx32,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap,
           .int .w64 ctrl, .v128 (broadcastByte16 Pure.TAG_DELETED)] := by
  intro remPairs
  induction remPairs with
  | zero => intro _ hPos; omega
  | succ rem' ih =>
    intro donePairs _ hSum
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    let off := 32 * donePairs
    let curMbs := (origMbs.take off).map convertSpecialCtrlByte ++ origMbs.drop off
    have hCurLen : curMbs.length = 2 ^ kOld + 16 := by
      simp only [curMbs, List.length_append, List.length_map, List.length_take, List.length_drop, hOrigLen]
      omega
    have hAlignOff : (ctrl + BitVec.ofNat 64 off) &&& 15#64 = 0#64 := by
      have hOff16 : BitVec.ofNat 64 off &&& 15#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15#64 : BitVec 64).toNat = 15 from rfl,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 4]
        simp only [BitVec.toNat_zero]; omega
      have hAdd := congrArg BitVec.toNat (show (ctrl &&& 15#64) = 0#64 from hCtrlAlign0)
      have hOffM := congrArg BitVec.toNat hOff16
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_zero] at hAdd hOffM
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_add, BitVec.toNat_zero]
      have hMod : (ctrl.toNat + (BitVec.ofNat 64 off).toNat) % 2 ^ 64 % 16 =
          (ctrl.toNat + (BitVec.ofNat 64 off).toNat) % 16 := by
        have hDiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]⟩
        exact Nat.mod_mod_of_dvd _ hDiv
      rw [hMod]; omega
    have hAlignOff16 : (ctrl + BitVec.ofNat 64 off + 16#64) &&& 15#64 = 0#64 := by
      have hA := congrArg BitVec.toNat hAlignOff
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_zero] at hA
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
        BitVec.toNat_add, BitVec.toNat_zero]
      have hDiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]⟩
      rw [Nat.mod_mod_of_dvd _ hDiv, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
    have hDropCur0 : curMbs.drop off = origMbs.drop off := by
      dsimp only [curMbs]
      rw [List.drop_append_of_le_length (by simp [hOrigLen]; omega)]
      simp
    let slice0 := (origMbs.drop off).take 16
    have hSlice0Len : slice0.length = 16 := by
      simp only [slice0, List.length_take, List.length_drop, hOrigLen]; exact Nat.min_eq_left (by omega)
    -- Step 1st 16B chunk (`[off, off + 16)`): assert align, load 128, pcmpgtb, por, assert align, store 128!
    have hAlignOff' : (ctrl + BitVec.ofNat 64 (32 * donePairs)) &&& 15#64 = 0#64 := hAlignOff
    have hAlignOff16' : (ctrl + BitVec.ofNat 64 (32 * donePairs) + 16#64) &&& 15#64 = 0#64 := hAlignOff16
    prog_steps_block 1
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off) (bs := curMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; rfl)
      (by simp only [MemW.bytes, hCurLen]; dsimp only [off]; omega) ?_
    simp only [MemW.bytes, hDropCur0]
    have hDec0 : Val.decodeLE .w128 slice0 = .v128 (AsmCore.word128OfBytesLE slice0 0) := rfl
    change (X86.ptsTo ctrl .full curMbs ∗ F) ⊢ _
    rw [show Val.decodeLE .w128 ((origMbs.drop off).take 16) = .v128 (AsmCore.word128OfBytesLE slice0 0) from hDec0]
    let gt0 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice0 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice0 0)]) (out := .v128 gt0)
      rfl rfl (fun _ hr _ => hr) ?_
    let conv0 := gt0 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt0, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off) (bs := curMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; rfl)
      (by simp only [MemW.bytes, hCurLen]; dsimp only [off]; omega) ?_
    have hEnc0 : Val.encodeLE .w128 (.v128 conv0) = slice0.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice0Len
    have hTakeCur0 : curMbs.take off = (origMbs.take off).map convertSpecialCtrlByte := by
      dsimp only [curMbs]
      rw [List.take_left' (by simp [hOrigLen]; dsimp only [off]; omega)]
    have hDropCur16 : curMbs.drop (off + 16) = origMbs.drop (off + 16) := by
      dsimp only [curMbs]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_map, List.length_take]; omega),
        List.nil_append, List.drop_drop]
      simp only [List.length_map, List.length_take, hOrigLen,
        Nat.min_eq_left (by dsimp only [off]; omega : off ≤ 2 ^ kOld + 16)]
      congr 1; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc0, hTakeCur0, hDropCur16]
    rw [list_replace_slice_conv16 origMbs off (by dsimp only [off]; omega)]
    -- Step `pxor v, v = 0#128`, then 2nd 16B chunk (`[off + 16, off + 32)`):
    let midMbs := (origMbs.take (off + 16)).map convertSpecialCtrlByte ++ origMbs.drop (off + 16)
    have hMidLen : midMbs.length = 2 ^ kOld + 16 := by
      simp only [midMbs, List.length_append, List.length_map, List.length_take, List.length_drop, hOrigLen]
      dsimp only [off]; omega
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 conv0, .v128 conv0]) (out := .v128 0#128)
      rfl rfl (fun _ hr _ => by
        simp only [x86V4Arch, x86V4ArchWith, x86IslandSpec, x86RawRel, rawPxor, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as128, BitVec.xor_self] at hr
        exact hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff16']; rfl) ?_
    have hOff16Bv : BitVec.ofNat 64 (32 * donePairs) + 16#64 = BitVec.ofNat 64 (off + 16) := by
      dsimp only [off]; rw [BitVec.ofNat_add]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off + 16) (bs := midMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_assoc, hOff16Bv])
      (by simp only [MemW.bytes, hMidLen]; dsimp only [off]; omega) ?_
    have hDropMid16 : midMbs.drop (off + 16) = origMbs.drop (off + 16) := by
      dsimp only [midMbs]
      rw [List.drop_append_of_le_length (by simp [hOrigLen]; dsimp only [off]; omega)]
      simp
    simp only [MemW.bytes, hDropMid16]
    let slice1 := (origMbs.drop (off + 16)).take 16
    have hSlice1Len : slice1.length = 16 := by
      simp only [slice1, List.length_take, List.length_drop, hOrigLen]; exact Nat.min_eq_left (by dsimp only [off]; omega)
    have hDec1 : Val.decodeLE .w128 slice1 = .v128 (AsmCore.word128OfBytesLE slice1 0) := rfl
    rw [show Val.decodeLE .w128 ((origMbs.drop (off + 16)).take 16) = .v128 (AsmCore.word128OfBytesLE slice1 0) from hDec1]
    let gt1 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice1 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice1 0)]) (out := .v128 gt1)
      rfl rfl (fun _ hr _ => hr) ?_
    let conv1 := gt1 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt1, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv1)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hAlignOff16']; rfl) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := off + 16) (bs := midMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_assoc, hOff16Bv])
      (by simp only [MemW.bytes, hMidLen]; dsimp only [off]; omega) ?_
    have hEnc1 : Val.encodeLE .w128 (.v128 conv1) = slice1.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice1Len
    have hTakeMid16 : midMbs.take (off + 16) = (origMbs.take (off + 16)).map convertSpecialCtrlByte := by
      dsimp only [midMbs]
      rw [List.take_left' (by simp [hOrigLen]; dsimp only [off]; omega)]
    have hDropMid32 : midMbs.drop (off + 16 + 16) = origMbs.drop (off + 16 + 16) := by
      dsimp only [midMbs]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_map, List.length_take]; omega),
        List.nil_append, List.drop_drop]
      simp only [List.length_map, List.length_take, hOrigLen,
        Nat.min_eq_left (by dsimp only [off]; omega : off + 16 ≤ 2 ^ kOld + 16)]
      congr 1; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc1, hTakeMid16, hDropMid32]
    rw [list_replace_slice_conv16 origMbs (off + 16) (by dsimp only [off]; omega),
      show off + 16 + 16 = 32 * (donePairs + 1) by dsimp only [off]; omega]
    change (X86.ptsTo ctrl .full
      ((origMbs.take (32 * (donePairs + 1))).map convertSpecialCtrlByte ++
        origMbs.drop (32 * (donePairs + 1))) ∗ F) ⊢ _
    have hOffNext : BitVec.ofNat 64 (32 * donePairs) + 32#64 = BitVec.ofNat 64 (32 * (donePairs + 1)) := by
      rw [show 32 * (donePairs + 1) = 32 * donePairs + 32 by omega, BitVec.ofNat_add]
    have hRemNext : BitVec.ofNat 64 (2 * (rem' + 1)) + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (2 * rem') := by
      rw [show 2 * (rem' + 1) = 2 * rem' + 2 by omega, BitVec.ofNat_add]; bv_omega
    prog_steps_block
    simp only [L2.cmpPredInvert, evalCmpPred, W.bits, hOffNext, hRemNext]
    cases rem' with
    | zero =>
      -- `remNext = 0`: exit loop to Block 28 -> Block 30!
      simp only [Nat.mul_zero, show (BitVec.ofNat 64 0 != 0#64) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      have hDoneEq : 32 * (donePairs + 1) = 2 ^ kOld := by omega
      rw [hDoneEq]
      prog_steps_block
      have hEven : (BitVec.truncate 8 (BitVec.ofNat 64 (2 ^ (kOld - 4))) &&& 1#8 == 0#8) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (1#8 : BitVec 8).toNat = 1 from rfl, show (0#8 : BitVec 8).toNat = 0 from rfl,
          Nat.and_two_pow_sub_one_eq_mod _ 1]
        have hPow2 : 2 ^ (kOld - 4) = 2 * 2 ^ (kOld - 5) := by
          rw [show kOld - 4 = (kOld - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hLt64 : 2 ^ (kOld - 4) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64
        rw [Nat.mod_eq_of_lt hLt64, Nat.mod_mod_of_dvd _ ⟨128, by decide⟩, hPow2]; omega
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
        W.bits, hEven, ↓reduceIte]
      exact hCont30 (BitVec.ofNat 64 (2 ^ kOld))
    | succ rem'' =>
      have hNe0 : (BitVec.ofNat 64 (2 * (rem'' + 1)) != 0#64) = true := by
        rw [bne_iff_ne]; intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (rem'' + 1) < 2 ^ 64), BitVec.toNat_zero] at this
        omega
      simp only [hNe0, ↓reduceIte]
      exact ih (donePairs + 1) (by omega) (by omega)

/-- Path A conversion entry (Blocks `4 -> 5 -> (6 -> 29 -> 30 | 26 -> 27 -> 28 -> 30)`). -/
public theorem rrInPlaceConvert_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr rcx32 cstAddr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed : Nat} {sc : Bool}
    (hSym5 : envCtx.symAddr 5 = cstAddr)
    (hCstAlign : cstAddr.toNat % 16 = 0)
    (hMemmoveCall : ∀ dst src dstOld srcBs, envCtx.calls 6 ccSysv6 (memmoveDisjointV4Spec dst src dstOld srcBs))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hOldRef : Pure.RefinesAssocMap oldEntries m)
    (hNotResize : reserveRehashWillResize oldEntries = false) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB : List Val → X86.SepProp := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let oldFullCap : Nat := fullCapacity oldEntries.length
    X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗
    X86.ptsToUninit (ab 0) 24 ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Pool netBudget liveUsed 1 sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 4
        [.int .w64 mapPtr, .int .w64 hOld.items,
         .int .w64 (hOld.bucketMask + 1#64), .int .w64 rcx32,
         .int .w64 hOld.bucketMask, .int .w64 (BitVec.ofNat 64 oldFullCap)] := by
  intro Post PostB oldFullCap
  -- Since `reserveRehashWillResize = false`, `oldEntries` MUST be non-empty (`2 ^ kOld`, `2 ≤ kOld ≤ 30`)!
  rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hOldLen, hOldItemsEq, hOldItemsLe, hNodupOld, hProbeOld⟩
  · simp [reserveRehashWillResize] at hNotResize
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
  have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hNotEmp : oldEntries.isEmpty = false := by
    cases oldEntries with | nil => simp at hOldLen; omega | cons _ _ => rfl
  have hItemsLtHalf : oldEntries.countP Pure.BucketEntry.isFull + 1 ≤ fullCapacity (2 ^ kOld) / 2 := by
    simp only [reserveRehashWillResize, hNotEmp, hOldLen, Bool.false_or, decide_eq_false_iff_not, Nat.not_lt] at hNotResize
    exact hNotResize
  have hNextEq : reserveRehashNextBuckets oldEntries = 2 ^ kOld := by
    simp only [reserveRehashNextBuckets, hNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen,
      hItemsLtHalf]
  have hRefLen : oldEntries.countP Pure.BucketEntry.isFull = m.length := hOldRef.2.1
  have hItemsEq : hOld.items.toNat = m.length := hOldItemsEq.trans hRefLen
  have hItemsLtCap : m.length < fullCapacity (2 ^ kOld) := by omega
  have hCstAlign0 : cstAddr &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_zero]; omega
  -- Unpack `TableBackingOwn M.Block hOld oldEntries` (non-empty branch!).
  conv => lhs; unfold TableBackingOwn
  simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, hOldLen]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧
      hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld) ≠ 0#64 ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat % 16 = 0 ∧
      hOld.ctrl.toNat = (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + 16 * 2 ^ kOld ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ X86.X86_USER_VA_LIMIT.toNat ∧
      (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)).toNat + tableAllocBytes16 (2 ^ kOld) ≤ 2 ^ 64⌝ ∗
    (X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗
     X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
     M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
     TableBucketsOwn hOld.ctrl oldEntries ∗
     X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
     M.Pool netBudget liveUsed 1 sc)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hMaskE, hBaseNe', hBaseAl', hCtrlNat', hBaseVa', hBase64'⟩ => ?_
  have hCtrlAlign0 : hOld.ctrl &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_zero, hCtrlNat']; omega
  have hBucketsBv : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
    rw [hMaskE, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  have hBucketsNe0 : (BitVec.ofNat 64 (2 ^ kOld) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64), BitVec.toNat_zero] at this
    omega
  rw [hBucketsBv, hMaskE, show oldFullCap = fullCapacity (2 ^ kOld) by simp [oldFullCap, hOldLen]]
  -- Step Block 4 (`buckets ≠ 0` -> Block 5)!
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    BitVec.and_self, hBucketsNe0, Bool.false_eq_true, ↓reduceIte]
  -- Step Block 5: load `hOld.ctrl` from `mapPtr`, compute `nGroups = if kOld ≤ 4 then 1 else 2^(kOld - 4)`!
  dsimp only [rawMapHdrOwn]
  prog_steps_block
  have hOldInv' : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat :=
    Or.inr ⟨kOld, hkOld2, hkOld30, hOldLen, hOldItemsEq, hOldItemsLe, hNodupOld, hProbeOld⟩
  have hPrimLen : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 2 ^ kOld := by simp [hOldLen]
  have hbOld : (oldEntries.map Pure.BucketEntry.ctrlByte).length = 4 ∨
      (oldEntries.map Pure.BucketEntry.ctrlByte).length = 8 ∨
      16 ≤ (oldEntries.map Pure.BucketEntry.ctrlByte).length := by
    rw [hPrimLen]; exact pow2_ge_four_cases hkOld2
  let origMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
  have hOrigLen : origMbs.length = 2 ^ kOld + 16 := by
    simpa [origMbs, hPrimLen] using mirrorCtrlBytes16_length rfl hbOld
  have hNGroups :
      (BitVec.ofNat 64 (2 ^ kOld) >>> ((BitVec.ofNat 64 (4#8).toNat).toNat % 64) - 0xffffffffffffffff#64 -
        BitVec.ofNat 64 (if BitVec.ult (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ kOld)) &&& 15#32)) 1#64 = true
          then 1 else 0)) =
      BitVec.ofNat 64 (if kOld ≤ 4 then 1 else 2 ^ (kOld - 4)) := by
    have hShr4 : (BitVec.ofNat 64 (4#8).toNat).toNat % 64 = 4 := rfl
    rw [hShr4]
    by_cases hLe4 : kOld ≤ 4
    · have hCases : kOld = 2 ∨ kOld = 3 ∨ kOld = 4 := by omega
      rcases hCases with rfl | rfl | rfl <;> decide
    · have hGe5 : 5 ≤ kOld := by omega
      have hDiv16 : 2 ^ kOld = 16 * 2 ^ (kOld - 4) := by
        rw [show kOld = (kOld - 4) + 4 by omega, Nat.pow_add, Nat.mul_comm]; rfl
      have hAnd0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ kOld)) &&& 15#32) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hLt32 : 2 ^ kOld < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          show (15#32 : BitVec 32).toNat = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4,
          Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64), Nat.mod_eq_of_lt hLt32, hDiv16]
        simp only [BitVec.toNat_zero]
        have hMod16 : (16 * 2 ^ (kOld - 4)) % 16 = 0 := Nat.mul_mod_right 16 _
        rw [hMod16]
      have hShrVal : BitVec.ofNat 64 (2 ^ kOld) >>> 4 = BitVec.ofNat 64 (2 ^ (kOld - 4)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64),
          Nat.shiftRight_eq_div_pow, hDiv16]
        have : 16 * 2 ^ (kOld - 4) / 2 ^ 4 = 2 ^ (kOld - 4) := by omega
        exact this
      rw [hShrVal, hAnd0, show BitVec.ult (0#64 : BitVec 64) 1#64 = true from rfl,
        ite_eq_left rfl, ite_eq_right hLe4]
      bv_omega
  simp only [L2.cmpPredInvert, evalCmpPred, evalSbb, evalBinOp, W.bits, Bool.false_eq_true, ↓reduceIte, hNGroups]
  by_cases hkLe4 : kOld ≤ 4
  · -- Small table (`kOld ∈ {2, 3, 4}`): `nGroups = 1` -> Block 6 -> Block 29 -> Block 30!
    simp only [hkLe4, ↓reduceIte, show (BitVec.ofNat 64 1 != 1#64) = false by rfl, Bool.false_eq_true]
    -- Block 6 -> Block 29: aligned 16B load at `ctrl`, pcmpgtb, aligned 16B load `cst16_off0`, por, aligned 16B store at `ctrl`!
    prog_steps_block
    wp_erased_enter_l2
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hCtrlAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full origMbs ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := hOld.ctrl) (idx := 0) (bs := origMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_zero])
      (by simp only [MemW.bytes, hOrigLen]; omega) ?_
    let slice0 := origMbs.take 16
    have hSlice0Len : slice0.length = 16 := by
      simp only [slice0, List.length_take, hOrigLen]; exact Nat.min_eq_left (by omega)
    simp only [MemW.bytes, List.drop_zero]
    rw [show Val.decodeLE .w128 (origMbs.take 16) = .v128 (AsmCore.word128OfBytesLE slice0 0) from rfl]
    let gt0 := _root_.X86.computePackedInt (.pcmpgt .b8) 0#128 (AsmCore.word128OfBytesLE slice0 0)
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 0#128, .v128 (AsmCore.word128OfBytesLE slice0 0)]) (out := .v128 gt0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            x86V4Arch, x86V4ArchWith, hSym5, hCstAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := cstAddr) (idx := 0) (bs := cst16_off0Atom.bytes)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            x86V4Arch, x86V4ArchWith, hSym5, BitVec.add_zero])
      (by simp [MemW.bytes, cst16_off0_len]) ?_
    have hDecCst : Val.decodeLE .w128 ((cst16_off0Atom.bytes.drop 0).take 16) =
        .v128 (broadcastByte16 Pure.TAG_DELETED) := by
      simp only [List.drop_zero, List.take_of_length_le (by rw [cst16_off0_len]; omega : cst16_off0Atom.bytes.length ≤ 16),
        Val.decodeLE, cst16_off0_word128]
    simp only [MemW.bytes, hDecCst]
    let conv0 := gt0 ||| broadcastByte16 Pure.TAG_DELETED
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 gt0, .v128 (broadcastByte16 Pure.TAG_DELETED)]) (out := .v128 conv0)
      rfl rfl (fun _ hr _ => hr) ?_
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            hCtrlAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo hOld.ctrl .full origMbs ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_store_slice_erased (A := x86V4Arch) (w := .w128)
      (base := hOld.ctrl) (idx := 0) (bs := origMbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            BitVec.add_zero])
      (by simp only [MemW.bytes, hOrigLen]; omega) ?_
    have hEnc0 : Val.encodeLE .w128 (.v128 conv0) = slice0.map convertSpecialCtrlByte :=
      convertSpecial16_leBytes128 hSlice0Len
    have hMax16 : max (2 ^ kOld) 16 = 16 := by
      have : 2 ^ kOld ≤ 16 := Nat.pow_le_pow_right (by omega) hkLe4; omega
    simp only [MemW.bytes, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hEnc0, List.take_zero, List.nil_append, Nat.zero_add]
    change (X86.ptsTo hOld.ctrl .full (slice0.map convertSpecialCtrlByte ++ origMbs.drop 16) ∗ _) ⊢ _
    prog_steps_block
    have hPerm : (X86.ptsTo hOld.ctrl .full (slice0.map convertSpecialCtrlByte ++ origMbs.drop 16) ∗
        X86.ptsToUninit (ab 0) 24 ∗
        X86.ptsToU64 mapPtr .full hOld.ctrl ∗
        X86.ptsToU64 (mapPtr + 8#64) .full hOld.bucketMask ∗
        X86.ptsToU64 (mapPtr + 16#64) .full hOld.growthLeft ∗
        X86.ptsToU64 (mapPtr + 24#64) .full hOld.items ∗
        M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
        TableBucketsOwn hOld.ctrl oldEntries ∗ M.Pool netBudget liveUsed 1 sc) ⊢
      (X86.ptsToUninit (ab 0) 24 ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
       TableBucketsOwn hOld.ctrl oldEntries ∗
       X86.ptsTo hOld.ctrl .full ((origMbs.take (max (2 ^ kOld) 16)).map convertSpecialCtrlByte ++ origMbs.drop (max (2 ^ kOld) 16)) ∗
       M.Pool netBudget liveUsed 1 sc) := by
      dsimp only [rawMapHdrOwn, slice0]; rw [hMax16]; sep_perm
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans hPerm ?_))
    exact rrInPlaceBlk30_ok hMemmoveCall hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hOldInv' hOldRef
      hNotResize hNextEq hItemsEq hItemsLtCap hCtrlAlign0 hMaskE
      hBaseNe' hBaseAl' hCtrlNat' hBaseVa' hBase64'
  · -- Large table (`5 ≤ kOld`): `nGroups = 2^(kOld - 4) ≥ 2` -> Block 26 -> Block 27 loop -> Block 28 -> Block 30!
    have hkOld5 : 5 ≤ kOld := by omega
    have hPowGe2 : 2 ≤ 2 ^ (kOld - 4) := by
      have : 2 ^ 1 ≤ 2 ^ (kOld - 4) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
    have hNgNe1 : (BitVec.ofNat 64 (2 ^ (kOld - 4)) != 1#64) = true := by
      rw [bne_iff_ne]; intro h1
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow64),
        show (1#64 : BitVec 64).toNat = 1 from rfl] at this
      omega
    simp only [hkLe4, ↓reduceIte, hNgNe1]
    -- Step Block 26: mask even `nGroups &&& 0x1ffffffffffffffe = nGroups`, load `cst16_off0` -> Block 27!
    prog_steps_block 1
    repeat' wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            x86V4Arch, x86V4ArchWith, hSym5,
            hCstAlign0]; rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := cstAddr) (idx := 0) (bs := cst16_off0Atom.bytes)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64, 
            x86V4Arch, x86V4ArchWith, hSym5, BitVec.add_zero])
      (by simp [MemW.bytes, cst16_off0_len]) ?_
    have hDecCst : Val.decodeLE .w128 ((cst16_off0Atom.bytes.drop 0).take 16) =
        .v128 (broadcastByte16 Pure.TAG_DELETED) := by
      simp only [List.drop_zero, List.take_of_length_le (by rw [cst16_off0_len]; omega : cst16_off0Atom.bytes.length ≤ 16),
        Val.decodeLE, cst16_off0_word128]
    simp only [MemW.bytes, hDecCst]
    change (X86.ptsTo cstAddr .discarded cst16_off0Atom.bytes ∗ _) ⊢ _
    prog_steps_block 1; prog_term
    have hMaskEven : (0x1ffffffffffffffe#64 : BitVec 64) &&& BitVec.ofNat 64 (2 ^ (kOld - 4)) =
        BitVec.ofNat 64 (2 * 2 ^ (kOld - 5)) := by
      have hEq2 : 2 ^ (kOld - 4) = 2 * 2 ^ (kOld - 5) := by
        rw [show kOld - 4 = (kOld - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hBits64 : ∀ j : Fin 64,
          (0x1ffffffffffffffe#64 : BitVec 64).getLsbD j.val = decide (1 ≤ j.val ∧ j.val < 61) := by
        decide
      have hLt61 : 2 ^ (kOld - 4) < 2 ^ 61 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [← hEq2]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_and, hBits64 ⟨j, hj⟩, BitVec.getLsbD_ofNat]
      by_cases hj0 : j = 0
      · subst hj0; rw [hEq2]; simp [Nat.testBit_zero]
      · by_cases hj61 : j < 61
        · simp [show 1 ≤ j ∧ j < 61 by omega]
        · have hZero : (2 ^ (kOld - 4)).testBit j = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt61 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hZero]
    rw [hMaskEven]
    have hMaxB : max (2 ^ kOld) 16 = 2 ^ kOld := by
      have : 16 ≤ 2 ^ kOld := by
        have : 2 ^ 4 ≤ 2 ^ kOld := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
      omega
    have h32Eq : 32 * (0 + 2 ^ (kOld - 5)) = 2 ^ kOld := by
      rw [Nat.zero_add, show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]; congr 1; omega
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)
    have hPerm26 :
        (X86.ptsToUninit (ab 0) 24 ∗
          X86.ptsToU64 mapPtr .full hOld.ctrl ∗
          X86.ptsToU64 (mapPtr + 8#64) .full hOld.bucketMask ∗
          X86.ptsToU64 (mapPtr + 16#64) .full hOld.growthLeft ∗
          X86.ptsToU64 (mapPtr + 24#64) .full hOld.items ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full origMbs ∗ M.Pool netBudget liveUsed 1 sc) ⊢
        (X86.ptsTo hOld.ctrl .full
          ((origMbs.take (32 * 0)).map convertSpecialCtrlByte ++ origMbs.drop (32 * 0)) ∗
         (X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗ M.Pool netBudget liveUsed 1 sc)) := by
      dsimp only [rawMapHdrOwn]
      simp only [Nat.mul_zero, List.take_zero, List.map_nil, List.nil_append, List.drop_zero]
      sep_perm
    refine X86.Entails.trans hPerm26 ?_
    exact rrInPlaceBlk27Loop_ok hkOld5 hkOld30 hCtrlAlign0 hOrigLen
      (fun rcxV => by
        refine X86.Entails.trans (?_ : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗ rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full
            ((origMbs.take (max (2 ^ kOld) 16)).map convertSpecialCtrlByte ++ origMbs.drop (max (2 ^ kOld) 16)) ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        · rw [hMaxB]; sep_perm
        exact rrInPlaceBlk30_ok hMemmoveCall hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hOldInv' hOldRef
          hNotResize hNextEq hItemsEq hItemsLtCap hCtrlAlign0 hMaskE
          hBaseNe' hBaseAl' hCtrlNat' hBaseVa' hBase64')
      (2 ^ (kOld - 5)) 0 (Nat.pow_pos (by omega)) h32Eq


end CaseStudies.Hashbrown.X86
