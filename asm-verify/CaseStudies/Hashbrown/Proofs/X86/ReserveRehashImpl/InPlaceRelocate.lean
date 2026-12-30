/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common
public import CaseStudies.Hashbrown.Proofs.X86.RehashInPlacePure16
import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.InPlaceProbe

/-!
# Path A (`rehash_in_place`) Relocation & Outer Scan (`ReserveRehash.InPlaceRelocate`)

Proves single-index relocation (`31 -> 33 -> (40 | 34 -> (44 | 35 -> 31))`) and the outer
bucket scan loop (`rrInPlaceBlk42_ok`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-- Path A Block 40 (same-group fast path): write `h2Tag k` at `i` and mirror `mOff(i)` -> Block 41. -/
private theorem rrInPlaceBlk40_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap k : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {slots : List Pure.BucketEntry} {m : CliMap} {kOld i : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hiLt : i < 2 ^ kOld)
    (hCLen : ctrlBytes.length = 2 ^ kOld)
    (hInvSame : RehashInPlaceInv16 kOld (i + 1) (ctrlBytes.set i (Pure.h2Tag k)) slots m)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 40
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
         .int .w64 (k * Pure.FX_SEED), .int .w64 Pure.FX_SEED,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl] := by
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
    rw [hCLen]; exact pow2_ge_four_cases hkOld2
  let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
  have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
    simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
  have hH2Calc : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
    rw [BitVec.mul_comm]; exact x86_h2Tag_eq k
  let mOffI := mirrorWriteOffset16 (2 ^ kOld) i
  have hMOffILt : mOffI < 2 ^ kOld + 16 := by
    dsimp only [mOffI, mirrorWriteOffset16]
    have := Nat.mod_lt (i + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
  -- Step Block 40: store `h2Tag k` at `ctrl + i` and `ctrl + mOffI`!
  prog_steps_block 3
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs) (off := i) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.as64]
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
      show (57#8 : BitVec 8).toNat = 57 from rfl,
      show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
      hH2Calc, Val.encodeLE, Val.asInt]
  · rw [hMbsLen]; omega
  change (X86.ptsTo ctrl .full (mbs.set i (Pure.h2Tag k)) ∗ _) ⊢ _
  repeat' wp_erased_pure
  have hPrevPosI := prevGroupPos16_eq hkOld2 hkOld30 hiLt
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs.set i (Pure.h2Tag k)) (off := mOffI) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.as64]
    have hMOffBv : BitVec.ofNat 64 mOffI = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) i) + 16#64 := by
      dsimp only [mOffI, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
    rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosI]
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
      show (57#8 : BitVec 8).toNat = 57 from rfl,
      show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
      hH2Calc, Val.encodeLE, Val.asInt]
  · rw [List.length_set, hMbsLen]; omega
  have hMirEq : (mbs.set i (Pure.h2Tag k)).set mOffI (Pure.h2Tag k) =
      mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k)) := by
    simpa [mbs, mOffI, hCLen] using mirrorCtrlBytes16_set_raw (b := Pure.h2Tag k) hbOld (by omega : i < ctrlBytes.length)
  rw [hMirEq]
  change (X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k))) ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
  wp_erased_term
  refine X86.Entails.trans (by sep_perm : _ ⊢
    TableBucketsOwn ctrl slots ∗ X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set i (Pure.h2Tag k))) ∗ F) ?_
  exact hCont41 (ctrlBytes.set i (Pure.h2Tag k)) slots hInvSame

/-- Path A Block 44 (move to empty): write `TAG_EMPTY` at `i` & mirror, move 16B `slotI -> slotNewI` -> Block 41. -/
private theorem rrInPlaceBlk44_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap k v : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {slots : List Pure.BucketEntry} {m : CliMap} {kOld i newI : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hiLt : i < 2 ^ kOld) (hNewLt : newI < 2 ^ kOld) (hNewNeI : newI ≠ i)
    (hCLen : ctrlBytes.length = 2 ^ kOld) (hSLen : slots.length = 2 ^ kOld)
    (hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v)
    (hSlotNewEmp : slots[newI]'(by omega) = Pure.BucketEntry.empty)
    (hInvMove : RehashInPlaceInv16 kOld (i + 1)
      ((ctrlBytes.set newI (Pure.h2Tag k)).set i Pure.TAG_EMPTY)
      ((slots.set i .empty).set newI (.full k v)) m)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (ctrlBytes.set newI (Pure.h2Tag k))) ∗
    (TableBucketsOwn ctrl slots ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 44
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
         .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (bucketSlotAddr ctrl newI),
         .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
         .int .w64 fullCap, .int .w64 ctrl] := by
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
    rw [hCLen]; exact pow2_ge_four_cases hkOld2
  let ctrl1 := ctrlBytes.set newI (Pure.h2Tag k)
  let mbs1 := mirrorCtrlBytes16 (2 ^ kOld) ctrl1
  let mOffI := mirrorWriteOffset16 (2 ^ kOld) i
  have hMbs1Len : mbs1.length = 2 ^ kOld + 16 := by
    have hC1Len : ctrl1.length = 2 ^ kOld := by simp [ctrl1, hCLen]
    have hC1Cases : ctrl1.length = 4 ∨ ctrl1.length = 8 ∨ 16 ≤ ctrl1.length := by simpa [hC1Len, hCLen] using hbOld
    simpa [mbs1, hC1Len] using mirrorCtrlBytes16_length rfl hC1Cases
  have hMOffILt : mOffI < 2 ^ kOld + 16 := by
    dsimp only [mOffI, mirrorWriteOffset16]
    have := Nat.mod_lt (i + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
  -- Focus both `slotI` (`.full k v`) and `slotNewI` (`.empty`)!
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono (tableBucketsOwn_focus2 ctrl slots (by omega) (by omega) (Ne.symm hNewNeI)) X86.Entails.rfl)) ?_
  rw [hSlotIVal, hSlotNewEmp]
  have hEmpSlot : BucketSlotOwn (bucketSlotAddr ctrl newI) .empty =
      X86.ptsToUninit (bucketSlotAddr ctrl newI) 16 := rfl
  have hFullSlot : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
      X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) := rfl
  rw [hEmpSlot, hFullSlot]
  -- Step Block 44: store `0xff` at `i` and `mOffI`, load 16B from `slotI`, store 16B to `slotNewI`!
  prog_steps_block 3
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs1) (off := i) (b := Pure.TAG_EMPTY)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          Val.encodeLE, Val.asInt, ↓reduceDIte]; rfl)
    (by rw [hMbs1Len]; omega) ?_
  repeat' wp_erased_pure
  have hPrevPosI := prevGroupPos16_eq hkOld2 hkOld30 hiLt
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs1.set i Pure.TAG_EMPTY) (off := mOffI) (b := Pure.TAG_EMPTY)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      have hMOffBv : BitVec.ofNat 64 mOffI = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) i) + 16#64 := by
        dsimp only [mOffI, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
      rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosI])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, 
          Val.encodeLE, Val.asInt, ↓reduceDIte]; rfl)
    (by rw [List.length_set, hMbs1Len]; omega) ?_
  let ctrl2 := ctrl1.set i Pure.TAG_EMPTY
  have hMir2 : (mbs1.set i Pure.TAG_EMPTY).set mOffI Pure.TAG_EMPTY =
      mirrorCtrlBytes16 (2 ^ kOld) ctrl2 := by
    have hb1 : ctrl1.length = 4 ∨ ctrl1.length = 8 ∨ 16 ≤ ctrl1.length := by simpa [ctrl1] using hbOld
    simpa [mbs1, ctrl2, mOffI, ctrl1, hCLen] using
      mirrorCtrlBytes16_set_raw (b := Pure.TAG_EMPTY) hb1 (by simp [ctrl1, hCLen]; omega)
  rw [hMir2]
  -- Load 16B from `slotI`, then store 16B to `slotNewI` (using `wpOps_store_uninit_erased`!)
  repeat' wp_erased_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
    (base := bucketSlotAddr ctrl i) (idx := 0) (bs := AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64, BitVec.add_zero])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  have hDropTake16 : ((AsmCore.leBytes64 k ++ AsmCore.leBytes64 v).drop 0).take 16 =
      AsmCore.leBytes64 k ++ AsmCore.leBytes64 v := by
    simp [AsmCore.leBytes64]
  simp only [MemW.bytes, hDropTake16]
  repeat' wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (w := .w128)
    (a := bucketSlotAddr ctrl newI)
    (F := BucketSlotOwn (bucketSlotAddr ctrl i) .empty ∗
          (∀ₛ (ei ej : Pure.BucketEntry),
            BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
            BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
            TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
          X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrl2) ∗ F)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]) ?_ ?_
  · have hSlotIToEmp : X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ⊢
        |==> BucketSlotOwn (bucketSlotAddr ctrl i) .empty := by
      rw [← hFullSlot]; exact bucketSlotOwn_to_uninit (bucketSlotAddr ctrl i) (.full k v)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hSlotIToEmp X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    change _ ⊢ (X86.ptsToUninit (bucketSlotAddr ctrl newI) 16 ∗ _)
    sep_perm
  · have hRoundTrip16 : Val.encodeLE .w128 (Val.decodeLE .w128 (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v)) =
        AsmCore.leBytes64 k ++ AsmCore.leBytes64 v := by
      simp only [Val.decodeLE, Val.encodeLE]
      exact leBytes128_word128OfBytesLE (by simp [AsmCore.leBytes64])
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hRoundTrip16]
    change (X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) ∗ _) ⊢ _
    wp_erased_term
    -- Reconstruct `TableBucketsOwn ctrl ((slots.set i .empty).set newI (.full k v))`!
    have hSlotNewFull : X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k ++ AsmCore.leBytes64 v) =
        BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v) := rfl
    rw [hSlotNewFull]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (((∀ₛ (ei ej : Pure.BucketEntry),
          BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
          BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
          TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
        BucketSlotOwn (bucketSlotAddr ctrl i) .empty) ∗
       BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v)) ∗
      (X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrl2) ∗ F)) ?_
    refine X86.Entails.trans (X86.sepConj_mono
      (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ .empty) X86.Entails.rfl) X86.Entails.rfl)
      X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.sepConj_mono
      (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k v)) X86.Entails.rfl) X86.Entails.rfl)
      X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.sepConj_mono
      (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
    exact hCont41 ctrl2 ((slots.set i .empty).set newI (.full k v)) hInvMove

/-- Path A Block 35 (swap with deleted): swap 16B `slotI <-> slotNewI` -> Block 31. -/
private theorem rrInPlaceBlk35_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap k v k2 v2 : BitVec 64}
    {mbs1 : List (BitVec 8)} {slots : List Pure.BucketEntry} {kOld i newI : Nat}
    (hiLt : i < 2 ^ kOld) (hNewLt : newI < 2 ^ kOld) (hNewNeI : newI ≠ i)
    (hSLen : slots.length = 2 ^ kOld)
    (hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v)
    (hSlotNewVal : slots[newI]'(by omega) = Pure.BucketEntry.full k2 v2)
    (hCont31 : TableBucketsOwn ctrl ((slots.set i (.full k2 v2)).set newI (.full k v)) ∗
      X86.ptsTo ctrl .full mbs1 ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 31
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full mbs1 ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 35
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
         .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
         .int .w64 (bucketSlotAddr ctrl newI), .int .w64 Pure.FX_SEED,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl] := by
  -- Focus both `slotI` (`.full k v`) and `slotNewI` (`.full k2 v2`), swap their two 64-bit words in Block 35!
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono (tableBucketsOwn_focus2 ctrl slots (by omega) (by omega) (Ne.symm hNewNeI)) X86.Entails.rfl)) ?_
  rw [hSlotIVal, hSlotNewVal]
  have hSI : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
      X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
      X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v) := by
    dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
  have hSN : BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k2 v2) =
      X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k2) ∗
      X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v2) := by
    dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
  rw [hSI, hSN]
  prog_steps_block
  -- Reconstruct `TableBucketsOwn ctrl ((slots.set i (.full k2 v2)).set newI (.full k v))`!
  have hSI' : X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k2) ∗
      X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v2) =
      BucketSlotOwn (bucketSlotAddr ctrl i) (.full k2 v2) := by
    dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
  have hSN' : X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k) ∗
      X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v) =
      BucketSlotOwn (bucketSlotAddr ctrl newI) (.full k v) := by
    dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (((∀ₛ (ei ej : Pure.BucketEntry),
        BucketSlotOwn (bucketSlotAddr ctrl i) ei -∗
        BucketSlotOwn (bucketSlotAddr ctrl newI) ej -∗
        TableBucketsOwn ctrl ((slots.set i ei).set newI ej)) ∗
      (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k2) ∗
       X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v2))) ∗
     (X86.ptsTo (bucketSlotAddr ctrl newI) .full (AsmCore.leBytes64 k) ∗
      X86.ptsTo (bucketSlotAddr ctrl newI + 8#64) .full (AsmCore.leBytes64 v))) ∗
    (X86.ptsTo ctrl .full mbs1 ∗ F)) ?_
  rw [hSI', hSN']
  refine X86.Entails.trans (X86.sepConj_mono
    (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k2 v2)) X86.Entails.rfl) X86.Entails.rfl)
    X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.sepConj_mono
    (X86.sepConj_mono (X86.sepConj_mono (X86.sepForall_elim _ (.full k v)) X86.Entails.rfl) X86.Entails.rfl)
    X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.sepConj_mono
    (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
  exact hCont31

/-- Path A Block 34 (different group): load `ctrl[newI]`, write `h2Tag k` at `newI` & mirror,
    dispatch to Block 44 (move to empty) or Block 35 (swap with deleted). -/
private theorem rrInPlaceBlk34_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap k v : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {slots : List Pure.BucketEntry} {m : CliMap}
    {kOld i newI targetStep lane u' : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hiLt : i < 2 ^ kOld) (hNewLt : newI < 2 ^ kOld) (hNewNeI : newI ≠ i)
    (hu : unplacedCount16 ctrlBytes = u' + 1)
    (hInv : RehashInPlaceInv16 kOld i ctrlBytes slots m)
    (hDel : ctrlBytes[i]? = some Pure.TAG_DELETED)
    (hSlotI : slots[i]? = some (Pure.BucketEntry.full k v))
    (hNewSpec : (ctrlBytes[newI]'(hInv.2.2.2.1 ▸ hNewLt)).getLsbD 7 = true)
    (hProbeNew : 2 ^ kOld < 16 ∨
      (targetStep < 2 ^ kOld ∧ lane < 16 ∧
       (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI ∧
       ∀ s < targetStep, ∀ l < 16,
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
         rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED))
    (hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
      (ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj)).getLsbD 7 = true →
      ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj) = Pure.TAG_DELETED)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl])
    (ih : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      unplacedCount16 ctrlBytes' = u' →
      RehashInPlaceInv16 kOld i ctrlBytes' slots' m →
      ctrlBytes'[i]? = some Pure.TAG_DELETED →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 31
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 34
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
         .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
         .int .w64 (k * Pure.FX_SEED), .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
         .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl] := by
  have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
  have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
  have hSLen : slots.length = 2 ^ kOld := hInv.2.2.2.2.1
  have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
    rw [hCLen]; exact pow2_ge_four_cases hkOld2
  have hSlotCond := hInv.2.2.2.2.2.2.2.2.2.2
  have hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v := by
    rw [List.getElem?_eq_getElem (by omega : i < slots.length)] at hSlotI; exact Option.some.inj hSlotI
  let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
  have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
    simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
  have hH2Calc : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
    rw [BitVec.mul_comm]; exact x86_h2Tag_eq k
  let oldNewB : BitVec 8 := ctrlBytes[newI]'(by omega)
  let mOffNew := mirrorWriteOffset16 (2 ^ kOld) newI
  have hMOffNewLt : mOffNew < 2 ^ kOld + 16 := by
    dsimp only [mOffNew, mirrorWriteOffset16]
    have := Nat.mod_lt (newI + 2 ^ kOld - 16 % 2 ^ kOld) hPosB; omega
  -- Step Block 34: load `ctrl[newI]` (`oldNewB`), store `h2Tag k` at `newI` and `mOffNew`, branch on `oldNewB == 0xff`!
  prog_steps_block 3
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
    (base := ctrl) (idx := newI) (bs := mbs) ?_ ?_ ?_
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.as64, BitVec.add_comm _ ctrl]
  · simp only [MemW.bytes, hMbsLen]; omega
  have hSliceNew : (mbs.drop newI).take 1 = [oldNewB] := by
    rw [list_take_one_drop mbs (by omega)]
    congr 1
    have hM := mirrorCtrlBytes16_raw_getElem hbOld (by omega : newI < ctrlBytes.length) (by omega : 0 < 16)
    simp only [hCLen, Nat.add_zero] at hM
    rw [hM]; unfold rawGroupLaneByte16
    simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ newI ∧ newI < 16) by omega,
      ↓reduceIte, Nat.mod_eq_of_lt hNewLt, List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length),
      Option.getD_some]; rfl
  have hDecNew : Val.decodeLE .w8 ((mbs.drop newI).take 1) = .int .w8 oldNewB := by
    rw [hSliceNew]; rfl
  simp only [MemW.bytes]
  rw [hDecNew]
  repeat' wp_erased_pure
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs) (off := newI) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64, BitVec.add_comm _ ctrl]
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
      show (57#8 : BitVec 8).toNat = 57 from rfl,
      show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
      hH2Calc, Val.encodeLE, Val.asInt]
  · rw [hMbsLen]; omega
  repeat' wp_erased_pure
  have hPrevPosNew := prevGroupPos16_eq hkOld2 hkOld30 hNewLt
  refine wpOps_store_slice_u8_erased (A := x86V4Arch)
    (base := ctrl) (bs := mbs.set newI (Pure.h2Tag k)) (off := mOffNew) (b := Pure.h2Tag k) ?_ ?_ ?_ ?_
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, evalCorePureOp, Val.asInt, Val.as64]
    have hMOffBv : BitVec.ofNat 64 mOffNew = BitVec.ofNat 64 (groupBeforeOffset16 (2 ^ kOld) newI) + 16#64 := by
      dsimp only [mOffNew, mirrorWriteOffset16, groupBeforeOffset16]; rw [BitVec.ofNat_add]
    rw [hMOffBv, ← BitVec.add_assoc, ← hPrevPosNew]
  · simp only [envGet, 
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, evalCorePureOp, W.bits, Bool.false_eq_true, ↓reduceIte, evalBinOp,
      show (57#8 : BitVec 8).toNat = 57 from rfl,
      show (BitVec.ofNat 64 57).toNat % 64 = 57 from rfl,
      hH2Calc, Val.encodeLE, Val.asInt]
  · rw [List.length_set, hMbsLen]; omega
  let ctrl1 := ctrlBytes.set newI (Pure.h2Tag k)
  let mbs1 := mirrorCtrlBytes16 (2 ^ kOld) ctrl1
  have hMirN : (mbs.set newI (Pure.h2Tag k)).set mOffNew (Pure.h2Tag k) = mbs1 := by
    simpa [mbs, mbs1, ctrl1, mOffNew, hCLen] using
      mirrorCtrlBytes16_set_raw (b := Pure.h2Tag k) hbOld (by omega : newI < ctrlBytes.length)
  rw [hMirN]
  change (X86.ptsTo ctrl .full mbs1 ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
  prog_steps_block
  simp only [
    
    
    
    BitVec.add_comm _ ctrl, neg_shl4_add_sub16_eq_slotAddr]
  rcases hSpecOnly newI hNewLt hNewSpec with hNewEmp | hNewDel
  · -- `oldNewB = TAG_EMPTY` -> Block 44: write `TAG_EMPTY` at `i` & mirror, move 16B `slotI -> slotNewI`, -> Block 41!
    have hEqFF : (oldNewB == 0xff#8) = true := by change (ctrlBytes[newI]'(by omega) == Pure.TAG_EMPTY) = true; rw [hNewEmp]; rfl
    have hNewEmpOpt : ctrlBytes[newI]? = some Pure.TAG_EMPTY := by
      rw [List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length), hNewEmp]
    have hSlotNewEmp : slots[newI]'(by omega) = Pure.BucketEntry.empty := by
      have hEmp := (hSlotCond newI Pure.TAG_EMPTY hNewLt hNewEmpOpt).1 rfl
      rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hEmp; exact Option.some.inj hEmp
    simp only [hEqFF, ↓reduceIte]
    have hInvMove := (rehashInPlaceInv16_move_empty hInv hiLt hNewLt hDel hSlotI hNewEmpOpt hProbeNew).2.2
    exact rrInPlaceBlk44_ok hkOld2 hkOld30 hiLt hNewLt hNewNeI hCLen hSLen hSlotIVal hSlotNewEmp hInvMove hCont41
  · -- `oldNewB = TAG_DELETED` -> Block 35: swap 16B `slotI <-> slotNewI` -> Block 31 (`ih` with `u'`)!
    have hNeFF : (oldNewB == 0xff#8) = false := by
      change (ctrlBytes[newI]'(by omega) == Pure.TAG_EMPTY) = false; rw [hNewDel]; rfl
    have hNewDelOpt : ctrlBytes[newI]? = some Pure.TAG_DELETED := by
      rw [List.getElem?_eq_getElem (by omega : newI < ctrlBytes.length), hNewDel]
    have hSlotNewFull : ∃ k2 v2, slots[newI]? = some (Pure.BucketEntry.full k2 v2) :=
      ((hSlotCond newI Pure.TAG_DELETED hNewLt hNewDelOpt).2.1 rfl).2
    rcases hSlotNewFull with ⟨k2, v2, hSlotNew⟩
    have hSlotNewVal : slots[newI]'(by omega) = Pure.BucketEntry.full k2 v2 := by
      rw [List.getElem?_eq_getElem (by omega : newI < slots.length)] at hSlotNew; exact Option.some.inj hSlotNew
    simp only [hNeFF, Bool.false_eq_true, ↓reduceIte]
    rcases rehashInPlaceInv16_swap_deleted hInv hiLt hNewLt hNewNeI hDel hSlotI hNewDelOpt hSlotNew hProbeNew with
      ⟨hDropU, hInvSwap⟩
    have hDelStill : ctrl1[i]? = some Pure.TAG_DELETED := by
      dsimp only [ctrl1]; rw [List.getElem?_set_ne hNewNeI]; exact hDel
    exact rrInPlaceBlk35_ok hiLt hNewLt hNewNeI hSLen hSlotIVal hSlotNewVal
      (ih ctrl1 ((slots.set i (.full k2 v2)).set newI (.full k v)) (by dsimp only [ctrl1]; omega) hInvSwap hDelStill)

/-- Path A Block 33 (`is_in_same_group` test): dispatches to Block 40 or Block 34. -/
private theorem rrInPlaceBlk33_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap k v : BitVec 64}
    {ctrlBytes : List (BitVec 8)} {slots : List Pure.BucketEntry} {m : CliMap}
    {kOld i targetStep u' : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hiLt : i < 2 ^ kOld)
    (hu : unplacedCount16 ctrlBytes = u' + 1)
    (hInv : RehashInPlaceInv16 kOld i ctrlBytes slots m)
    (hDel : ctrlBytes[i]? = some Pure.TAG_DELETED)
    (hSlotI : slots[i]? = some (Pure.BucketEntry.full k v))
    (hTargetLt : targetStep < 2 ^ kOld)
    (hNoSpecBefore : ∀ s < targetStep, ∀ l < 16,
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
      rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED)
    (hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
      (ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj)).getLsbD 7 = true →
      ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hInv.2.2.2.1 ▸ hj) = Pure.TAG_DELETED)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl])
    (ih : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      unplacedCount16 ctrlBytes' = u' →
      RehashInPlaceInv16 kOld i ctrlBytes' slots' m →
      ctrlBytes'[i]? = some Pure.TAG_DELETED →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 31
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (newI lane : Nat) (hNewLt : newI < 2 ^ kOld),
      lane < 16 →
      (ctrlBytes[newI]'(hInv.2.2.2.1 ▸ hNewLt)).getLsbD 7 = true →
      (2 ^ kOld < 16 ∨ (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI) →
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 33
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 (k * Pure.FX_SEED), .int .w64 (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 newI), .int .w64 Pure.FX_SEED,
           .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)), .int .w64 fullCap, .int .w64 ctrl] := by
  have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
  intro newI lane hNewLt hLane16 hNewSpec hProbeDisj
  -- Step Block 33: test `(((newI - pos0) ^^^ (i - pos0)) &&& mask) < 16`!
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits]
  let sameExpr : BitVec 64 :=
    (((BitVec.ofNat 64 newI - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1))) ^^^
      (BitVec.ofNat 64 i - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)))) &&&
     BitVec.ofNat 64 (2 ^ kOld - 1))
  by_cases hSame : sameExpr.ult 16#64 = true
  · -- SAME GROUP -> Block 40: write `h2Tag k` at `i` and mirror `mOff(i)` -> Block 41!
    have hSameUnf := hSame
    dsimp only [sameExpr] at hSameUnf
    simp only [hSameUnf, ↓reduceIte]
    have hSameProp : 2 ^ kOld < 16 ∨
        (targetStep < 2 ^ kOld ∧ ∃ lI < 16,
          (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lI) % 2 ^ kOld = i ∧
          ∀ s < targetStep, ∀ l < 16,
            rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
            rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED) := by
      by_cases hSm : 2 ^ kOld < 16
      · exact Or.inl hSm
      · right
        have hk4 : 4 ≤ kOld := by
          by_cases h2 : kOld = 2
          · subst h2; omega
          · by_cases h3 : kOld = 3
            · subst h3; omega
            · omega
        rcases hProbeDisj with hSm' | hNewEq
        · exact False.elim (hSm hSm')
        · have hUltNat : sameExpr.toNat < 16 := BitVec.ult_iff_lt.mp hSame
          rw [show sameExpr = (((BitVec.ofNat 64 i - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1))) ^^^
                (BitVec.ofNat 64 newI - (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)))) &&&
                BitVec.ofNat 64 (2 ^ kOld - 1)) by dsimp only [sameExpr]; rw [BitVec.xor_comm]] at hUltNat
          rcases is_in_same_group16_of_masked hk4 hkOld30 hLane16 hiLt hNewEq.symm hUltNat with ⟨lI, hlI16, hlIEq⟩
          exact ⟨hTargetLt, lI, hlI16, hlIEq, hNoSpecBefore⟩
    have hInvSame : RehashInPlaceInv16 kOld (i + 1) (ctrlBytes.set i (Pure.h2Tag k)) slots m := by
      rcases hSameProp with hSm | ⟨hT, lI, hlI16, hlIEq, hNS⟩
      · exact (rehashInPlaceInv16_same_group (step := 0) (lane := 0) hInv hiLt hDel hSlotI (Or.inl hSm)).2
      · exact (rehashInPlaceInv16_same_group (step := targetStep) (lane := lI) hInv hiLt hDel hSlotI (Or.inr ⟨hT, hlI16, hlIEq, hNS⟩)).2
    exact rrInPlaceBlk40_ok hkOld2 hkOld30 hiLt hCLen hInvSame hCont41
  · -- DIFFERENT GROUP -> Block 34!
    have hSameF : sameExpr.ult 16#64 = false := by
      cases h : sameExpr.ult 16#64
      · rfl
      · exact False.elim (hSame h)
    have hSameFUnf := hSameF
    dsimp only [sameExpr] at hSameFUnf
    simp only [hSameFUnf, Bool.false_eq_true, ↓reduceIte]
    have hNewNeI : newI ≠ i := by
      intro hEq; subst hEq
      have h0 : sameExpr = 0#64 := by
        dsimp only [sameExpr]; rw [BitVec.xor_self, BitVec.zero_and]
      have hT : sameExpr.ult 16#64 = true := by rw [h0]; rfl
      exact hSame hT
    have hProbeNew : 2 ^ kOld < 16 ∨
        (targetStep < 2 ^ kOld ∧ lane < 16 ∧
         (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) targetStep + lane) % 2 ^ kOld = newI ∧
         ∀ s < targetStep, ∀ l < 16,
           rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_EMPTY ∧
           rawGroupLaneByte16 ctrlBytes (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) s) l ≠ Pure.TAG_DELETED) := by
      rcases hProbeDisj with hSm | hEq
      · exact Or.inl hSm
      · exact Or.inr ⟨hTargetLt, hLane16, hEq, hNoSpecBefore⟩
    exact rrInPlaceBlk34_ok hkOld2 hkOld30 hiLt hNewLt hNewNeI hu hInv hDel hSlotI hNewSpec hProbeNew hSpecOnly hCont41 ih

/-- Path A single-index relocation loop (Blocks `31 -> 36/37/38/32/39 -> 33 -> (40 | 34 -> (44 | 35 -> 31))`),
    terminating at Block 41 by induction on `unplacedCount16 ctrlBytes`. -/
private theorem rrInPlaceBlk31_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {ctrl mapPtr itemsV fullCap : BitVec 64}
    {m : CliMap} {kOld i : Nat}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hCtrlAlign0 : (ctrl &&& 15#64) = 0#64)
    (hiLt : i < 2 ^ kOld)
    (hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
      RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
      TableBucketsOwn ctrl slots' ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 itemsV,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl]) :
    ∀ (u : Nat) (ctrlBytes : List (BitVec 8)) (slots : List Pure.BucketEntry),
      unplacedCount16 ctrlBytes = u →
      RehashInPlaceInv16 kOld i ctrlBytes slots m →
      ctrlBytes[i]? = some Pure.TAG_DELETED →
      TableBucketsOwn ctrl slots ∗
      X86.ptsTo ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 31
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 (bucketSlotAddr ctrl i),
           .int .w64 mapPtr, .int .w64 itemsV, .int .w64 (ctrl - (BitVec.ofNat 64 i <<< 4)),
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 fullCap, .int .w64 ctrl] := by
  intro u
  induction u with
  | zero =>
    intro ctrlBytes slots hu _ hDel
    exfalso
    have hPos : 0 < unplacedCount16 ctrlBytes := by
      unfold unplacedCount16
      have hMem : Pure.TAG_DELETED ∈ ctrlBytes := List.mem_of_getElem? hDel
      have hAux : ∀ xs : List (BitVec 8), Pure.TAG_DELETED ∈ xs → 0 < xs.countP (· == Pure.TAG_DELETED) := by
        intro xs; induction xs with
        | nil => intro h; simp at h
        | cons a tl ih =>
          intro h; rcases List.mem_cons.mp h with rfl | htl
          · simp
          · simp only [List.countP_cons]; have := ih htl; split <;> omega
      exact hAux ctrlBytes hMem
    omega
  | succ u' ih =>
    intro ctrlBytes slots hu hInv hDel
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
    have hSLen : slots.length = 2 ^ kOld := hInv.2.2.2.2.1
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    have hSlotCond := hInv.2.2.2.2.2.2.2.2.2.2
    -- From `hDel` and `hSlotCond`, slot `i` holds `.full k v`!
    have hSpecOnly : ∀ j (hj : j < 2 ^ kOld),
        (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true →
        ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY ∨ ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED := by
      intro j hj hMsb
      by_cases hE : ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_EMPTY
      · exact Or.inl hE
      · by_cases hD : ctrlBytes[j]'(hCLen ▸ hj) = Pure.TAG_DELETED
        · exact Or.inr hD
        · exfalso
          have hC := (hSlotCond j (ctrlBytes[j]'(hCLen ▸ hj)) hj (List.getElem?_eq_getElem (hCLen ▸ hj))).2.2 hE hD
          rcases hC with ⟨kj, _, _, hH2, _⟩
          rw [hH2, h2Tag_msb_false] at hMsb; cases hMsb
    have hSlotIFull : ∃ k v, slots[i]? = some (Pure.BucketEntry.full k v) :=
      ((hSlotCond i Pure.TAG_DELETED hiLt hDel).2.1 rfl).2
    rcases hSlotIFull with ⟨k, v, hSlotI⟩
    have hSlotIVal : slots[i]'(by omega) = Pure.BucketEntry.full k v := by
      rw [List.getElem?_eq_getElem (by omega : i < slots.length)] at hSlotI; exact Option.some.inj hSlotI
    have hHasSpec0 : ∃ j, ∃ (hj : j < 2 ^ kOld), (ctrlBytes[j]'(hCLen ▸ hj)).getLsbD 7 = true := by
      refine ⟨i, hiLt, ?_⟩
      rw [List.getElem?_eq_getElem (hCLen ▸ hiLt)] at hDel
      rw [Option.some.inj hDel]; rfl
    rcases rehashInPlace_probe_exists hInv (Pure.fxHash k) with ⟨targetStep, hTargetLt, hNoSpecBefore, hHasTarget⟩
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let pos0 := probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0
    have hPos0Lt : pos0 < 2 ^ kOld := probeGroupPos16_lt (Pure.fxHash k) hPosB 0
    have hPos0Bv : (Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1)) = BitVec.ofNat 64 pos0 := by
      have hPos0Lt64 : pos0 < 2 ^ 64 :=
        Nat.lt_trans hPos0Lt (Nat.lt_of_le_of_lt hLe30 hPow64)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPos0Lt64]
      exact probeGroupPos16_zero (Pure.fxHash k) (k := kOld) (by omega)
    have hFxStateMul : k * Pure.FX_SEED = Pure.FX_SEED * k := BitVec.mul_comm _ _
    have hFxHashCalc : (((k * Pure.FX_SEED) >>> 32) ^^^ (k * Pure.FX_SEED)) = Pure.fxHash k := by
      rw [hFxStateMul]; exact x86_fxHash_eq k
    have hH2Calc : ((k * Pure.FX_SEED) >>> 57).truncate 8 = Pure.h2Tag k := by
      rw [hFxStateMul]; exact x86_h2Tag_eq k
    have hCont33 := rrInPlaceBlk33_ok hkOld2 hkOld30 hiLt hu hInv hDel hSlotI hTargetLt hNoSpecBefore hSpecOnly hCont41 ih
    -- Step Block 31: read `k` from `slotI`, compute `fxHash k`, `pos0`, load 16B at `ctrl + pos0`, `pmovmskb`!
    refine X86.Entails.trans (X86.sepConj_mono (tableBucketsOwn_focus_ro ctrl slots (idx := i) (hSLen ▸ hiLt)) X86.Entails.rfl) ?_
    have hSlotIRo : BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) =
        X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
        X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v) := by
      dsimp only [BucketSlotOwn]; rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]; simp [AsmCore.leBytes64]
    have hSlotIEq : slots[i]'(hSLen ▸ hiLt) = Pure.BucketEntry.full k v := hSlotIVal
    rw [hSlotIEq]
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono (by rw [hSlotIRo]; exact X86.Entails.rfl) X86.Entails.rfl) X86.Entails.rfl) ?_
    prog_steps_block
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗ _) ?_
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w64)
      (base := bucketSlotAddr ctrl i) (idx := 0) (bs := AsmCore.leBytes64 k)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, sub_shl4_sub16_eq_slotAddr, BitVec.add_zero])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    have hDropTake8 : ((AsmCore.leBytes64 k).drop 0).take 8 = AsmCore.leBytes64 k := by
      simp [AsmCore.leBytes64]
    have hDecK : Val.decodeLE .w64 (AsmCore.leBytes64 k) = .int .w64 k := by
      simp [Val.decodeLE]
    simp only [MemW.bytes, hDropTake8, hDecK]
    change (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗ _) ⊢ _
    -- Re-close `TableBucketsOwn ctrl slots` immediately!
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((BucketSlotOwn (bucketSlotAddr ctrl i) (.full k v) -∗ TableBucketsOwn ctrl slots) ∗
        (X86.ptsTo (bucketSlotAddr ctrl i) .full (AsmCore.leBytes64 k) ∗
         X86.ptsTo (bucketSlotAddr ctrl i + 8#64) .full (AsmCore.leBytes64 v))) ∗
      (X86.ptsTo ctrl .full mbs ∗ F)) ?_
    rw [← hSlotIRo]
    refine X86.Entails.trans (X86.sepConj_mono (X86.sepImp_mp _ _) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F)) ?_
    prog_steps_block 2
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w128)
      (base := ctrl) (idx := pos0) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64, 
            Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
            show (32#8 : BitVec 8).toNat = 32 from rfl,
            
            show (32#64 : BitVec 64).toNat % 64 = 32 from rfl,
            hFxHashCalc, hPos0Bv])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hDec31 : Val.decodeLE .w128 ((mbs.drop pos0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec31]
    suffices hGen31 : ∀ (pm31 : BitVec 64),
        pm31 = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0) 16 0#64 →
        X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F) ⊢ _ by
      exact hGen31 _ rfl
    intro pm31 hPm31Eq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop pos0).take 16) 0)]) (out := .int .w64 pm31)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPm31Eq.symm)) ?_
    have hSlice31Len : ((mbs.drop pos0).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, hMbsLen]; exact Nat.min_eq_left (by omega)
    have hPm31Lt : pm31.toNat < 2 ^ 16 := by rw [hPm31Eq]; exact pmovmskb_lt_65536 _
    clear hDec31 hDecK
    change (X86.ptsTo ctrl .full mbs ∗ (TableBucketsOwn ctrl slots ∗ F)) ⊢ _
    prog_steps_block
    simp only [
      BitVec.and_self,
      Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
      show (32#8 : BitVec 8).toNat = 32 from rfl,
      show (32#64 : BitVec 64).toNat % 64 = 32 from rfl,
      hFxHashCalc]
    by_cases hStep0 : targetStep = 0
    · subst hStep0
      rcases hHasTarget with ⟨lT, hlT16, hSpecT⟩
      have hPmBitT : pm31.getLsbD lT = true := by
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice31Len (i := lT) (by omega)
        rw [← hPm31Eq] at hG
        simp only [hlT16, ↓reduceDIte] at hG
        have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := pos0) (lane := lT) (by omega) hlT16
        simp only [hCLen] at hEl
        rw [hG, hEl]; exact hSpecT
      have hPmNe0 : pm31 ≠ 0#64 := fun h0 => by rw [h0, BitVec.getLsbD_zero] at hPmBitT; cases hPmBitT
      have hCondF : (pm31.truncate 32 == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h0; apply hPmNe0; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : pm31.toNat < 2 ^ 32)] at this
        exact this
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      have hEqPos : Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0) := hPos0Bv
      simpa only [← hEqPos] using
        rrInPlaceBlk32_to_33_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasSpec0
          hPm31Eq hPmNe0 hCont33
    · -- `0 < targetStep`: `pm31 = 0` -> Block 36 -> Block 37 (`rrInPlaceProbeLoop_ok`)!
      have hPmEq0 : pm31 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_zero]
        have hG := matchEmptyOrDeletedMask16_getLsbD hSlice31Len (i := j) hj
        rw [← hPm31Eq] at hG
        rw [hG]
        split
        · rename_i hj16
          have hEl := mirrorCtrlBytes16_raw_slice16_getElem hbOld (pos := pos0) (lane := j) (by omega) hj16
          simp only [hCLen] at hEl
          rw [hEl]
          have hNS : rawGroupLaneByte16 ctrlBytes pos0 j ≠ Pure.TAG_EMPTY ∧
              rawGroupLaneByte16 ctrlBytes pos0 j ≠ Pure.TAG_DELETED := hNoSpecBefore 0 (by omega) j hj16
          cases hb7 : (rawGroupLaneByte16 ctrlBytes pos0 j).getLsbD 7
          · rfl
          · exfalso
            unfold rawGroupLaneByte16 at hb7 hNS
            simp only [hCLen] at hb7 hNS
            split at hb7
            · rename_i hPad; simp only [hPad] at hNS; exact hNS.1 rfl
            · rename_i hNotPad
              simp only [hNotPad, ↓reduceIte] at hNS
              have hModLt : (pos0 + j) % 2 ^ kOld < 2 ^ kOld := Nat.mod_lt _ hPosB
              simp only [List.getElem?_eq_getElem (by omega : (pos0 + j) % 2 ^ kOld < ctrlBytes.length),
                Option.getD_some] at hb7 hNS
              rcases hSpecOnly ((pos0 + j) % 2 ^ kOld) hModLt hb7 with hE | hD
              · exact hNS.1 hE
              · exact hNS.2 hD
        · rfl
      have hCondT : (pm31.truncate 32 == 0#32) = true := by rw [hPmEq0]; rfl
      simp only [hCondT, ↓reduceIte]
      -- Block 36 -> Block 37
      prog_steps_block
      have hEqPos : Pure.fxHash k &&& BitVec.ofNat 64 (2 ^ kOld - 1) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash k) (2 ^ kOld) 0) := hPos0Bv
      have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 ((0 + 1) * 16) := rfl
      simpa only [← hEqPos, ← h16] using
        rrInPlaceProbeLoop_ok hkOld2 hkOld30 hCtrlAlign0 hCLen hTargetLt hNoSpecBefore hHasTarget hHasSpec0 hSpecOnly
          hCont33 targetStep 0 (by omega) (by omega)

/-- Path A outer bucket scan loop (Blocks `42 -> 41/43 -> 31..44 -> 41 -> 45 -> 46 -> 47`). -/
public theorem rrInPlaceBlk42_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {mapPtr : BitVec 64} {hOld : RawMapHdr}
    {oldEntries : List Pure.BucketEntry} {m : CliMap}
    {netBudget liveUsed kOld : Nat} {sc : Bool}
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0)
    (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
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
    ∀ (rem i : Nat) (ctrlBytes : List (BitVec 8)) (slots : List Pure.BucketEntry),
      i < 2 ^ kOld → 2 ^ kOld - i = rem →
      RehashInPlaceInv16 kOld i ctrlBytes slots m →
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      TableBucketsOwn hOld.ctrl slots ∗
      X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes) ∗
      M.Pool netBudget liveUsed 1 sc ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 42
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 hOld.items,
           .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
  intro Post PostB rem
  induction rem with
  | zero => intro i _ _ hi hrem; omega
  | succ rem' ih =>
    intro i ctrlBytes slots hiLt hrem hInv
    have hPosB : 0 < 2 ^ kOld := Nat.pow_pos (by omega)
    have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCLen : ctrlBytes.length = 2 ^ kOld := hInv.2.2.2.1
    have hbOld : ctrlBytes.length = 4 ∨ ctrlBytes.length = 8 ∨ 16 ≤ ctrlBytes.length := by
      rw [hCLen]; exact pow2_ge_four_cases hkOld2
    let mbs := mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes
    have hMbsLen : mbs.length = 2 ^ kOld + 16 := by
      simpa [mbs, hCLen] using mirrorCtrlBytes16_length rfl hbOld
    let F42 : X86.SepProp :=
      X86.ptsToUninit (ab 0) 24 ∗
      rawMapHdrOwn mapPtr .full hOld ∗
      M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
      M.Pool netBudget liveUsed 1 sc
    -- Build Block 41 continuation: if `i == 2^kOld - 1` -> Block 45, else `i + 1` -> `ih`!
    have hCont41 : ∀ (ctrlBytes' : List (BitVec 8)) (slots' : List Pure.BucketEntry),
        RehashInPlaceInv16 kOld (i + 1) ctrlBytes' slots' m →
        TableBucketsOwn hOld.ctrl slots' ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗ F42 ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 41
            [.int .w64 (BitVec.ofNat 64 i), .int .w64 0#64, .int .w64 mapPtr, .int .w64 hOld.items,
             .int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
             .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ kOld))), .int .w64 hOld.ctrl] := by
      intro ctrlBytes' slots' hInv'
      prog_steps_block
      by_cases hLast : i + 1 = 2 ^ kOld
      · have hEqMask : (BitVec.ofNat 64 i == BitVec.ofNat 64 (2 ^ kOld - 1)) = true := by
          have : i = 2 ^ kOld - 1 := by omega
          subst this; exact beq_self_eq_true _
        simp only [hEqMask, ↓reduceIte]
        rw [hLast] at hInv'
        refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl slots' ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        exact rrInPlaceBlk45_ok hMapNe hMapAlign hMapBound hkOld2 hkOld30 hOldLen hNotResize hNextEq
          hItemsEq hItemsLtCap hMaskEq hBaseNe hBaseAlign hCtrlNat hBaseVa hBase64 hInv'
      · have hNeMask : (BitVec.ofNat 64 i == BitVec.ofNat 64 (2 ^ kOld - 1)) = false := by
          rw [beq_eq_false_iff_ne]; intro hEq
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64)] at this
          omega
        have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
        simp only [hNeMask, Bool.false_eq_true, ↓reduceIte, hAdd1]
        refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
          X86.ptsToUninit (ab 0) 24 ∗
          rawMapHdrOwn mapPtr .full hOld ∗
          M.Block (hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)) (tableAllocBytes16 (2 ^ kOld)) ∗
          TableBucketsOwn hOld.ctrl slots' ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) ctrlBytes') ∗
          M.Pool netBudget liveUsed 1 sc) ?_
        exact ih (i + 1) ctrlBytes' slots' (by omega) (by omega) hInv'
    -- Step Block 42: load `ctrlBytes[i]`, check `!(BitVec.ssubOverflow 0#8 ctrlBytes[i])`!
    refine X86.Entails.trans (by dsimp only [F42]; sep_perm : _ ⊢
      X86.ptsTo hOld.ctrl .full mbs ∗ (TableBucketsOwn hOld.ctrl slots ∗ F42)) ?_
    prog_steps_block 3
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch) (w := .w8)
      (base := hOld.ctrl) (idx := i) (bs := mbs)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, Val.as64])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSliceI : (mbs.drop i).take 1 = [ctrlBytes[i]'(by omega)] := by
      rw [list_take_one_drop mbs (by omega)]
      congr 1
      have hM := mirrorCtrlBytes16_raw_getElem hbOld (by omega : i < ctrlBytes.length) (by omega : 0 < 16)
      simp only [hCLen, Nat.add_zero] at hM
      rw [hM]; unfold rawGroupLaneByte16
      simp only [hCLen, Nat.add_zero, show ¬(2 ^ kOld < 16 ∧ 2 ^ kOld ≤ i ∧ i < 16) by omega,
        ↓reduceIte, Nat.mod_eq_of_lt hiLt, List.getElem?_eq_getElem (by omega : i < ctrlBytes.length),
        Option.getD_some]
    have hDecI : Val.decodeLE .w8 ((mbs.drop i).take 1) = .int .w8 (ctrlBytes[i]'(by omega)) := by
      rw [hSliceI]; rfl
    simp only [MemW.bytes]
    rw [hDecI]
    change (X86.ptsTo hOld.ctrl .full mbs ∗ (TableBucketsOwn hOld.ctrl slots ∗ F42)) ⊢ _
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, W.bits,
      show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl,
      evalOvfPred, ssubOverflow_zero_eight]
    by_cases hIsDel : ctrlBytes[i]'(by omega) = Pure.TAG_DELETED
    · -- `ctrlBytes[i] = TAG_DELETED` -> Block 43 -> Block 31 (`rrInPlaceBlk31_ok`)!
      simp only [hIsDel, beq_self_eq_true, ↓reduceIte]
      have hDelOpt : ctrlBytes[i]? = some Pure.TAG_DELETED := by
        rw [List.getElem?_eq_getElem (by omega : i < ctrlBytes.length), hIsDel]
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
        W.bits,
        
        BitVec.add_comm _ hOld.ctrl, not_shl4_eq_slotAddr]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        TableBucketsOwn hOld.ctrl slots ∗ X86.ptsTo hOld.ctrl .full mbs ∗ F42) ?_
      exact rrInPlaceBlk31_ok hkOld2 hkOld30 hCtrlAlign0 hiLt hCont41 (unplacedCount16 ctrlBytes)
        ctrlBytes slots rfl hInv hDelOpt
    · -- `ctrlBytes[i] ≠ TAG_DELETED` -> Block 41 directly (`rehashInPlaceInv16_skip`)!
      have hBeqF : (ctrlBytes[i]'(by omega) == Pure.TAG_DELETED) = false := by
        rw [beq_eq_false_iff_ne]; exact hIsDel
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
      have hNotDelOpt : ctrlBytes[i]? ≠ some Pure.TAG_DELETED := by
        rw [List.getElem?_eq_getElem (by omega : i < ctrlBytes.length)]
        intro h; exact hIsDel (Option.some.inj h)
      have hInvSkip := rehashInPlaceInv16_skip hInv hiLt hNotDelOpt
      refine X86.Entails.trans (by sep_perm : _ ⊢
        TableBucketsOwn hOld.ctrl slots ∗ X86.ptsTo hOld.ctrl .full mbs ∗ F42) ?_
      exact hCont41 ctrlBytes slots hInvSkip


end CaseStudies.Hashbrown.X86
