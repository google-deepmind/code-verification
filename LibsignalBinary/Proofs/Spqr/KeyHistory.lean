/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `KeyHistory`, Drop Glues, `VecDeque::grow`, & `next_key_internal` (`KeyHistory`)

Aggregates the `KeyHistory` drop glues (`KeyHistoryDrop`, `KeyHistoryDropPb`,
`KeyHistoryDropChain`) and `VecDeque<ChainEpoch>::grow` (`KeyHistoryGrow`), and proves the
`0-sorry` `AbiCallOk` contract `next_key_internal_atom_ok` for
`ChainEpochDirection::next_key_internal` connected to
`CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistory

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup ptsTo_append
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochDirection spqrHkdfWith chainNextInfo
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  nextKeyInternalAtom hkdfToSliceAtom sliceConcatAtom
  chainNextInfoAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx
  roDataAtomLoaded_ptsTo_bounds
  chainNextInfoAtom_bytes cst32Off0Atom_bytes
  spqrHkdfWith_length length_toBEBytes leBytes32_rev32_64_eq_toBEBytes4
  hkdfToSliceCallSpec sliceConcat2CallSpec
  addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_split_ptsTo reaches_join_ptsTo
)

/-! ## 1. Reusable `.rodata` Extraction & SIMD/HKDF Split Helpers -/

/-- Duplicate persistent context `C` (given `hro : C ⊢ RODataAtomLoaded atom pl`) to add persistent
`ptsTo` bytes into `(C ∗ ptsTo ...)` and expose the 48-bit address bound for `atom`. -/
theorem reaches_with_rodata {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} [SepPersistent C] {pl : LinkPlacement}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : C ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc
        ((C ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ R) post)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    Reaches onExit pc (C ∗ R) post := by
  have hdup : (C ∗ R) ⊢ ((C ∗ RODataAtomLoaded atom pl) ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup C))) ?_
    exact sepConj_mono_left R (sepConj_mono_right C hro)
  refine Reaches.mono_pre hdup ?_
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre (sepConj_mono_left R (sepConj_mono_right C hb)) ?_
  let φ := (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
    (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48
  refine Reaches.mono_pre (by sep_perm :
    ((C ∗ (⌜φ⌝ ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) ∗ R) ⊢
      ⌜φ⌝ ∗ ((C ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ R)) ?_
  apply Reaches.pure_left
  rintro ⟨_, hbnd⟩
  exact hk hbnd

theorem add_one_32_beq_zero_false {ctr : BitVec 32} (hctr : ctr ≠ 0xffffffff#32) :
    (ctr + 1#32 == 0#32) = false := by
  rw [Bool.eq_false_iff]
  intro heq
  rw [beq_iff_eq] at heq
  apply hctr
  apply BitVec.eq_of_toNat_eq
  have ht := congrArg BitVec.toNat heq
  have hlt := ctr.isLt
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hmax : (0xffffffff#32 : BitVec 32).toNat = 4294967295 := rfl
  rw [BitVec.toNat_add, h1, h0] at ht
  rw [hmax]
  omega

theorem ptsTo_slices2_to_u64x4 (p p0 n0 p1 n1 : BitVec 64) :
    ptsTo p .full (leBytes64 p0 ++ leBytes64 n0 ++ leBytes64 p1 ++ leBytes64 n1) =
      (ptsToU64 p .full p0 ∗ ptsToU64 (p + 8#64) .full n0 ∗
        ptsToU64 (p + 16#64) .full p1 ∗ ptsToU64 (p + 24#64) .full n1) := by
  rw [List.append_assoc, List.append_assoc,
    ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 p0).length = 8#64 from rfl,
    ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 n0).length = 8#64 from rfl,
    show p + 8#64 + 8#64 = p + 16#64 from addr_add_nat_add p 8 8,
    ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 p1).length = 8#64 from rfl,
    show p + 16#64 + 8#64 = p + 24#64 from addr_add_nat_add p 16 8]
  rfl

theorem split_bytes64_as_u128x4 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    bs =
      (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∧
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs.take 32 ∧
    leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) =
      (bs.drop 32).take 32 := by
  have h01 : leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) =
      bs.take 32 := by
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, ← List.take_add]
  have h23 : leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) =
      (bs.drop 32).take 32 := by
    have h48 : (bs.drop 48).take 16 = ((bs.drop 32).drop 16).take 16 := by
      rw [List.drop_drop]
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      h48, ← List.take_add]
  refine ⟨?_, h01, h23⟩
  rw [h01, h23]
  have hd : (bs.drop 32).take 32 = bs.drop 32 :=
    List.take_of_length_le (by simp [hlen])
  rw [hd, List.take_append_drop]

/-! ## 2. `ChainEpochDirection::next_key_internal` (`nextKeyInternalAtom`) -/

/-- Pure bridge connecting `nextKeyInternal`'s HKDF output to
`ChainEpochDirection.nextKeyInternal (spqrHkdfWith F)`. -/
theorem nextKeyInternal_eq_ok (F : ShaState → List (BitVec 8) → ShaState)
    {next : List (BitVec 8)} {ctr : BitVec 32}
    (hlen : next.length = 32) (hctr : ctr ≠ 0xffffffff#32) :
    let ctr' := ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
      (toBEBytes 4 ctr' ++ chainNextInfo) 64
    ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
      .ok (genr8r.take 32, ctr', (ctr', (genr8r.drop 32).take 32)) := by
  unfold ChainEpochDirection.nextKeyInternal
  have h1 : (next.length != 32) = false := by simp [hlen]
  have h2 : (ctr == 0xffffffff#32) = false := beq_false_of_ne hctr
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- `AbiSpec` for `ChainEpochDirection::next_key_internal(outPair @ x0, next @ x1..x2, ctr @ x3)`. -/
@[expose] def nextKeyInternalSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + concatStackNeed + hkdfStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPairPtr ∧ rb.x1 = nextBufPtr ∧ rb.x2 = 32#64 ∧ rb.x3 = ctrPtr ∧
      next.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
      outPairPtr.toNat + 36 ≤ 2 ^ 64 ∧
      nextBufPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctrPtr.toNat + 4 ≤ 2 ^ 64 ∧
      mallocPhysCost 35 ≤ physAvail ∧ mallocSlotsCost 35 ≤ slotsAvail⌝ ∗
    ptsToUninit outPairPtr 36 ∗
    ptsTo nextBufPtr .full next ∗
    ptsToU32 ctrPtr .full ctr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let ctr' := ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
      (toBEBytes 4 ctr' ++ chainNextInfo) 64
    let next' := genr8r.take 32
    let outKey := (genr8r.drop 32).take 32
    ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
        .ok (next', ctr', (ctr', outKey)) ∧
      next'.length = 32 ∧ outKey.length = 32⌝ ∗
    ptsTo nextBufPtr .full next' ∗
    ptsToU32 ctrPtr .full ctr' ∗
    ptsToU32 outPairPtr .full ctr' ∗
    ptsTo (outPairPtr + 4#64) .full outKey ∗
    heap (physAvail - mallocPhysCost 35) (slotsAvail - mallocSlotsCost 35)

theorem nextKeyInternalSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) :
    (nextKeyInternalSpec F heap outPairPtr nextBufPtr ctrPtr next ctr
      physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem nextKeyInternalSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) :
    (nextKeyInternalSpec F heap outPairPtr nextBufPtr ctrPtr next ctr
      physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric 2-slice `concat` contract charging fixed `(costP, costS)` against `heap`. -/
@[expose] def sliceConcat2BudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (costP costS : Nat)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outVecPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      outVecPtr ≠ 0#64 ∧ outVecPtr.toNat % 8 = 0 ∧ outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      slicesPtr ≠ 0#64 ∧ slicesPtr.toNat % 8 = 0 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + bs0.length ≤ 2 ^ 64 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧
      costP ≤ pa ∧ costS ≤ sa⌝ ∗
    ptsToUninit outVecPtr 24 ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗ ptsTo p1 dq1 bs1 ∗
    heap pa sa
  post := fun _ _ =>
    SpqrByteVecOwn block outVecPtr .full (bs0 ++ bs1) ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗ ptsTo p1 dq1 bs1 ∗
    heap (pa - costP) (sa - costS)

theorem sliceConcat2BudgetSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (costP costS : Nat)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (pa sa stackNeed : Nat) :
    (sliceConcat2BudgetSpec heap block costP costS dq0 dq1 outVecPtr slicesPtr p0 p1
      bs0 bs1 pa sa stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sliceConcat2BudgetSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (costP costS : Nat)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (pa sa stackNeed : Nat) :
    (sliceConcat2BudgetSpec heap block costP costS dq0 dq1 outVecPtr slicesPtr p0 p1
      bs0 bs1 pa sa stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric `AbiSpec` for `ChainEpochDirection::next_key_internal` (`rfl`-equal to both
`nextKeyInternalSpec` and `PoolAlloc2a.nextKeyInternalPoolSpec`). -/
@[expose] def nextKeyInternalUnifiedSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (costP costS : Nat)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + concatStackNeed + hkdfStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPairPtr ∧ rb.x1 = nextBufPtr ∧ rb.x2 = 32#64 ∧ rb.x3 = ctrPtr ∧
      next.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
      outPairPtr.toNat + 36 ≤ 2 ^ 64 ∧
      nextBufPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctrPtr.toNat + 4 ≤ 2 ^ 64 ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPairPtr 36 ∗
    ptsTo nextBufPtr .full next ∗
    ptsToU32 ctrPtr .full ctr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let ctr' := ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
      (toBEBytes 4 ctr' ++ chainNextInfo) 64
    let next' := genr8r.take 32
    let outKey := (genr8r.drop 32).take 32
    ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
        .ok (next', ctr', (ctr', outKey)) ∧
      next'.length = 32 ∧ outKey.length = 32⌝ ∗
    ptsTo nextBufPtr .full next' ∗
    ptsToU32 ctrPtr .full ctr' ∗
    ptsToU32 outPairPtr .full ctr' ∗
    ptsTo (outPairPtr + 4#64) .full outKey ∗
    heap (physAvail - costP) (slotsAvail - costS)

theorem nextKeyInternalUnifiedSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (costP costS : Nat) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) :
    (nextKeyInternalUnifiedSpec F heap costP costS outPairPtr nextBufPtr ctrPtr next ctr
      physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem nextKeyInternalUnifiedSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (costP costS : Nat) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat) :
    (nextKeyInternalUnifiedSpec F heap costP costS outPairPtr nextBufPtr ctrPtr next ctr
      physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section NextKeyInternalProof
attribute [local irreducible] spqrHkdfWith
attribute [local simp]
  sliceConcat2BudgetSpec_frameX16 sliceConcat2BudgetSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-- Unified `AbiCallOk` contract for `ChainEpochDirection::next_key_internal` (`nextKeyInternalAtom`),
parameterized over an arbitrary heap predicate, block predicate, and `(costP, costS)` for the
35-byte `info` concatenation buffer. -/
theorem next_key_internal_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (costP costS : Nat)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ (outVecPtr slicesPtr p0 : BitVec 64),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2BudgetSpec heap block costP costS .full .discarded
          outVecPtr slicesPtr p0 (pl.atomAddr chainNextInfoAtom.id)
          (toBEBytes 4 (ctr + 1#32)) chainNextInfo physAvail slotsAvail concatStackNeed))
    (hhkdf : ∀ (infoPtr outPtr : BitVec 64),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (heap (physAvail - costP) (slotsAvail - costS))
          .discarded .full .full (pl.atomAddr cst32Off0Atom.id) nextBufPtr infoPtr outPtr
          (List.replicate 32 0#8) next (toBEBytes 4 (ctr + 1#32) ++ chainNextInfo) 64 hkdfStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req (physAvail - costP) (slotsAvail - costS)
          freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
      (nextKeyInternalUnifiedSpec F heap costP costS outPairPtr nextBufPtr ctrPtr next ctr
        physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded nextKeyInternalAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_info : ctx ⊢ RODataAtomLoaded chainNextInfoAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_cc := hpl.ven_nki_concat
  have hven_hk := hpl.ven_nki_hkdf
  have hven_da := hpl.ven_nki_dealloc
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [nextKeyInternalUnifiedSpec]
  sym_open_inv as
    ⟨hx0, hx1, hx2, hx3, hnext_len, hctr_ne, hout_bnd, hnext_bnd, hctr_bnd, hphys, hslots⟩
  subst hx0 hx1 hx3
  have hrb0 : rb0 = { rb0 with x2 := 32#64 } := by cases rb0; subst hx2; rfl
  conv in Carbon.regsOwn _ => rw [hrb0]
  refine reaches_with_rodata chainNextInfoAtom hro_info fun hinfo_bnd => ?_
  refine reaches_with_rodata cst32Off0Atom
    (Entails.trans (Carbon.sepConj_elim_left _ _) hro_cst32) fun hcst32_bnd => ?_
  rw [chainNextInfoAtom_bytes, cst32Off0Atom_bytes]
  have hcode' :
      ((ctx ∗ ptsTo (pl.atomAddr chainNextInfoAtom.id) .discarded chainNextInfo) ∗
        ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8)) ⊢
        CodeAtomLoaded nextKeyInternalAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) hcode)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr chainNextInfoAtom.id) .discarded chainNextInfo ∗
        ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8)) ⊢
        CodeAtomLoaded nextKeyInternalAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcmn_false : (ctr + BitVec.truncate 32 1#64 == 0#32) = false :=
    add_one_32_beq_zero_false hctr_ne
  sym_stack_alloc 176
  let spF := rb0.sp - 176#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 176 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 176 ≤ rb0.sp.toNat; omega)]
    rfl
  sym_steps to 0x6c
  refine reaches_forget_ptsTo spF 8 (by dsimp only [spF]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit spF 8 80 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]
  sym_steps to 0x78
  have hsp0_lt := rb0.sp.isLt
  have hadj_x1 : rb0.sp - 176#64 + 128#64 - 40#64 = rb0.sp - 176#64 + 88#64 := by bv_omega
  have hadj_p0 : rb0.sp - 176#64 + 128#64 - 4#64 = rb0.sp - 176#64 + 124#64 := by bv_omega
  have hadj_64 : rb0.sp - 176#64 + 32#64 + 32#64 = rb0.sp - 176#64 + 64#64 := by bv_omega
  have hadj_120 : rb0.sp - 176#64 + 8#64 + 96#64 + 16#64 = rb0.sp - 176#64 + 120#64 := by bv_omega
  have hadj_104 : rb0.sp - 176#64 + 8#64 + 96#64 = rb0.sp - 176#64 + 104#64 := by bv_omega
  have hadj_124 : BitVec.ofNat 64 (128 + 18446744073709551612) = 124#64 := rfl
  have hadj_c4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := rfl
  have hadj_c31 : BitVec.zeroExtend 64 (BitVec.truncate 32 31#64) = 31#64 := rfl
  have hadj_c2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl
  rw [hadj_x1, hadj_p0, hadj_64, hadj_120, hadj_104, hadj_124, hadj_c4, hadj_c31, hadj_c2]
  have hbe_eq :
      leBytes32 ((rev32_64 ((ctr + BitVec.truncate 32 1#64).zeroExtend 64)).truncate 32) =
        toBEBytes 4 (ctr + 1#32) := by
    have hc1 : ctr + BitVec.truncate 32 1#64 = ctr + 1#32 := rfl
    rw [hc1]
    have htr : ((ctr + 1#32).zeroExtend 64).truncate 32 = ctr + 1#32 := by simp
    simpa [htr] using leBytes32_rev32_64_eq_toBEBytes4 ((ctr + 1#32).zeroExtend 64)
  have hinfo_len : chainNextInfo.length = 31 := by decide
  have hctr_be_len : (toBEBytes 4 (ctr + 1#32)).length = 4 := length_toBEBytes 4 _
  have hsalt_len : (List.replicate 32 0#8).length = 32 := rfl
  have hcNext_sz : chainNextInfoAtom.size = 31 := rfl
  have hcst32_sz : cst32Off0Atom.size = 32 := rfl
  have hsp88_toNat : (spF + 88#64).toNat = spF.toNat + 88 := by
    rw [BitVec.toNat_add, show (88#64 : BitVec 64).toNat = 88 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hsp88_bnd : (spF + 88#64).toNat + 32 ≤ 2 ^ 64 := by rw [hsp88_toNat]; omega
  have hsp88_nz : spF + 88#64 ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hsp88_toNat] at this; change spF.toNat + 88 = 0 at this; omega
  have hsp88_al : (spF + 88#64).toNat % 8 = 0 := by rw [hsp88_toNat]; omega
  have hsp64_toNat : (spF + 64#64).toNat = spF.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hsp64_bnd : (spF + 64#64).toNat + 24 ≤ 2 ^ 64 := by rw [hsp64_toNat]; omega
  have hsp64_nz : spF + 64#64 ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hsp64_toNat] at this; change spF.toNat + 64 = 0 at this; omega
  have hsp64_al : (spF + 64#64).toNat % 8 = 0 := by rw [hsp64_toNat]; omega
  have hsp124_bnd : (spF + 124#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (124#64 : BitVec 64).toNat = 124 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hspF_bnd64 : spF.toNat + 64 ≤ 2 ^ 64 := by omega
  have hslices_perm :
      (ptsTo (rb0.sp - 176#64 + 88#64) .full
          (leBytes64 (rb0.sp - 176#64 + 124#64) ++ leBytes64 4#64) ∗
        ptsTo (rb0.sp - 176#64 + 104#64) .full
          (leBytes64 (pl.atomAddr chainNextInfoAtom.id) ++ leBytes64 31#64)) =
      (ptsToU64 (rb0.sp - 176#64 + 88#64) .full (rb0.sp - 176#64 + 124#64) ∗
        ptsToU64 (rb0.sp - 176#64 + 96#64) .full
          (BitVec.ofNat 64 (toBEBytes 4 (ctr + 1#32)).length) ∗
        ptsToU64 (rb0.sp - 176#64 + 104#64) .full (pl.atomAddr chainNextInfoAtom.id) ∗
        ptsToU64 (rb0.sp - 176#64 + 112#64) .full
          (BitVec.ofNat 64 chainNextInfo.length)) := by
    have h1 :
        (ptsTo (rb0.sp - 176#64 + 88#64) .full
            (leBytes64 (rb0.sp - 176#64 + 124#64) ++ leBytes64 4#64) ∗
          ptsTo (rb0.sp - 176#64 + 104#64) .full
            (leBytes64 (pl.atomAddr chainNextInfoAtom.id) ++ leBytes64 31#64)) =
        ptsTo (rb0.sp - 176#64 + 88#64) .full
          (leBytes64 (rb0.sp - 176#64 + 124#64) ++ leBytes64 4#64 ++
            leBytes64 (pl.atomAddr chainNextInfoAtom.id) ++ leBytes64 31#64) := by
      rw [show rb0.sp - 176#64 + 104#64 = rb0.sp - 176#64 + 88#64 + BitVec.ofNat 64
            (leBytes64 (rb0.sp - 176#64 + 124#64) ++ leBytes64 4#64).length from
          (addr_add_nat_add (rb0.sp - 176#64) 88 16).symm,
        ← ptsTo_append (by simp), ← List.append_assoc]
    rw [h1, ptsTo_slices2_to_u64x4, hctr_be_len, hinfo_len,
      show rb0.sp - 176#64 + 88#64 + 8#64 = rb0.sp - 176#64 + 96#64 by bv_omega,
      show rb0.sp - 176#64 + 88#64 + 16#64 = rb0.sp - 176#64 + 104#64 by bv_omega,
      show rb0.sp - 176#64 + 88#64 + 24#64 = rb0.sp - 176#64 + 112#64 by bv_omega]
  have hdo_slices : ∀ {C P R : SepProp} {r : Carbon.MachineRegs}
        {pc : BitVec 64} {post : BitVec 64 → SepProp},
      (P ⊢ (ptsTo (rb0.sp - 176#64 + 88#64) .full
          (leBytes64 (rb0.sp - 176#64 + 124#64) ++ leBytes64 4#64) ∗
        ptsTo (rb0.sp - 176#64 + 104#64) .full
          (leBytes64 (pl.atomAddr chainNextInfoAtom.id) ++ leBytes64 31#64)) ∗ R) →
      Reaches onExit pc
        (C ∗ Carbon.regsOwn r ∗
          (ptsToU64 (rb0.sp - 176#64 + 88#64) .full (rb0.sp - 176#64 + 124#64) ∗
            ptsToU64 (rb0.sp - 176#64 + 96#64) .full
              (BitVec.ofNat 64 (toBEBytes 4 (ctr + 1#32)).length) ∗
            ptsToU64 (rb0.sp - 176#64 + 104#64) .full (pl.atomAddr chainNextInfoAtom.id) ∗
            ptsToU64 (rb0.sp - 176#64 + 112#64) .full
              (BitVec.ofNat 64 chainNextInfo.length)) ∗ R) post →
      Reaches onExit pc (C ∗ Carbon.regsOwn r ∗ P) post := fun hp hk =>
    LibsignalBinary.Proofs.Spqr.Defs.reaches_perm_from_2nd hk
      (Entails.trans hp (by rw [hslices_perm]; exact Entails.rfl))
  refine hdo_slices (by sep_frame; exact Entails.rfl) ?_
  conv in ptsTo (rb0.sp - 176#64 + 124#64) _ _ => rw [hbe_eq]
  have hcall_cc := hconcat (spF + 64#64) (spF + 88#64) (spF + 124#64)
  dsimp only [spF] at hcall_cc hsp64_bnd hsp64_nz hsp64_al hsp88_bnd hsp88_nz hsp88_al hsp124_bnd ⊢
  sym_call hcall_cc
  let info := toBEBytes 4 (ctr + 1#32) ++ chainNextInfo
  have hinfo_tot : info.length = 35 := by simp [info, hctr_be_len, hinfo_len]
  sym_open_inv [SpqrByteVecOwn] as
    ⟨cap, bufPtr, hvec_hdr_bnd, hlen_le_cap, hcap_lt63, hbuf_ne, hbuf_bnd⟩
  have hinfo_le_cap : info.length ≤ cap := hlen_le_cap
  have hcap_ne0 : cap ≠ 0 := by omega
  simp only [hcap_ne0, ite_false, ite_true]
  refine reaches_forget_ptsTo spF 32 (by dsimp only [spF]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 32#64) 32 (by dsimp only [spF]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit spF 32 32 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]
  sym_steps to 0xa0
  sym_bind_regs rbA0
  have hrbA0 : rbA0 = { rbA0 with
      x3 := BitVec.ofNat 64 next.length } := by
    rw [hnext_len]; rfl
  conv in Carbon.regsOwn _ =>
    rw [hrbA0]
    dsimp only [rbA0]
  have hspF_toNat' : (rb0.sp - 176#64).toNat = rb0.sp.toNat - 176 := hspF_toNat
  have hcall_hk := hhkdf bufPtr spF
  dsimp only [spF] at hcall_hk ⊢
  sym_call hcall_hk
  sym_steps to 0xa8
  sym_branch hcbz_ic
  · exfalso
    exact hcap_ne0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_ic)
  · refine reaches_forget_ptsTo bufPtr info.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit bufPtr info.length (cap - info.length)
      (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [show info.length + (cap - info.length) = cap by omega]
    sym_steps to 0xb4
    sym_call (hdealloc bufPtr cap)
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next info 64
    have hgen_len : genr8r.length = 64 := spqrHkdfWith_length F _ _ _ 64
    obtain ⟨hgen_split, hgen_01, hgen_23⟩ := split_bytes64_as_u128x4 hgen_len
    conv in ptsTo (rb0.sp - 176#64) _ _ =>
      change ptsTo (rb0.sp - 176#64) .full genr8r
      rw [hgen_split]
    refine reaches_split_ptsTo spF
      (leBytes128 (word128OfBytesLE genr8r 0) ++ leBytes128 (word128OfBytesLE genr8r 16))
      (leBytes128 (word128OfBytesLE genr8r 32) ++ leBytes128 (word128OfBytesLE genr8r 48))
      (by simp) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    rw [show BitVec.ofNat 64
        (leBytes128 (word128OfBytesLE genr8r 0) ++ leBytes128 (word128OfBytesLE genr8r 16)).length =
        32#64 by simp]
    refine reaches_forget_ptsTo rb0.x1 32 (by sep_frame; exact Entails.rfl) hnext_len ?_
    dsimp only [spF]
    sym_steps to 0xd0
    refine reaches_forget_ptsTo spF 32 (by dsimp only [spF]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 32#64) 32 (by dsimp only [spF]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine KeyHistoryDrop.reaches_forget_vecHdr24 (spF + 64#64) _ _ _
      (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine KeyHistoryDrop.reaches_forget_vecHdr24 (spF + 88#64) _ _ _
      (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 88#64 + 24#64) 8
      (by dsimp only [spF]; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit (spF + 88#64) 24 8 (by omega)
      (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 124#64) 4 (by dsimp only [spF]; sep_frame; exact Entails.rfl) hctr_be_len ?_
    refine reaches_merge_uninit spF 32 32 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 64 24 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 88 32 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 120 4 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 124 4 (by omega) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
    dsimp only [spF]
    sym_steps to 0xe0
    sym_stack_free
    refine reaches_join_ptsTo (rb0.x0 + 4#64)
      (leBytes128 (word128OfBytesLE genr8r 32))
      (leBytes128 (word128OfBytesLE genr8r 48))
      (by simp)
      (by
        rw [show (leBytes128 (word128OfBytesLE genr8r 32)).length = 16 by simp,
          show rb0.x0 + 4#64 + BitVec.ofNat 64 16 = rb0.x0 + 20#64 from
            addr_add_nat_add rb0.x0 4 16]
        sep_frame; exact Entails.rfl) ?_
    rw [hgen_01, hgen_23]
    have hnext'_len : (genr8r.take 32).length = 32 := by simp [hgen_len]
    have houtKey_len : ((genr8r.drop 32).take 32).length = 32 := by simp [hgen_len]
    sym_steps
    sym_pack_post unfold [] []
    exact nextKeyInternal_eq_ok F hnext_len hctr_ne

/-- Verified `AbiCallOk` contract for `ChainEpochDirection::next_key_internal` (`nextKeyInternalAtom`). -/
theorem next_key_internal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
        (bs0 bs1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1
          bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ (pa sa : Nat) (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
      (nextKeyInternalSpec F m.Heap outPairPtr nextBufPtr ctrPtr next ctr
        physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed) := by
  refine next_key_internal_unified_atom_ok F m.Heap m.Block
    (mallocPhysCost 35) (mallocSlotsCost 35) outPairPtr nextBufPtr ctrPtr next ctr
    physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed
    hpl hctx hro_cst32 ?_ ?_ ?_
  · intro outVecPtr slicesPtr p0
    have htot : (toBEBytes 4 (ctr + 1#32)).length + chainNextInfo.length = 35 := by
      rw [length_toBEBytes]; decide
    refine AbiCallOk.conseq
      (spec := sliceConcat2CallSpec m.Heap m.Block .full .discarded outVecPtr slicesPtr p0
        (pl.atomAddr chainNextInfoAtom.id) (toBEBytes 4 (ctr + 1#32)) chainNextInfo
        physAvail slotsAvail concatStackNeed)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
      (hconcat .full .discarded outVecPtr slicesPtr p0 (pl.atomAddr chainNextInfoAtom.id)
        (toBEBytes 4 (ctr + 1#32)) chainNextInfo physAvail slotsAvail)
    · dsimp only [sliceConcat2BudgetSpec, sliceConcat2CallSpec,
        ChainDefs.optAllocPhysCost, ChainDefs.optAllocSlotsCost]
      rw [htot]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by decide, h10, h11, h12, h13⟩ Entails.rfl
    · dsimp only [sliceConcat2BudgetSpec, sliceConcat2CallSpec,
        ChainDefs.optAllocPhysCost, ChainDefs.optAllocSlotsCost]
      rw [htot]; exact Entails.rfl
  · intro infoPtr outPtr
    exact hhkdf (physAvail - mallocPhysCost 35) (slotsAvail - mallocSlotsCost 35)
      .discarded .full .full (pl.atomAddr cst32Off0Atom.id) nextBufPtr infoPtr outPtr
      (List.replicate 32 0#8) next (toBEBytes 4 (ctr + 1#32) ++ chainNextInfo) 64
  · intro ptr req
    exact dealloc_no_refund_ok m ptr req (physAvail - mallocPhysCost 35)
      (slotsAvail - mallocSlotsCost 35) freeStackNeed hdealloc

end NextKeyInternalProof

end LibsignalBinary.Proofs.Spqr.KeyHistory
