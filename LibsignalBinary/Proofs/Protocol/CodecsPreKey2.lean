/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst5

/-!
# Shared Prost Record-Decode Pure & Ownership Helpers (`Protocol.CodecsPreKey2`)

Pure `decodeVarint` / `varintSlow` / `decodeKey` / `skipField` / `mergeBytes` / `mergeUint32` /
`decodeFieldsLoop` lemmas, heap/stack budget bounds, and `ProstDecodeErrorBoxOwn` packaging helpers
shared by `P043` (`PreKeyRecord::deserialize`) and `P002` (`IdentityKeyPair::try_from`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey2

open Arm64 (USER_VA_LIMIT ConditionHolds leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU64
  sepExists sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append conditionHolds_CS_subPState
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (
  WireType recursionLimit decodeVarintAux decodeVarint decodeKey
  skipBytes skipScalar skipField skipGroup mergeBytes mergeUint32
)
open CryptoVerification.LibsignalTripleRatchet (varintSlowAux varintSlow)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop skipUnknown PreKeyRecordStructure IdentityKeyPairStructure
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProstStackEntry ProstStackBufOwn ProstKindNonOwning
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostRawVecGrowOneCap
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstDecodeErr0Own prostBytesMergeSubStack bytesMergeStepPhys mergeVarintField
)

/-! ## 1. Stack & Heap Budgets for Protobuf Record Decoders (`P043`, `P002`) -/

@[expose] def prostDecodeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  9984 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

theorem prostDecodeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    112 + m.mallocStackNeed ≤ prostDecodeSubStack m ∧
    192 + m.mallocStackNeed ≤ prostDecodeSubStack m ∧
    224 + prostBytesMergeSubStack m ≤ prostDecodeSubStack m ∧
    96 * (100 + 1) + 192 + m.mallocStackNeed ≤ prostDecodeSubStack m ∧
    96 + m.mallocStackNeed ≤ prostDecodeSubStack m ∧
    32 + m.mallocStackNeed ≤ prostDecodeSubStack m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ prostDecodeSubStack m ∧
    32 + m.freeStackNeed ≤ prostDecodeSubStack m ∧
    m.freeStackNeed ≤ prostDecodeSubStack m ∧
    224 + prostDecodeSubStack m ≤
      12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
  have hm : m.mallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmr : Nat.max m.mallocStackNeed m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
    simp only [Nat.max_def]; split <;> omega
  unfold prostDecodeSubStack prostBytesMergeSubStack
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

@[expose] def prostLoopPhys (n : Nat) : Nat := (2 * n + 8) * 2200000
@[expose] def prostLoopSlots (n : Nat) : Nat := (2 * n + 8) * 36

theorem prostLoop_le_budget {n : Nat} (hle : n ≤ 2097152) :
    prostLoopPhys n ≤ (2 * 2097152 + 8) * 2200000 ∧
    prostLoopSlots n ≤ (2 * 2097152 + 8) * 36 := by
  unfold prostLoopPhys prostLoopSlots
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem prostBytesMergeStepPhys_le {n : Nat} (hle : n ≤ 2097152) :
    bytesMergeStepPhys (Nat.max 72 (2 * n)) ≤ 2 * 2200000 ∧
    Nat.max 72 (2 * n) ≤ MAX_MALLOC_REQ := by
  unfold bytesMergeStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize MAX_MALLOC_REQ at *
  have hmax : Nat.max 72 (2 * n) ≤ 4194304 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

theorem prostCost72_bounds :
    mallocPhysCost 72 ≤ 2200000 ∧ mallocSlotsCost 72 ≤ 36 := by
  unfold mallocPhysCost mallocSlotsCost MMAP_THRESHOLD; decide

theorem prostPush0_facts {pa sa : Nat} (hpa : 2200000 ≤ pa) (hsa : 36 ≤ sa) :
    ProstPushBudgetOk 0 0 pa sa ∧
    prostPushCapAfter 0 0 = 4 ∧
    pa - 2200000 ≤ prostPushPhysAfter 0 0 pa ∧
    sa - 36 ≤ prostPushSlotsAfter 0 0 sa := by
  have hc128 : mallocPhysCost 128 ≤ 2200000 ∧ mallocSlotsCost 128 ≤ 36 := by
    unfold mallocPhysCost mallocSlotsCost MMAP_THRESHOLD; decide
  have hm128 : 128 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
  have hcap4 : prostRawVecGrowOneCap 0 = 4 := rfl
  refine ⟨?_, rfl, ?_, ?_⟩
  · dsimp only [ProstPushBudgetOk, DefsSpecsWire.ProstGrowBudgetOk]
    simp only [Nat.lt_irrefl, ↓reduceIte, hcap4, Nat.reduceMul]
    exact ⟨hm128, by omega, by omega⟩
  · dsimp only [prostPushPhysAfter, DefsSpecsWire.prostGrowPhysAfter]
    simp only [Nat.lt_irrefl, ↓reduceIte, hcap4, Nat.reduceMul]; omega
  · dsimp only [prostPushSlotsAfter, DefsSpecsWire.prostGrowSlotsAfter]
    simp only [Nat.lt_irrefl, ↓reduceIte, hcap4, Nat.reduceMul]; omega

/-! ## 2. `ProstDecodeErrorBoxOwn` & Cursor Helpers -/

theorem prostKindNonOwning_of_word {w : BitVec 64} {k : Nat} (padBs : List (BitVec 8))
    (hpad : padBs.length = 40) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    ProstKindNonOwning (leBytes64 w ++ padBs) :=
  CodecsProst2.prostKindNonOwning_of_word padBs hpad hk hw

theorem prostDecodeErrInner_to_box4 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64)
    {kb : List (BitVec 8)} {c : Nat} (es : List ProstStackEntry)
    (hk : ProstKindNonOwning kb) (hc : c ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kb c es ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ c)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl

theorem prostDecodeErr0Own_to_box4 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    ProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErr0Own
  exact sepExists_elim fun _ => pure_sepConj_elim_left fun hk =>
    prostDecodeErrInner_to_box4 block boxPtr [] hk (by decide)

theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) :=
  CodecsProst2.bv64_ofNat_sub hle hn

theorem subs_no_borrow_of_le {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 k)) = false := by
  have hcs : (AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 k)).c = true := by
    change ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 k)) = true
    rw [conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  change (!(AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 k)).c) = false; rw [hcs]; rfl

theorem cursor_advance_bound {dataPtr : BitVec 64} {len k : Nat}
    (hbnd : dataPtr.toNat + len ≤ 2 ^ 64) (hle : k ≤ len) :
    (dataPtr + BitVec.ofNat 64 k).toNat + (len - k) ≤ 2 ^ 64 :=
  CodecsProst2.cursor_advance_bound hbnd hle

theorem cursor_chain_ptr (dataPtr : BitVec 64) {bsLen curLen nextLen : Nat}
    (hbs_lt : bsLen < 2 ^ 64) (hcur : curLen ≤ bsLen) (hnext : nextLen ≤ curLen) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen) + BitVec.ofNat 64 (curLen - nextLen) =
      dataPtr + BitVec.ofNat 64 (bsLen - nextLen) :=
  CodecsProst5.cursor_chain_ptr dataPtr hbs_lt hcur hnext

theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  CodecsProst2.ptsToU64_pair_eq p a b

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs curBs : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) (hle : curBs.length ≤ bs.length)
    (hdrop : curBs = bs.drop (bs.length - curBs.length)) :
    ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - curBs.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) dq curBs) :=
  CodecsProst5.ptsTo_split_at_drop hbnd hle hdrop

theorem ptsTo_split_last_at_m1 (dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64) (_hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    ∃ pLast : BitVec 64, dataPtr + BitVec.ofNat 64 bs.length - 1#64 = pLast ∧
      ptsTo dataPtr dq bs = (ptsTo dataPtr dq bs.dropLast ∗ ptsTo pLast dq [bs.getLast hne]) := by
  obtain ⟨p, hp, hs⟩ := CodecsProst2.ptsTo_split_last_at_m1 dataPtr dq bs hne hbs_lt
  exact ⟨p, by rw [hp, BitVec.add_sub_cancel], hs⟩

/-! ## 3. Pure `decodeVarint`, `varintSlow`, `decodeKey`, `skipField`, & `decodeFieldsLoop` Lemmas -/

theorem signExtend64_bit63 (b : BitVec 8) : (b.signExtend 64).getLsbD 63 = b.getLsbD 7 :=
  CodecsProst2.signExtend64_bit63 b

theorem signExtend32_ze64_bit31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 :=
  CodecsProst2.signExtend32_ze64_bit31 b

theorem decodeVarint_cons_bit7_false {b0 : BitVec 8} {rest0 : List (BitVec 8)}
    (hf : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
  have h0 : decodeVarint (b0 :: rest0) = CodecsProst2.decAux 0 0 (b0 :: rest0) := rfl
  rw [h0, CodecsProst2.decAux_false (by omega) (by omega) hf,
    CodecsProst2.signExtend64_of_bit7_false hf]; simp

theorem decodeVarintAux_suffix :
    ∀ (l : List (BitVec 8)) (i : Nat) (acc v : BitVec 64) (r : List (BitVec 8)),
      decodeVarintAux i acc l = some (v, r) → ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ r = l.drop k :=
  CodecsProst2.decodeVarintAux_suffix

theorem varintSlow_some_iff (l : List (BitVec 8)) (v : BitVec 64) (k : Nat) :
    varintSlow l = some (v, k) ↔ 1 ≤ k ∧ k ≤ l.length ∧ decodeVarint l = some (v, l.drop k) :=
  CodecsProst2.varintSlow_some_iff l v k

theorem decodeVarint_none_of_varintSlow_none {bs : List (BitVec 8)}
    (hnone : varintSlow bs = none) : decodeVarint bs = none :=
  CodecsProst2.decodeVarint_none_of_varintSlow_none hnone

theorem drop_chain {bs cur next : List (BitVec 8)} (h1 : cur.length ≤ bs.length)
    (hd1 : cur = bs.drop (bs.length - cur.length)) (h2 : next.length ≤ cur.length)
    (hd2 : next = cur.drop (cur.length - next.length)) :
    next.length ≤ bs.length ∧ next = bs.drop (bs.length - next.length) :=
  CodecsProst5.drop_chain h1 hd1 h2 hd2

theorem suffix_of_drop_k {s rest : List (BitVec 8)} {k : Nat}
    (hle : k ≤ s.length) (hd : rest = s.drop k) :
    rest.length ≤ s.length ∧ rest = s.drop (s.length - rest.length) :=
  CodecsProst5.suffix_of_drop_k hle hd

theorem decodeKey_some_drop {bs rest : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hok : decodeKey bs = some ((tag, wt), rest)) :
    rest.length < bs.length ∧ rest = bs.drop (bs.length - rest.length) :=
  CodecsProst5.decodeKey_some_drop hok

theorem skipScalar_some_suffix {wt : WireType} {bs bs' : List (BitVec 8)}
    (hok : skipScalar wt bs = some bs') :
    bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) :=
  CodecsProst5.skipScalar_some_suffix hok

theorem skipField_some_suffix :
    ∀ (fuel depth tag : Nat) (wt : WireType) (bs bs' : List (BitVec 8)),
      skipField fuel depth tag wt bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) :=
  fun _ _ _ _ _ _ h => CodecsProst5.skipField_some_suffix h

theorem skipGroup_some_suffix :
    ∀ (fuel depth tag : Nat) (bs bs' : List (BitVec 8)),
      skipGroup fuel depth tag bs = some bs' →
      bs'.length ≤ bs.length ∧ bs' = bs.drop (bs.length - bs'.length) :=
  fun _ _ _ _ _ h => CodecsProst5.skipGroup_some_suffix h

theorem mergeBytes_some_suffix {wt : WireType} {bs val nextBs : List (BitVec 8)}
    (hok : mergeBytes wt bs = some (val, nextBs)) :
    wt = .lengthDelimited ∧
    nextBs.length + 1 ≤ bs.length ∧
    nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold mergeBytes at hok
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      rcases p with ⟨len, mid⟩
      simp only [hd] at hok
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len mid hd
      by_cases hlt : mid.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, hnext⟩; subst hnext
        have hmid_len : mid.length = bs.length - k := by rw [hdrop, List.length_drop]
        have hnext_len : (mid.drop len.toNat).length = mid.length - len.toNat := List.length_drop
        refine ⟨rfl, by omega, ?_⟩
        calc mid.drop len.toNat = (bs.drop k).drop len.toNat := congrArg (List.drop len.toNat) hdrop
          _ = bs.drop (k + len.toNat) := by rw [List.drop_drop]
          _ = bs.drop (bs.length - (mid.drop len.toNat).length) := by congr 1; omega
  · simp [hwt] at hok

theorem mergeUint32_some_suffix {wt : WireType} {bs nextBs : List (BitVec 8)} {v : BitVec 32}
    (hok : mergeUint32 wt bs = some (v, nextBs)) :
    nextBs.length + 1 ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold mergeUint32 at hok
  by_cases hwt : wt = .varint
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      rcases p with ⟨val, r⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 val r hd
      have hr : r.length = bs.length - k := by rw [hdrop, List.length_drop]
      exact ⟨by omega, hdrop.trans (by congr 1; omega)⟩
  · simp [hwt] at hok

theorem mergeVarintField_eq_mergeUint32 (wt : WireType) (bs : List (BitVec 8)) :
    (mergeVarintField wt bs).map (fun p => (p.1.truncate 32, p.2)) = mergeUint32 wt bs := by
  unfold mergeVarintField mergeUint32
  by_cases hwt : wt = .varint
  · subst hwt; simp; cases decodeVarint bs <;> rfl
  · have hb : (wt == .varint) = false := beq_eq_false_iff_ne.mpr hwt
    simp [hwt, hb]

theorem wireType_ofNat_of_lt6 {v : BitVec 64} (hlt : v < 6#64) :
    ∃ wt : WireType, WireType.ofNat? v.toNat = some wt ∧ v = BitVec.ofNat 64 wt.toNat :=
  CodecsProst5.wireType_ofNat_of_lt6 hlt

theorem wireType_ofNat_of_ge6 {v : BitVec 64} (hge : 6#64 ≤ v) :
    WireType.ofNat? v.toNat = none :=
  CodecsProst5.wireType_ofNat_of_ge6 hge

theorem key_and7_toNat (key : BitVec 64) : (key &&& 0x7#64).toNat = key.toNat % 8 :=
  CodecsProst5.key_and7_toNat key

theorem key_hi32_iff {key : BitVec 64} :
    (key >>> 32 == 0#64) = false ↔ 2 ^ 32 ≤ key.toNat := by
  rw [Bool.eq_false_iff, Ne, CodecsProst5.key_hi32_iff, Nat.not_lt]

theorem lsr_w_3_toNat {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).toNat = key.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt]

theorem pkr_mergeField_some_suffix {st st' : PreKeyRecordStructure}
    {tag : Nat} {wt : WireType} {bs nextBs : List (BitVec 8)}
    (hok : PreKeyRecordStructure.mergeField st tag wt bs = some (st', nextBs)) :
    nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold PreKeyRecordStructure.mergeField at hok
  match tag with
  | 1 =>
    cases hm : mergeUint32 wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩
      have hs := mergeUint32_some_suffix hm
      exact ⟨by omega, hs.2⟩
  | 2 | 3 =>
    cases hm : mergeBytes wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩
      have hs := mergeBytes_some_suffix hm
      exact ⟨by omega, hs.2.2⟩
  | 0 | _ + 4 =>
    dsimp only [skipUnknown] at hok
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hok
    rcases hok with ⟨_, hs, _, rfl⟩
    exact skipField_some_suffix _ _ _ _ _ _ hs

theorem ikp_mergeField_some_suffix {st st' : IdentityKeyPairStructure}
    {tag : Nat} {wt : WireType} {bs nextBs : List (BitVec 8)}
    (hok : IdentityKeyPairStructure.mergeField st tag wt bs = some (st', nextBs)) :
    nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold IdentityKeyPairStructure.mergeField at hok
  match tag with
  | 1 | 2 =>
    cases hm : mergeBytes wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩
      have hs := mergeBytes_some_suffix hm
      exact ⟨by omega, hs.2.2⟩
  | 0 | _ + 3 =>
    dsimp only [skipUnknown] at hok
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hok
    rcases hok with ⟨_, hs, _, rfl⟩
    exact skipField_some_suffix _ _ _ _ _ _ hs

theorem decodeFieldsLoop_fuel_irrel {M : Type}
    (mergeField : M → Nat → WireType → List (BitVec 8) → Option (M × List (BitVec 8)))
    (hm_le : ∀ st st' tag wt bs nextBs,
      mergeField st tag wt bs = some (st', nextBs) → nextBs.length ≤ bs.length) :
    ∀ (f1 f2 : Nat) (bs : List (BitVec 8)) (st : M),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeFieldsLoop mergeField f1 st bs = decodeFieldsLoop mergeField f2 st bs
  | f1, f2, [], _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | _ + 1, 0, _ :: _, _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, b :: rest0, st, h1, h2 => by
    dsimp only [decodeFieldsLoop]
    cases hdk : decodeKey (b :: rest0) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩
      simp only []
      have hrest_lt := (decodeKey_some_drop hdk).1
      cases hm : mergeField st tag wt rest with
      | none => rfl
      | some q =>
        rcases q with ⟨st', nextBs⟩
        simp only []
        have hnext_le := hm_le st st' tag wt rest nextBs hm
        have hlt : nextBs.length < (b :: rest0).length := Nat.lt_of_le_of_lt hnext_le hrest_lt
        exact decodeFieldsLoop_fuel_irrel mergeField hm_le f1 f2 nextBs st'
          (by simp at h1 hlt ⊢; omega) (by simp at h2 hlt ⊢; omega)

theorem decodeLoop_step_key_none {M : Type}
    (mergeField : M → Nat → WireType → List (BitVec 8) → Option (M × List (BitVec 8)))
    {bs : List (BitVec 8)} {st : M} (hne : bs ≠ []) (hdk : decodeKey bs = none) :
    decodeFieldsLoop mergeField bs.length st bs = none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest0 => dsimp [decodeFieldsLoop]; rw [hdk]

theorem decodeLoop_step_key_some {M : Type}
    (mergeField : M → Nat → WireType → List (BitVec 8) → Option (M × List (BitVec 8)))
    (hm_le : ∀ st st' tag wt bs nextBs,
      mergeField st tag wt bs = some (st', nextBs) → nextBs.length ≤ bs.length)
    {bs rest : List (BitVec 8)} {st : M} {tag : Nat} {wt : WireType}
    (hdk : decodeKey bs = some ((tag, wt), rest)) :
    decodeFieldsLoop mergeField bs.length st bs =
      match mergeField st tag wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop mergeField nextBs.length st' nextBs := by
  cases bs with
  | nil => simp [decodeKey, decodeVarint, decodeVarintAux] at hdk
  | cons b rest0 =>
    have hrest_lt := (decodeKey_some_drop hdk).1
    dsimp [decodeFieldsLoop]; rw [hdk]; simp only []
    cases hm : mergeField st tag wt rest with
    | none => rfl
    | some q =>
      rcases q with ⟨st', nextBs⟩
      have hnext_le := hm_le st st' tag wt rest nextBs hm
      exact decodeFieldsLoop_fuel_irrel mergeField hm_le rest0.length nextBs.length nextBs st'
        (by simp at hrest_lt; omega) (Nat.le_refl _)

/-! ## 5. Key Bitfield & `decodeKey` Classification Lemmas -/

theorem lsr32_bne_zero_iff {key : BitVec 64} :
    (key >>> 32 != 0#64) = true ↔ 2 ^ 32 ≤ key.toNat := by
  rw [bne_iff_ne]; bv_omega

theorem bv32_eq_ofNat_iff (v : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    v = BitVec.ofNat 32 k ↔ v.toNat = k := by
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk])

theorem trunc32_ze64 (v : BitVec 32) : (BitVec.zeroExtend 64 v).truncate 32 = v :=
  CodecsProst2.trunc32_ze64 v

theorem ubfm64_lsr32_eq (key : BitVec 64) :
    (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then key >>> 32
     else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then key.sshiftRight 32
     else key >>> 32 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = key >>> 32 := rfl

theorem ubfm32_lsr3_eq (key : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
           BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))
         else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
           BitVec.zeroExtend 64 ((BitVec.truncate 32 key).sshiftRight 3)
         else
           BitVec.zeroExtend 64
             (BitVec.truncate 32
               (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3 &&&
                 BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1))))) =
      BitVec.zeroExtend 64 ((key.truncate 32) >>> 3) := by
  change BitVec.zeroExtend 64
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) = _
  bv_omega

theorem decodeKey_of_ge32 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdec : decodeVarint bs = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey bs = none := by
  unfold decodeKey; simp only [hdec, hge, ↓reduceIte]

theorem decodeKey_of_wt_none {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = none) :
    decodeKey bs = none := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt]

theorem decodeKey_of_tag0 {bs rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 < 1) :
    decodeKey bs = none := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt, ht0]

theorem decodeKey_of_valid {bs rest : List (BitVec 8)} {key : BitVec 64}
    {wt : WireType} {tag : Nat}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt)
    (ht_pos : ¬ (key.toNat / 8 < 1)) (ht_eq : tag = key.toNat / 8) :
    decodeKey bs = some ((tag, wt), rest) := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  subst ht_eq; unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt, ht_pos]

end LibsignalBinary.Proofs.Protocol.CodecsPreKey2
