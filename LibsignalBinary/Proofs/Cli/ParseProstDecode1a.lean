/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstSkip1

/-!
# `SignedPreKeyRecordStructure::decode` Spec & Pure Helpers (`Cli.ParseProstDecode1a`)

Defines `signedPreKeyDecodeSpec`, `decodeKyberPreKeyFullSpec`, and pure `spkDecodeSteps` / fuel /
suffix lemmas of `<SignedPreKeyRecordStructure as prost::Message>::decode` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec Dfrac ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalProtoCodec (
  WireType recursionLimit decodeVarint decodeKey skipField mergeBytes mergeUint32)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop skipUnknown le64 mergeFixed64 SignedPreKeyRecordStructure KyberPreKeyRecord)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (decodeKey_some_drop skipField_some_suffix)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps decodeKyberPreKeySpec)
open LibsignalBinary.Generated.Cli (
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
)

abbrev cliSignedPreKeyDecodeAtom :=
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom

abbrev cliDecodeKyberPreKeyAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom

/-! ## 1. Stack & Heap Budgets + `signedPreKeyDecodeSpec` & `decodeKyberPreKeyFullSpec` -/

@[expose] def spkDecodeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  9984 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

theorem spkDecodeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    144 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    400 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      spkDecodeSubStack m ∧
    96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    32 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m ∧
    m.freeStackNeed ≤ spkDecodeSubStack m ∧
    128 + (224 + spkDecodeSubStack m) ≤
      12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
  let M := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hm : m.mallocStackNeed ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤ M :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤ M :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmr : Nat.max m.mallocStackNeed m.reallocStackNeed ≤ M := Nat.max_le.mpr ⟨hm, hr⟩
  unfold spkDecodeSubStack
  exact ⟨by omega, by omega, by omega, by omega,
    Nat.le_trans (Nat.add_le_add_left hmr 176) (Nat.add_le_add_right (by decide : 176 ≤ 9984) _),
    by omega, by omega⟩

attribute [local irreducible] spkDecodeSubStack

@[expose] def spkLoopPhys (k : Nat) : Nat := (4 * k + 4) * IO_STEP_PHYS
@[expose] def spkLoopSlots (k : Nat) : Nat := (4 * k + 4) * IO_STEP_SLOTS

theorem spkLoop_le_decodeSpk {k : Nat} (hle : k ≤ 5) :
    spkLoopPhys k ≤ DECODE_SPK_PHYS ∧ spkLoopSlots k ≤ DECODE_SPK_SLOTS := by
  unfold spkLoopPhys spkLoopSlots DECODE_SPK_PHYS DECODE_SPK_SLOTS
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem spkBytesMergeStepPhys_le_two_ioStep {n : Nat} (hle : n ≤ FILE_CAP) :
    Nat.max 1081344 (Arm64.Process.pageAlignUp (Nat.max 72 (2 * n) + 20) + 16384) ≤
      2 * IO_STEP_PHYS ∧
    Nat.max 72 (2 * n) ≤ MAX_MALLOC_REQ := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize FILE_CAP IO_STEP_PHYS MAX_MALLOC_REQ at *
  have hmax : Nat.max 72 (2 * n) ≤ 4194304 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- `AbiSpec` for `<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`).
Because LLVM IPSCCP specialized this crate-local instance across all `stores::record()` callsites
(which filter out empty slices before calling `decode`), `+0x048: b +0x068` enters `decode_varint`
unconditionally: on `bs = []` it returns `Err(InvalidVarint)` (`none`), and on all non-empty slices
(`!bs.isEmpty`) it matches `SignedPreKeyRecordStructure.decode bs` 1-to-1. -/
@[expose] def signedPreKeyDecodeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + spkDecodeSubStack m
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧
      spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail ∧
      spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SignedPreKeyDecodeResultOwn m.Block sretPtr
      (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
           (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs))

#derive_abi_frames signedPreKeyDecodeSpec

/-- Full `AbiSpec` for `libsignal_cli::stores::decode_kyber_pre_key` (`33i`) across both empty and
non-empty slices; coincides definitionally with `StoresDefs.decodeKyberPreKeySpec` whenever
`1 ≤ bs.length` (all `stores::record()` callsites). -/
@[expose] def decodeKyberPreKeyFullSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ spkDecodeSteps bs.length .empty bs ≤ 5 ∧
      DECODE_SPK_PHYS ≤ physAvail ∧ DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    KyberPreKeyResultOwn m.Block sretPtr .full
      (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS)

theorem decodeKyberPreKeyFullSpec_eq_of_nonempty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ []) :
    decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail =
      decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail := by
  have he : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold decodeKyberPreKeyFullSpec decodeKyberPreKeySpec; simp [he]

/-! ## 2. Pure `le64`, `mergeBytes`, & `SignedPreKeyRecordStructure` Fuel/Suffix Lemmas -/

theorem leBytes64_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  have hv : (le64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
    unfold le64; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold leBytes64; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow]; omega)

theorem mergeBytes_some_suffix {wt : WireType} {bs val nextBs : List (BitVec 8)}
    (hok : mergeBytes wt bs = some (val, nextBs)) :
    wt = .lengthDelimited ∧ nextBs.length + 1 ≤ bs.length ∧
    nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold mergeBytes at hok
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      rcases p with ⟨len, mid⟩; simp only [hd] at hok
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len mid hd
      by_cases hlt : mid.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩
        have hmid_len : mid.length = bs.length - k := by rw [hdrop, List.length_drop]
        have hnext_len : (mid.drop len.toNat).length = mid.length - len.toNat := List.length_drop
        have hdl : (bs.drop (k + len.toNat)).length = bs.length - (k + len.toNat) := List.length_drop
        exact ⟨rfl, by omega, by rw [hdrop, List.drop_drop]; congr 1; omega⟩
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
      rcases p with ⟨val, r⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 val r hd
      have hr : r.length = bs.length - k := by rw [hdrop, List.length_drop]
      exact ⟨by omega, hdrop.trans (by congr 1; omega)⟩
  · simp [hwt] at hok

theorem mergeFixed64_some_suffix {wt : WireType} {bs nextBs : List (BitVec 8)} {v : BitVec 64}
    (hok : mergeFixed64 wt bs = some (v, nextBs)) :
    nextBs.length + 8 = bs.length ∧ nextBs = bs.drop 8 := by
  unfold mergeFixed64 at hok
  by_cases hwt : wt = .sixtyFourBit
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨_, rfl⟩; exact ⟨by simp, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => cases hok
  · simp [hwt] at hok

theorem spk_mergeField_some_suffix {rec rec' : SignedPreKeyRecordStructure}
    {tag : Nat} {wt : WireType} {bs nextBs : List (BitVec 8)}
    (hok : SignedPreKeyRecordStructure.mergeField rec tag wt bs = some (rec', nextBs)) :
    nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold SignedPreKeyRecordStructure.mergeField at hok
  match tag with
  | 1 =>
    cases hm : mergeUint32 wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; have hs := mergeUint32_some_suffix hm; exact ⟨by omega, hs.2⟩
  | 2 | 3 | 4 =>
    cases hm : mergeBytes wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; have hs := mergeBytes_some_suffix hm; exact ⟨by have := hs.2.1; omega, hs.2.2⟩
  | 5 =>
    cases hm : mergeFixed64 wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; obtain ⟨hlen, hdrop⟩ := mergeFixed64_some_suffix hm
      exact ⟨by omega, hdrop.trans (by congr 1; omega)⟩
  | 0 =>
    dsimp only [skipUnknown] at hok
    cases hs : skipField (2 * bs.length + 2) recursionLimit 0 wt bs with
    | none => rw [hs] at hok; simp at hok
    | some r =>
      rw [hs] at hok; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; exact skipField_some_suffix _ _ _ _ _ _ hs
  | n + 6 =>
    dsimp only [skipUnknown] at hok
    cases hs : skipField (2 * bs.length + 2) recursionLimit (n + 6) wt bs with
    | none => rw [hs] at hok; simp at hok
    | some r =>
      rw [hs] at hok; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; exact skipField_some_suffix _ _ _ _ _ _ hs

theorem spk_decodeFieldsLoop_fuel_irrel :
    ∀ (bs : List (BitVec 8)) (f1 f2 : Nat) (rec : SignedPreKeyRecordStructure),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f1 rec bs =
        decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f2 rec bs
  | [], f1, f2, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | _ :: _, 0, _, _, h1, _ => by simp at h1
  | _ :: _, _ + 1, 0, _, _, h2 => by simp at h2
  | b :: rest0, f1 + 1, f2 + 1, rec, h1, h2 => by
    conv_lhs => unfold decodeFieldsLoop
    conv_rhs => unfold decodeFieldsLoop
    cases hdk : decodeKey (b :: rest0) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩; dsimp only []
      have hrest_lt := (decodeKey_some_drop hdk).1
      cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => rfl
      | some q =>
        rcases q with ⟨rec', nextBs⟩; dsimp only []
        have hlt := Nat.lt_of_le_of_lt (spk_mergeField_some_suffix hm).1 hrest_lt
        exact spk_decodeFieldsLoop_fuel_irrel nextBs f1 f2 rec'
          (by simp at h1 hlt ⊢; omega) (by simp at h2 hlt ⊢; omega)

theorem spk_decodeLoop_step_key_none {bs : List (BitVec 8)} {rec : SignedPreKeyRecordStructure}
    (hne : bs ≠ []) (hdk : decodeKey bs = none) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs = none := by
  cases bs with | nil => exact absurd rfl hne | cons _ _ => simp [decodeFieldsLoop, hdk]

theorem spk_decodeLoop_step_merge_none {bs rest : List (BitVec 8)} {rec : SignedPreKeyRecordStructure}
    {tag : Nat} {wt : WireType} (hne : bs ≠ [])
    (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = none) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs = none := by
  cases bs with | nil => exact absurd rfl hne | cons _ _ => simp [decodeFieldsLoop, hdk, hm]

theorem spk_decodeLoop_step_ok {bs rest nextBs : List (BitVec 8)}
    {rec rec' : SignedPreKeyRecordStructure} {tag : Nat} {wt : WireType}
    (hne : bs ≠ []) (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec', nextBs)) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs =
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail =>
    simp only [List.length_cons]; conv_lhs => unfold decodeFieldsLoop
    rw [hdk]; dsimp only []; rw [hm]; dsimp only []
    have hrest_lt := (decodeKey_some_drop hdk).1
    have hnext_le := (spk_mergeField_some_suffix hm).1
    exact spk_decodeFieldsLoop_fuel_irrel nextBs tail.length nextBs.length rec'
      (by simp at hrest_lt; omega) (Nat.le_refl _)

theorem spk_decodeSteps_pos {bs : List (BitVec 8)} (rec : SignedPreKeyRecordStructure)
    (hne : bs ≠ []) : 1 ≤ spkDecodeSteps bs.length rec bs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail =>
    simp only [List.length_cons]; conv_rhs => unfold spkDecodeSteps
    cases decodeKey (b :: tail) with
    | none => dsimp only []; omega
    | some p =>
      rcases p with ⟨⟨t, w⟩, r⟩; dsimp only []
      cases SignedPreKeyRecordStructure.mergeField rec t w r <;> dsimp only [] <;> omega

theorem spk_decodeSteps_fuel_irrel :
    ∀ (bs : List (BitVec 8)) (f1 f2 : Nat) (rec : SignedPreKeyRecordStructure),
      bs.length ≤ f1 → bs.length ≤ f2 →
      spkDecodeSteps f1 rec bs = spkDecodeSteps f2 rec bs
  | [], f1, f2, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | _ :: _, 0, _, _, h1, _ => by simp at h1
  | _ :: _, _ + 1, 0, _, _, h2 => by simp at h2
  | b :: rest0, f1 + 1, f2 + 1, rec, h1, h2 => by
    conv_lhs => unfold spkDecodeSteps
    conv_rhs => unfold spkDecodeSteps
    cases hdk : decodeKey (b :: rest0) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩; dsimp only []
      have hrest_lt := (decodeKey_some_drop hdk).1
      cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => rfl
      | some q =>
        rcases q with ⟨rec', nextBs⟩; dsimp only []
        have hlt := Nat.lt_of_le_of_lt (spk_mergeField_some_suffix hm).1 hrest_lt
        exact congrArg (1 + ·) (spk_decodeSteps_fuel_irrel nextBs f1 f2 rec'
          (by simp at h1 hlt ⊢; omega) (by simp at h2 hlt ⊢; omega))

theorem spk_decodeSteps_step_ok {bs rest nextBs : List (BitVec 8)}
    {rec rec' : SignedPreKeyRecordStructure} {tag : Nat} {wt : WireType}
    (hne : bs ≠ []) (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec', nextBs)) :
    spkDecodeSteps bs.length rec bs = 1 + spkDecodeSteps nextBs.length rec' nextBs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail =>
    simp only [List.length_cons]; conv_lhs => unfold spkDecodeSteps
    rw [hdk]; dsimp only []; rw [hm]; dsimp only []
    have hrest_lt := (decodeKey_some_drop hdk).1
    have hnext_le := (spk_mergeField_some_suffix hm).1
    exact congrArg (1 + ·) (spk_decodeSteps_fuel_irrel nextBs tail.length nextBs.length rec'
      (by simp at hrest_lt; omega) (Nat.le_refl _))

end LibsignalBinary.Proofs.Cli.ParseProstDecode1a
