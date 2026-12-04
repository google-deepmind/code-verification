/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstSkip1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SignedPreKeyRecordStructure::decode` Spec, Pure Helpers, & Frame Invariants (`Cli.ParseProstDecode1a`)

Defines `signedPreKeyDecodeSpec`, `decodeKyberPreKeyFullSpec`, pure `spkDecodeSteps` / fuel / suffix
lemmas, and stack-frame invariants of `<SignedPreKeyRecordStructure as prost::Message>::decode` for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode1a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_l bupd_frame_r)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (
  WireType recursionLimit decodeVarint decodeKey skipField mergeBytes mergeUint32)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop skipUnknown le64 mergeFixed64 SignedPreKeyRecordStructure KyberPreKeyRecord)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord prostStackBytes prostStackEntryBytes
  RustVecU8Own ProstStackEntry ProstStackBufOwn ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostRawVecGrowOneCap
  prostDecodeErrorFromCallSpec prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstDecodeErr0Own prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (decodeKey_some_drop skipField_some_suffix suffix_of_drop_k)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement cliDropGlueDecodeErrorAtom
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 reaches_forget_niche_tail reaches_finish_tail_dealloc
  dropGlueDecodeErrorBoxSpec dropGlueDecodeErrorInnerSpec ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps decodeKyberPreKeySpec)
open LibsignalBinary.Generated.Cli (
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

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

theorem signedPreKeyDecodeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (signedPreKeyDecodeSpec m sretPtr slicePtr dq bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem signedPreKeyDecodeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (signedPreKeyDecodeSpec m sretPtr slicePtr dq bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
  unfold decodeKyberPreKeyFullSpec decodeKyberPreKeySpec
  simp [he]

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
        rcases hok with ⟨_, hnext⟩; subst hnext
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
      simp only [Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; exact ⟨by simp, rfl⟩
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
  | [], f1, f2, rec, _, _ => by cases f1 <;> cases f2 <;> rfl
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
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest => simp [decodeFieldsLoop, hdk]

theorem spk_decodeLoop_step_merge_none {bs rest : List (BitVec 8)} {rec : SignedPreKeyRecordStructure}
    {tag : Nat} {wt : WireType} (hne : bs ≠ [])
    (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = none) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs = none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail => simp [decodeFieldsLoop, hdk, hm]

theorem spk_decodeLoop_step_ok {bs rest nextBs : List (BitVec 8)}
    {rec rec' : SignedPreKeyRecordStructure} {tag : Nat} {wt : WireType}
    (hne : bs ≠ []) (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec', nextBs)) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs =
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tail =>
    simp only [List.length_cons]
    conv_lhs => unfold decodeFieldsLoop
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
  | [], f1, f2, rec, _, _ => by cases f1 <;> cases f2 <;> rfl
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
    simp only [List.length_cons]
    conv_lhs => unfold spkDecodeSteps
    rw [hdk]; dsimp only []; rw [hm]; dsimp only []
    have hrest_lt := (decodeKey_some_drop hdk).1
    have hnext_le := (spk_mergeField_some_suffix hm).1
    exact congrArg (1 + ·) (spk_decodeSteps_fuel_irrel nextBs tail.length nextBs.length rec'
      (by simp at hrest_lt; omega) (Nat.le_refl _))

/-! ## 3. `ProstDecodeErrorBoxOwn` Packaging & `drop_glue<DecodeError>` in `CliParseLoadedCtx` -/

theorem prostDecodeErrorBox4_of_inner {block : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {kindBytes : List (BitVec 8)} {cap : Nat} {es : List ProstStackEntry}
    (hk : ProstKindNonOwning kindBytes) (hc : cap ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl

theorem prostDecodeErrorBox4_of_err0 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold CliProstDecodeErr0Own
  exact sepExists_elim fun kb => pure_sepConj_elim_left fun hk =>
    prostDecodeErrorBox4_of_inner hk (by decide)

theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => ?_
  let body : BitVec 64 → SepProp := fun stackPtr =>
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗ ProstStackBufOwn block cap stackPtr es
  exact pure_sepConj_intro_left hbnd.1
    (Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (sepExists_intro body sp))

private theorem prostStackBytes_len : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | _ :: es => by
    simp only [prostStackBytes, prostStackEntryBytes, List.length_append, List.length_cons,
      Carbon.length_leBytes64, prostStackBytes_len es]; omega

private theorem speTag_decode_facts {k : Nat} (hk : k < 11) :
    (speTagBaseWord + BitVec.ofNat 64 k).msb = true ∧
    (speTagBaseWord + BitVec.ofNat 64 k) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k ∧
    decide (11#64 ≤ BitVec.ofNat 64 k) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | _ + 11 => omega

private theorem lsl5_mul32 {cap : Nat} (h : 32 * cap ≤ MAX_MALLOC_REQ) :
    BitVec.ofNat 64 cap <<< 5 = BitVec.ofNat 64 (32 * cap) := by
  have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

local macro "prove_cs_drop" : tactic => `(tactic|
  (repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | simp))

theorem cli_drop_glue_decode_error_in_parse_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (boxPtr : BitVec 64) (maxStackCap physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueDecodeErrorAtom.id) ctx
      (dropGlueDecodeErrorBoxSpec m.Heap m.Block boxPtr maxStackCap physAvail slotsAvail
        m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueDecodeErrorAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  have hven_stack := hpl.no_veneers cliDropGlueDecodeErrorAtom.id 0x44
  have hven_box := hpl.no_veneers cliDropGlueDecodeErrorAtom.id 0x5c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueDecodeErrorBoxSpec]
  sym_open_inv [ProstDecodeErrorBoxOwn, ProstDecodeErrorInnerOwn]
  rcases ‹ProstKindNonOwning kindBytes› with ⟨hkind48, k, hk11, htake8⟩
  subst ‹rb0.x0 = boxPtr›
  have hsplit_kind : ptsTo (rb0.x0 + 24#64) .full kindBytes =
      (ptsToU64 (rb0.x0 + 24#64) .full (speTagBaseWord + BitVec.ofNat 64 k) ∗
       ptsTo (rb0.x0 + 32#64) .full (kindBytes.drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 kindBytes, htake8]
    have h := ptsTo_append (addr := rb0.x0 + 24#64) (dq := .full)
      (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) (bs2 := kindBytes.drop 8)
      (by simp [hkind48])
    rwa [show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)).length = 8 by simp,
      show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega] at h
  sep_rw [Entails.of_eq hsplit_kind]
  obtain ⟨hmsb, hxor, hcs_false⟩ := speTag_decode_facts hk11
  sym_stack_alloc 32; sym_steps to 0x2c; sym_branch hbhs
  · exfalso; rw [hxor, hcs_false] at hbhs; cases hbhs
  · dsimp only [ProstStackBufOwn]
    by_cases hcap_pos : 0 < cap
    · simp only [hcap_pos, ↓reduceIte]
      sym_open_inv as ⟨hesCap, h32Max, hstNe, _, _, hstBnd⟩
      have h63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
      have hc_ne0 : (BitVec.ofNat 64 cap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by omega)).mp hz; omega
      sym_steps to 0x34; sym_branch hcbz
      refine reaches_forget_ptsTo stackPtr (32 * es.length) (by sep_frame; exact Entails.rfl)
        (prostStackBytes_len es) ?_
      refine reaches_merge_uninit stackPtr (32 * es.length) (32 * cap - 32 * es.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show 32 * es.length + (32 * cap - 32 * es.length) = 32 * cap by omega]
      sym_steps; rw [lsl5_mul32 h32Max]
      sym_call (dealloc_no_refund_in_runtime_ctx m stackPtr (32 * cap) physAvail slotsAvail hdpl hrt hm)
      sym_steps to 0x5c; sym_stack_free
      refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_niche_tail (rb0.x0 + 24#64) _ 48
        (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (by simp [hkind48]) ?_
      refine reaches_merge_uninit rb0.x0 24 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      exact Reaches.mono_post (fun _ => by simp only [Carbon.emp_sepConj]; exact Entails.rfl)
        (reaches_finish_tail_dealloc (R := emp) m rb0 rbTail rb0.x0 72 physAvail slotsAvail
          (32 + m.freeStackNeed) hdpl hrt hm hsp0 (by omega) rfl (by prove_cs_drop)
          ⟨‹rb0.x0 ≠ 0#64›, rfl⟩ (by sep_frame))
    · have hc0 : cap = 0 := by omega
      subst hc0; simp only [Nat.lt_irrefl, ↓reduceIte]; sym_open_inv as ⟨_, _⟩
      sym_steps to 0x5c; sym_stack_free
      refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_niche_tail (rb0.x0 + 24#64) _ 48
        (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (by simp [hkind48]) ?_
      refine reaches_merge_uninit rb0.x0 24 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      exact Reaches.mono_post (fun _ => by simp only [Carbon.emp_sepConj]; exact Entails.rfl)
        (reaches_finish_tail_dealloc (R := emp) m rb0 rbTail rb0.x0 72 physAvail slotsAvail
          (32 + m.freeStackNeed) hdpl hrt hm hsp0 (by omega) rfl (by prove_cs_drop)
          ⟨‹rb0.x0 ≠ 0#64›, rfl⟩ (by sep_frame))

/-! ## 4. Stack-Frame Invariants & Shared Epilogues (`+0x290`, `+0x288`, `+0x174`) -/

@[expose] def SpkSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 224#64 ∧
  r.x29 = (rb.sp - 224#64) + 160#64 ∧
  r.x19 = rb.x0 ∧
  r.x24 = (rb.sp - 224#64) + 16#64 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
             x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }

theorem spkSavedRegs_step {rb r1 r2 : MachineRegs}
    (hs : SpkSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 224#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : r2.x19 = rb.x0 := by rfl)
    (hx24 : r2.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    SpkSavedRegs rb r2 :=
  ⟨hsp, hx29, hx19, hx24, CalleeSavedPreserved.trans hs.2.2.2.2 hnext⟩

theorem spkSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : SpkSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : rMid.x19 = rb.x0 := by rfl)
    (hx24 : rMid.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    SpkSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, _, _, hcs⟩
  exact ⟨hsp, hx29, hx19, hx24, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl,
    x25_eq := hmid.x25_eq.trans hcs.x25_eq, x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq, x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := rfl,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem spk_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : SpkSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧
      rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧
      rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧
      rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧
      rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, _, _, hcs⟩; rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24,
    x25_eq := hx25.trans hcs.x25_eq, x26_eq := hx26.trans hcs.x26_eq,
    x27_eq := hx27.trans hcs.x27_eq, x28_eq := hx28.trans hcs.x28_eq,
    x29_eq := hx29, sp_eq := hsp,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq,
    d10_eq := s10.trans hcs.d10_eq, d11_eq := s11.trans hcs.d11_eq,
    d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

@[expose] def SpkSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def SpkFieldsStackOwn (block : BitVec 64 → Nat → SepProp)
    (sp0 : BitVec 64) (rec : SignedPreKeyRecordStructure) : SepProp :=
  RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗
  RustVecU8Own block (sp0 + 40#64) .full rec.privateKey ∗
  RustVecU8Own block (sp0 + 64#64) .full rec.signature ∗
  ptsToU64 (sp0 + 88#64) .full rec.timestamp ∗
  ptsToU32 (sp0 + 96#64) .full rec.id ∗
  ptsToUninit (sp0 + 100#64) 4

@[expose] def SpkDecodePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
      (SignedPreKeyDecodeResultOwn m.Block sretPtr opt ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap physOut slotsOut)

theorem spk_sub224_bound {rb : MachineRegs} {n : Nat} (hsp224 : 224 + n ≤ rb.sp.toNat) :
    (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt
  rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 224 + 224 ≤ 2 ^ 64; omega

theorem spk_off_eq (sp0 : BitVec 64) :
    (sp0 + 160#64) - 56#64 = sp0 + 104#64 ∧
    (sp0 + 160#64) - 48#64 = sp0 + 112#64 ∧
    (sp0 + 160#64) - 40#64 = sp0 + 120#64 ∧
    (sp0 + 160#64) - 39#64 = sp0 + 121#64 ∧
    (sp0 + 16#64) + 24#64 = sp0 + 40#64 ∧
    (sp0 + 16#64) + 48#64 = sp0 + 64#64 ∧
    (sp0 + 16#64) + 64#64 = sp0 + 80#64 ∧
    (sp0 + 16#64) + 80#64 = sp0 + 96#64 ∧
    (sp0 + 16#64) + 8#64 = sp0 + 24#64 ∧
    (sp0 + 16#64) + 16#64 = sp0 + 32#64 ∧
    (sp0 + 40#64) + 8#64 = sp0 + 48#64 ∧
    (sp0 + 40#64) + 16#64 = sp0 + 56#64 ∧
    (sp0 + 64#64) + 8#64 = sp0 + 72#64 ∧
    (sp0 + 64#64) + 16#64 = sp0 + 80#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem spk_uninit_split (base : BitVec 64) (a b total : Nat)
    (hle : a + b ≤ total) (hbd : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h1 : total - a = b + (total - (a + b)) := by omega
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [h1, ptsToUninit_add (by omega), h2]

theorem spk_reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (addr : BitVec 64) (n : Nat)
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (show ctx ∗ regsOwn r ∗ rest ⊢ ptsToUninit addr n ∗ (ctx ∗ regsOwn r ∗ F) by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm)) ?_
  exact Reaches.materialize_uninit addr n fun bs hbs =>
    Reaches.mono_pre (by sep_perm) (hk bs hbs)

theorem spk_reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : rest ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr n ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  rw [← hlen] at hk
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
      (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)) hk

private theorem spk_vec_buf_clear (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (if cap = 0 then emp
     else ptsTo bufPtr .full v ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
        else emp)) ⊢
    |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  by_cases hc0 : cap = 0
  · simp only [hc0, ↓reduceIte]; exact Carbon.bupd_intro _
  · simp only [hc0, ↓reduceIte]
    have hm : (ptsToUninit bufPtr v.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
        ptsToUninit bufPtr cap := by
      have hu := ptsToUninit_add (addr := bufPtr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu
      exact Entails.of_eq hu.symm
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr v))
      (Entails.trans (bupd_frame_r _ _) (Carbon.bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block bufPtr cap) hm)

theorem spk_reaches_clear_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hextract : rest ⊢
      (if cap = 0 then emp
       else ptsTo bufPtr .full v ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
          else emp)) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (spk_vec_buf_clear block bufPtr cap v hle hbd))
    (bupd_frame_r _ F)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
      (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)) hk

theorem spk_reaches_open_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ RustVecU8Own block vp .full bs ∗ F)
    (hk : ∀ (cap : Nat) (ptr : BitVec 64),
      vp.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 →
      ptr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        ((ptsToU64 vp .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vp + 8#64) .full ptr ∗
          ptsToU64 (vp + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp else ptsTo ptr .full bs ∗
            (if (Dfrac.full : Dfrac) = .full then
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap
             else emp))) ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  sym_open_inv [RustVecU8Own] as ⟨cap, ptr, h1, h2, h3, h4, h5⟩
  exact Reaches.mono_pre (by sep_perm) (hk cap ptr h1 h2 h3 h4 h5)

end LibsignalBinary.Proofs.Cli.ParseProstDecode1a
