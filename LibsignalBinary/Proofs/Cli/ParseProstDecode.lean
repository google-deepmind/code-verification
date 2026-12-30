/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseProstDecode1Decomp
import GeneratedLean.VDec.CliV5ParseProstDecode2Decomp
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `SignedPreKeyRecordStructure::decode` & `decode_kyber_pre_key` (`Cli.ParseProstDecode`)

ProofLib V5 verification of `signed_pre_key_decode_atom_ok`,
`decode_kyber_pre_key_full_atom_ok`, and `decode_kyber_pre_key_nonempty_atom_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId wpBlockTerm wpOps wpTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr2)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType recursionLimit decodeVarint decodeKey
  skipField mergeBytes mergeUint32)
open CryptoVerification.RecordCodecs (decodeFieldsLoop skipUnknown le64 mergeFixed64
  SignedPreKeyRecordStructure KyberPreKeyRecord)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord RustVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProstPushBudgetOk ProstGrowBudgetOk
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostGrowPhysAfter prostGrowSlotsAfter
  prostRawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (drop_chain suffix_of_drop_k decodeKey_some_drop
  skipField_some_suffix ptsTo_split_at_drop key_and7_toNat key_hi32_iff)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn CliProstDecodeErr0Own
  cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz prostKindNonOwning_of_word
  ptsToU64_pair_eq decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok
  cli_prost_skip_field_atom_ok cli_prost_bytes_merge_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bytesMergeStepPhys cliBytesMergeSubStack)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (dealloc_no_refund_in_runtime_ctx
  cli_drop_glue_decode_error_box_of_code ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps
  decodeKyberPreKeySpec)
open LibsignalBinary.Generated.Cli (
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom)
open GeneratedLean.VDec.CliV5ParseProstDecode1Decomp (cliParseProstDecode1_cc
  cliParseProstDecode1_ccTable cliParseProstDecode1_hints cliParseProstDecode1_l2
  cliParseProstDecode1_lowerSoundWith)
open GeneratedLean.VDec.CliV5ParseProstDecode2Decomp (cliParseProstDecode2_cc
  cliParseProstDecode2_ccTable cliParseProstDecode2_hints cliParseProstDecode2_l2
  cliParseProstDecode2_lowerSoundWith)

abbrev cliSignedPreKeyDecodeAtom :=
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom

abbrev cliDecodeKyberPreKeyAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom

/-! ## 1. Specs, Stack/Heap Budgets, & Pure Fuel/Suffix Lemmas -/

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

@[expose] def spkLoopPhys (k : Nat) : Nat := (4 * k + 4) * IO_STEP_PHYS
@[expose] def spkLoopSlots (k : Nat) : Nat := (4 * k + 4) * IO_STEP_SLOTS

private theorem spkLoop_le_decodeSpk {k : Nat} (hle : k ≤ 5) :
    spkLoopPhys k ≤ DECODE_SPK_PHYS ∧ spkLoopSlots k ≤ DECODE_SPK_SLOTS :=
  ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

private theorem spkBytesMergeStepPhys_le_two_ioStep {n : Nat} (hle : n ≤ FILE_CAP) :
    Nat.max 1081344 (Arm64.Process.pageAlignUp (Nat.max 72 (2 * n) + 20) + 16384) ≤
      2 * IO_STEP_PHYS ∧ Nat.max 72 (2 * n) ≤ MAX_MALLOC_REQ := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize FILE_CAP IO_STEP_PHYS MAX_MALLOC_REQ at *
  have hmax : Nat.max 72 (2 * n) ≤ 4194304 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- `AbiSpec` for `<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`). -/
@[expose] def signedPreKeyDecodeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + spkDecodeSubStack m
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ FILE_CAP ∧
      spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail ∧
      spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SignedPreKeyDecodeResultOwn m.Block sretPtr
      (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
           (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs))

/-- Full `AbiSpec` for `libsignal_cli::stores::decode_kyber_pre_key` (`33i`). -/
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

attribute [local irreducible] spkDecodeSubStack cliBytesMergeSubStack

private theorem leBytes64_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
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

private theorem mergeBytes_some_suffix {wt : WireType} {bs val nextBs : List (BitVec 8)}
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
        exact ⟨rfl, by omega, by rw [hdrop, List.drop_drop]; congr 1; rw [List.length_drop]; omega⟩
  · simp [hwt] at hok

private theorem spk_mergeField_some_suffix {rec rec' : SignedPreKeyRecordStructure}
    {tag : Nat} {wt : WireType} {bs nextBs : List (BitVec 8)}
    (hok : SignedPreKeyRecordStructure.mergeField rec tag wt bs = some (rec', nextBs)) :
    nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold SignedPreKeyRecordStructure.mergeField at hok
  match tag with
  | 1 =>
    unfold mergeUint32 at hok; by_cases hwt : wt = .varint
    · subst hwt; cases hd : decodeVarint bs with
      | none => simp [hd] at hok
      | some p =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hd, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩
        obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 p.1 p.2 hd
        exact suffix_of_drop_k hkle hdrop
    · simp [hwt] at hok
  | 2 | 3 | 4 =>
    cases hm : mergeBytes wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; have hs := mergeBytes_some_suffix hm; exact ⟨by omega, hs.2.2⟩
  | 5 =>
    unfold mergeFixed64 at hok; by_cases hwt : wt = .sixtyFourBit
    · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
      match bs with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩; exact suffix_of_drop_k (k := 8) (by simp) rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
      | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => cases hok
    · simp [hwt] at hok
  | 0 | _ + 6 =>
    dsimp only [skipUnknown] at hok
    cases hs : skipField (2 * bs.length + 2) recursionLimit _ wt bs with
    | none => rw [hs] at hok; simp at hok
    | some _ =>
      rw [hs] at hok; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; exact skipField_some_suffix hs

private theorem spk_fuel_irrel :
    ∀ (bs : List (BitVec 8)) (f1 f2 : Nat) (rec : SignedPreKeyRecordStructure),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f1 rec bs =
        decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f2 rec bs ∧
      spkDecodeSteps f1 rec bs = spkDecodeSteps f2 rec bs
  | [], f1, f2, _, _, _ => by cases f1 <;> cases f2 <;> exact ⟨rfl, rfl⟩
  | _ :: _, 0, _, _, h1, _ => by simp at h1
  | _ :: _, _ + 1, 0, _, _, h2 => by simp at h2
  | b :: rest0, f1 + 1, f2 + 1, rec, h1, h2 => by
    unfold decodeFieldsLoop spkDecodeSteps
    cases hdk : decodeKey (b :: rest0) with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩
      have hrest_lt := (decodeKey_some_drop hdk).1
      dsimp only []
      cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => exact ⟨rfl, rfl⟩
      | some q =>
        have hlt := Nat.lt_of_le_of_lt (spk_mergeField_some_suffix hm).1 hrest_lt
        have ih := spk_fuel_irrel q.2 f1 f2 q.1 (by simp at h1 hlt ⊢; omega) (by simp at h2 hlt ⊢; omega)
        exact ⟨ih.1, congrArg (1 + ·) ih.2⟩

private theorem spk_step_none {bs : List (BitVec 8)} {rec : SignedPreKeyRecordStructure}
    (hne : bs ≠ []) (hnone : match decodeKey bs with
      | none => True | some ((t, w), r) => SignedPreKeyRecordStructure.mergeField rec t w r = none) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs = none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tl =>
    simp only [List.length_cons]; unfold decodeFieldsLoop
    cases hdk : decodeKey (b :: tl) with
    | none => rfl
    | some p => simp only [hdk] at hnone; dsimp only []; rw [hnone]

private theorem spk_step_ok {bs rest nextBs : List (BitVec 8)}
    {rec rec' : SignedPreKeyRecordStructure} {tag : Nat} {wt : WireType}
    (hne : bs ≠ []) (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec', nextBs)) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs =
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
    spkDecodeSteps bs.length rec bs = 1 + spkDecodeSteps nextBs.length rec' nextBs := by
  rcases bs with _ | ⟨b, tail⟩
  · exact absurd rfl hne
  · simp only [List.length_cons]
    have h1 : decodeFieldsLoop SignedPreKeyRecordStructure.mergeField (tail.length + 1) rec (b :: tail) =
        decodeFieldsLoop SignedPreKeyRecordStructure.mergeField tail.length rec' nextBs := by
      conv_lhs => unfold decodeFieldsLoop; simp [hdk, hm]
    have h2 : spkDecodeSteps (tail.length + 1) rec (b :: tail) = 1 + spkDecodeSteps tail.length rec' nextBs := by
      conv_lhs => unfold spkDecodeSteps; simp [hdk, hm]
    have hrest_lt := (decodeKey_some_drop hdk).1
    have hnext_le := (spk_mergeField_some_suffix hm).1
    have hf := spk_fuel_irrel nextBs tail.length nextBs.length rec' (by simp at hrest_lt; omega) (Nat.le_refl _)
    exact ⟨h1.trans hf.1, h2.trans (congrArg (1 + ·) hf.2)⟩

private theorem spk_decodeSteps_pos {bs : List (BitVec 8)} (rec : SignedPreKeyRecordStructure)
    (hne : bs ≠ []) : 1 ≤ spkDecodeSteps bs.length rec bs := by
  rcases bs with _ | ⟨b, tail⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, spkDecodeSteps]; split
    · omega
    · split <;> omega

/-! ## 2. Pure & Separation-Logic Packaging Helpers -/

private abbrev VecBufOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private abbrev VecHdrOwn (vp ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 vp .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vp + 8#64) .full ptr ∗
  ptsToU64 (vp + 16#64) .full (BitVec.ofNat 64 bs.length)

private abbrev FreeSlotOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat) :
    SepProp :=
  if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap

private theorem id_pad4_append (p : BitVec 64) (id : BitVec 32) (pad4 : List (BitVec 8))
    (hpad4 : pad4.length = 4) :
    ptsTo p .full (leBytes32 id ++ pad4) = (ptsToU32 p .full id ∗ ptsTo (p + 4#64) .full pad4) := by
  unfold ptsToU32
  simpa [show (leBytes32 id).length = 4 by simp] using
    ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 id) (bs2 := pad4) (by simp [hpad4])

private theorem leBytes64_word64_id_pad4 (id : BitVec 32) (pad4 : List (BitVec 8))
    (hpad4 : pad4.length = 4) :
    leBytes64 (word64OfBytesLE (leBytes32 id ++ pad4) 0) = leBytes32 id ++ pad4 := by
  have hl8 : (leBytes32 id ++ pad4).length = 8 := by simp [hpad4]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem pack_rustVecU8 (block : BitVec 64 → Nat → SepProp) (vp ptr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hvp_bd : vp.toNat + 24 ≤ 2 ^ 64)
    (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hpne : ptr ≠ 0#64)
    (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (VecHdrOwn vp ptr cap bs ∗ VecBufOwn block ptr cap bs) ⊢ RustVecU8Own block vp .full bs := by
  unfold RustVecU8Own; dsimp only [VecHdrOwn, VecBufOwn]
  refine (Entails.trans ?_ (sepExists_intro _ cap))
  refine (Entails.trans ?_ (sepExists_intro _ ptr))
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvp_bd, hle, hc63, hpne, hbd⟩ (by sep_perm)

private theorem pack_spk_record (block : BitVec 64 → Nat → SepProp)
    (p ptr1 ptr2 ptr3 : BitVec 64) (cap1 cap2 cap3 : Nat) (rec : SignedPreKeyRecordStructure)
    (pad4 : List (BitVec 8)) (hp_bd : p.toNat + 88 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hle1 : rec.publicKey.length ≤ cap1) (hc1 : cap1 < 2 ^ 63) (hp1 : ptr1 ≠ 0#64) (hb1 : ptr1.toNat + cap1 ≤ 2 ^ 64)
    (hle2 : rec.privateKey.length ≤ cap2) (hc2 : cap2 < 2 ^ 63) (hp2 : ptr2 ≠ 0#64) (hb2 : ptr2.toNat + cap2 ≤ 2 ^ 64)
    (hle3 : rec.signature.length ≤ cap3) (hc3 : cap3 < 2 ^ 63) (hp3 : ptr3 ≠ 0#64) (hb3 : ptr3.toNat + cap3 ≤ 2 ^ 64) :
    (VecHdrOwn p ptr1 cap1 rec.publicKey ∗ VecBufOwn block ptr1 cap1 rec.publicKey ∗
     VecHdrOwn (p + 24#64) ptr2 cap2 rec.privateKey ∗ VecBufOwn block ptr2 cap2 rec.privateKey ∗
     VecHdrOwn (p + 48#64) ptr3 cap3 rec.signature ∗ VecBufOwn block ptr3 cap3 rec.signature ∗
     ptsToU64 (p + 72#64) .full rec.timestamp ∗ ptsToU32 (p + 80#64) .full rec.id ∗
     ptsTo (p + 84#64) .full pad4) ⊢ SignedPreKeyRecordStructureOwn block p .full rec := by
  have hv1 := pack_rustVecU8 block p ptr1 cap1 rec.publicKey (by omega) hle1 hc1 hp1 hb1
  have hv2 := pack_rustVecU8 block (p + 24#64) ptr2 cap2 rec.privateKey (by bv_omega) hle2 hc2 hp2 hb2
  have hv3 := pack_rustVecU8 block (p + 48#64) ptr3 cap3 rec.signature (by bv_omega) hle3 hc3 hp3 hb3
  unfold SignedPreKeyRecordStructureOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hp_bd, hpad4⟩ ?_; sep_rw [hv1, hv2, hv3]; sep_perm

private theorem ptsToU64_pair_eq_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes128 (b ++ a)) := by
  rw [ProofLib.Core.V5.leBytes128_append64 b a, ptsToU64_pair_eq]

private theorem wpProgOps_call_materialize_at {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {Pre R : SepProp} (addr : BitVec 64) (len : Nat)
    (hPull : Pre ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hPull
    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall P ext cfg ab (fun o _ => onExit o) sym cc argVars rest env k).elim_uninit
      addr len R hCont)

private theorem ctx_entails_veneers {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans ((Entails.of_eq (AtomSep.emp_sepConj ctx).symm).trans (AtomSep.sepConj_elim_left emp ctx))
    (atomVeneersLoaded_of_noVeneers hno)

private theorem entails_open_vec {block : BitVec 64 → Nat → SepProp}
    {vp : BitVec 64} {bs : List (BitVec 8)} {F Q : SepProp}
    (hk : ∀ (cap : Nat) (ptr : BitVec 64),
      vp.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 → ptr.toNat + cap ≤ 2 ^ 64 →
      ((VecHdrOwn vp ptr cap bs ∗ VecBufOwn block ptr cap bs) ∗ F) ⊢ Q) :
    (RustVecU8Own block vp .full bs ∗ F) ⊢ Q := by
  unfold RustVecU8Own
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun cap => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun ptr => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_)
  exact Entails.trans (by dsimp only [VecHdrOwn, VecBufOwn]; simp only [↓reduceIte]; sep_perm) (hk cap ptr h1 h2 h3 h4 h5)

private theorem entails_open_3vecs {block : BitVec 64 → Nat → SepProp}
    {base : BitVec 64} {v1 v2 v3 : List (BitVec 8)} {F Q : SepProp}
    (hk : ∀ (cap1 : Nat) (ptr1 : BitVec 64) (cap2 : Nat) (ptr2 : BitVec 64) (cap3 : Nat) (ptr3 : BitVec 64),
      v1.length ≤ cap1 → cap1 < 2 ^ 63 → ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      v2.length ≤ cap2 → cap2 < 2 ^ 63 → ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      v3.length ≤ cap3 → cap3 < 2 ^ 63 → ptr3 ≠ 0#64 → ptr3.toNat + cap3 ≤ 2 ^ 64 →
      (VecHdrOwn base ptr1 cap1 v1 ∗ VecBufOwn block ptr1 cap1 v1 ∗
       VecHdrOwn (base + 24#64) ptr2 cap2 v2 ∗ VecBufOwn block ptr2 cap2 v2 ∗
       VecHdrOwn (base + 48#64) ptr3 cap3 v3 ∗ VecBufOwn block ptr3 cap3 v3 ∗ F) ⊢ Q) :
    (RustVecU8Own block base .full v1 ∗ RustVecU8Own block (base + 24#64) .full v2 ∗
     RustVecU8Own block (base + 48#64) .full v3 ∗ F) ⊢ Q := by
  refine entails_open_vec fun c1 p1 _ l1 hc1 hp1 hb1 => ?_
  have h2 := entails_open_vec (block := block) (vp := base + 24#64) (bs := v2)
    (F := VecHdrOwn base p1 c1 v1 ∗ VecBufOwn block p1 c1 v1 ∗ RustVecU8Own block (base + 48#64) .full v3 ∗ F)
    fun c2 p2 _ l2 hc2 hp2 hb2 => by
      have h3 := entails_open_vec (block := block) (vp := base + 48#64) (bs := v3)
        (F := VecHdrOwn base p1 c1 v1 ∗ VecBufOwn block p1 c1 v1 ∗
              VecHdrOwn (base + 24#64) p2 c2 v2 ∗ VecBufOwn block p2 c2 v2 ∗ F)
        fun c3 p3 _ l3 hc3 hp3 hb3 =>
          Entails.trans (by sep_perm) (hk c1 p1 c2 p2 c3 p3 l1 hc1 hp1 hb1 l2 hc2 hp2 hb2 l3 hc3 hp3 hb3)
      exact Entails.trans (by sep_perm) h3
  exact Entails.trans (by sep_perm) h2

private theorem entails_open_spk_record {block : BitVec 64 → Nat → SepProp}
    {base : BitVec 64} {rec : SignedPreKeyRecordStructure} {F Q : SepProp}
    (hk : ∀ (pad4 : List (BitVec 8)) (cap1 : Nat) (ptr1 : BitVec 64)
        (cap2 : Nat) (ptr2 : BitVec 64) (cap3 : Nat) (ptr3 : BitVec 64),
      base.toNat + 88 ≤ 2 ^ 64 → pad4.length = 4 →
      rec.publicKey.length ≤ cap1 → cap1 < 2 ^ 63 → ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      rec.privateKey.length ≤ cap2 → cap2 < 2 ^ 63 → ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      rec.signature.length ≤ cap3 → cap3 < 2 ^ 63 → ptr3 ≠ 0#64 → ptr3.toNat + cap3 ≤ 2 ^ 64 →
      (VecHdrOwn base ptr1 cap1 rec.publicKey ∗ VecBufOwn block ptr1 cap1 rec.publicKey ∗
       VecHdrOwn (base + 24#64) ptr2 cap2 rec.privateKey ∗ VecBufOwn block ptr2 cap2 rec.privateKey ∗
       VecHdrOwn (base + 48#64) ptr3 cap3 rec.signature ∗ VecBufOwn block ptr3 cap3 rec.signature ∗
       ptsToU64 (base + 72#64) .full rec.timestamp ∗ ptsToU32 (base + 80#64) .full rec.id ∗
       ptsTo (base + 84#64) .full pad4 ∗ F) ⊢ Q) :
    (SignedPreKeyRecordStructureOwn block base .full rec ∗ F) ⊢ Q := by
  unfold SignedPreKeyRecordStructureOwn
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun pad4 => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hbd, hpad4⟩ => ?_)
  have h3 := entails_open_3vecs (block := block) (base := base)
    (v1 := rec.publicKey) (v2 := rec.privateKey) (v3 := rec.signature)
    (F := ptsToU64 (base + 72#64) .full rec.timestamp ∗ ptsToU32 (base + 80#64) .full rec.id ∗
          ptsTo (base + 84#64) .full pad4 ∗ F)
    fun c1 p1 c2 p2 c3 p3 l1 hc1 hp1 hb1 l2 hc2 hp2 hb2 l3 hc3 hp3 hb3 =>
      Entails.trans (by sep_perm) (hk pad4 c1 p1 c2 p2 c3 p3 hbd hpad4 l1 hc1 hp1 hb1 l2 hc2 hp2 hb2 l3 hc3 hp3 hb3)
  exact Entails.trans (by sep_perm) h3

private theorem pack_ptsTo_u64_tail (p w : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length ≤ 2 ^ 64 - 8) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail)
    (by simp only [AtomSep.length_leBytes64]; omega)
  rw [show (leBytes64 w).length = 8 by simp] at h; exact h.symm

private theorem pack_kind_u64_u8_u8_tail (p w : BitVec 64) (b0 b1 : BitVec 8)
    (pad38 : List (BitVec 8)) (hp : pad38.length = 38) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗
      ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) =
      ptsTo p .full (leBytes64 w ++ ([b0] ++ ([b1] ++ pad38))) := by
  have h1 := ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad38) (by simp [hp])
  have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1] ++ pad38) (by simp [hp])
  have h3 := pack_ptsTo_u64_tail p w ([b0] ++ ([b1] ++ pad38)) (by simp [hp])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h3, ← h1, ← h2]

private theorem pack_kind_u64_u16_tail (p w : BitVec 64) (u16 : BitVec 16)
    (pad38 : List (BitVec 8)) (hp : pad38.length = 38) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full (Arm64.leBytes16 u16) ∗
      ptsTo (p + 10#64) .full pad38) =
      ptsTo p .full (leBytes64 w ++ (Arm64.leBytes16 u16 ++ pad38)) := by
  have h16 : (Arm64.leBytes16 u16).length = 2 := by simp [Arm64.leBytes16]
  have h1 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := Arm64.leBytes16 u16) (bs2 := pad38) (by omega)
  have h2 := pack_ptsTo_u64_tail p w (Arm64.leBytes16 u16 ++ pad38) (by simp [h16, hp])
  rw [h16, show (p + 8#64) + BitVec.ofNat 64 2 = p + 10#64 by bv_omega] at h1
  rw [← h2, ← h1]

private theorem rustVecU8Own_nil (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64)
    (hbd : vp.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vp .full 0#64 ∗ ptsToU64 (vp + 8#64) .full 1#64 ∗ ptsToU64 (vp + 16#64) .full 0#64) ⊢
      RustVecU8Own block vp .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl 0, by decide, by decide, by decide⟩ Entails.rfl

private theorem prostDecodeErrorBox4_of_inner {block : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {kindBytes : List (BitVec 8)} {cap : Nat} {es : List ProstStackEntry}
    (hk : ProstKindNonOwning kindBytes) (hc : cap ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl

private theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  conv_lhs => unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => pure_sepConj_intro_left hbnd.1 ?_
  unfold ProstDecodeErrorInnerOwn
  refine Entails.trans ?_ (sepExists_intro _ sp)
  exact pure_sepConj_intro_left hbnd Entails.rfl

private theorem vecBufOwn_to_freeSlotOwn {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {cap : Nat} {v : List (BitVec 8)}
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    VecBufOwn block ptr cap v ⊢ |==> FreeSlotOwn block ptr cap := by
  dsimp only [VecBufOwn, FreeSlotOwn]
  by_cases hc0 : cap = 0
  · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
  · simp only [hc0, ↓reduceIte]
    have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
    rw [show v.length + (cap - v.length) = cap by omega] at hu
    exact (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v)).trans
      ((bupd_frame_r _ _).trans (AtomSep.bupd_mono
        ((Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm).trans (sepConj_mono_left _ (Entails.of_eq hu.symm)))))

private theorem ofNat64_ne_zero_of_lt63 {c : Nat} (hne : c ≠ 0) (hlt : c < 2 ^ 63) :
    (BitVec.ofNat 64 c == 0#64) = false :=
  Bool.eq_false_iff.mpr fun hz => hne ((ofNat64_eq_zero_iff (by omega)).mp hz)

private theorem key_hi32_ne_iff {key : BitVec 64} :
    (key >>> 32 != 0#64) = true ↔ 2 ^ 32 ≤ key.toNat := by
  rw [bne_iff_ne]; constructor
  · intro h; by_contra hlt; exact h (beq_iff_eq.mp (key_hi32_iff.mpr (by omega)))
  · intro hge heq; have := key_hi32_iff.mp (beq_iff_eq.mpr heq); omega

private theorem spk_bm_budget {stepPhys curSteps paCur saCur physOut slotsOut : Nat}
    (hstep : stepPhys ≤ 2 * IO_STEP_PHYS) (hpos : 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * stepPhys ≤ paCur ∧ 72 ≤ saCur ∧ IO_STEP_PHYS ≤ paCur - 2 * stepPhys ∧
    IO_STEP_SLOTS ≤ saCur - 72 ∧ physOut ≤ paCur - 2 * stepPhys - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - 72 - IO_STEP_SLOTS ∧
    (∀ nextSteps, nextSteps + 1 ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur - 2 * stepPhys ∧ spkLoopSlots nextSteps ≤ saCur - 72 ∧
      physOut ≤ (paCur - 2 * stepPhys) - spkLoopPhys nextSteps ∧
      slotsOut ≤ (saCur - 72) - spkLoopSlots nextSteps) := by
  have h5p : 5 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have h5s : 5 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  have : IO_STEP_SLOTS = 36 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hlt1 => ?_⟩
  have hdp : spkLoopPhys nextSteps + 4 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := by
    unfold spkLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hds : spkLoopSlots nextSteps + 4 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := by
    unfold spkLoopSlots; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem spk_step1_budget {curSteps paCur saCur physOut slotsOut : Nat}
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * IO_STEP_PHYS ≤ paCur ∧ 2 * IO_STEP_SLOTS ≤ saCur ∧
    physOut ≤ paCur - 2 * IO_STEP_PHYS ∧ slotsOut ≤ saCur - 2 * IO_STEP_SLOTS ∧
    mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - mallocPhysCost 72 ∧ IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72 ∧
    physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS ∧ slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS ∧
    physOut ≤ paCur - mallocPhysCost 72 ∧ slotsOut ≤ saCur - mallocSlotsCost 72 ∧
    (∀ nextSteps, nextSteps ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur ∧ spkLoopSlots nextSteps ≤ saCur ∧
      physOut ≤ paCur - spkLoopPhys nextSteps ∧ slotsOut ≤ saCur - spkLoopSlots nextSteps) := by
  have h2p : 2 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have h2s : 2 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hle => ?_⟩
  have hdp : spkLoopPhys nextSteps ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have hds : spkLoopSlots nextSteps ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem ptsTo_split_tail72 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 72) :
    ∃ (w0 w1 w2 w3 w4 w5 w7 : BitVec 64) (q6 : BitVec 128),
      ptsTo base .full bs =
        (ptsToU64 base .full w0 ∗
         ptsToU64 (base + 8#64) .full w1 ∗
         ptsToU64 (base + 16#64) .full w2 ∗
         ptsToU64 (base + 24#64) .full w3 ∗
         ptsToU64 (base + 32#64) .full w4 ∗
         ptsToU64 (base + 40#64) .full w5 ∗
         ptsTo (base + 48#64) .full (leBytes128 q6) ∗
         ptsToU64 (base + 64#64) .full w7) := by
  have h64 : ∀ (l : List (BitVec 8)), l.length = 8 → l = leBytes64 (word64OfBytesLE l 0) := fun l hl => by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have h128 : ∀ (l : List (BitVec 8)), l.length = 16 → l = leBytes128 (word128OfBytesLE l 0) := fun l hl => by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have hsplit : ∀ (p : BitVec 64) (l : List (BitVec 8)) (k : Nat), k ≤ l.length → l.length ≤ 2 ^ 64 →
      ptsTo p .full l = (ptsTo p .full (l.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (l.drop k)) := by
    intro p l k hkl h64'
    conv_lhs => rw [← List.take_append_drop k l]
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := l.take k) (bs2 := l.drop k)
      (by simp [List.length_take, List.length_drop]; omega)
    simpa [List.length_take, Nat.min_eq_left hkl] using h
  refine ⟨word64OfBytesLE (bs.take 8) 0, word64OfBytesLE ((bs.drop 8).take 8) 0,
    word64OfBytesLE ((bs.drop 16).take 8) 0, word64OfBytesLE ((bs.drop 24).take 8) 0,
    word64OfBytesLE ((bs.drop 32).take 8) 0, word64OfBytesLE ((bs.drop 40).take 8) 0,
    word64OfBytesLE (bs.drop 64) 0, word128OfBytesLE ((bs.drop 48).take 16) 0, ?_⟩
  rw [hsplit base bs 8 (by omega) (by omega),
      hsplit (base + 8#64) (bs.drop 8) 8 (by simp; omega) (by simp; omega),
      hsplit (base + 8#64 + 8#64) ((bs.drop 8).drop 8) 8 (by simp; omega) (by simp; omega),
      hsplit (base + 8#64 + 8#64 + 8#64) (((bs.drop 8).drop 8).drop 8) 8 (by simp; omega) (by simp; omega),
      hsplit (base + 8#64 + 8#64 + 8#64 + 8#64) ((((bs.drop 8).drop 8).drop 8).drop 8) 8 (by simp; omega) (by simp; omega),
      hsplit (base + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8) 8 (by simp; omega) (by simp; omega),
      hsplit (base + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 16 (by simp; omega) (by simp; omega)]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, ptsToU64]
  rw [← h64 (bs.take 8) (by simp; omega), ← h64 ((bs.drop 8).take 8) (by simp; omega),
      ← h64 ((bs.drop 16).take 8) (by simp; omega), ← h64 ((bs.drop 24).take 8) (by simp; omega),
      ← h64 ((bs.drop 32).take 8) (by simp; omega), ← h64 ((bs.drop 40).take 8) (by simp; omega),
      ← h128 ((bs.drop 48).take 16) (by simp; omega), ← h64 (bs.drop 64) (by simp; omega)]

/-! ## 3. `SignedPreKeyRecordStructure::decode` (ProofLib V5) -/

private def spkProg : MidProg :=
  MidProg.add MidProg.empty 12 { fn := cliParseProstDecode1_l2, cc := 0, abPred := fun _ => True }

private def SpkFieldsStackOwn (block : BitVec 64 → Nat → SepProp) (sp0 : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (pad4 : List (BitVec 8)) : SepProp :=
  RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗
  RustVecU8Own block (sp0 + 40#64) .full rec.privateKey ∗
  RustVecU8Own block (sp0 + 64#64) .full rec.signature ∗
  ptsToU64 (sp0 + 88#64) .full rec.timestamp ∗
  ptsToU32 (sp0 + 96#64) .full rec.id ∗ ptsTo (sp0 + 100#64) .full pad4

private abbrev SpkPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (opt : Option SignedPreKeyRecordStructure) (physOut slotsOut : Nat) : List Val → SepProp :=
  fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseProstDecode1_l2.allocas ab ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
      SignedPreKeyDecodeResultOwn m.Block sretPtr opt ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut)

private abbrev wpSpk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (physOut slotsOut : Nat) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased spkProg ext cfg (fun o _ => onExit o))
    .erased ext cfg cliParseProstDecode1_l2 ab
    (SpkPost m ab sretPtr slicePtr dqSlice bs opt physOut slotsOut)
    (SpkPost m ab sretPtr slicePtr dqSlice bs opt physOut slotsOut)
    (fun o _ => onExit o) blkId args

private abbrev spkBytesSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat) :=
  mkV4GprSpec 1 3 1
    (fun xs =>
      ⌜xs.length = 3 ∧ xs[0]!.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        xs[1]! = vecPtr ∧ xs[2]! = bufPtrPtr ∧
        bs.length < 2 ^ 62 ∧ Nat.max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ ∧
        2 * bytesMergeStepPhys (Nat.max 72 (2 * bs.length)) ≤ pa ∧ 72 ≤ sa⌝ ∗
      RustVecU8Own m.Block vecPtr .full oldBs ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap pa sa)
    (fun _ rs =>
      let r0 := rs[0]!
      match mergeBytes wt bs with
      | some (valBs, nextBs) =>
        ⌜r0 = 0#64⌝ ∗ RustVecU8Own m.Block vecPtr .full valBs ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq bs ∗ m.Heap (pa - 2 * bytesMergeStepPhys (Nat.max 72 (2 * bs.length))) (sa - 72)
      | none =>
        RustVecU8Own m.Block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ CliProstDecodeErr0Own m.Block r0 ∗
        m.Heap (pa - 2 * bytesMergeStepPhys (Nat.max 72 (2 * bs.length))) (sa - 72))

private abbrev spkVarintSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :=
  mkV4GprSpec 2 1 2
    (fun xs =>
      ⌜xs = [bufPtrPtr] ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap pa sa)
    (fun _ rs =>
      let r0 := rs[0]!; let r1 := rs[1]!
      match decodeVarint bs with
      | some (val, nextBs) =>
        ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
      | none =>
        ⌜r0 = 1#64⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ CliProstDecodeErr0Own m.Block r1 ∗
        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))

private abbrev spkSkipSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :=
  mkV4GprSpec 3 4 1
    (fun xs =>
      ⌜xs.length = 4 ∧ xs[0]!.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        xs[1]!.truncate 32 = tag ∧ xs[2]! = bufPtrPtr ∧
        xs[3]!.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ m.Heap pa sa)
    (fun _ rs =>
      let r0 := rs[0]!
      match skipField (2 * bs.length + 2) depth tag.toNat wt bs with
      | some nextBs =>
        ⌜r0 = 0#64⌝ ∗
        CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
      | none =>
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ CliProstDecodeErr0Own m.Block r0 ∗
        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))

private abbrev spkFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :=
  mkV4GprSpec 4 1 1
    (fun xs =>
      ⌜xs = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      ptsTo kindPtr .full kindBytes ∗ m.Heap pa sa)
    (fun _ rs =>
      ptsTo kindPtr .full kindBytes ∗
      ProstDecodeErrorInnerOwn m.Block rs[0]! kindBytes 0 [] ∗
      m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))

private abbrev spkPushSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (pa sa : Nat) :=
  mkV4GprSpec 5 5 0
    (fun xs =>
      ⌜xs = [selfPtr, entry.msgPtr, entry.msgLen, entry.fieldPtr, entry.fieldLen] ∧
        ProstPushBudgetOk cap es.length pa sa⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗
      ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes cap es ∗ m.Heap pa sa)
    (fun _ _ =>
      ptsToU64 selfPtr .full boxPtr ∗
      ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes (prostPushCapAfter cap es.length) (es ++ [entry]) ∗
      m.Heap (prostPushPhysAfter cap es.length pa) (prostPushSlotsAfter cap es.length sa))

private abbrev spkDeallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) :=
  mkV4GprSpec 6 3 0
    (fun xs =>
      ⌜xs.length = 3 ∧ xs[0]! = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa)
    (fun _ _ => m.Heap pa sa)

private structure SpkExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) : Prop where
  callBytes : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa,
      ext.calls 0 1 (spkBytesSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa)
  callVarint : ∀ bufPtrPtr slicePtr dataPtr dq bs pa sa, bs.length < 2 ^ 64 →
      ext.calls 1 2 (spkVarintSpec m bufPtrPtr slicePtr dataPtr dq bs pa sa)
  callSkip : ∀ wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa, bs.length < 2 ^ 64 → depth ≤ 100 →
      ext.calls 2 3 (spkSkipSpec m wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa)
  callFrom : ∀ kindPtr kindBytes pa sa,
      ext.calls 3 4 (spkFromSpec m kindPtr kindBytes pa sa)
  callPush : ∀ selfPtr boxPtr kindBytes cap es entry pa sa,
      ext.calls 10 5 (spkPushSpec m selfPtr boxPtr kindBytes cap es entry pa sa)
  callDealloc : ∀ ptr req pa sa,
      ext.calls 11 6 (spkDeallocSpec m ptr req pa sa)

section SpkDecodeV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {sretPtr slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat}

private theorem ptsToUninit_merge (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p (m + n) :=
  (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

private theorem abHead_cursor_bupd (a curPtr : BitVec 64) (curLen : Nat) :
    (ptsToU64 a .full curPtr ∗ ptsToU64 (a + 8#64) .full (BitVec.ofNat 64 curLen)) ⊢
      |==> ptsToUninit a 16 := by
  have h := ProofLib.Core.V5.bupd_sep_pair
    (ProofLib.Core.V5.ptsToU64_to_uninit a curPtr)
    (ProofLib.Core.V5.ptsToU64_to_uninit (a + 8#64) (BitVec.ofNat 64 curLen))
  exact Entails.trans h (AtomSep.bupd_mono (Entails.of_eq (ptsToUninit_merge a 8 8 (by decide))))

private theorem abTail_u64_uninit48_bupd (a v : BitVec 64) :
    (ptsToU64 (a + 104#64) .full v ∗ ptsToUninit (a + 112#64) 48) ⊢
      |==> ptsToUninit (a + 104#64) 56 := by
  have h := ProofLib.Core.V5.bupd_sep_pair
    (ProofLib.Core.V5.ptsToU64_to_uninit (a + 104#64) v)
    (AtomSep.bupd_intro (ptsToUninit (a + 112#64) 48))
  have hm := ptsToUninit_merge (a + 104#64) 8 48 (by decide)
  rw [show (a + 104#64) + BitVec.ofNat 64 8 = a + 112#64 by bv_omega] at hm
  exact Entails.trans h (AtomSep.bupd_mono (Entails.of_eq hm))

private theorem abTail_u64_bytes48_bupd (a v : BitVec 64) (bs48 : List (BitVec 8)) (h48 : bs48.length = 48) :
    (ptsToU64 (a + 104#64) .full v ∗ ptsTo (a + 112#64) .full bs48) ⊢
      |==> ptsToUninit (a + 104#64) 56 := by
  have h48' : ptsTo (a + 112#64) .full bs48 ⊢ |==> ptsToUninit (a + 112#64) 48 := by
    simpa [h48] using ptsTo_uninit_of_full (a + 112#64) bs48
  have h := ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (a + 104#64) v) h48'
  have hm := ptsToUninit_merge (a + 104#64) 8 48 (by decide)
  rw [show (a + 104#64) + BitVec.ofNat 64 8 = a + 112#64 by bv_omega] at hm
  exact Entails.trans h (AtomSep.bupd_mono (Entails.of_eq hm))

private theorem abTail_u64_u64_uninit40_bupd (a v1 v2 : BitVec 64) (P40 : SepProp)
    (h40 : P40 ⊢ |==> ptsToUninit (a + 120#64) 40) :
    (ptsToU64 (a + 104#64) .full v1 ∗ ptsToU64 (a + 112#64) .full v2 ∗ P40) ⊢
      |==> ptsToUninit (a + 104#64) 56 := by
  have h := ProofLib.Core.V5.bupd_sep_pair
    (ProofLib.Core.V5.ptsToU64_to_uninit (a + 104#64) v1)
    (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (a + 112#64) v2) h40)
  have hm1 := ptsToUninit_merge (a + 112#64) 8 40 (by decide)
  rw [show (a + 112#64) + BitVec.ofNat 64 8 = a + 120#64 by bv_omega] at hm1
  have hm2 := ptsToUninit_merge (a + 104#64) 8 48 (by decide)
  rw [show (a + 104#64) + BitVec.ofNat 64 8 = a + 112#64 by bv_omega] at hm2
  have hm : (ptsToUninit (a + 104#64) 8 ∗ ptsToUninit (a + 112#64) 8 ∗ ptsToUninit (a + 120#64) 40) =
      ptsToUninit (a + 104#64) 56 := by rw [hm1, hm2]
  exact Entails.trans h (AtomSep.bupd_mono (Entails.of_eq hm))

private theorem spk_err_free_chain (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (AbDead : SepProp) (hAb : AbDead ⊢ |==> ptsToUninit (ab 0) 160)
    (errPtr ptr2 ptr3 : BitVec 64) (cap2 cap3 paCur saCur : Nat)
    (v2 v3 tail72 : List (BitVec 8)) (htail72 : tail72.length = 72)
    (hle2 : v2.length ≤ cap2) (hc2 : cap2 < 2 ^ 63) (hp2 : ptr2 ≠ 0#64) (hbd2 : ptr2.toNat + cap2 ≤ 2 ^ 64)
    (hle3 : v3.length ≤ cap3) (hc3 : cap3 < 2 ^ 63) (hp3 : ptr3 ≠ 0#64) (hbd3 : ptr3.toNat + cap3 ≤ 2 ^ 64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) :
    (AbDead ∗
     VecBufOwn m.Block ptr2 cap2 v2 ∗ VecBufOwn m.Block ptr3 cap3 v3 ∗
     ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
     ptsTo (sretPtr + 16#64) .full tail72 ∗
     ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 46
      [.int .w64 (BitVec.ofNat 64 cap3), .int .w64 ptr3,
       .int .w64 (BitVec.ofNat 64 cap2), .int .w64 ptr2] := by
  have hret_post :
      (AbDead ∗
       ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
       ptsTo (sretPtr + 16#64) .full tail72 ∗
       ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
      SpkPost m ab sretPtr slicePtr dqSlice bs none physOut slotsOut [] := by
    dsimp only [SpkPost]
    refine Entails.trans (sepConj_mono_left _ hAb) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    have hpack : (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
        ptsTo (sretPtr + 16#64) .full tail72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr) ⊢
        SignedPreKeyDecodeResultOwn m.Block sretPtr none := by
      unfold SignedPreKeyDecodeResultOwn ptsToU64
      refine Entails.trans ?_ (sepExists_intro _ errPtr)
      refine Entails.trans ?_ (sepExists_intro _ tail72)
      exact pure_sepConj_intro_left ⟨hsret_bd, htail72⟩ (by sep_perm)
    have hmid : ptsToUninit (ab 0) 160 ⊢
        ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseProstDecode1_l2.allocas ab := by
      dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux,
        cliParseProstDecode1_l2, AtomSep.IPM.instIpmLogicAtomSep]
      exact pure_sepConj_intro_left hab_bd (Entails.of_eq (AtomSep.sepConj_emp _).symm)
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_rw [hmid, hpack, m.Heap_mono hpa_rem hsa_rem]; sep_perm
  have hfree3 :
      (AbDead ∗ VecBufOwn m.Block ptr3 cap3 v3 ∗
       ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
       ptsTo (sretPtr + 16#64) .full tail72 ∗
       ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
      wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 48
        [.int .w64 (BitVec.ofNat 64 cap3), .int .w64 ptr3] := by
    prog_enter; prog_steps_block
    by_cases hc3z : cap3 = 0
    · subst hc3z; dsimp only [VecBufOwn]; simp only [↓reduceIte]
      prog_branch_true by decide
      prog_enter; prog_steps_block
      exact Entails.trans (by sep_perm) hret_post
    · prog_branch_false by exact ofNat64_ne_zero_of_lt63 hc3z hc3
      prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := spkProg) (ext := ext)
        (xs := [ptr3, BitVec.ofNat 64 cap3, 1#64])
        (F := AbDead ∗
              ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
              ptsTo (sretPtr + 16#64) .full tail72 ∗
              ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ ptsTo slicePtr dqSlice bs)
        rfl (E.callDealloc ptr3 cap3 paCur saCur) rfl rfl ?_ ?_
      · have h3 := vecBufOwn_to_freeSlotOwn (block := m.Block) hle3 hbd3
        dsimp only [FreeSlotOwn] at h3; simp only [hc3z, ↓reduceIte] at h3
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h3) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hp3⟩ Entails.rfl))
      · prog_steps_block
        exact Entails.trans (by sep_perm) hret_post
  prog_enter; prog_steps_block
  by_cases hc2z : cap2 = 0
  · subst hc2z; dsimp only [VecBufOwn]; simp only [↓reduceIte]
    prog_branch_true by decide
    exact Entails.trans (by sep_perm) hfree3
  · prog_branch_false by exact ofNat64_ne_zero_of_lt63 hc2z hc2
    prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := spkProg) (ext := ext)
      (xs := [ptr2, BitVec.ofNat 64 cap2, 1#64])
      (F := AbDead ∗ VecBufOwn m.Block ptr3 cap3 v3 ∗
            ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
            ptsTo (sretPtr + 16#64) .full tail72 ∗
            ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ ptsTo slicePtr dqSlice bs)
      rfl (E.callDealloc ptr2 cap2 paCur saCur) rfl rfl ?_ ?_
    · have h2 := vecBufOwn_to_freeSlotOwn (block := m.Block) hle2 hbd2
      dsimp only [FreeSlotOwn] at h2; simp only [hc2z, ↓reduceIte] at h2
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h2) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hp2⟩ Entails.rfl))
    · prog_steps 2
      exact Entails.trans (by sep_perm) hfree3

private theorem spk_epilogue_err (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (AbHead AbTail : SepProp)
    (hHead : AbHead ⊢ |==> ptsToUninit (ab 0) 16)
    (hTail : AbTail ⊢ |==> ptsToUninit (ab 0 + 104#64) 56)
    (errPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (herr_nz : errPtr ≠ 0#64) (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) :
    (AbHead ∗ SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     AbTail ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 43
      [.int .w64 errPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64)] := by
  dsimp only [SpkFieldsStackOwn]
  have hopen := entails_open_3vecs (block := m.Block) (base := ab 0 + 16#64)
    (v1 := rec.publicKey) (v2 := rec.privateKey) (v3 := rec.signature)
    (F := AbHead ∗ ptsToU64 (ab 0 + 88#64) .full rec.timestamp ∗
          ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4 ∗
          AbTail ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
    (Q := wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 43
      [.int .w64 errPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen
  refine Entails.trans (by sep_perm) (hopen fun cap1 ptr1 cap2 ptr2 cap3 ptr3 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 => ?_)
  dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  prog_branch_false by exact Bool.eq_false_iff.mpr fun h => herr_nz (beq_iff_eq.mp h)
  prog_alloca_split sretPtr into [8, 8]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  let AbDead : SepProp :=
    AbHead ∗
    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ab 0 + 24#64) .full ptr1 ∗
    ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 rec.publicKey.length) ∗
    ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (ab 0 + 48#64) .full ptr2 ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rec.privateKey.length) ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 cap3) ∗ ptsToU64 (ab 0 + 72#64) .full ptr3 ∗
    ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 rec.signature.length) ∗
    ptsToU64 (ab 0 + 88#64) .full rec.timestamp ∗
    (ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4) ∗
    AbTail
  have hforget_ab : AbDead ⊢ |==> ptsToUninit (ab 0) 160 := by
    have h96 : (ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4) ⊢ |==> ptsToUninit (ab 0 + 96#64) 8 := by
      have hid := id_pad4_append (ab 0 + 96#64) rec.id pad4 hpad4
      rw [show (ab 0 + 96#64) + 4#64 = ab 0 + 100#64 by bv_omega] at hid
      rw [← hid]
      simpa [hpad4] using ptsTo_uninit_of_full (ab 0 + 96#64) (leBytes32 rec.id ++ pad4)
    have hmerge : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
        ptsToUninit (ab 0 + 104#64) 56) = ptsToUninit (ab 0) 160 := by
      have m1 : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
          (ptsToUninit (ab 0 + BitVec.ofNat 64 k) m ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (k + m)) n) =
            ptsToUninit (ab 0 + BitVec.ofNat 64 k) (m + n) := fun k m n h => by
        have := ptsToUninit_merge (ab 0 + BitVec.ofNat 64 k) m n h
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [m1 96 8 56 (by decide), m1 88 8 64 (by decide), m1 80 8 72 (by decide),
          m1 72 8 80 (by decide), m1 64 8 88 (by decide), m1 56 8 96 (by decide),
          m1 48 8 104 (by decide), m1 40 8 112 (by decide), m1 32 8 120 (by decide),
          m1 24 8 128 (by decide), m1 16 8 136 (by decide)]
      exact ptsToUninit_merge (ab 0) 16 144 (by decide)
    have hstep := ProofLib.Core.V5.bupd_sep_pair hHead
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 16#64) (BitVec.ofNat 64 cap1))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 24#64) ptr1)
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 32#64) (BitVec.ofNat 64 rec.publicKey.length))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 40#64) (BitVec.ofNat 64 cap2))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 48#64) ptr2)
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 56#64) (BitVec.ofNat 64 rec.privateKey.length))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 64#64) (BitVec.ofNat 64 cap3))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 72#64) ptr3)
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 80#64) (BitVec.ofNat 64 rec.signature.length))
      (ProofLib.Core.V5.bupd_sep_pair (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 88#64) rec.timestamp)
      (ProofLib.Core.V5.bupd_sep_pair h96 hTail)))))))))))
    exact Entails.trans hstep (AtomSep.bupd_mono (Entails.of_eq hmerge))
  by_cases hc1z : cap1 = 0
  · subst hc1z; dsimp only [VecBufOwn]; simp only [↓reduceIte]
    prog_branch_true by decide
    exact Entails.trans (by dsimp only [AbDead]; sep_perm)
      (spk_err_free_chain E hab_bd hsret_bd AbDead hforget_ab errPtr ptr2 ptr3 cap2 cap3 paCur saCur
        rec.privateKey rec.signature tail72 htail72 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 hpa_rem hsa_rem)
  · prog_branch_false by exact ofNat64_ne_zero_of_lt63 hc1z hc1
    prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := spkProg) (ext := ext)
      (xs := [ptr1, BitVec.ofNat 64 cap1, 1#64])
      (F := AbDead ∗ VecBufOwn m.Block ptr2 cap2 rec.privateKey ∗ VecBufOwn m.Block ptr3 cap3 rec.signature ∗
            ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (sretPtr + 8#64) .full (leBytes64 errPtr) ∗
            ptsTo (sretPtr + 16#64) .full tail72 ∗
            ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ ptsTo slicePtr dqSlice bs)
      rfl (E.callDealloc ptr1 cap1 paCur saCur) rfl rfl ?_ ?_
    · have h1 := vecBufOwn_to_freeSlotOwn (block := m.Block) hle1 hbd1
      dsimp only [FreeSlotOwn] at h1; simp only [hc1z, ↓reduceIte] at h1
      dsimp only [AbDead]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hp1⟩ Entails.rfl))
    · prog_steps 2
      exact Entails.trans (by sep_perm)
        (spk_err_free_chain E hab_bd hsret_bd AbDead hforget_ab errPtr ptr2 ptr3 cap2 cap3 paCur saCur
          rec.privateKey rec.signature tail72 htail72 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 hpa_rem hsa_rem)

private theorem spk_epilogue_ok
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (curPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (pad4 tail72 : List (BitVec 8)) (paCur saCur : Nat)
    (hopt : opt = some rec) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) :
    (ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 43
      [.int .w64 0#64, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64)] := by
  subst hopt
  dsimp only [SpkFieldsStackOwn]
  have hopen := entails_open_3vecs (block := m.Block) (base := ab 0 + 16#64)
    (v1 := rec.publicKey) (v2 := rec.privateKey) (v3 := rec.signature)
    (F := ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 88#64) .full rec.timestamp ∗
          ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4 ∗
          ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
    (Q := wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs (some rec) physOut slotsOut 43
      [.int .w64 0#64, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen
  refine Entails.trans (by sep_perm) (hopen fun cap1 ptr1 cap2 ptr2 cap3 ptr3 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 => ?_)
  let wIdPad : BitVec 64 := word64OfBytesLE (leBytes32 rec.id ++ pad4) 0
  have hwIdPad := leBytes64_word64_id_pad4 rec.id pad4 hpad4
  have hp96 : (ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4) =
      ptsToU64 (ab 0 + 96#64) .full wIdPad := by
    unfold ptsToU64; rw [hwIdPad]
    have h := (id_pad4_append (ab 0 + 96#64) rec.id pad4 hpad4).symm
    rwa [show (ab 0 + 96#64) + 4#64 = ab 0 + 100#64 by bv_omega] at h
  dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hp96,
    Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 80#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp)]
  prog_enter; prog_steps_block
  obtain ⟨w0, w1, w2, w3, w4, w5, w7, q6, htail_eq⟩ := ptsTo_split_tail72 (sretPtr + 16#64) tail72 htail72
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htail_eq
  sep_rw [Entails.of_eq htail_eq]
  prog_steps_block
  dsimp only [SpkPost]
  refine Entails.trans (pure_sepConj_intro_left hab_bd Entails.rfl) ?_
  prog_reclaim
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE]
  rw [ProofLib.Core.V5.leBytes128_append64 rec.timestamp (BitVec.ofNat 64 rec.signature.length),
      ptsToU64_pair_eq (sretPtr + 64#64)]
  have hs80 : ptsTo (sretPtr + 80#64) .full (leBytes64 wIdPad) =
      (ptsToU32 (sretPtr + 80#64) .full rec.id ∗ ptsTo (sretPtr + 84#64) .full pad4) := by
    rw [hwIdPad]
    have h := id_pad4_append (sretPtr + 80#64) rec.id pad4 hpad4
    rwa [show (sretPtr + 80#64) + 4#64 = sretPtr + 84#64 by bv_omega] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs80 ⊢
  rw [hs80]
  have hrec := pack_spk_record m.Block sretPtr ptr1 ptr2 ptr3 cap1 cap2 cap3 rec pad4
    hsret_bd hpad4 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3
  dsimp only [VecHdrOwn, ptsToU64] at hrec; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec
  unfold SignedPreKeyDecodeResultOwn; dsimp only []
  sep_rw [hrec, m.Heap_mono hpa_rem hsa_rem]; sep_perm

private theorem spk_err0_to_epilogue (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (errPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) :
    (ptsToUninit (ab 0) 16 ∗ SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
     CliProstDecodeErr0Own m.Block errPtr ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 43
      [.int .w64 errPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64)] := by
  have hnz : CliProstDecodeErr0Own m.Block errPtr ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr :=
    sepExists_elim fun kindBytes => pure_sepConj_elim_left fun hk =>
      Entails.trans (prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes 0 [])
        (sepConj_mono_right _ (prostDecodeErrorBox4_of_inner hk (by decide)))
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hnz) ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun herr_nz => ?_)
  exact Entails.trans (by sep_perm)
    (spk_epilogue_err E hab_bd hsret_bd (ptsToUninit (ab 0) 16)
      (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToUninit (ab 0 + 112#64) 48)
      (AtomSep.bupd_intro _) (abTail_u64_uninit48_bupd (ab 0) (ab 0))
      errPtr rec pad4 tail72 paCur saCur hpad4 htail72 herr_nz hpa_rem hsa_rem)

private theorem spk_push_err (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (AbHead AbScratch40 : SepProp)
    (hHead : AbHead ⊢ |==> ptsToUninit (ab 0) 16)
    (h40 : AbScratch40 ⊢ |==> ptsToUninit (ab 0 + 120#64) 40)
    (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hpa_push : IO_STEP_PHYS ≤ paCur) (hsa_push : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS) :
    (AbHead ∗ SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToU64 (ab 0 + 112#64) .full errPtr ∗ AbScratch40 ∗
     CliProstDecodeErr0Own m.Block errPtr ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 42
      [.int .w64 (ab 0 + 112#64), .int .w64 msgPtr, .int .w64 27#64,
       .int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64),
       .int .w64 fieldPtr, .int .w64 fieldLen] := by
  unfold CliProstDecodeErr0Own
  refine Entails.trans (by sep_perm)
    (Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left
      (fun kindBytes => ⌜ProstKindNonOwning kindBytes⌝ ∗ ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 0 [])
      (AbHead ∗ SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
       ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToU64 (ab 0 + 112#64) .full errPtr ∗ AbScratch40 ∗
       ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)))
      (sepExists_elim fun kindBytes => ?_))
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hk => ?_)
  prog_enter
  let entry : ProstStackEntry := ⟨msgPtr, 27#64, fieldPtr, fieldLen⟩
  have hbud : ProstPushBudgetOk 0 0 paCur saCur := by
    unfold ProstPushBudgetOk ProstGrowBudgetOk prostRawVecGrowOneCap
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, Nat.max_eq_left (Nat.zero_le 4)]
    have h1 : 32 * 4 ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (32 * 4) ≤ IO_STEP_PHYS ∧ mallocSlotsCost (32 * 4) ≤ IO_STEP_SLOTS := by decide
    refine ⟨h1.1, by omega, by omega⟩
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := spkProg) (ext := ext)
    (xs := [ab 0 + 112#64, msgPtr, 27#64, fieldPtr, fieldLen])
    (F := AbHead ∗ SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
          ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ AbScratch40 ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
          ptsTo slicePtr dqSlice bs)
    rfl (E.callPush (ab 0 + 112#64) errPtr kindBytes 0 [] entry paCur saCur) rfl rfl ?_ ?_
  · refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hbud⟩ Entails.rfl))
  · prog_steps 4
    have hcap : prostPushCapAfter 0 0 = 4 := rfl
    have hpa' : physOut ≤ prostPushPhysAfter 0 0 paCur := by
      unfold prostPushPhysAfter prostGrowPhysAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, Nat.max_eq_left (Nat.zero_le 4)]
      have : mallocPhysCost (32 * 4) ≤ IO_STEP_PHYS := by decide
      omega
    have hsa' : slotsOut ≤ prostPushSlotsAfter 0 0 saCur := by
      unfold prostPushSlotsAfter prostGrowSlotsAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, Nat.max_eq_left (Nat.zero_le 4)]
      have : mallocSlotsCost (32 * 4) ≤ IO_STEP_SLOTS := by decide
      omega
    have hbox : ProstDecodeErrorInnerOwn m.Block errPtr kindBytes (prostPushCapAfter 0 0) ([] ++ [entry]) ⊢
        ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr :=
      Entails.trans (prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes _ _)
        (sepConj_mono_right _ (prostDecodeErrorBox4_of_inner hk (by rw [hcap])))
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hbox) ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun herr_nz => ?_)
    exact Entails.trans (by sep_perm)
      (spk_epilogue_err E hab_bd hsret_bd AbHead
        (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToU64 (ab 0 + 112#64) .full errPtr ∗ AbScratch40)
        hHead (abTail_u64_u64_uninit40_bupd (ab 0) (ab 0) errPtr AbScratch40 h40)
        errPtr rec pad4 tail72 _ _ hpad4 htail72 herr_nz hpa' hsa')

private inductive SpkFromTail where
  | uninit40
  | u64And32 (w : BitVec 64)

private def SpkFromTail.own (a : BitVec 64) : SpkFromTail → SepProp
  | .uninit40 => ptsToUninit (a + 120#64) 40
  | .u64And32 w => ptsTo (a + 120#64) .full (leBytes64 w) ∗ ptsToUninit (a + 128#64) 32

private theorem spk_from_err (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (curPtr kindWord : BitVec 64) (curLen : Nat) (tail : SpkFromTail)
    (rec : SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hkind_nz : kindWord = 0x8000000000000003#64 ∨ kindWord = 0x8000000000000004#64 ∨ kindWord = 0x8000000000000005#64)
    (hpa_m : mallocPhysCost 72 ≤ paCur) (hsa_m : mallocSlotsCost 72 ≤ saCur)
    (hpa_rem : physOut ≤ paCur - mallocPhysCost 72) (hsa_rem : slotsOut ≤ saCur - mallocSlotsCost 72) :
    (ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
     ptsToUninit (ab 0 + 112#64) 8 ∗ tail.own (ab 0) ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 30
      [.int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64), .int .w64 kindWord] := by
  prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  suffices hcont : ∀ (bs40 : List (BitVec 8)), bs40.length = 40 →
      (ptsTo (ab 0 + 120#64) .full bs40 ∗
       ptsTo (ab 0 + 112#64) .full (leBytes64 kindWord) ∗
       ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
       SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
       ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢ _ by
    cases tail with
    | uninit40 =>
      dsimp only [SpkFromTail.own]
      exact wpProgOps_call_materialize_at (ab 0 + 120#64) 40 (by sep_perm) fun bs40 hbs40 =>
        Entails.trans (by sep_perm) (hcont bs40 hbs40)
    | u64And32 w =>
      dsimp only [SpkFromTail.own]
      refine wpProgOps_call_materialize_at (ab 0 + 128#64) 32 (by sep_perm) fun bs32 hbs32 => ?_
      have h40_eq : (ptsTo (ab 0 + 120#64) .full (leBytes64 w) ∗ ptsTo (ab 0 + 128#64) .full bs32) =
          ptsTo (ab 0 + 120#64) .full (leBytes64 w ++ bs32) := by
        have h := pack_ptsTo_u64_tail (ab 0 + 120#64) w bs32 (by omega)
        rwa [show (ab 0 + 120#64) + 8#64 = ab 0 + 128#64 by bv_omega] at h
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq h40_eq)) ?_)
      exact Entails.trans (by sep_perm) (hcont (leBytes64 w ++ bs32) (by simp [hbs32]))
  intro bs40 hbs40
  let kindBytes := leBytes64 kindWord ++ bs40
  have hkb_eq : (ptsTo (ab 0 + 112#64) .full (leBytes64 kindWord) ∗ ptsTo (ab 0 + 120#64) .full bs40) =
      ptsTo (ab 0 + 112#64) .full kindBytes := by
    have h := pack_ptsTo_u64_tail (ab 0 + 112#64) kindWord bs40 (by omega)
    rwa [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by bv_omega] at h
  have hkb_len : kindBytes.length = 48 := by simp [kindBytes, hbs40]
  have hkb_no : ProstKindNonOwning kindBytes := by
    dsimp only [kindBytes]
    rcases hkind_nz with rfl | rfl | rfl
    · exact prostKindNonOwning_of_word (w := 0x8000000000000003#64) (k := 3) bs40 hbs40 (by omega) (by unfold speTagBaseWord; bv_omega)
    · exact prostKindNonOwning_of_word (w := 0x8000000000000004#64) (k := 4) bs40 hbs40 (by omega) (by unfold speTagBaseWord; bv_omega)
    · exact prostKindNonOwning_of_word (w := 0x8000000000000005#64) (k := 5) bs40 hbs40 (by omega) (by unfold speTagBaseWord; bv_omega)
  have hk_bd : (ab 0 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    have : (ab 0 + 112#64).toNat = (ab 0).toNat + 112 := by bv_omega
    omega
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
    (xs := [ab 0 + 112#64])
    (F := ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
          SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗ ptsTo slicePtr dqSlice bs)
    rfl (E.callFrom (ab 0 + 112#64) kindBytes paCur saCur) rfl rfl ?_ fun errPtr => ?_
  · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hkb_eq)) ?_)
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hk_bd, hkb_len, hpa_m, hsa_m⟩ Entails.rfl))
  · prog_steps 2
    have hbox : ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 0 [] ⊢
        ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr :=
      Entails.trans (prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes 0 [])
        (sepConj_mono_right _ (prostDecodeErrorBox4_of_inner hkb_no (by decide)))
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hbox) ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun herr_nz => ?_)
    exact Entails.trans (by sep_perm)
      (spk_epilogue_err E hab_bd hsret_bd
        (ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen))
        (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsTo (ab 0 + 112#64) .full kindBytes)
        (abHead_cursor_bupd (ab 0) curPtr curLen)
        (abTail_u64_bytes48_bupd (ab 0) (ab 0) kindBytes hkb_len)
        errPtr rec pad4 tail72 _ _ hpad4 htail72 herr_nz hpa_rem hsa_rem)

private inductive SpkTag5ErrKind where
  | badWt (u16 : BitVec 16)
  | shortBuf

private def SpkTag5ErrKind.own (a : BitVec 64) : SpkTag5ErrKind → SepProp
  | .badWt u16 =>
    ptsTo (a + 112#64) .full (leBytes64 0x8000000000000006#64) ∗
    ptsTo (a + 120#64) .full (Arm64.leBytes16 u16) ∗ ptsToUninit (a + 122#64) 38
  | .shortBuf =>
    ptsTo (a + 112#64) .full (leBytes64 0x8000000000000007#64) ∗ ptsToUninit (a + 120#64) 40

private theorem spk_from_and_push (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (curPtr : BitVec 64) (curLen : Nat) (ek : SpkTag5ErrKind)
    (rec : SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hpa_m : mallocPhysCost 72 ≤ paCur) (hsa_m : mallocSlotsCost 72 ≤ saCur)
    (hpa_push : IO_STEP_PHYS ≤ paCur - mallocPhysCost 72) (hsa_push : IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72)
    (hpa_rem : physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS)
    (hsa_rem : slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS) :
    (ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ek.own (ab 0) ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs none physOut slotsOut 40
      [.int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  have hk_bd : (ab 0 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    have : (ab 0 + 112#64).toNat = (ab 0).toNat + 112 := by bv_omega
    omega
  prog_enter; prog_steps_block
  suffices hcont : ∀ (kindBytes : List (BitVec 8)), kindBytes.length = 48 → ProstKindNonOwning kindBytes →
      (ptsTo (ab 0 + 112#64) .full kindBytes ∗
       ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
       SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
       ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢ _ by
    cases ek with
    | badWt u16 =>
      dsimp only [SpkTag5ErrKind.own]
      refine wpProgOps_call_materialize_at (ab 0 + 122#64) 38 (by sep_perm) fun pad38 hp38 => ?_
      have heq := pack_kind_u64_u16_tail (ab 0 + 112#64) 0x8000000000000006#64 u16 pad38 hp38
      rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by bv_omega,
          show (ab 0 + 112#64) + 10#64 = ab 0 + 122#64 by bv_omega] at heq
      have h40 : (Arm64.leBytes16 u16 ++ pad38).length = 40 := by simp [Arm64.leBytes16, hp38]
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq heq)) ?_)
      exact Entails.trans (by sep_perm) (hcont _ (by simp [h40])
        (prostKindNonOwning_of_word (w := 0x8000000000000006#64) (k := 6) _ h40 (by omega) (by unfold speTagBaseWord; bv_omega)))
    | shortBuf =>
      dsimp only [SpkTag5ErrKind.own]
      refine wpProgOps_call_materialize_at (ab 0 + 120#64) 40 (by sep_perm) fun pad40 hp40 => ?_
      have heq := pack_ptsTo_u64_tail (ab 0 + 112#64) 0x8000000000000007#64 pad40 (by omega)
      rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by bv_omega] at heq
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq heq)) ?_)
      exact Entails.trans (by sep_perm) (hcont _ (by simp [hp40])
        (prostKindNonOwning_of_word (w := 0x8000000000000007#64) (k := 7) _ hp40 (by omega) (by unfold speTagBaseWord; bv_omega)))
  intro kindBytes hkb_len hkb_no
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
    (xs := [ab 0 + 112#64])
    (F := ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen) ∗
          SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗ ptsTo slicePtr dqSlice bs)
    rfl (E.callFrom (ab 0 + 112#64) kindBytes paCur saCur) rfl rfl ?_ fun errPtr => ?_
  · exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hk_bd, hkb_len, hpa_m, hsa_m⟩ Entails.rfl))
  · have hlen8 : (kindBytes.take 8).length = 8 := by simp [hkb_len]
    have hsplit48 : ptsTo (ab 0 + 112#64) .full kindBytes =
        (ptsTo (ab 0 + 112#64) .full (kindBytes.take 8) ∗ ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8)) := by
      conv_lhs => rw [← List.take_append_drop 8 kindBytes]
      have h := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
        (bs1 := kindBytes.take 8) (bs2 := kindBytes.drop 8) (by simp [List.length_drop]; omega)
      rw [hlen8, show (ab 0 + 112#64) + BitVec.ofNat 64 8 = ab 0 + 120#64 by bv_omega] at h
      exact h
    have htake8 : ptsTo (ab 0 + 112#64) .full (kindBytes.take 8) =
        ptsToU64 (ab 0 + 112#64) .full (word64OfBytesLE (kindBytes.take 8) 0) := by
      unfold ptsToU64
      have h8 : 0 + 8 ≤ (kindBytes.take 8).length := by omega
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE h8, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen8)]
    sep_rw [Entails.of_eq (hsplit48.trans (by rw [htake8]))]
    prog_steps_block; prog_enter; prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64,
      List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    have herr0 : ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 0 [] ⊢ CliProstDecodeErr0Own m.Block errPtr :=
      cliProstDecodeErr0Own_of_inner m.Block errPtr kindBytes hkb_no
    have h40 : ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8) ⊢ |==> ptsToUninit (ab 0 + 120#64) 40 := by
      simpa [List.length_drop, hkb_len] using ptsTo_uninit_of_full (ab 0 + 120#64) (kindBytes.drop 8)
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ herr0) ?_)
    exact Entails.trans (by sep_perm)
      (spk_push_err E hab_bd hsret_bd
        (ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 curLen))
        (ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8))
        (abHead_cursor_bupd (ab 0) curPtr curLen) h40
        errPtr (ext.symAddr 4) (ext.symAddr 9) 9#64
        rec pad4 tail72 _ _ hpad4 htail72 hpa_push hsa_push hpa_rem hsa_rem)

private theorem spk_after_field
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (curPtr : BitVec 64) (curBs : List (BitVec 8))
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (pad4 tail72 : List (BitVec 8)) (paCur saCur : Nat)
    (hcur_len : curBs.length < 2 ^ 64) (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hloop : curBs ≠ [] →
      (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) curPtr curBs ∗
       SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
       ptsToUninit (ab 0 + 112#64) 48 ∗
       ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
      wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 3
        [.int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)]) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) curPtr curBs ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 2
      [.int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  dsimp only [CliProstBufCursorOwn]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hcur_bd => ?_)
  prog_enter; prog_steps_block
  cases curBs with
  | nil =>
    simp only [List.length_nil] at hopt ⊢
    prog_branch_true by decide
    prog_enter; prog_steps 2
    exact Entails.trans (by sep_perm)
      (spk_epilogue_ok hab_bd hsret_bd curPtr rec opt pad4 tail72 paCur saCur
        (by rw [hopt]; rfl) hpad4 htail72 hpa_rem hsa_rem)
  | cons b0 bs0 =>
    have hne : (BitVec.ofNat 64 (b0 :: bs0).length == 0#64) = false :=
      Bool.eq_false_iff.mpr fun hz => by
        have := (ofNat64_eq_zero_iff (by simpa using hcur_len)).mp hz
        simp at this
    prog_branch_false by exact hne
    have hre : (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
        ptsToU64 (ab 0) .full curPtr ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (b0 :: bs0).length)) ⊢
        CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) curPtr (b0 :: bs0) :=
      pure_sepConj_intro_left hcur_bd Entails.rfl
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hre) ?_)
    exact Entails.trans (by sep_perm) (hloop (by simp))

private theorem spk_advance_ptr (base : BitVec 64) {n m k : Nat} (h1 : k ≤ m) (h2 : m ≤ n) :
    (base + BitVec.ofNat 64 (n - m)) + BitVec.ofNat 64 (m - k) = base + BitVec.ofNat 64 (n - k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show n - m + (m - k) = n - k by omega]

private theorem spk_key_tag_trunc_lshr {key : BitVec 64} (h32 : key.toNat < 2 ^ 32) :
    BitVec.zeroExtend 64 (key.truncate 32 >>> 3#32) = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32 >>> 3#32 == 0#32) = true ↔ key.toNat / 8 = 0) := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
  have hsh : (key.truncate 32 >>> 3#32).toNat = key.toNat / 8 := by
    change (key.truncate 32 >>> (3#32).toNat).toNat = key.toNat / 8
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_setWidth, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [beq_iff_eq]; constructor
    · intro h; have h1 := congrArg BitVec.toNat h; rw [hsh] at h1; exact h1
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl

private theorem spk_tag_sle2_iff {tag : Nat} (hlt : tag < 2 ^ 29) :
    (BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 tag)) 2#32 = true ↔ tag ≤ 2) := by
  rw [BitVec.sle_eq_decide, decide_eq_true_iff]
  have h1 : (BitVec.truncate 32 (BitVec.ofNat 64 tag)).toInt = (tag : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> bv_omega
  have h2 : (2#32 : BitVec 32).toInt = 2 := by decide
  rw [h1, h2]; omega

private theorem spk_tag_trunc32_eq_iff {tag k : Nat} (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 tag) == BitVec.ofNat 32 k) = true ↔ tag = k) := by
  rw [beq_iff_eq]; constructor
  · intro h; have := congrArg BitVec.toNat h; bv_omega
  · intro h; subst h; bv_omega

private abbrev SpkLoopIH (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (physOut slotsOut : Nat) (n : Nat) : Prop :=
  ∀ (curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat)
      (pad4 tail72 : List (BitVec 8)),
    curBs.length = n → curBs ≠ [] → curBs.length ≤ bs.length →
    curBs = bs.drop (bs.length - curBs.length) →
    opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs →
    spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur →
    spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur →
    physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs) →
    slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs) →
    pad4.length = 4 → tail72.length = 72 →
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 3
      [.int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)]

private inductive SpkBytesField where
  | pubKey | privKey | sig

private def SpkBytesField.tag : SpkBytesField → Nat
  | .pubKey => 2 | .privKey => 3 | .sig => 4

private def SpkBytesField.blkId : SpkBytesField → BlockId
  | .pubKey => 16 | .privKey => 1 | .sig => 18

private def SpkBytesField.vecAddr (a : BitVec 64) : SpkBytesField → BitVec 64
  | .pubKey => a + 16#64 | .privKey => a + 40#64 | .sig => a + 64#64

private def SpkBytesField.get (rec : SignedPreKeyRecordStructure) : SpkBytesField → List (BitVec 8)
  | .pubKey => rec.publicKey | .privKey => rec.privateKey | .sig => rec.signature

private def SpkBytesField.set (rec : SignedPreKeyRecordStructure) (v : List (BitVec 8)) : SpkBytesField → SignedPreKeyRecordStructure
  | .pubKey => { rec with publicKey := v }
  | .privKey => { rec with privateKey := v }
  | .sig => { rec with signature := v }

private theorem spk_branch_bytes (E : SpkExt m ext) (f : SpkBytesField)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (curBs rest : List (BitVec 8)) (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hdk : decodeKey curBs = some ((f.tag, wt), rest))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hih : ∀ k < curBs.length, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut k) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut f.blkId
      [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr,
       .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  obtain ⟨hrest_lt, hrest_drop⟩ := decodeKey_some_drop hdk
  have hrest_le : rest.length ≤ bs.length := by omega
  have hrest_drop_bs : rest = bs.drop (bs.length - rest.length) :=
    (drop_chain hcur_le hcur_drop (Nat.le_of_lt hrest_lt) hrest_drop).2
  have hslice_split := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop_bs
  obtain ⟨hbm_step, hbm_req⟩ := spkBytesMergeStepPhys_le_two_ioStep (n := rest.length) (by omega)
  have hpos := spk_decodeSteps_pos rec hcur_ne
  obtain ⟨hbm_pa, hbm_sa, hpush_pa, hpush_sa, hpush_pr, hpush_sr, hnext_b⟩ :=
    spk_bm_budget hbm_step hpos hpa_cur hsa_cur hpa_rem hsa_rem
  have hwt_tr : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    cases wt <;> decide
  have hrest_lt62 : rest.length < 2 ^ 62 := by
    have : FILE_CAP < 2 ^ 62 := by decide
    omega
  have hcall_common : ∀ (RestFields : SepProp)
      (recSet : List (BitVec 8) → SignedPreKeyRecordStructure)
      (hSplit : SpkFieldsStackOwn m.Block (ab 0) rec pad4 ⊢ (RustVecU8Own m.Block (f.vecAddr (ab 0)) .full (f.get rec) ∗ RestFields))
      (hRejoin : ∀ v, (RustVecU8Own m.Block (f.vecAddr (ab 0)) .full v ∗ RestFields) ⊢ SpkFieldsStackOwn m.Block (ab 0) (recSet v) pad4)
      (hRejoinOld : (RustVecU8Own m.Block (f.vecAddr (ab 0)) .full (f.get rec) ∗ RestFields) ⊢ SpkFieldsStackOwn m.Block (ab 0) rec pad4)
      (hMergeEq : SignedPreKeyRecordStructure.mergeField rec f.tag wt rest =
        (mergeBytes wt rest).map fun (v, r) => (recSet v, r))
      (hErrBlk : ∀ (errPtr : BitVec 64) (paE saE : Nat),
        errPtr ≠ 0#64 → opt = none →
        IO_STEP_PHYS ≤ paE → IO_STEP_SLOTS ≤ saE →
        physOut ≤ paE - IO_STEP_PHYS → slotsOut ≤ saE - IO_STEP_SLOTS →
        (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗ ptsToUninit (ab 0) 16 ∗
         SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
         CliProstDecodeErr0Own m.Block errPtr ∗
         ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
         ptsTo slicePtr dqSlice bs ∗ m.Heap paE saE) ⊢
        wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut
          (match f with | .pubKey => 17 | .privKey => 36 | .sig => 19)
          [.int .w64 errPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)]),
      (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
       SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
       ptsToUninit (ab 0 + 112#64) 48 ∗
       ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
       ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
      wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut f.blkId
        [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr,
         .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
    intro RestFields recSet hSplit hRejoin hRejoinOld hMergeEq hErrBlk
    cases f with
    | pubKey | privKey | sig =>
      dsimp only [SpkBytesField.blkId, SpkBytesField.vecAddr, SpkBytesField.get, SpkBytesField.set, SpkBytesField.tag] at hSplit hRejoin hRejoinOld hMergeEq hErrBlk ⊢
      prog_enter; prog_steps_block
      first
      | refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
          (xs := [BitVec.ofNat 64 wt.toNat, ab 0 + 16#64, ab 0 + 104#64])
          (F := RestFields ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
                ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
                ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)))
          rfl (E.callBytes wt (ab 0 + 16#64) (ab 0 + 104#64) (ab 0)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.publicKey rest paCur saCur)
          rfl rfl ?_ fun r0 => ?_
      | refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
          (xs := [BitVec.ofNat 64 wt.toNat, ab 0 + 40#64, ab 0 + 104#64])
          (F := RestFields ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
                ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
                ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)))
          rfl (E.callBytes wt (ab 0 + 40#64) (ab 0 + 104#64) (ab 0)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.privateKey rest paCur saCur)
          rfl rfl ?_ fun r0 => ?_
      | refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
          (xs := [BitVec.ofNat 64 wt.toNat, ab 0 + 64#64, ab 0 + 104#64])
          (F := RestFields ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
                ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
                ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)))
          rfl (E.callBytes wt (ab 0 + 64#64) (ab 0 + 104#64) (ab 0)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.signature rest paCur saCur)
          rfl rfl ?_ fun r0 => ?_
      · sep_rw [hSplit, Entails.of_eq hslice_split]
        exact Entails.trans (by sep_perm) (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, hwt_tr, rfl, rfl, hrest_lt62, hbm_req, hbm_pa, hbm_sa⟩ Entails.rfl))
      · cases hmb : mergeBytes wt rest with
        | some p =>
          rcases p with ⟨valBs, nextBs⟩
          dsimp only
          refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr0 => ?_)
          have hr0' : r0 = 0#64 := hr0
          subst hr0'
          dsimp only [SpkBytesField.tag] at hdk
          have hm_some := hMergeEq
          rw [hmb] at hm_some; dsimp only [Option.map] at hm_some
          obtain ⟨_, hnext_le_r, hnext_drop_r⟩ := mergeBytes_some_suffix hmb
          have hnext_lt : nextBs.length < curBs.length := by omega
          have hnext_le_bs : nextBs.length ≤ bs.length := by omega
          have hnext_drop_bs : nextBs = bs.drop (bs.length - nextBs.length) :=
            (drop_chain hrest_le hrest_drop_bs (by omega) hnext_drop_r).2
          obtain ⟨hopt_next, hsteps_next⟩ := spk_step_ok hcur_ne hdk hm_some
          obtain ⟨hpa_n, hsa_n, hpr_n, hsr_n⟩ := hnext_b (spkDecodeSteps nextBs.length (recSet valBs) nextBs) (by omega)
          have hadv := spk_advance_ptr slicePtr (k := nextBs.length) (m := rest.length) (n := bs.length) (by omega) hrest_le
          have hrejoin_s : (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) =
              ptsTo slicePtr dqSlice bs := hslice_split.symm
          prog_steps 2
          sep_rw [Entails.of_eq hrejoin_s, hRejoin valBs]
          have hcur_eq : CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
              ((slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs =
              CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
                (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by rw [hadv]
          sep_rw [Entails.of_eq hcur_eq]
          exact Entails.trans (by sep_perm)
            (spk_after_field hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length))
              nextBs (recSet valBs) opt pad4 tail72 _ _ (by omega) hpad4 htail72 (hopt.trans hopt_next)
              (by omega) (by omega) fun hne =>
                hih nextBs.length hnext_lt nextBs (recSet valBs) _ _ pad4 tail72 rfl hne hnext_le_bs
                  hnext_drop_bs (hopt.trans hopt_next) hpa_n hsa_n hpr_n hsr_n hpad4 htail72)
        | none =>
          dsimp only
          have hopt_none : opt = none := by
            rw [hopt]; exact spk_step_none hcur_ne (by simp only [SpkBytesField.tag, hdk, hMergeEq, hmb]; rfl)
          have hrejoin_s : (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) =
              ptsTo slicePtr dqSlice bs := hslice_split.symm
          have herr_rfl : CliProstDecodeErr0Own m.Block [r0][0]! = CliProstDecodeErr0Own m.Block r0 := rfl
          have hnz := cliProstDecodeErr0Own_peek_nz m.Block r0
          sep_rw [Entails.of_eq herr_rfl, hnz]
          refine pure_sepConj_elim_left fun hr0_nz => ?_
          sep_rw [Entails.of_eq hrejoin_s, hRejoinOld]
          prog_steps_block
          first
            | prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hr0_nz (beq_iff_eq.mp h)
            | prog_branch_true by exact bne_iff_ne.mpr hr0_nz
          exact Entails.trans (by sep_perm)
            (hErrBlk r0 _ _ hr0_nz hopt_none hpush_pa hpush_sa hpush_pr hpush_sr)
  cases f with
  | pubKey =>
    refine hcall_common _ (fun v => { rec with publicKey := v })
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (fun v => by unfold SpkFieldsStackOwn SpkBytesField.vecAddr; sep_perm)
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (by unfold SignedPreKeyRecordStructure.mergeField SpkBytesField.tag; rfl)
      (fun errPtr paE saE _ hopt_none hpp hps hpr hsr => by
        subst hopt_none
        prog_alloca_split (ab 0 + 112#64) into [8, 40]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps 1; prog_enter; prog_steps 4
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by sep_perm)
          (spk_push_err E hab_bd hsret_bd (ptsToUninit (ab 0) 16) (ptsToUninit (ab 0 + 120#64) 40)
            (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
            errPtr (ext.symAddr 4) (ext.symAddr 6) 10#64
            rec pad4 tail72 paE saE hpad4 htail72 hpp hps hpr hsr))
  | privKey =>
    refine hcall_common
      (RustVecU8Own m.Block (ab 0 + 16#64) .full rec.publicKey ∗
       RustVecU8Own m.Block (ab 0 + 64#64) .full rec.signature ∗
       ptsToU64 (ab 0 + 88#64) .full rec.timestamp ∗
       ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4)
      (fun v => { rec with privateKey := v })
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (fun v => by unfold SpkFieldsStackOwn SpkBytesField.vecAddr; sep_perm)
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (by unfold SignedPreKeyRecordStructure.mergeField SpkBytesField.tag; rfl)
      (fun errPtr paE saE _ hopt_none hpp hps hpr hsr => by
        subst hopt_none
        prog_alloca_split (ab 0 + 112#64) into [8, 40]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps 4
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by sep_perm)
          (spk_push_err E hab_bd hsret_bd (ptsToUninit (ab 0) 16) (ptsToUninit (ab 0 + 120#64) 40)
            (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
            errPtr (ext.symAddr 4) (ext.symAddr 8) 11#64
            rec pad4 tail72 paE saE hpad4 htail72 hpp hps hpr hsr))
  | sig =>
    refine hcall_common
      (RustVecU8Own m.Block (ab 0 + 16#64) .full rec.publicKey ∗
       RustVecU8Own m.Block (ab 0 + 40#64) .full rec.privateKey ∗
       ptsToU64 (ab 0 + 88#64) .full rec.timestamp ∗
       ptsToU32 (ab 0 + 96#64) .full rec.id ∗ ptsTo (ab 0 + 100#64) .full pad4)
      (fun v => { rec with signature := v })
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (fun v => by unfold SpkFieldsStackOwn SpkBytesField.vecAddr; sep_perm)
      (by unfold SpkFieldsStackOwn SpkBytesField.vecAddr SpkBytesField.get; sep_perm)
      (by unfold SignedPreKeyRecordStructure.mergeField SpkBytesField.tag; rfl)
      (fun errPtr paE saE _ hopt_none hpp hps hpr hsr => by
        subst hopt_none
        prog_alloca_split (ab 0 + 112#64) into [8, 40]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps 1; prog_enter; prog_steps 4; prog_enter; prog_steps 2
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by sep_perm)
          (spk_push_err E hab_bd hsret_bd (ptsToUninit (ab 0) 16) (ptsToUninit (ab 0 + 120#64) 40)
            (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
            errPtr (ext.symAddr 4) (ext.symAddr 5) 9#64
            rec pad4 tail72 paE saE hpad4 htail72 hpp hps hpr hsr))

private theorem spk_branch_tag1 (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (curBs rest : List (BitVec 8)) (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hdk : decodeKey curBs = some ((1, wt), rest))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hih : ∀ k < curBs.length, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut k) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 20
      [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr,
       .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  obtain ⟨hrest_lt, hrest_drop⟩ := decodeKey_some_drop hdk
  have hrest_le : rest.length ≤ bs.length := by omega
  have hrest_drop_bs : rest = bs.drop (bs.length - rest.length) :=
    (drop_chain hcur_le hcur_drop (Nat.le_of_lt hrest_lt) hrest_drop).2
  have hslice_split := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop_bs
  obtain ⟨_, _, _, _, hpa_m, hsa_m, hpa_p, hsa_p, hpa_pr, hsa_pr, _, _, hnext_b⟩ :=
    spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem
  prog_enter; prog_steps_block
  by_cases hwt : wt = .varint
  · subst hwt
    prog_branch_false by decide
    prog_enter; prog_steps_block
    have hrest_lt64 : rest.length < 2 ^ 64 := by
      have : FILE_CAP < 2 ^ 64 := by decide
      omega
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (P := spkProg) (ext := ext)
      (xs := [ab 0 + 104#64])
      (F := SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
            ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
            ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)))
      rfl (E.callVarint (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
        dqSlice rest paCur saCur hrest_lt64) rfl rfl ?_ fun r0 r1 => ?_
    · sep_rw [Entails.of_eq hslice_split]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, hpa_m, hsa_m⟩ Entails.rfl))
    · dsimp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hrejoin_s : (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
          ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) =
          ptsTo slicePtr dqSlice bs := hslice_split.symm
      cases hdv : decodeVarint rest with
      | some p =>
        rcases p with ⟨val, nextBs⟩
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_)
        subst hr0; subst hr1
        have hm_some : SignedPreKeyRecordStructure.mergeField rec 1 .varint rest =
            some ({ rec with id := r1.truncate 32 }, nextBs) := by
          unfold SignedPreKeyRecordStructure.mergeField mergeUint32; simp [hdv]
        obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix rest 0 0 r1 nextBs hdv
        obtain ⟨hnext_le_r, hnext_drop_r⟩ := suffix_of_drop_k hkle hdrop
        have hnext_lt : nextBs.length < curBs.length := by omega
        have hnext_le_bs : nextBs.length ≤ bs.length := by omega
        have hnext_drop_bs : nextBs = bs.drop (bs.length - nextBs.length) :=
          (drop_chain hrest_le hrest_drop_bs hnext_le_r hnext_drop_r).2
        obtain ⟨hopt_next, hsteps_next⟩ := spk_step_ok hcur_ne hdk hm_some
        obtain ⟨hpa_n, hsa_n, hpr_n, hsr_n⟩ := hnext_b (spkDecodeSteps nextBs.length { rec with id := r1.truncate 32 } nextBs) (by omega)
        have hadv := spk_advance_ptr slicePtr (k := nextBs.length) (m := rest.length) (n := bs.length) hnext_le_r hrest_le
        have hcur_eq : CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
            ((slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs =
            CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
              (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by rw [hadv]
        dsimp only [SpkFieldsStackOwn]
        prog_steps_block; prog_enter; prog_steps_block
        dsimp only [ProofLib.V4.Val.encodeLE]
        sep_rw [Entails.of_eq hrejoin_s, Entails.of_eq hcur_eq]
        exact Entails.trans (by unfold SpkFieldsStackOwn ptsToU32; sep_perm)
          (spk_after_field hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length))
            nextBs { rec with id := r1.truncate 32 } opt pad4 tail72 paCur saCur
            (by omega) hpad4 htail72 (hopt.trans hopt_next) (by omega) (by omega) fun hne =>
              hih nextBs.length hnext_lt nextBs { rec with id := r1.truncate 32 } paCur saCur pad4 tail72
                rfl hne hnext_le_bs hnext_drop_bs (hopt.trans hopt_next) hpa_n hsa_n hpr_n hsr_n hpad4 htail72)
      | none =>
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr0 => ?_)
        subst hr0
        have hopt_none : opt = none := by
          rw [hopt]; exact spk_step_none hcur_ne (by simp [hdk, SignedPreKeyRecordStructure.mergeField, mergeUint32, hdv])
        subst hopt_none
        have hnz := cliProstDecodeErr0Own_peek_nz m.Block r1
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hnz) ?_)
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr1_nz => ?_)
        sep_rw [Entails.of_eq hrejoin_s]
        prog_steps_block; prog_enter; prog_steps_block
        prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hr1_nz (beq_iff_eq.mp h)
        prog_alloca_split (ab 0 + 112#64) into [8, 40]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        prog_enter; prog_steps 4
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by sep_perm)
          (spk_push_err E hab_bd hsret_bd (ptsToUninit (ab 0) 16) (ptsToUninit (ab 0 + 120#64) 40)
            (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
            r1 (ext.symAddr 4) (ext.symAddr 7) 2#64
            rec pad4 tail72 _ _ hpad4 htail72 hpa_p hsa_p hpa_pr hsa_pr)
  · have hopt_none : opt = none := by
      rw [hopt]; exact spk_step_none hcur_ne (by simp [hdk, SignedPreKeyRecordStructure.mergeField, mergeUint32, hwt])
    subst hopt_none
    have hwt_ne : (BitVec.ofNat 64 wt.toNat != 0#64) = true := by cases wt <;> first | exact absurd rfl hwt | decide
    prog_branch_true by exact hwt_ne
    dsimp only [CliProstBufCursorOwn]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
    prog_alloca_split (ab 0 + 112#64) into [8, 1, 1, 38]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    refine wpProgOps_call_materialize_at (ab 0 + 122#64) 38 (by sep_perm) fun pad38 hp38 => ?_
    let b0 : BitVec 8 := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBytes : List (BitVec 8) := leBytes64 0x8000000000000006#64 ++ ([b0] ++ ([0#8] ++ pad38))
    have hkb_eq := pack_kind_u64_u8_u8_tail (ab 0 + 112#64) 0x8000000000000006#64 b0 0#8 pad38 hp38
    rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by bv_omega,
        show (ab 0 + 112#64) + 9#64 = ab 0 + 121#64 by bv_omega,
        show (ab 0 + 112#64) + 10#64 = ab 0 + 122#64 by bv_omega] at hkb_eq
    have h40 : ([b0] ++ ([0#8] ++ pad38)).length = 40 := by simp [hp38]
    have hkb_len : kindBytes.length = 48 := by simp [kindBytes, hp38]
    have hkb_no : ProstKindNonOwning kindBytes :=
      prostKindNonOwning_of_word (w := 0x8000000000000006#64) (k := 6) _ h40 (by omega) (by unfold speTagBaseWord; bv_omega)
    have hk_bd : (ab 0 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
      have : (ab 0 + 112#64).toNat = (ab 0).toNat + 112 := by bv_omega
      omega
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
      (xs := [ab 0 + 112#64])
      (F := ptsToU64 (ab 0) .full (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
            SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
            ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗ ptsTo slicePtr dqSlice bs)
      rfl (E.callFrom (ab 0 + 112#64) kindBytes paCur saCur) rfl rfl ?_ fun errPtr => ?_
    · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hkb_eq)) ?_)
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hk_bd, hkb_len, hpa_m, hsa_m⟩ Entails.rfl))
    · have hlen8 : (kindBytes.take 8).length = 8 := by simp [hkb_len]
      have hsplit48 : ptsTo (ab 0 + 112#64) .full kindBytes =
          (ptsTo (ab 0 + 112#64) .full (kindBytes.take 8) ∗ ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8)) := by
        conv_lhs => rw [← List.take_append_drop 8 kindBytes]
        have h := ptsTo_append (addr := ab 0 + 112#64) (dq := .full)
          (bs1 := kindBytes.take 8) (bs2 := kindBytes.drop 8) (by simp [List.length_drop]; omega)
        rw [hlen8, show (ab 0 + 112#64) + BitVec.ofNat 64 8 = ab 0 + 120#64 by bv_omega] at h
        exact h
      have htake8 : ptsTo (ab 0 + 112#64) .full (kindBytes.take 8) =
          ptsToU64 (ab 0 + 112#64) .full (word64OfBytesLE (kindBytes.take 8) 0) := by
        unfold ptsToU64
        have h8 : 0 + 8 ≤ (kindBytes.take 8).length := by omega
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE h8, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen8)]
      sep_rw [Entails.of_eq (hsplit48.trans (by rw [htake8]))]
      prog_steps_block; prog_enter; prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64,
        List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      have herr0 : ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 0 [] ⊢ CliProstDecodeErr0Own m.Block errPtr :=
        cliProstDecodeErr0Own_of_inner m.Block errPtr kindBytes hkb_no
      have h40' : ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8) ⊢ |==> ptsToUninit (ab 0 + 120#64) 40 := by
        simpa [List.length_drop, hkb_len] using ptsTo_uninit_of_full (ab 0 + 120#64) (kindBytes.drop 8)
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ herr0) ?_)
      exact Entails.trans (by sep_perm)
        (spk_push_err E hab_bd hsret_bd
          (ptsToU64 (ab 0) .full (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
           ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 rest.length))
          (ptsTo (ab 0 + 120#64) .full (kindBytes.drop 8))
          (abHead_cursor_bupd (ab 0) _ rest.length) h40'
          errPtr (ext.symAddr 4) (ext.symAddr 7) 2#64
          rec pad4 tail72 _ _ hpad4 htail72 hpa_p hsa_p hpa_pr hsa_pr)

private theorem spk_branch_tag5 (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (curBs rest : List (BitVec 8)) (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hdk : decodeKey curBs = some ((5, wt), rest))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hih : ∀ k < curBs.length, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut k) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 11
      [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 sretPtr,
       .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  obtain ⟨hrest_lt, hrest_drop⟩ := decodeKey_some_drop hdk
  have hrest_le : rest.length ≤ bs.length := by omega
  have hrest_drop_bs : rest = bs.drop (bs.length - rest.length) :=
    (drop_chain hcur_le hcur_drop (Nat.le_of_lt hrest_lt) hrest_drop).2
  obtain ⟨_, _, _, _, hpa_m, hsa_m, hpa_p, hsa_p, hpa_pr, hsa_pr, _, _, hnext_b⟩ :=
    spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem
  dsimp only [CliProstBufCursorOwn]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hcur_bd => ?_)
  prog_enter; prog_steps_block
  by_cases hwt : wt = .sixtyFourBit
  · subst hwt
    prog_branch_false by decide
    prog_enter; prog_steps_block
    have hrest_lt64 : rest.length < 2 ^ 64 := by
      have : FILE_CAP < 2 ^ 64 := by decide
      omega
    by_cases hlt8 : rest.length < 8
    · have hopt_none : opt = none := by
        rw [hopt]; apply spk_step_none hcur_ne
        simp only [hdk, SignedPreKeyRecordStructure.mergeField, mergeFixed64, ne_eq, not_true_eq_false, ↓reduceIte]
        match rest, hlt8 with
        | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
        | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
      subst hopt_none
      prog_branch_true by
        rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrest_lt64]
        omega
      prog_alloca_split (ab 0 + 112#64) into [8, 40]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter; prog_steps 3
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      exact Entails.trans (by dsimp only [SpkTag5ErrKind.own]; sep_perm)
        (spk_from_and_push E hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
          rest.length .shortBuf rec pad4 tail72 paCur saCur hpad4 htail72 hpa_m hsa_m hpa_p hsa_p hpa_pr hsa_pr)
    · have hge8 : 8 ≤ rest.length := by omega
      prog_branch_false by
        rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrest_lt64]
        omega
      match hrest_eq : rest with
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
      | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
        simp at hge8
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs =>
        subst hrest_eq
        let ts : BitVec 64 := le64 b0 b1 b2 b3 b4 b5 b6 b7
        have hslice_split := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop_bs
        have h8_split : ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) dqSlice
              (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs) =
            (ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) dqSlice ts ∗
             ptsTo ((slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) + 8#64) dqSlice nextBs) := by
          unfold ptsToU64; rw [leBytes64_le64]
          have h := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length))
            (dq := dqSlice) (bs1 := [b0, b1, b2, b3, b4, b5, b6, b7]) (bs2 := nextBs) (by simp at hrest_lt64 ⊢; omega)
          simpa using h
        sep_rw [Entails.of_eq hslice_split, Entails.of_eq h8_split]
        dsimp only [SpkFieldsStackOwn]
        prog_enter; prog_steps 10
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        have hrejoin : (ptsTo slicePtr dqSlice (bs.take (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) ∗
            ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) dqSlice ts ∗
            ptsTo ((slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) + 8#64) dqSlice nextBs) =
            ptsTo slicePtr dqSlice bs := by
          rw [← h8_split, ← hslice_split]
        have hsub8 : BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - 8#64 =
            BitVec.ofNat 64 nextBs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat, List.length_cons] at hrest_lt64 ⊢
          omega
        have hadv8 : (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) + 8#64 =
            slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length) := by
          have h := spk_advance_ptr slicePtr (k := nextBs.length)
            (m := (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length) (n := bs.length) (by simp; omega) hrest_le
          have hdiff : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - nextBs.length = 8 := by simp; omega
          rw [hdiff] at h; exact h
        have hm_some : SignedPreKeyRecordStructure.mergeField rec 5 .sixtyFourBit
            (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs) = some ({ rec with timestamp := ts }, nextBs) := rfl
        have hnext_lt : nextBs.length < curBs.length := by simp at hrest_lt; omega
        have hnext_le_bs : nextBs.length ≤ bs.length := by simp at hrest_le; omega
        have hnext_drop_bs : nextBs = bs.drop (bs.length - nextBs.length) := by
          have hd8 : nextBs = (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).drop
              ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - nextBs.length) := by
            have hdiff : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - nextBs.length = 8 := by simp; omega
            rw [hdiff]; rfl
          exact (drop_chain hrest_le hrest_drop_bs (by simp; omega) hd8).2
        obtain ⟨hopt_next, hsteps_next⟩ := spk_step_ok hcur_ne hdk hm_some
        obtain ⟨hpa_n, hsa_n, hpr_n, hsr_n⟩ := hnext_b (spkDecodeSteps nextBs.length { rec with timestamp := ts } nextBs) (by omega)
        have hcur_next : (ptsToU64 (ab 0 + 104#64) .full (ab 0) ∗
            ptsTo (ab 0) .full (leBytes64 ((slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length)) + 8#64)) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length - 8#64))) ⊢
            CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by
          rw [hadv8, hsub8]
          have hbd_next : (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)).toNat + nextBs.length ≤ 2 ^ 64 := by
            by_cases hn0 : nextBs.length = 0
            · rw [hn0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
            · have hbs_lt64 : bs.length < 2 ^ 64 := by
                have : FILE_CAP < 2 ^ 64 := by decide
                omega
              have hsub_lt : bs.length - nextBs.length < 2 ^ 64 := by omega
              have hsum_lt : slicePtr.toNat + (bs.length - nextBs.length) < 2 ^ 64 := by omega
              have hadd_toNat : (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)).toNat = slicePtr.toNat + (bs.length - nextBs.length) := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hsum_lt]
              omega
          exact pure_sepConj_intro_left ⟨hcur_bd.1, hcur_bd.2.1, hbd_next⟩ Entails.rfl
        sep_rw [Entails.of_eq hrejoin, hcur_next]
        refine Entails.trans ?_
          (spk_after_field hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length))
            nextBs { rec with timestamp := ts } opt pad4 tail72 paCur saCur
            (by simp at hrest_lt64; omega) hpad4 htail72 (hopt.trans hopt_next) (by omega) (by omega) fun hne =>
              hih nextBs.length hnext_lt nextBs { rec with timestamp := ts } paCur saCur pad4 tail72
                rfl hne hnext_le_bs hnext_drop_bs (hopt.trans hopt_next) hpa_n hsa_n hpr_n hsr_n hpad4 htail72)
        unfold SpkFieldsStackOwn ptsToU64; sep_perm
  · have hopt_none : opt = none := by
      rw [hopt]; exact spk_step_none hcur_ne (by simp [hdk, SignedPreKeyRecordStructure.mergeField, mergeFixed64, hwt])
    subst hopt_none
    have hwt_ne : (BitVec.ofNat 64 wt.toNat != 1#64) = true := by cases wt <;> first | exact absurd rfl hwt | decide
    prog_branch_true by exact hwt_ne
    prog_alloca_split (ab 0 + 112#64) into [8, 2, 38]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps 6
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.asInt]
    exact Entails.trans (by dsimp only [SpkTag5ErrKind.own]; sep_perm)
      (spk_from_and_push E hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
        rest.length (.badWt (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat))) 1#16))
        rec pad4 tail72 paCur saCur hpad4 htail72 hpa_m hsa_m hpa_p hsa_p hpa_pr hsa_pr)

private theorem spk_branch_skip (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (curBs rest : List (BitVec 8)) (tag : Nat) (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (htag6 : 6 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hdk : decodeKey curBs = some ((tag, wt), rest))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hih : ∀ k < curBs.length, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut k) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 24
      [.int .w64 (BitVec.ofNat 64 wt.toNat), .int .w64 (BitVec.ofNat 64 tag),
       .int .w64 sretPtr, .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 160#64)] := by
  obtain ⟨hrest_lt, hrest_drop⟩ := decodeKey_some_drop hdk
  have hrest_le : rest.length ≤ bs.length := by omega
  have hrest_drop_bs : rest = bs.drop (bs.length - rest.length) :=
    (drop_chain hcur_le hcur_drop (Nat.le_of_lt hrest_lt) hrest_drop).2
  have hslice_split := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop_bs
  obtain ⟨_, _, _, _, hpa_m, hsa_m, _, _, _, _, hpa_e, hsa_e, hnext_b⟩ :=
    spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem
  have hrest_lt64 : rest.length < 2 ^ 64 := by
    have : FILE_CAP < 2 ^ 64 := by decide
    omega
  have hwt_tr : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> decide
  have htag_tr : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by bv_omega
  have htag32_toNat : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmerge_skip : SignedPreKeyRecordStructure.mergeField rec tag wt rest =
      (skipField (2 * rest.length + 2) recursionLimit tag wt rest).map fun r => (rec, r) := by
    obtain ⟨k, rfl⟩ : ∃ k, tag = k + 6 := ⟨tag - 6, by omega⟩
    unfold SignedPreKeyRecordStructure.mergeField skipUnknown
    cases skipField (2 * rest.length + 2) recursionLimit (k + 6) wt rest <;> rfl
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := spkProg) (ext := ext)
    (xs := [BitVec.ofNat 64 wt.toNat, BitVec.ofNat 64 tag, ab 0 + 104#64, 100#64])
    (F := SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
          ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)))
    rfl (E.callSkip wt (BitVec.ofNat 32 tag) recursionLimit (ab 0 + 104#64) (ab 0)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hrest_lt64 (by decide))
    rfl rfl ?_ fun r0 => ?_
  · sep_rw [Entails.of_eq hslice_split]
    have h100 : (100#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 recursionLimit := by decide
    exact Entails.trans (by sep_perm) (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hwt_tr, htag_tr, rfl, h100, by decide, hpa_m, hsa_m⟩ Entails.rfl))
  · dsimp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [htag32_toNat]
    have hrejoin_s : (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
        ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) =
        ptsTo slicePtr dqSlice bs := hslice_split.symm
    cases hsf : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
    | some nextBs =>
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr0 => ?_)
      subst hr0
      have hm_some : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec, nextBs) := by
        rw [hmerge_skip, hsf]; rfl
      obtain ⟨hnext_le_r, hnext_drop_r⟩ := skipField_some_suffix hsf
      have hnext_lt : nextBs.length < curBs.length := by omega
      have hnext_le_bs : nextBs.length ≤ bs.length := by omega
      have hnext_drop_bs : nextBs = bs.drop (bs.length - nextBs.length) :=
        (drop_chain hrest_le hrest_drop_bs hnext_le_r hnext_drop_r).2
      obtain ⟨hopt_next, hsteps_next⟩ := spk_step_ok hcur_ne hdk hm_some
      obtain ⟨hpa_n, hsa_n, hpr_n, hsr_n⟩ := hnext_b (spkDecodeSteps nextBs.length rec nextBs) (by omega)
      have hadv := spk_advance_ptr slicePtr (k := nextBs.length) (m := rest.length) (n := bs.length) hnext_le_r hrest_le
      have hcur_eq : CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
          ((slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs =
          CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by rw [hadv]
      prog_steps 2
      sep_rw [Entails.of_eq hrejoin_s, Entails.of_eq hcur_eq]
      exact Entails.trans (by sep_perm)
        (spk_after_field hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length))
          nextBs rec opt pad4 tail72 paCur saCur (by omega) hpad4 htail72 (hopt.trans hopt_next)
          (by omega) (by omega) fun hne =>
            hih nextBs.length hnext_lt nextBs rec paCur saCur pad4 tail72
              rfl hne hnext_le_bs hnext_drop_bs (hopt.trans hopt_next) hpa_n hsa_n hpr_n hsr_n hpad4 htail72)
    | none =>
      dsimp only
      have hopt_none : opt = none := by
        rw [hopt]; exact spk_step_none hcur_ne (by simp [hdk, hmerge_skip, hsf])
      subst hopt_none
      have herr_rfl : CliProstDecodeErr0Own m.Block [r0][0]! = CliProstDecodeErr0Own m.Block r0 := rfl
      have hnz := cliProstDecodeErr0Own_peek_nz m.Block r0
      sep_rw [Entails.of_eq herr_rfl, hnz]
      refine pure_sepConj_elim_left fun hr0_nz => ?_
      sep_rw [Entails.of_eq hrejoin_s]
      prog_steps_block
      prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hr0_nz (beq_iff_eq.mp h)
      prog_enter; prog_steps 2; prog_enter; prog_steps 2
      exact Entails.trans (by sep_perm)
        (spk_err0_to_epilogue E hab_bd hsret_bd r0 rec pad4 tail72 _ _ hpad4 htail72 hpa_e hsa_e)

private theorem spk_loop_at_call (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (pad4 tail72 : List (BitVec 8))
    (paCur saCur : Nat) (hcur_ne : curBs ≠ []) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpad4 : pad4.length = 4) (htail72 : tail72.length = 72)
    (hih : ∀ k < curBs.length, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut k) :
    (CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
     SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗
     ptsToUninit (ab 0 + 112#64) 48 ∗
     ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
     ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur) ⊢
    wpOps (progArch arm64V4Arch .erased spkProg ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o)
      [ProofLib.V4.Op.call 1 2 [0],
       ProofLib.V4.Op.pure (ProofLib.V4.CorePureOp.const ProofLib.V4.W.w64 1#64) [],
       ProofLib.V4.Op.pure (ProofLib.V4.CorePureOp.bin ProofLib.V4.BinOp.and ProofLib.V4.W.w64) [2, 0],
       ProofLib.V4.Op.pure (ProofLib.V4.CorePureOp.const ProofLib.V4.W.w64 0#64) [],
       ProofLib.V4.Op.pure (ProofLib.V4.CorePureOp.cmp ProofLib.V4.CmpPred.ne ProofLib.V4.W.w64) [1, 0]]
      [.int .w64 (ab 0 + 104#64), .int .w64 0x38#64, .int .w64 (ab 0 + 160#64),
       .int .w64 (ab 0 + 16#64), .int .w64 sretPtr]
      (fun env' =>
        wpTerm (progArch arm64V4Arch .erased spkProg ext cfg (fun o _ => onExit o))
          .erased ext 3
          (wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut)
          (SpkPost m ab sretPtr slicePtr dqSlice bs opt physOut slotsOut)
          (SpkPost m ab sretPtr slicePtr dqSlice bs opt physOut slotsOut)
          (.condBr 0 43 [4, 10, 9] 4 [4, 10, 9, 8]) env') := by
  have hslice_split := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hcur_le hcur_drop
  obtain ⟨_, _, _, _, hpa_m, hsa_m, _, _, _, _, hpa_e, hsa_e, _⟩ :=
    spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem
  have hcur_lt64 : curBs.length < 2 ^ 64 := by
    have : FILE_CAP < 2 ^ 64 := by decide
    omega
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (P := spkProg) (ext := ext)
    (xs := [ab 0 + 104#64])
    (F := SpkFieldsStackOwn m.Block (ab 0) rec pad4 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
          ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72 ∗
          ptsTo slicePtr dqSlice (bs.take (bs.length - curBs.length)))
    rfl (E.callVarint (ab 0 + 104#64) (ab 0) (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length))
      dqSlice curBs paCur saCur hcur_lt64) rfl rfl ?_ fun r0 key => ?_
  · sep_rw [Entails.of_eq hslice_split]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hpa_m, hsa_m⟩ Entails.rfl))
  · have hrejoin_s : (ptsTo slicePtr dqSlice (bs.take (bs.length - curBs.length)) ∗
        ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) dqSlice curBs) =
        ptsTo slicePtr dqSlice bs := hslice_split.symm
    cases hdv : decodeVarint curBs with
    | none =>
      dsimp only
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr0 => ?_)
      have hr0' : r0 = 1#64 := hr0
      subst hr0'
      have hopt_none : opt = none := by
        rw [hopt]; exact spk_step_none hcur_ne (by simp [decodeKey, hdv])
      subst hopt_none
      have herr_rfl : CliProstDecodeErr0Own m.Block [1#64, key][1]! = CliProstDecodeErr0Own m.Block key := rfl
      sep_rw [Entails.of_eq hrejoin_s, Entails.of_eq herr_rfl]
      prog_steps 2
      exact Entails.trans (by sep_perm)
        (spk_err0_to_epilogue E hab_bd hsret_bd key rec pad4 tail72 _ _ hpad4 htail72 hpa_e hsa_e)
    | some p =>
      rcases p with ⟨key', rest⟩
      dsimp only
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_)
      have hr0' : r0 = 0#64 := hr0
      have hr1' : key = key' := hr1
      subst hr0'; subst hr1'
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdv
      obtain ⟨hrest_le_c, hrest_drop_c⟩ := suffix_of_drop_k hkle hdrop
      have hadv := spk_advance_ptr slicePtr (k := rest.length) (m := curBs.length) (n := bs.length) hrest_le_c hcur_le
      have hcur_eq : CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
          ((slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) + BitVec.ofNat 64 (curBs.length - rest.length)) rest =
          CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by rw [hadv]
      sep_rw [Entails.of_eq hrejoin_s, Entails.of_eq hcur_eq]
      prog_steps_block; prog_enter; prog_steps_block
      by_cases hhi : 2 ^ 32 ≤ key.toNat
      · have hopt_none : opt = none := by
          rw [hopt]; apply spk_step_none hcur_ne
          simp [decodeKey, hdv, show 4294967296 ≤ key.toNat by omega]
        subst hopt_none
        prog_branch_true by exact key_hi32_ne_iff.mpr hhi
        dsimp only [CliProstBufCursorOwn]
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        prog_alloca_split (ab 0 + 112#64) into [8, 8, 32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_enter; prog_steps 4
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by dsimp only [SpkFromTail.own]; sep_perm)
          (spk_from_err E hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
            0x8000000000000004#64 rest.length (.u64And32 key)
            rec pad4 tail72 paCur saCur hpad4 htail72 (Or.inr (Or.inl rfl)) hpa_m hsa_m hpa_e hsa_e)
      · have h32 : key.toNat < 2 ^ 32 := by omega
        prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hhi (key_hi32_ne_iff.mp h)
        prog_steps_block
        by_cases hwt6 : 6 ≤ key.toNat % 8
        · have hopt_none : opt = none := by
            rw [hopt]; apply spk_step_none hcur_ne
            have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
              have hlt8 : key.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
              have h67 : key.toNat % 8 = 6 ∨ key.toNat % 8 = 7 := by omega
              rcases h67 with h | h <;> rw [h] <;> rfl
            simp [decodeKey, hdv, show ¬ (4294967296 ≤ key.toNat) by omega, hwt_none]
          subst hopt_none
          prog_branch_true by
            rw [BitVec.ule_iff_toNat_le, key_and7_toNat]; simp; omega
          dsimp only [CliProstBufCursorOwn]
          refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
          prog_alloca_split (ab 0 + 112#64) into [8, 8, 32]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_enter; prog_steps 4
          dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
          exact Entails.trans (by dsimp only [SpkFromTail.own]; sep_perm)
            (spk_from_err E hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
              0x8000000000000003#64 rest.length (.u64And32 (key &&& 7#64))
              rec pad4 tail72 paCur saCur hpad4 htail72 (Or.inl rfl) hpa_m hsa_m hpa_e hsa_e)
        · have hwt_lt6 : key.toNat % 8 < 6 := by omega
          prog_branch_false by
            rw [Bool.eq_false_iff, ne_eq, BitVec.ule_iff_toNat_le, key_and7_toNat]; simp; omega
          prog_steps_block
          obtain ⟨htag_val, htag_zero⟩ := spk_key_tag_trunc_lshr h32
          have hwt_some : ∃ wt : WireType, WireType.ofNat? (key.toNat % 8) = some wt ∧ wt.toNat = key.toNat % 8 := by
            have hcases : key.toNat % 8 = 0 ∨ key.toNat % 8 = 1 ∨ key.toNat % 8 = 2 ∨
                key.toNat % 8 = 3 ∨ key.toNat % 8 = 4 ∨ key.toNat % 8 = 5 := by omega
            rcases hcases with h | h | h | h | h | h <;> rw [h]
            · exact ⟨.varint, rfl, rfl⟩
            · exact ⟨.sixtyFourBit, rfl, rfl⟩
            · exact ⟨.lengthDelimited, rfl, rfl⟩
            · exact ⟨.startGroup, rfl, rfl⟩
            · exact ⟨.endGroup, rfl, rfl⟩
            · exact ⟨.thirtyTwoBit, rfl, rfl⟩
          obtain ⟨wt, hwt_eq, hwt_toNat⟩ := hwt_some
          by_cases htag0 : key.toNat / 8 = 0
          · have hopt_none : opt = none := by
              rw [hopt]; apply spk_step_none hcur_ne
              simp [decodeKey, hdv, show ¬ (4294967296 ≤ key.toNat) by omega,
                show key.toNat < 8 by omega, hwt_eq]
            subst hopt_none
            prog_branch_true by exact htag_zero.mpr htag0
            dsimp only [CliProstBufCursorOwn]
            refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
            prog_alloca_split (ab 0 + 112#64) into [8, 40]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            prog_enter; prog_steps 2
            exact Entails.trans (by dsimp only [SpkFromTail.own]; sep_perm)
              (spk_from_err E hab_bd hsret_bd (slicePtr + BitVec.ofNat 64 (bs.length - rest.length))
                0x8000000000000005#64 rest.length .uninit40
                rec pad4 tail72 paCur saCur hpad4 htail72 (Or.inr (Or.inr rfl)) hpa_m hsa_m hpa_e hsa_e)
          · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => htag0 (htag_zero.mp h)
            have hwt_word : key &&& 7#64 = BitVec.ofNat 64 wt.toNat := by
              apply BitVec.eq_of_toNat_eq
              rw [key_and7_toNat, BitVec.toNat_ofNat, hwt_toNat, Nat.mod_eq_of_lt (Nat.lt_trans hwt_lt6 (by decide))]
            have hdk : decodeKey curBs = some ((key.toNat / 8, wt), rest) := by
              unfold decodeKey; rw [hdv]
              simp [show ¬ (4294967296 ≤ key.toNat) by omega,
                show ¬ (key.toNat < 8) by omega, hwt_eq]
            have htag29 : key.toNat / 8 < 2 ^ 29 := by omega
            have hargs_eq : [Val.int .w64 (key &&& 7#64),
                Val.int .w64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3#32)),
                Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 16#64), Val.int .w64 (ab 0 + 160#64)] =
                [Val.int .w64 (BitVec.ofNat 64 wt.toNat), Val.int .w64 (BitVec.ofNat 64 (key.toNat / 8)),
                 Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 16#64), Val.int .w64 (ab 0 + 160#64)] := by
              rw [hwt_word, htag_val]
            refine Entails.trans ?_ (Entails.of_eq (congrArg (wpSpk m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut 7) hargs_eq.symm))
            prog_enter; prog_steps_block
            by_cases hle2 : key.toNat / 8 ≤ 2
            · prog_branch_true by exact (spk_tag_sle2_iff htag29).mpr hle2
              prog_steps_block
              by_cases ht1 : key.toNat / 8 = 1
              · prog_branch_true by exact (spk_tag_trunc32_eq_iff htag29 (by decide)).mpr ht1
                rw [ht1] at hdk
                exact Entails.trans (by sep_perm)
                  (spk_branch_tag1 E hab_bd hsret_bd hslice_bd hbs_cap curBs rest wt rec opt pad4 tail72
                    paCur saCur hcur_ne hcur_le hcur_drop hdk hopt hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)
              · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => ht1 ((spk_tag_trunc32_eq_iff htag29 (by decide)).mp h)
                have ht2 : key.toNat / 8 = 2 := by omega
                prog_steps_block
                prog_branch_false by
                  rw [Bool.eq_false_iff, ne_eq, bne_iff_ne, not_not]
                  exact beq_iff_eq.mp ((spk_tag_trunc32_eq_iff htag29 (by decide)).mpr ht2)
                rw [ht2] at hdk
                exact Entails.trans (by sep_perm)
                  (spk_branch_bytes E .pubKey hab_bd hsret_bd hslice_bd hbs_cap curBs rest wt rec opt pad4 tail72
                    paCur saCur hcur_ne hcur_le hcur_drop hdk hopt hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)
            · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => hle2 ((spk_tag_sle2_iff htag29).mp h)
              prog_steps_block
              by_cases ht3 : key.toNat / 8 = 3
              · prog_branch_true by exact (spk_tag_trunc32_eq_iff htag29 (by decide)).mpr ht3
                rw [ht3] at hdk
                exact Entails.trans (by sep_perm)
                  (spk_branch_bytes E .privKey hab_bd hsret_bd hslice_bd hbs_cap curBs rest wt rec opt pad4 tail72
                    paCur saCur hcur_ne hcur_le hcur_drop hdk hopt hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)
              · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => ht3 ((spk_tag_trunc32_eq_iff htag29 (by decide)).mp h)
                prog_steps_block
                by_cases ht4 : key.toNat / 8 = 4
                · prog_branch_true by exact (spk_tag_trunc32_eq_iff htag29 (by decide)).mpr ht4
                  rw [ht4] at hdk
                  exact Entails.trans (by sep_perm)
                    (spk_branch_bytes E .sig hab_bd hsret_bd hslice_bd hbs_cap curBs rest wt rec opt pad4 tail72
                      paCur saCur hcur_ne hcur_le hcur_drop hdk hopt hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)
                · prog_branch_false by exact Bool.eq_false_iff.mpr fun h => ht4 ((spk_tag_trunc32_eq_iff htag29 (by decide)).mp h)
                  prog_steps_block
                  by_cases ht5 : key.toNat / 8 = 5
                  · prog_branch_false by
                      rw [Bool.eq_false_iff, ne_eq, bne_iff_ne, not_not]
                      exact beq_iff_eq.mp ((spk_tag_trunc32_eq_iff htag29 (by decide)).mpr ht5)
                    rw [ht5] at hdk
                    exact Entails.trans (by sep_perm)
                      (spk_branch_tag5 E hab_bd hsret_bd hslice_bd hbs_cap curBs rest wt rec opt pad4 tail72
                        paCur saCur hcur_ne hcur_le hcur_drop hdk hopt hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)
                  · prog_branch_true by
                      rw [bne_iff_ne]; intro heq
                      exact ht5 ((spk_tag_trunc32_eq_iff htag29 (by decide)).mp (beq_iff_eq.mpr heq))
                    exact Entails.trans (by sep_perm)
                      (spk_branch_skip E hab_bd hsret_bd hslice_bd hbs_cap curBs rest (key.toNat / 8) wt rec opt pad4 tail72
                        paCur saCur hcur_ne hcur_le hcur_drop (by omega) htag29 hdk hopt
                        hpa_cur hsa_cur hpa_rem hsa_rem hpad4 htail72 hih)

private theorem spk_loop (E : SpkExt m ext)
    (hab_bd : (ab 0).toNat + 160 ≤ 2 ^ 64) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (opt : Option SignedPreKeyRecordStructure) :
    ∀ n, SpkLoopIH m ext cfg ab sretPtr slicePtr dqSlice bs opt physOut slotsOut n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rec paCur saCur pad4 tail72 hn hne hle hdrop hopt hpa hsa hpr hsr hpad4 htail72
    subst hn
    prog_enter; prog_steps 1
    exact spk_loop_at_call E hab_bd hsret_bd hslice_bd hbs_cap curBs rec opt pad4 tail72
      paCur saCur hne hle hdrop hopt hpa hsa hpr hsr hpad4 htail72 ih

private theorem spk_wp_core (E : SpkExt m ext)
    (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (physAvail slotsAvail : Nat)
    (hpa : spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail)
    (hsa : spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail) :
    (ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased spkProg ext cfg (fun o _ => onExit o) 12 0
      ([sretPtr, slicePtr, BitVec.ofNat 64 bs.length].map (Val.int .w64))
      (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        SignedPreKeyDecodeResultOwn m.Block sretPtr
          (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
               (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs))) := by
  have hsret_split : ptsToUninit sretPtr 88 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 72) :=
    (ptsToUninit_merge sretPtr 16 72 (by omega)).symm
  sep_rw [Entails.of_eq hsret_split]
  prog_inline; intro ab _; dsimp only [List.map]
  change ((ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 72 ∗
           ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ∗
          (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 160 ∗ emp))) ⊢ _
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _))
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hab_bd => ?_))
  prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 16, 16, 4, 4, 8, 48]
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine wpProgOps_call_materialize_at (sretPtr + 16#64) 72 (by sep_perm) fun tail72 htail72 => ?_
  refine wpProgOps_call_materialize_at (ab 0 + 100#64) 4 (by sep_perm) fun pad4 hpad4 => ?_
  have hp16 : ptsTo (ab 0 + 16#64) .full (leBytes128 0x00000000000000010000000000000000#128) =
      (ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsToU64 (ab 0 + 24#64) .full 1#64) := by
    have h := (ptsToU64_pair_eq_u128 (ab 0 + 16#64) 0#64 1#64).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hp32 : ptsTo (ab 0 + 32#64) .full (leBytes128 0#128) =
      (ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (ab 0 + 40#64) .full 0#64) := by
    have h := (ptsToU64_pair_eq_u128 (ab 0 + 32#64) 0#64 0#64).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hp48 : ptsTo (ab 0 + 48#64) .full (leBytes128 0x00000000000000000000000000000001#128) =
      (ptsToU64 (ab 0 + 48#64) .full 1#64 ∗ ptsToU64 (ab 0 + 56#64) .full 0#64) := by
    have h := (ptsToU64_pair_eq_u128 (ab 0 + 48#64) 1#64 0#64).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hp64 : ptsTo (ab 0 + 64#64) .full (leBytes128 0x00000000000000010000000000000000#128) =
      (ptsToU64 (ab 0 + 64#64) .full 0#64 ∗ ptsToU64 (ab 0 + 72#64) .full 1#64) := by
    have h := (ptsToU64_pair_eq_u128 (ab 0 + 64#64) 0#64 1#64).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hp80 : ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) =
      (ptsToU64 (ab 0 + 80#64) .full 0#64 ∗ ptsToU64 (ab 0 + 88#64) .full 0#64) := by
    have h := (ptsToU64_pair_eq_u128 (ab 0 + 80#64) 0#64 0#64).symm
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  have hv1 := rustVecU8Own_nil m.Block (ab 0 + 16#64) (by bv_omega)
  have hv2 := rustVecU8Own_nil m.Block (ab 0 + 40#64) (by bv_omega)
  have hv3 := rustVecU8Own_nil m.Block (ab 0 + 64#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3
  have hcur_init :
      (ptsTo (ab 0 + 104#64) .full (leBytes64 (ab 0)) ∗
       ptsTo (ab 0) .full (leBytes64 slicePtr) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
      CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) slicePtr bs :=
    pure_sepConj_intro_left ⟨by bv_omega, by omega, hslice_bd⟩ Entails.rfl
  sep_rw [Entails.of_eq hp16, Entails.of_eq hp32, Entails.of_eq hp48,
    Entails.of_eq hp64, Entails.of_eq hp80, hv1, hv2, hv3, hcur_init]
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil, spkDecodeSteps] at hpa hsa hslice_bd ⊢
    obtain ⟨_, _, _, _, hpa_m, hsa_m, _, _, _, _, hpa_e, hsa_e, _⟩ :=
      spk_step1_budget hpa hsa (Nat.le_refl _) (Nat.le_refl _)
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr2 (P := spkProg) (ext := ext)
      (xs := [ab 0 + 104#64])
      (F := SpkFieldsStackOwn m.Block (ab 0) .empty pad4 ∗ ptsToUninit (ab 0 + 112#64) 48 ∗
            ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full tail72)
      rfl (E.callVarint (ab 0 + 104#64) (ab 0) slicePtr dqSlice [] physAvail slotsAvail (by decide))
      rfl rfl ?_ fun r0 r1 => ?_
    · exact Entails.trans (by unfold SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hpa_m, hsa_m⟩ Entails.rfl))
    · dsimp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [show decodeVarint [] = none from rfl]; dsimp only []
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hr0 => ?_)
      subst hr0
      prog_steps 2
      exact Entails.trans (by sep_perm)
        (spk_err0_to_epilogue E hab_bd hsret_bd r1 .empty pad4 tail72 _ _ hpad4 htail72 hpa_e hsa_e)
  | cons b0 bs0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hcur_eq : CliProstBufCursorOwn (ab 0 + 104#64) (ab 0) slicePtr (b0 :: bs0) =
        CliProstBufCursorOwn (ab 0 + 104#64) (ab 0)
          (slicePtr + BitVec.ofNat 64 ((b0 :: bs0).length - (b0 :: bs0).length)) (b0 :: bs0) := by
      simp only [Nat.sub_self, BitVec.add_zero]
    sep_rw [Entails.of_eq hcur_eq]
    exact Entails.trans (by unfold SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_perm)
      (spk_loop_at_call E hab_bd hsret_bd hslice_bd hbs_cap (b0 :: bs0) .empty
        (SignedPreKeyRecordStructure.decode (b0 :: bs0)) pad4 tail72 physAvail slotsAvail
        (by simp) (Nat.le_refl _) (by simp) rfl hpa hsa (Nat.le_refl _) (Nat.le_refl _)
        hpad4 htail72 (fun k _ => spk_loop E hab_bd hsret_bd hslice_bd hbs_cap _ k))

end SpkDecodeV5

private def spkSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match s with
  | 0 => pl.atomAddr LibsignalBinary.Proofs.Cli.ParseProstBytes1.cliBytesMergeAtom.id
  | 1 => pl.atomAddr LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliDecodeVarintAtom.id
  | 2 => pl.atomAddr LibsignalBinary.Proofs.Cli.ParseProstVarint.cliSkipFieldAtom.id
  | 3 => pl.symAddr "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"
  | 10 => pl.symAddr "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"
  | 11 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 12 => pl.atomAddr cliSignedPreKeyDecodeAtom.id
  | _ => match cliParseProstDecode1_hints.syms.find? (fun d => d.sym == s) with
         | some d => pl.resolveTarget d.target d.addend
         | none => 0#64

private def spkStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 224 + cliBytesMergeSubStack m
  | 1 => 160 + m.mallocStackNeed
  | 2 => 96 * (recursionLimit + 1) + 160 + m.mallocStackNeed
  | 3 => 32 + m.mallocStackNeed
  | 10 => 176 + Nat.max m.mallocStackNeed m.reallocStackNeed
  | 11 => m.freeStackNeed
  | 12 => 224 + spkDecodeSubStack m
  | _ => 0

theorem signed_pre_key_decode_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  let ext : Arm64EnvCtx :=
    { symAddr := spkSymAddr pl
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = 1 ∧ ∃ wt vecPtr bufPtrPtr sPtr dPtr dq oldBs curBs pa sa,
          spec = spkBytesSpec m wt vecPtr bufPtrPtr sPtr dPtr dq oldBs curBs pa sa) ∨
        (sym = 1 ∧ ccId = 2 ∧ ∃ bufPtrPtr sPtr dPtr dq curBs pa sa, curBs.length < 2 ^ 64 ∧
          spec = spkVarintSpec m bufPtrPtr sPtr dPtr dq curBs pa sa) ∨
        (sym = 2 ∧ ccId = 3 ∧ ∃ wt tag depth bufPtrPtr sPtr dPtr dq curBs pa sa,
          curBs.length < 2 ^ 64 ∧ depth ≤ 100 ∧
          spec = spkSkipSpec m wt tag depth bufPtrPtr sPtr dPtr dq curBs pa sa) ∨
        (sym = 3 ∧ ccId = 4 ∧ ∃ kindPtr kindBytes pa sa,
          spec = spkFromSpec m kindPtr kindBytes pa sa) ∨
        (sym = 10 ∧ ccId = 5 ∧ ∃ selfPtr boxPtr kindBytes cap es entry pa sa,
          spec = spkPushSpec m selfPtr boxPtr kindBytes cap es entry pa sa) ∨
        (sym = 11 ∧ ccId = 6 ∧ ∃ ptr req pa sa,
          spec = spkDeallocSpec m ptr req pa sa)
      callsInd := fun _ _ _ => False
      callConvs := cliParseProstDecode1_ccTable }
  have hE : SpkExt m ext :=
    { callBytes := fun wt vecPtr bufPtrPtr sPtr dPtr dq oldBs curBs pa sa =>
        Or.inl ⟨rfl, rfl, wt, vecPtr, bufPtrPtr, sPtr, dPtr, dq, oldBs, curBs, pa, sa, rfl⟩
      callVarint := fun bufPtrPtr sPtr dPtr dq curBs pa sa hlt =>
        Or.inr (Or.inl ⟨rfl, rfl, bufPtrPtr, sPtr, dPtr, dq, curBs, pa, sa, hlt, rfl⟩)
      callSkip := fun wt tag depth bufPtrPtr sPtr dPtr dq curBs pa sa hlt hd =>
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, wt, tag, depth, bufPtrPtr, sPtr, dPtr, dq, curBs, pa, sa, hlt, hd, rfl⟩))
      callFrom := fun kindPtr kindBytes pa sa =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, kindPtr, kindBytes, pa, sa, rfl⟩)))
      callPush := fun selfPtr boxPtr kindBytes cap es entry pa sa =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, selfPtr, boxPtr, kindBytes, cap, es, entry, pa, sa, rfl⟩))))
      callDealloc := fun ptr req pa sa =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩)))) }
  have hExtSound : Arm64ExtSound onExit ctx ext (spkStackOf m) .sysv := by
    intro sym ccId cc sig spec hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, wt, vecPtr, bufPtrPtr, sPtr, dPtr, dq, oldBs, curBs, pa, sa, rfl⟩ |
      ⟨rfl, rfl, bufPtrPtr, sPtr, dPtr, dq, curBs, pa, sa, hlt64, rfl⟩ |
      ⟨rfl, rfl, wt, tag, depth, bufPtrPtr, sPtr, dPtr, dq, curBs, pa, sa, hlt64, hd100, rfl⟩ |
      ⟨rfl, rfl, kindPtr, kindBytes, pa, sa, rfl⟩ |
      ⟨rfl, rfl, selfPtr, boxPtr, kindBytes, cap, es, entry, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hcc_eq : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 1 (spkStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨_, h0, h1, h2, h62, hreq, hpa, hsa⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h62, hreq, hpa, hsa⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [aapcs64GprVals, LibsignalBinary.Proofs.Cli.ParseProstBytes1.cliProstBytesMergeSpec]
          cases mergeBytes wt curBs <;> exact Entails.rfl)
        (cli_prost_bytes_merge_atom_ok m wt vecPtr bufPtrPtr sPtr dPtr dq oldBs curBs pa sa hpl hctx hext)
    · have hcc_eq : cc = aapcs64CallConv 1 2 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 2 (spkStackOf m 1) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨hx, hpa, hsa⟩ => by
          simp only [aapcs64GprVals, List.cons.injEq, and_true] at hx
          exact pure_sepConj_intro_left ⟨hx, hpa, hsa⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [aapcs64GprVals, LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliProstDecodeVarintSpec]
          cases decodeVarint curBs <;> exact Entails.rfl)
        (cli_prost_decode_varint_atom_ok m bufPtrPtr sPtr dPtr dq curBs pa sa hlt64 hpl hctx hext)
    · have hcc_eq : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 4 1 (spkStackOf m 2) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr
        (by unfold LibsignalBinary.Proofs.Cli.ParseProstVarint.cliProstSkipFieldSpec spkStackOf; change 96 * (depth + 1) + 160 + m.mallocStackNeed ≤ 96 * (100 + 1) + 160 + m.mallocStackNeed; omega)
        (fun rb => pure_sepConj_elim_left fun ⟨_, h0, h1, h2, h3, hd32, hpa, hsa⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, hd32, hpa, hsa⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [aapcs64GprVals, LibsignalBinary.Proofs.Cli.ParseProstVarint.cliProstSkipFieldSpec]
          cases skipField (2 * curBs.length + 2) depth tag.toNat wt curBs <;> exact Entails.rfl)
        (cli_prost_skip_field_atom_ok m wt tag depth bufPtrPtr sPtr dPtr dq curBs pa sa hlt64 hpl hctx hext)
    · have hcc_eq : cc = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 1 (spkStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨hx, hbd, h48, hpa, hsa⟩ => by
          simp only [aapcs64GprVals, List.cons.injEq, and_true] at hx
          exact pure_sepConj_intro_left ⟨hx, hbd, h48, hpa, hsa⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (hext.wire.prost_err_from_ok kindPtr .full kindBytes pa sa)
    · have hcc_eq : cc = aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 5 0 (spkStackOf m 10) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨hx, hbud⟩ => by
          simp only [aapcs64GprVals, List.cons.injEq, and_true] at hx
          exact pure_sepConj_intro_left ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, hbud⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (hext.wire.prost_err_push_ok selfPtr .full boxPtr kindBytes cap es entry pa sa)
    · have hcc_eq : cc = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (spkStackOf m 11) .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨_, h0, hnz⟩ =>
          pure_sepConj_intro_left ⟨h0, hnz⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa ⟨hpl.runtime, hpl.no_veneers⟩ hext.runtimeCtx hext.mallocCtx)
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded cliSignedPreKeyDecodeAtom pl :=
    ctx_entails_veneers (hpl.no_veneers cliSignedPreKeyDecodeAtom.id)
  have hLinked : Arm64ProgLinked onExit ctx spkProg ext (spkStackOf m) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := cliParseProstDecode1_cc) rfl ?_
    intro envCtx hSymEq _ hCcEq hCalls
    apply arm64NoTpidr_to_with
    change ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx envCtx
      cliParseProstDecode1_cc (cliParseProstDecode1_hints.frameSize + spkDecodeSubStack m) .sysv
      cliParseProstDecode1_l2
    refine (cliParseProstDecode1_lowerSoundWith onExit pl ctx envCtx (spkDecodeSubStack m)
      (fun d => spkStackOf m d.sym) hcode hven ?_ ?_ ?_).forget
    · intro d hd
      have hsb := spkDecodeSubStack_bounds m
      simp [cliParseProstDecode1_hints] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · change 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m
        unfold cliBytesMergeSubStack; omega
      · change 160 + m.mallocStackNeed ≤ spkDecodeSubStack m; omega
      · change 96 * (recursionLimit + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m
        change 96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m; omega
      · change 32 + m.mallocStackNeed ≤ spkDecodeSubStack m; omega
      · change 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m; omega
      · change m.freeStackNeed ≤ spkDecodeSubStack m; omega
    · intro d calleeCc sig spec hd hcc hsig hcall
      have hcc' : ext.callConvs.lookup d.ccId = some calleeCc := by simpa [ext] using hcc
      simp [cliParseProstDecode1_hints] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstBytes1.cliBytesMergeAtom.id 0) 0 = ext.symAddr 0 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstBytes1.cliBytesMergeAtom.id 0) 0) _
        rw [haddr]; exact hCalls 0 1 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliDecodeVarintAtom.id 0) 0 = ext.symAddr 1 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstVarint1.cliDecodeVarintAtom.id 0) 0) _
        rw [haddr]; exact hCalls 1 2 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstVarint.cliSkipFieldAtom.id 0) 0 = ext.symAddr 2 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.ParseProstVarint.cliSkipFieldAtom.id 0) 0) _
        rw [haddr]; exact hCalls 2 3 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.sym "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from" false) 0 = ext.symAddr 3 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.sym "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from" false) 0) _
        rw [haddr]; exact hCalls 3 4 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.sym "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push" false) 0 = ext.symAddr 10 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.sym "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push" false) 0) _
        rw [haddr]; exact hCalls 10 5 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩; dsimp only []
        have haddr : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0 = ext.symAddr 11 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, spkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0) _
        rw [haddr]; exact hCalls 11 6 calleeCc sig spec hcc' hsig hcall
    · intro d hd
      rw [hSymEq]
      simp [cliParseProstDecode1_hints] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ext, spkSymAddr, cliParseProstDecode1_hints]
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 12) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      ⌜xs = [sretPtr, slicePtr, BitVec.ofNat 64 bs.length] ∧
        sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ FILE_CAP ∧
        spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail ∧
        spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      SignedPreKeyDecodeResultOwn m.Block sretPtr
        (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
             (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs)))
    (fun rb => pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ =>
      pure_sepConj_intro_left ⟨by simp [aapcs64GprVals, h0, h1, h2], h3, h4, h5, h6, h7⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs _ =>
      Entails.trans (AtomSep.sepConj_elim_right ctx _)
        (pure_sepConj_elim_left fun ⟨hxs, hsret_bd, hslice_bd, hbs_cap, hpa, hsa⟩ => by
          subst hxs
          exact spk_wp_core hE hsret_bd hslice_bd hbs_cap physAvail slotsAvail hpa hsa))

/-! ## 4. `decode_kyber_pre_key` (ProofLib V5) -/

private def kpkSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cliSignedPreKeyDecodeAtom.id
  | 1 => pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueDecodeErrorAtom.id
  | 2 => pl.atomAddr cliDecodeKyberPreKeyAtom.id
  | _ => 0#64

private def kpkStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 224 + spkDecodeSubStack m
  | 1 => 32 + m.freeStackNeed
  | 2 => 128 + (224 + spkDecodeSubStack m)
  | _ => 0

private def kpkProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := cliParseProstDecode2_l2, cc := 0, abPred := fun _ => True }

private abbrev kpkSpkSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sret slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :=
  mkV4GprSpec 1 3 0
    (fun xs =>
      ⌜xs = [sret, slicePtr, BitVec.ofNat 64 bs.length] ∧
        sret.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ FILE_CAP ∧
        spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail ∧
        spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail⌝ ∗
      ptsToUninit sret 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      SignedPreKeyDecodeResultOwn m.Block sret
        (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
             (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs)))

private abbrev kpkDropSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (errPtr : BitVec 64) (physAvail slotsAvail : Nat) :=
  mkV4GprSpec 2 1 0
    (fun xs =>
      ⌜xs = [errPtr]⌝ ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
      m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS))
    (fun _ _ => m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS))

private theorem kpk_wp_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hSpk : ∀ sret : BitVec 64, ext.calls 0 1 (kpkSpkSpec m sret slicePtr dqSlice bs physAvail slotsAvail))
    (hDrop : ∀ errPtr : BitVec 64, ext.calls 1 2 (kpkDropSpec m errPtr physAvail slotsAvail))
    (xs : List (BitVec 64)) (hLen : xs.length = 3) :
    (⌜xs = [sretPtr, slicePtr, BitVec.ofNat 64 bs.length] ∧
        sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length ≤ FILE_CAP ∧ spkDecodeSteps bs.length .empty bs ≤ 5 ∧
        DECODE_SPK_PHYS ≤ physAvail ∧ DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased kpkProg ext cfg (fun o _ => onExit o) 2 0
      (xs.map (Val.int .w64))
      (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        (KyberPreKeyResultOwn m.Block sretPtr .full
          (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) ∗
         ptsTo slicePtr dqSlice bs ∗
         m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS))) := by
  refine pure_sepConj_elim_left fun ⟨hxs, hsret_bd, hslice_bd, hbs_cap, hbs_steps, hpa, hsa⟩ => ?_
  subst hxs
  obtain ⟨hpa_loop, hsa_loop⟩ := spkLoop_le_decodeSpk hbs_steps
  have hpa_spk : spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail := Nat.le_trans hpa_loop hpa
  have hsa_spk : spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail := Nat.le_trans hsa_loop hsa
  prog_inline; intro ab _; dsimp only [List.map]
  prog_alloca_split (ab 0) into [8, 88]
  change ((ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ∗
    ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 88) ∗ emp)) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 88 ∗ emp))
    (pure_sepConj_elim_left fun hab_bd => ?_)
  prog_enter; prog_steps_block
  have hab8_bd : (ab 0 + 8#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  refine wpProgOps_call_ext_gpr0 (P := kpkProg) (ext := ext)
    (xs := [ab 0 + 8#64, slicePtr, BitVec.ofNat 64 bs.length])
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 88)
    rfl (hSpk (ab 0 + 8#64)) rfl rfl
    (Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hab8_bd, hslice_bd, hbs_cap, hpa_spk, hsa_spk⟩ Entails.rfl))) ?_
  sep_rw [m.Heap_mono
    (show physAvail - DECODE_SPK_PHYS ≤ physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs) by omega)
    (show slotsAvail - DECODE_SPK_SLOTS ≤ slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs) by omega)]
  cases hopt : (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) with
  | some rec =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) = .ok ⟨rec⟩ := by
      cases hb : bs.isEmpty <;> simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn]
    refine Entails.trans (by sep_perm) (entails_open_spk_record (block := m.Block) (base := ab 0 + 8#64) (rec := rec)
      (F := m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS) ∗
            ptsTo slicePtr dqSlice bs ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 88)
      fun pad4 cap1 ptr1 cap2 ptr2 cap3 ptr3
        _ hpad4 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 => ?_)
    let wIdPad : BitVec 64 := word64OfBytesLE (leBytes32 rec.id ++ pad4) 0
    have hwIdPad := leBytes64_word64_id_pad4 rec.id pad4 hpad4
    have hp88 : (ptsToU32 (ab 0 + 88#64) .full rec.id ∗ ptsTo (ab 0 + 92#64) .full pad4) =
        ptsToU64 (ab 0 + 88#64) .full wIdPad := by
      unfold ptsToU64; rw [hwIdPad]
      have h := (id_pad4_append (ab 0 + 88#64) rec.id pad4 hpad4).symm
      rwa [show (ab 0 + 88#64) + 4#64 = ab 0 + 92#64 by bv_omega] at h
    dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp88,
      Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 24#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)),
      Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 40#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)),
      Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 64#64) ptr3 (BitVec.ofNat 64 rec.signature.length)),
      Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 80#64) rec.timestamp wIdPad)]
    prog_steps_block
    have hne_cmn : (BitVec.ofNat 64 cap1 + 1#64 == 0#64) = false := by
      apply Bool.eq_false_iff.mpr; intro h; have := beq_iff_eq.mp h; bv_omega
    prog_branch_false by exact hne_cmn
    prog_alloca_split sretPtr into [8, 8, 16, 16, 8, 16, 16]
    prog_steps_block
    refine Entails.trans (pure_sepConj_intro_left hab_bd Entails.rfl) ?_
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE]
    rw [ProofLib.Core.V5.leBytes128_append64 (BitVec.ofNat 64 cap2) (BitVec.ofNat 64 rec.publicKey.length),
        ProofLib.Core.V5.leBytes128_append64 (BitVec.ofNat 64 rec.privateKey.length) ptr2,
        ProofLib.Core.V5.leBytes128_append64 (BitVec.ofNat 64 rec.signature.length) ptr3,
        ProofLib.Core.V5.leBytes128_append64 wIdPad rec.timestamp,
        ptsToU64_pair_eq (sretPtr + 16#64), ptsToU64_pair_eq (sretPtr + 32#64),
        ptsToU64_pair_eq (sretPtr + 56#64), ptsToU64_pair_eq (sretPtr + 72#64)]
    have hs80 : ptsToU64 (sretPtr + 80#64) .full wIdPad =
        (ptsToU32 (sretPtr + 80#64) .full rec.id ∗ ptsTo (sretPtr + 84#64) .full pad4) := by
      unfold ptsToU64; rw [hwIdPad]
      have h := id_pad4_append (sretPtr + 80#64) rec.id pad4 hpad4
      rwa [show (sretPtr + 80#64) + 4#64 = sretPtr + 84#64 by bv_omega] at h
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs80 ⊢
    rw [hs80]
    have hrec := pack_spk_record m.Block sretPtr ptr1 ptr2 ptr3 cap1 cap2 cap3 rec pad4
      hsret_bd hpad4 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3
    dsimp only [VecHdrOwn] at hrec; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec
    dsimp only [KyberPreKeyResultOwn, ptsToU64] at hrec ⊢; sep_rw [hrec]; sep_perm
  | none =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) =
        .error .invalidProtobufEncoding := by
      cases hb : bs.isEmpty <;> [ (simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]); rfl ]
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn]
    refine Entails.trans (by
        have h : (m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS) ∗
            (∃ₛ errPtr, ∃ₛ tail72, ⌜(ab 0 + 8#64).toNat + 88 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗
              ptsToU64 (ab 0 + 8#64) .full vecNoneNicheWord ∗ ptsToU64 (ab 0 + 8#64 + 8#64) .full errPtr ∗
              ptsTo (ab 0 + 8#64 + 16#64) .full tail72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr) ∗
            ptsTo slicePtr dqSlice bs ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 88) ⊢
          ((∃ₛ errPtr, ∃ₛ tail72, ⌜(ab 0 + 8#64).toNat + 88 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗
              ptsToU64 (ab 0 + 8#64) .full vecNoneNicheWord ∗ ptsToU64 (ab 0 + 8#64 + 8#64) .full errPtr ∗
              ptsTo (ab 0 + 8#64 + 16#64) .full tail72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr) ∗
           (m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS) ∗
            ptsTo slicePtr dqSlice bs ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 88)) := by sep_perm
        exact h) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun errPtr => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun tail72 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨_, htail72⟩ => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    have hcmn : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
    prog_branch_true by exact hcmn
    prog_steps_block
    prog_alloca_split sretPtr into [8, 8, 40, 32]
    refine wpProgOps_call_materialize_at (sretPtr + 16#64) 40 (by sep_perm) fun pad40 hpad40 => ?_
    refine wpProgOps_call_materialize_at (sretPtr + 56#64) 32 (by sep_perm) fun tail32 htail32 => ?_
    refine wpProgOps_call_ext_gpr0 (P := kpkProg) (ext := ext) (xs := [errPtr])
      (F := ptsToU64 (ab 0 + 8#64) .full vecNoneNicheWord ∗ ptsToU64 (ab 0 + 16#64) .full errPtr ∗
            ptsTo (ab 0 + 24#64) .full tail72 ∗ ptsToUninit (ab 0) 8 ∗
            ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
            ptsTo (sretPtr + 16#64) .full pad40 ∗ ptsTo (sretPtr + 56#64) .full tail32 ∗
            ptsTo slicePtr dqSlice bs)
      rfl (hDrop errPtr) rfl rfl
      (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))) ?_
    prog_steps_block
    refine Entails.trans (pure_sepConj_intro_left hab_bd Entails.rfl) ?_
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.Val.encodeLE]
    have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 0x8000000000000002#64) ∗ ptsTo (sretPtr + 16#64) .full pad40) ⊢
        SignalProtocolErrorOwn m.Block (sretPtr + 8#64) .full .invalidProtobufEncoding := by
      unfold SignalProtocolErrorOwn
      refine Entails.trans ?_ (sepExists_intro _ (.copy 2 pad40))
      refine pure_sepConj_intro_left (by intro pl40 h; cases h) ?_
      unfold SignalProtocolErrorValOwn ptsToU64
      rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨by bv_omega, by decide, hpad40⟩ Entails.rfl
    have herr_pack :
        (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorOwn m.Block (sretPtr + 8#64) .full .invalidProtobufEncoding ∗
         ptsTo (sretPtr + 56#64) .full tail32) ⊢
        KyberPreKeyResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) := by
      unfold KyberPreKeyResultOwn ptsToU64
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      exact pure_sepConj_intro_left ⟨hsret_bd, htail32⟩ Entails.rfl
    sep_rw [hspe, herr_pack]; sep_perm

theorem decode_kyber_pre_key_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDecodeKyberPreKeyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded cliDecodeKyberPreKeyAtom pl :=
    ctx_entails_veneers (hpl.no_veneers cliDecodeKyberPreKeyAtom.id)
  let ext : Arm64EnvCtx :=
    { symAddr := kpkSymAddr pl
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ ∃ sret : BitVec 64, spec = kpkSpkSpec m sret slicePtr dqSlice bs physAvail slotsAvail) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ errPtr : BitVec 64, spec = kpkDropSpec m errPtr physAvail slotsAvail)
      callsInd := fun _ _ _ => False
      callConvs := cliParseProstDecode2_ccTable }
  have hExtSound : Arm64ExtSound onExit ctx ext (kpkStackOf m) .sysv := by
    intro sym ccId cc sig spec hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, sret, rfl⟩ | ⟨rfl, rfl, errPtr, rfl⟩
    · have hcc_eq : cc = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hCc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (kpkStackOf m 0) .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun ⟨hxs, h1, h2, h3, h4, h5⟩ => by
          simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2.1, hxs.2.2, h1, h2, h3, h4, h5⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (signed_pre_key_decode_atom_ok m sret slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext)
    · have hcc_eq : cc = aapcs64CallConv 1 0 0 0 false := Option.some.inj (hCc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 0 (kpkStackOf m 1) .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig_eq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
        (fun rb => pure_sepConj_elim_left fun hxs => by
          simp only [aapcs64GprVals, List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left hxs Entails.rfl)
        (fun _ _ => Entails.rfl)
        (cli_drop_glue_decode_error_box_of_code m errPtr 4 (physAvail - DECODE_SPK_PHYS)
          (slotsAvail - DECODE_SPK_SLOTS) ⟨hpl.runtime, hpl.no_veneers⟩
          (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hext.runtimeCtx hext.mallocCtx)
  have hLinked : Arm64ProgLinked onExit ctx kpkProg ext (kpkStackOf m) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := cliParseProstDecode2_cc) rfl ?_
    intro envCtx hSymEq _ hCcEq hCalls
    apply arm64NoTpidr_to_with
    change ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx envCtx
      cliParseProstDecode2_cc (cliParseProstDecode2_hints.frameSize + (224 + spkDecodeSubStack m)) .sysv
      cliParseProstDecode2_l2
    refine (cliParseProstDecode2_lowerSoundWith onExit pl ctx envCtx (224 + spkDecodeSubStack m)
      (fun d => kpkStackOf m d.sym) hcode hven ?_ ?_).forget
    · intro d hd; simp [cliParseProstDecode2_hints] at hd; rcases hd with rfl | rfl
      · exact Nat.le_refl _
      · have hf := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
        change 32 + m.freeStackNeed ≤ 224 + spkDecodeSubStack m; omega
    · intro d calleeCc sig spec hd hcc hsig hcall
      have hcc' : ext.callConvs.lookup d.ccId = some calleeCc := by simpa [ext] using hcc
      simp [cliParseProstDecode2_hints] at hd; rcases hd with rfl | rfl
      · refine ⟨rfl, ?_⟩
        dsimp only []
        have haddr : pl.resolveTarget (.atom cliSignedPreKeyDecodeAtom.id 0) 0 = ext.symAddr 0 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, kpkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom cliSignedPreKeyDecodeAtom.id 0) 0) _
        rw [haddr]; exact hCalls 0 1 calleeCc sig spec hcc' hsig hcall
      · refine ⟨rfl, ?_⟩
        dsimp only []
        have haddr : pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueDecodeErrorAtom.id 0) 0 = ext.symAddr 1 := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, ext, kpkSymAddr]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueDecodeErrorAtom.id 0) 0) _
        rw [haddr]; exact hCalls 1 2 calleeCc sig spec hcc' hsig hcall
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (spkDecodeSubStack_bounds m).2.2.2.2.2.2
    (fun xs =>
      ⌜xs = [sretPtr, slicePtr, BitVec.ofNat 64 bs.length] ∧
        sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length ≤ FILE_CAP ∧ spkDecodeSteps bs.length .empty bs ≤ 5 ∧
        DECODE_SPK_PHYS ≤ physAvail ∧ DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail)
    (fun _ _ =>
      KyberPreKeyResultOwn m.Block sretPtr .full
        (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS))
    (fun rb => pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      pure_sepConj_intro_left ⟨by simp [aapcs64GprVals, h0, h1, h2], h3, h4, h5, h6, h7, h8⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen =>
      Entails.trans (AtomSep.sepConj_elim_right ctx _)
        (kpk_wp_core m ext { tlsBase := 0#64 } sretPtr slicePtr dqSlice bs physAvail slotsAvail
          (fun sret => Or.inl ⟨rfl, rfl, sret, rfl⟩)
          (fun errPtr => Or.inr ⟨rfl, rfl, errPtr, rfl⟩)
          xs hLen))

/-- Non-empty slice specialization of `decode_kyber_pre_key_full_atom_ok`. -/
theorem decode_kyber_pre_key_nonempty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have heq : decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail =
      decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail := by
    have he : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    unfold decodeKyberPreKeyFullSpec decodeKyberPreKeySpec; simp [he]
  rw [← heq]
  exact decode_kyber_pre_key_full_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

end LibsignalBinary.Proofs.Cli.ParseProstDecode
