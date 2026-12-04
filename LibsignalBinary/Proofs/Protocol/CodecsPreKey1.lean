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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `PreKeyRecord::key_pair` & `PreKeyRecord::deserialize` Specs (`Protocol.CodecsPreKey1`)

Defines `preKeyRecordKeyPairSpec` and `preKeyRecordDeserializeSpec` (`rfl`-aligned with
`Cli.ExtDepsProtocol1` and `Cli.StoresSpecs`) and proves `0-sorry` `AbiCallOk` for `P049`
`PreKeyRecord::key_pair` (`preKeyRecordKeyPairSym`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches CodeAtomLoaded regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_mono sepConj_assoc sepConj_mono
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro bupd_frame_r)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError PublicKey KeyPair djbType)
open CryptoVerification.RecordCodecs (PreKeyRecord)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own KeyPairAt PublicKeyAt PrivateKeyAt
  PreKeyRecordOwn SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveKeyPairResultOwn CurveKeyPairSerdeResultOwn curveKeyPairDecode
  curveKeyPairFromPubPrivSpec_frameX16 curveKeyPairFromPubPrivSpec_frameX30
  curve_key_pair_from_public_and_private_sym_ok
)

attribute [local simp] curveKeyPairFromPubPrivSpec_frameX16 curveKeyPairFromPubPrivSpec_frameX30

/-! ## 1. Mangled Symbols, Heap Budgets, & `AbiSpec`s (`rfl`-Aligned with `Cli`) -/

@[expose] def preKeyRecordDeserializeSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize"

@[expose] def preKeyRecordKeyPairSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pair"

/-- `FILE_CAP = 2 ^ 21 = 2,097,152` B (`rfl`-identical to `Cli.IoDefs.FILE_CAP`). -/
@[expose] def FILE_CAP : Nat := 2097152

/-- Per-growth physical-memory ceiling (`rfl`-identical to `Cli.IoDefs.IO_STEP_PHYS`). -/
@[expose] def IO_STEP_PHYS : Nat := 2200000

/-- Per-growth `vaSlots` ceiling (`rfl`-identical to `Cli.IoDefs.IO_STEP_SLOTS`). -/
@[expose] def IO_STEP_SLOTS : Nat := 36

/-- Record decode physical budget (`rfl`-identical to `Cli.StoresDefs.DECODE_SPK_PHYS`). -/
@[expose] def DECODE_SPK_PHYS : Nat := (2 * FILE_CAP + 8) * IO_STEP_PHYS

/-- Record decode `vaSlots` budget (`rfl`-identical to `Cli.StoresDefs.DECODE_SPK_SLOTS`). -/
@[expose] def DECODE_SPK_SLOTS : Nat := (2 * FILE_CAP + 8) * IO_STEP_SLOTS

/-- `56`-byte `Result<PreKeyRecord, SPE>` (`rfl`-identical to `Cli.StoresDefs.PreKeyRecordResultOwn`). -/
@[expose] def PreKeyRecordResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError PreKeyRecord) : SepProp :=
  match res with
  | .ok rec =>
    PreKeyRecordOwn block sretPtr .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id
  | .error err =>
    ⌜sretPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorOwn block (sretPtr + 8#64) .full err

/-- `PreKeyRecord::key_pair(recPtr @ x0, sretPtr @ x8 : 72 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.preKeyRecordKeyPairSpec`). -/
@[expose] def preKeyRecordKeyPairSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 72 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 72 ∗ PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId
  post := fun _ _ =>
    CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId

@[simp] theorem preKeyRecordKeyPairSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (pubBs privBs : List (BitVec 8))
    (id : BitVec 32) (sn : Nat) :
    (preKeyRecordKeyPairSpec block sretPtr recPtr dq pubBs privBs id sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem preKeyRecordKeyPairSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (pubBs privBs : List (BitVec 8))
    (id : BitVec 32) (sn : Nat) :
    (preKeyRecordKeyPairSpec block sretPtr recPtr dq pubBs privBs id sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `PreKeyRecord::deserialize(sretPtr @ x8 : 56 B, slicePtr @ x0, sliceLen @ x1)`
(budget-parameterized `(physNeed, slotsNeed, stackNeed)` contract synced with `Cli.StoresSpecs`). -/
@[expose] def preKeyRecordDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeyRecordResultOwn m.Block sretPtr (PreKeyRecord.deserialize bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

@[simp] theorem preKeyRecordDeserializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem preKeyRecordDeserializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `P049` `PreKeyRecord::key_pair` (`preKeyRecordKeyPairSym`, `75i`) -/

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ R)) hk)

private theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] :=
  Carbon.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)
private theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] :=
  Carbon.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  Carbon.Pure.leBytes64_word64OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)
private theorem le128_w128 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
  Carbon.Pure.leBytes128_word128OfBytesLE
    (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) (off := 0) (by simp)
private theorem w32_off4 (a0 a1 a2 a3 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.word32OfBytesLE (a0 :: a1 :: a2 :: a3 :: rest) 4 = Arm64.word32OfBytesLE rest 0 := rfl
private theorem w64_off8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.word64OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) 8 = Arm64.word64OfBytesLE rest 0 := rfl
private theorem w128_off16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.word128OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest) 16 =
      Arm64.word128OfBytesLE rest 0 := rfl
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8,
        w32_off4, w64_off8, w128_off16, le16_w16, le32_w32, le64_w64, le128_w128,
        List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take,
      List.cons_append, List.nil_append]))

private theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

private theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem list_len65_init {bs : List (BitVec 8)} (h : bs.length = 65) :
    ∃ (z : BitVec 8)
      (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
       a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 8)
      (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
       b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8),
      bs = [z, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
            a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨z, bs1⟩; · simp at h
  have h64 : bs1.length = 64 := by simp at h; omega
  rcases list_len32_expand (bs := bs1.take 32) (by simp [h64]) with
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
     a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, ha⟩
  rcases list_len32_expand (bs := bs1.drop 32) (by simp [h64]) with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hb⟩
  refine ⟨z, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_⟩
  rw [← List.take_append_drop 32 bs1, ha, hb]; rfl

private theorem uninit_72_err {p : BitVec 64} :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 48) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
    ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_72_err_priv {p : BitVec 64} :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 1 ∗
       ptsToUninit (p + 9#64) 7 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 48) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
    ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 1) (n := 63) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64) (m := 7) (n := 56) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64 + 7#64) (m := 8) (n := 48) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_72_serde_err {p : BitVec 64} :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗
       ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
    ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide),
    ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64) (m := 32) (n := 16) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem leBytes64_badKeyType (t : BitVec 8) :
    leBytes64 (1#64 ||| (t.zeroExtend 64 <<< 8)) = [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
  revert t; decide

private theorem spe_copy_err_intro {block : BitVec 64 → Nat → SepProp} {P : SepProp}
    {ptr ptr16 : BitVec 64} {w1 w2 : BitVec 64} {mid32 : List (BitVec 8)}
    (tag : Nat) {err : SignalProtocolError}
    (hp : P ⊢ ptsTo ptr .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo ptr16 .full mid32)
    (hp16 : ptr16 = ptr + 16#64) (hptr : ptr.toNat + 48 ≤ 2 ^ 64)
    (hw1 : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (htag : isSpeCopyTag tag = true)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne : tag ≠ 23) (hmid : mid32.length = 32) :
    P ⊢ SignalProtocolErrorOwn block ptr .full err := by
  refine Entails.trans hp ?_
  subst hp16 hw1; dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]
  refine pure_sepConj_intro_left ⟨hptr, htag, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (by simp), len_leBytes64, ptsTo_append (bs1 := leBytes64 w2) (by simp [hmid]),
    len_leBytes64, BitVec.add_assoc]
  sep_cancel

private theorem curveKeyPairDecode_cases (pubBs privBs : List (BitVec 8)) :
    (∃ kp, curveKeyPairDecode pubBs privBs = .ok kp) ∨
      curveKeyPairDecode pubBs privBs = .error .noKeyTypeIdentifier ∨
      (∃ t, curveKeyPairDecode pubBs privBs = .error (.badKeyType t)) ∨
      (∃ n, curveKeyPairDecode pubBs privBs = .error (.badKeyLength n)) := by
  unfold curveKeyPairDecode PublicKey.deserialize; cases pubBs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; by_cases hp : privBs.length = 32
        · simp only [hp, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
        · simp only [hp, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))

private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) = ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h
  exact h.symm

private def VecU8TailOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
  (if cap = 0 then emp
   else if dq = .full then
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
   else emp)

private theorem rustVecU8_expose (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        VecU8TailOwn block hdrPtr bufPtr dq cap bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ => ?_
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, by omega, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; rw [← hpair]; sep_perm
  · simp only [hc, ↓reduceIte]; rw [← hpair]; sep_perm

private theorem rustVecU8_repack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs) ⊢
      RustVecU8Own block hdrPtr dq bs := by
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  rw [← hpair]; dsimp only [RustVecU8Own, VecU8TailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

set_option maxHeartbeats 400000 in
private theorem pre_key_record_key_pair_ok_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32)
    (kp : KeyPair) (hdec : curveKeyPairDecode pubBs privBs = .ok kp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom.id)
      ctx (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v24 := hpl.no_veneers rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom.id 0x24
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [preKeyRecordKeyPairSpec, PreKeyRecordOwn]
  sym_open_inv as ⟨recPad, hx8, hx0, hsret72, hrec56, hrecPad⟩; subst hx8 hx0
  sep_rw [rustVecU8_expose block rb.x0 dqRec pubBs]
  sep_rw [rustVecU8_expose block (rb.x0 + 24#64) dqRec privBs]
  sym_open_inv as ⟨privCap, privPtr, pubCap, pubPtr,
    hpriv24, hprivCap, hprivCap63, hprivNe, hprivCapBd, hpriv63, hpriv_bnd,
    hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩
  have hoff32 : (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 := by bv_omega
  rw [hoff32]
  have hcallee := curve_key_pair_from_public_and_private_sym_ok (onExit := onExit)
    (rb.sp - 112#64 + 8#64) pubPtr privPtr dqRec dqRec pubBs privBs hpl hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 112; stack_frame split (rb.sp - 112#64) [8, 72, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 112#64 + 8#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee; rw [hdec]
  dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨pad7_in, _, hpad_in, _, _⟩
  rcases list_len32_expand kp.publicKey.bytes.toList_length with
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
     p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
  rcases list_len32_expand kp.privateKey.bytes.toList_length with
    ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
     s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, hsk_eq⟩
  rw [hpk_eq, hsk_eq, ptsToUninit_add (addr := rb.x8) (m := 65) (n := 7) (by decide)]
  have hin65 : (ptsToU8 (rb.sp - 112#64 + 8#64) .full 0#8 ∗
      ptsTo (rb.sp - 112#64 + 8#64 + 1#64) .full
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗
      ptsTo (rb.sp - 112#64 + 8#64 + 1#64 + 32#64) .full
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
         s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]) =
      ptsTo (rb.sp - 112#64 + 8#64) .full
        [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31,
         s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
         s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] := by
    dsimp only [ptsToU8]
    change _ = ptsTo (rb.sp - 112#64 + 8#64) .full ([0#8] ++
      ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
        p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ++
       [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
        s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]))
    rw [ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp)]
    simp only [List.length_cons, List.length_nil, BitVec.add_assoc]
  sep_rw [Entails.of_eq hin65]
  refine reaches_mat_uninit (rb.sp - 112#64) 8 (by sep_cancel; exact Entails.rfl) fun sc0 hsc0 => ?_
  rcases list_len8_expand hsc0 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩
  refine reaches_mat_uninit (rb.sp - 112#64 + 104#64) 8 (by sep_cancel; exact Entails.rfl) fun sc1 hsc1 => ?_
  rcases list_len8_expand hsc1 with ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩
  refine reaches_mat_uninit (rb.x8 + 65#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine reaches_mat_uninit rb.x8 65 (by sep_cancel; exact Entails.rfl) fun out65 hout65 => ?_
  rcases list_len65_init hout65 with
    ⟨oz, oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, oa8, oa9, oa10, oa11, oa12, oa13, oa14, oa15,
     oa16, oa17, oa18, oa19, oa20, oa21, oa22, oa23, oa24, oa25, oa26, oa27, oa28, oa29, oa30, oa31,
     ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15,
     ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩
  sym_steps to 0x4c
  sym_chunk_steps (latch := false) to 0x5c; norm_slice
  sym_chunk_steps (latch := false) to 0x64; norm_slice
  sym_chunk_steps (latch := false) to 0x6c; norm_slice
  sym_chunk_steps (latch := false) to 0x74; norm_slice
  sym_chunk_steps (latch := false) to 0x7c; norm_slice
  sym_chunk_steps (latch := false) to 0x84; norm_slice
  sym_chunk_steps (latch := false) to 0x8c; norm_slice
  sym_chunk_steps (latch := false) to 0x94; norm_slice
  sym_chunk_steps (latch := false) to 0x9c; norm_slice
  sym_chunk_steps (latch := false) to 0xa4; norm_slice
  sym_chunk_steps (latch := false) to 0xa8; norm_slice
  sym_chunk_steps (latch := false) to 0xac; norm_slice
  sym_chunk_steps (latch := false) to 0xb0; norm_slice
  sym_chunk_steps (latch := false) to 0xc0; norm_slice
  have hout65_eq : ptsTo rb.x8 .full
      [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31,
       s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
       s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] =
      (ptsToU8 rb.x8 .full 0#8 ∗
       ptsTo (rb.x8 + 1#64) .full
         [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
          p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗
       ptsTo (rb.x8 + 1#64 + 32#64) .full
         [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
          s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]) := by
    dsimp only [ptsToU8]
    change ptsTo rb.x8 .full ([0#8] ++
      ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
        p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ++
       [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
        s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31])) = _
    rw [ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp)]
    simp only [List.length_cons, List.length_nil]
  refine reaches_demote_at (rb.sp - 112#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_demote_at (rb.sp - 112#64 + 8#64) 65 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_demote_at (rb.sp - 112#64 + 8#64 + 65#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_
  refine reaches_demote_at (rb.sp - 112#64 + 104#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
  have hj72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 65 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 65#64) 7) =
      ptsToUninit (rb.sp - 112#64 + 8#64) 72 :=
    (ptsToUninit_add (addr := rb.sp - 112#64 + 8#64) (m := 65) (n := 7) (by decide)).symm
  sep_rw [Entails.of_eq hj72]
  sep_rw [Entails.of_eq hout65_eq]
  stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
  rw [← hoff32]
  sep_rw [rustVecU8_repack block rb.x0 pubPtr dqRec pubCap pubBs hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
  sep_rw [rustVecU8_repack block (rb.x0 + 24#64) privPtr dqRec privCap privBs hpriv24 hprivCap hprivCap63 hprivNe hprivCapBd]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ pad7) (sepExists_intro _ recPad))
  simp only [BitVec.add_assoc]; sep_cancel; all_goals bv_omega

private theorem preKeyRecordOwn_intro (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (preKeyId : BitVec 32) (recPad : List (BitVec 8))
    (hrec56 : recPtr.toNat + 56 ≤ 2 ^ 64) (hrecPad : recPad.length = 4) :
    (RustVecU8Own block recPtr dqRec pubBs ∗
     RustVecU8Own block (recPtr + 24#64) dqRec privBs ∗
     ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗
     ptsTo (recPtr + 52#64) dqRec recPad) ⊢
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad)
  exact pure_sepConj_intro_left ⟨hrec56, hrecPad⟩ Entails.rfl

set_option maxHeartbeats 400000 in
theorem pre_key_record_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom.id)
      ctx (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304) := by
  by_cases h_ok : ∃ kp, curveKeyPairDecode pubBs privBs = .ok kp
  · rcases h_ok with ⟨kp, hdec⟩
    exact pre_key_record_key_pair_ok_case block sretPtr recPtr dqRec pubBs privBs preKeyId kp hdec
      hpl hcore hcodecs hlog hlog_align hlog_bnd
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v24 := hpl.no_veneers rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord8key_pairAtom.id 0x24
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [preKeyRecordKeyPairSpec]
  sym_open_inv [PreKeyRecordOwn] as ⟨recPad, hx8, hx0, hsret72, hrec56, hrecPad⟩; subst hx8 hx0
  sep_rw [rustVecU8_expose block rb.x0 dqRec pubBs]
  sep_rw [rustVecU8_expose block (rb.x0 + 24#64) dqRec privBs]
  sym_open_inv as ⟨privCap, privPtr, pubCap, pubPtr,
    hpriv24, hprivCap, hprivCap63, hprivNe, hprivCapBd, hpriv63, hpriv_bnd,
    hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩
  have hoff32 : (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 := by bv_omega
  rw [hoff32]
  have hcallee := curve_key_pair_from_public_and_private_sym_ok (onExit := onExit)
    (rb.sp - 112#64 + 8#64) pubPtr privPtr dqRec dqRec pubBs privBs hpl hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 112; stack_frame split (rb.sp - 112#64) [8, 72, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 112#64 + 8#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee
  rcases curveKeyPairDecode_cases pubBs privBs with ⟨kp, hdec⟩ | hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩
  · exfalso; exact h_ok ⟨kp, hdec⟩
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]
    sym_open_inv as ⟨pad7_in, tail48_in, _, hpad_in, htail_in⟩
    rw [uninit_72_serde_err]
    refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
    refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_
    have hle0 : ptsToU64 (rb.sp - 112#64 + 8#64 + 8#64) .full 0#64 =
        ptsTo (rb.sp - 112#64 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h0, BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hle0]; sym_steps; dsimp only [ptsToU8, ptsToU64]
    have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2 := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
    have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 0#64)
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2]; sep_rw [hu3]; sep_rw [hu4]
    simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, htail_in]
    have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 112#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗
        ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := by
      rw [uninit_72_err, ptsToUninit_add (addr := rb.sp - 112#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    rw [← hoff32]
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqRec pubCap pubBs hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [rustVecU8_repack block (rb.x0 + 24#64) privPtr dqRec privCap privBs hpriv24 hprivCap hprivCap63 hprivNe hprivCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqRec pubBs privBs preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_
    have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [h1b]
    sep_cancel
    refine spe_copy_err_intro 7 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel)
      ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]
    sym_open_inv as ⟨pad7_in, tail48_in, extra_in, _, hpad_in, htail_in⟩
    rw [uninit_72_serde_err]
    refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
    refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_
    have hlet : ptsToU64 (rb.sp - 112#64 + 8#64 + 8#64) .full (1#64 ||| (t.zeroExtend 64 <<< 8)) =
        ptsTo (rb.sp - 112#64 + 16#64) .full [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      simp only [ptsToU64, leBytes64_badKeyType, BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hlet]; sym_steps; dsimp only [ptsToU8, ptsToU64]
    have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2 := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
    have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 extra_in)
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2]; sep_rw [hu3]; sep_rw [hu4]
    simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, htail_in]
    have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 112#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗
        ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := by
      rw [uninit_72_err, ptsToUninit_add (addr := rb.sp - 112#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    rw [← hoff32]
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqRec pubCap pubBs hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [rustVecU8_repack block (rb.x0 + 24#64) privPtr dqRec privCap privBs hpriv24 hprivCap hprivCap63 hprivNe hprivCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqRec pubBs privBs preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_
    have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [h1b]
    sep_cancel
    refine spe_copy_err_intro 8 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel)
      ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]
    sym_open_inv as ⟨pad7_in, pad7b_in, tail48_in, _, hpad_in, hpad7b_len, htail_in⟩
    rw [uninit_72_serde_err]
    refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
    refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_
    have hsplit2 : ∀ p7 : List (BitVec 8), p7.length = 7 →
        ptsTo (rb.sp - 112#64 + 8#64 + 8#64) .full (2#8 :: p7) =
          (ptsTo (rb.sp - 112#64 + 16#64) .full [2#8] ∗ ptsTo (rb.sp - 112#64 + 17#64) .full p7) := by
      intro p7 hp7; change ptsTo _ .full ([2#8] ++ p7) = _
      rw [ptsTo_append (by simp [hp7])]; simp only [List.length_singleton, BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq (hsplit2 pad7b_in hpad7b_len)]; sym_steps; dsimp only [ptsToU8, ptsToU64]
    have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2a := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [2#8]
    have hu2b := ptsTo_uninit_of_full (rb.sp - 112#64 + 17#64) pad7b_in
    have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 (BitVec.ofNat 64 n))
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2a]; sep_rw [hu2b]; sep_rw [hu3]; sep_rw [hu4]
    simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, hpad7b_len, htail_in]
    have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 112#64 + 16#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 17#64) 7 ∗
        ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) =
        ptsToUninit (rb.sp - 112#64 + 8#64) 72 := by
      rw [uninit_72_err_priv]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    rw [← hoff32]
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqRec pubCap pubBs hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [rustVecU8_repack block (rb.x0 + 24#64) privPtr dqRec privCap privBs hpriv24 hprivCap hprivCap63 hprivNe hprivCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqRec pubBs privBs preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_
    have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [h1b]
    sep_cancel
    refine spe_copy_err_intro 9 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel)
      ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide

theorem pre_key_record_key_pair_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8)) (preKeyId : BitVec 32)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr preKeyRecordKeyPairSym) ctx
      (preKeyRecordKeyPairSpec block sretPtr recPtr dqRec pubBs privBs preKeyId 304) := by
  rw [show pl.symAddr preKeyRecordKeyPairSym = _ from hpl.sym_44]
  exact pre_key_record_key_pair_atom_ok block sretPtr recPtr dqRec pubBs privBs preKeyId
    hpl hcore hcodecs hlog hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsPreKey1
