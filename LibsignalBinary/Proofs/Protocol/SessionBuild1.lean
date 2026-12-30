/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SessionNewDecomp

/-!
# `SessionState::new` & Identity-Key Specifications (`Protocol.SessionBuild1`)

Proves `0-sorry` `AbiCallOk` contracts for [LibsignalBinary](../../../README.md):
1. Shared `AbiSpec`s for `P072` (`SessionState::new`), `P069` (`local_identity_key`), and
   `P066` (`remote_identity_key`), `rfl`-identical to `Cli.ExtDepsProtocol2`.
2. Heap-free `drop_glue<SignalProtocolError>` contract (`drop_glue_spe_copy_le27_atom_ok`) for
   `.copy` variants (`tag ≤ 27`).
3. `P072` `SessionState::new` (`session_state_new_atom_ok`, `session_state_new_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded RODataAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro
  sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left pers_dup bupd_intro
  roDataAtomLoaded_extract_slice
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (
  PublicKey IdentityKey SignalProtocolError djbType
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag
  RustVecU8Own PublicKeyAt IdentityKeyAt
  ProtoSessionData SessionStructureOwn VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey LocalIkResultOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo
  reaches_merge_uninit reaches_strip_alloc_pure
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Generated.Protocol (
  cst16_off200Atom
  cst16_off200AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
  libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom
  libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState3newAtom
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_keyAtom
)

/-! ## 1. Symbols, Pure Models, & `AbiSpec`s (`rfl`-Aligned with `Cli.ExtDepsProtocol2`) -/

abbrev dropGlueSpeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom

abbrev dropGlueSpeJtAtom :=
  libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtom

abbrev sessionNewAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState3newAtom

abbrev sessionLocalIkAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_keyAtom

@[expose] def sessionStateNewSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState3new"

@[expose] def sessionStateLocalIkSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key"

@[expose] def sessionStateRemoteIkSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key"

/-- Pure result of `SessionState::new(ver, our_ik, their_ik, rk, alice_base_key, pq_state)`
(`rfl`-identical to `Cli.ExtDepsProtocol2.protoSessionNew`). -/
@[expose] def protoSessionNew (ver : BitVec 8) (ourIk theirIk : IdentityKey)
    (rk : List (BitVec 8)) (aliceBaseKey : PublicKey) (pqState : List (BitVec 8)) :
    ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize
    remoteIdentityPublic := theirIk.serialize
    rootKey := rk
    receiverChains := []
    aliceBaseKey := aliceBaseKey.serialize
    pqRatchetState := pqState
    senderChain := none
    pendingPreKey := none
    pendingKyberPreKey := none
    sessionVersion := ver.zeroExtend 32
    previousCounter := 0#32
    remoteRegistrationId := 0#32
    localRegistrationId := 0#32 }

@[expose] def sessionStateNewPhysNeed : Nat := 3 * mallocPhysCost 33 + mallocPhysCost 32
@[expose] def sessionStateNewSlotsNeed : Nat := 3 * mallocSlotsCost 33 + mallocSlotsCost 32

/-- `SessionState::new(ver @ w0, ourIk @ x1, theirIk @ x2, rk @ x3, baseKey @ x4, pqVec @ x5, sret @ x8)`
(`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateNewSpec`). -/
@[expose] def sessionStateNewSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0.truncate 8 = ver ∧
      rb.x1 = ourIkPtr ∧ rb.x2 = theirIkPtr ∧ rb.x3 = rkPtr ∧
      rb.x4 = baseKeyPtr ∧ rb.x5 = pqVecPtr ∧
      rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    IdentityKeyAt ourIkPtr dqOik ourIk ∗
    IdentityKeyAt theirIkPtr dqTik theirIk ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    RustVecU8Own block pqVecPtr .full pqState ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full
        (protoSessionNew ver ourIk theirIk rk baseKey pqState) ∗
      IdentityKeyAt ourIkPtr dqOik ourIk ∗
      IdentityKeyAt theirIkPtr dqTik theirIk ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      ptsToUninit pqVecPtr 24 ∗
      heap pa sa

#derive_abi_frames sessionStateNewSpec

/-- `SessionState::local_identity_key(selfPtr @ x0, sret @ x8 : 56 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateLocalIkSpec`). -/
@[expose] def sessionStateLocalIkSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.localIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    LocalIkResultOwn block sretPtr .full (decodeIdentityKey sd.localIdentityPublic) ∗
    SessionStructureOwn block selfPtr dq sd

#derive_abi_frames sessionStateLocalIkSpec

/-- Exact `56`-byte hardware envelope of `SessionState::local_identity_key`
(`Result<IdentityKey, InvalidSessionError>`). -/
@[expose] def LocalIkExactResultOwn (pl : LinkPlacement)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError IdentityKey) : SepProp :=
  match res with
  | .ok ik =>
    ∃ₛ pad23 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad23.length = 23⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗
      IdentityKeyAt (sretPtr + 1#64) dq ik ∗
      ptsTo (sretPtr + 0x21#64) dq pad23
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗
      ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id) ∗
      ptsToU64 (sretPtr + 16#64) dq 26#64 ∗
      ptsTo (sretPtr + 24#64) dq tail32

@[expose] def sessionStateLocalIkExactSpec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.localIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    LocalIkExactResultOwn pl sretPtr .full (decodeIdentityKey sd.localIdentityPublic) ∗
    SessionStructureOwn block selfPtr dq sd

#derive_abi_frames sessionStateLocalIkExactSpec

/-! ## 2. Shared Slice, `.rodata`, & Heap-Free `.copy` `SPE` Drop Helpers -/

private theorem mask_4095_bit (k : Fin 64) : (4095#64 : BitVec 64)[k.1] = decide (k.1 < 12) := by
  revert k; decide

theorem adrp_add_lo12 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + BitVec.zeroExtend 64 (BitVec.truncate 12 x) = x := by
  have h12 : BitVec.zeroExtend 64 (BitVec.truncate 12 x) = Arm64.Obj.lo12Of x := by
    ext i hi; simp [Arm64.Obj.lo12Of, hi]; rw [mask_4095_bit ⟨i, hi⟩, Bool.and_comm]
  rw [h12]; exact AtomSep.Pure.pageOf_add_lo12Of x

private theorem cst16_off200_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off200Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off200AtomId) .discarded cst16_off200Atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++ Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  have hlo : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have hhi : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
  rw [hlo, hhi, List.take_append_drop]

theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases list_len8_expand (bs := bs.take 8) (by simp [h]) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0⟩
  rcases list_len8_expand (bs := (bs.drop 8).take 8) (by simp [h]) with ⟨b8, b9, b10, b11, b12, b13, b14, b15, h1⟩
  rcases list_len8_expand (bs := (bs.drop 16).take 8) (by simp [h]) with ⟨b16, b17, b18, b19, b20, b21, b22, b23, h2⟩
  rcases list_len8_expand (bs := bs.drop 24) (by simp [h]) with ⟨b24, b25, b26, b27, b28, b29, b30, b31, h3⟩
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_⟩
  have heq : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ bs.drop 24)) := by
    conv_lhs => rw [← List.take_append_drop 8 bs]
    congr 1
    conv_lhs => rw [← List.take_append_drop 8 (bs.drop 8)]
    rw [List.drop_drop]
    congr 1
    conv_lhs => rw [← List.take_append_drop 8 (bs.drop 16)]
    rw [List.drop_drop]
  rw [heq, h0, h1, h2, h3]; rfl

theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by bv_omega
theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] :=
  AtomSep.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)
theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  AtomSep.Pure.leBytes64_word64OfBytesLE
    (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)
theorem w64_off8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.word64OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) 8 =
      Arm64.word64OfBytesLE rest 0 := rfl

theorem deser_cases (bs : List (BitVec 8)) :
    (∃ pk, PublicKey.deserialize bs = .ok pk) ∨
    PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
    (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
    (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) := by
  unfold PublicKey.deserialize
  cases bs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))

theorem vec_slice_borrow {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {bufPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) =
    (ptsTo bufPtr dq bs ∗
     (if cap = 0 then emp
      else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
      else emp)) ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64 := by
  by_cases hc0 : cap = 0
  · subst hc0
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0
    refine ⟨?_, Nat.le_of_lt bufPtr.isLt⟩
    simp only [↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj]
  · refine ⟨?_, by omega⟩
    simp only [hc0, ↓reduceIte]

/-- Heap-free `drop_glue<SignalProtocolError>` contract for `.copy` variants (`tag ≤ 27`, e.g. `7, 8, 9`). -/
@[expose] def dropGlueSpeCopySpec (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧
      isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗
    ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
    ptsTo (selfPtr + 8#64) .full payload40
  post := fun _ _ => ptsToUninit selfPtr 48

#derive_abi_frames dropGlueSpeCopySpec

private theorem spe_copy_le27_facts {tag : Nat} (hle : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    (speTagBaseWord + BitVec.ofNat 64 tag) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 tag ∧
    decide (BitVec.ofNat 64 tag < 35#64) = true ∧
    decide (27#64 < BitVec.ofNat 64 tag) = false ∧
    tag + 1 ≤ dropGlueSpeJtAtom.size ∧
    (dropGlueSpeJtAtom.bytes.drop tag).take 1 = [27#8] := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => revert hcopy; decide
  | n + 28 => omega

theorem drop_glue_spe_copy_le27_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8))
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueSpeAtom.id) ctx
      (dropGlueSpeCopySpec selfPtr tag payload40) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueSpeAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropGlueSpeJtAtom pl :=
    Entails.trans hctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp
  dsimp only [dropGlueSpeCopySpec]
  sym_open_inv as ⟨hx0, hb48, hle27, hcopy, hpl40⟩; subst hx0
  obtain ⟨hxor, hlt35, hgt27, hsub, htake⟩ := spe_copy_le27_facts hle27 hcopy
  have hslice : ctx ⊢ ptsTo
      (pl.atomAddr libsignal_protocol_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId + BitVec.ofNat 64 tag)
      .discarded [27#8] := by
    refine Entails.trans hro ?_
    change RODataAtomLoaded dropGlueSpeJtAtom pl ⊢
      ptsTo (pl.atomAddr dropGlueSpeJtAtom.id + BitVec.ofNat 64 tag) .discarded [27#8]
    rw [← htake]
    exact roDataAtomLoaded_extract_slice hsub
  sym_stack_alloc 32
  sym_steps to 0x24
  sym_branch hbhi
  · simp only [hxor, hlt35, ↓reduceIte, hgt27] at hbhi; cases hbhi
  · simp only [hxor, hlt35, ↓reduceIte]
    sym_steps to 0x34
    apply AtomSep.Reaches.with_ctx_ptsTo_discarded hslice
    sym_step
    apply AtomSep.Reaches.drop_discarded_after_regs
    sym_steps to 0x3c
    sym_step
    rw [show pl.atomAddr dropGlueSpeAtom.id + 64#64 +
        BitVec.zeroExtend 64 (BitVec.truncate 32 27#64) <<< 2 =
        pl.atomAddr dropGlueSpeAtom.id + 0xac#64 by bv_omega]
    sym_steps
    sym_stack_free
    refine reaches_forget_ptsTo rb0.x0 8 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 8#64) 40 (by sep_frame; exact Entails.rfl) hpl40 ?_
    refine reaches_merge_uninit rb0.x0 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_ret

/-! ## 3. `P072` `SessionState::new` (ProofLib V5) -/

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  have hw : Arm64.word128OfBytesLE (Arm64.leBytes64 lo ++ Arm64.leBytes64 hi) 0 = hi ++ lo := by simp
  rw [← hw, AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.take_of_length_le (by simp)]; rfl

private theorem box33_to_vecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = 33)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 33 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 33#64 ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full 33#64 ∗
     ptsTo bufPtr .full bs ∗
     block bufPtr 33) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ 33)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, show ¬(33 = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl 33, by omega, hne, hbnd⟩, emp_sepConj]
  sep_perm

theorem session_state_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateNewPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateNewSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 128 + m.mallocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr sessionNewAtom.id) ctx
      (sessionStateNewSpec m.Heap m.Block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
        dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.ProtoV5SessionNewDecomp (
    protoSessionNew_cc protoSessionNew_ccTable protoSessionNew_hints protoSessionNew_l2
    protoSessionNew_lowerSoundWith_liveVeneers
  ) in
  have hcode : ctx ⊢ CodeAtomLoaded sessionNewAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off200AtomId) .discarded cst16_off200Atom.bytes :=
    Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) (cst16_off200_extract pl)
  have hven : ctx ⊢ AtomLiveVeneersLoaded sessionNewAtom protoSessionNew_hints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers sessionNewAtom.id))
  let mcs : Nat := 32 + m.mallocStackNeed
  let pa1 := physAvail - mallocPhysCost 33; let sa1 := slotsAvail - mallocSlotsCost 33
  let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
  let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
  let pa4 := pa3 - mallocPhysCost 33; let sa4 := sa3 - mallocSlotsCost 33
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr CoreCurve.publicKeySerializeSym
    else if s == 1 then pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym
    else if s == 2 then pl.symAddr VerifiedLibraries.RustStd.rustAllocSym
    else if s == 3 then pl.atomAddr cst16_off200AtomId
    else if s == 4 then pl.atomAddr sessionNewAtom.id
    else 0#64
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 32 + m.mallocStackNeed
    else if s == 1 then 0
    else if s == 2 then m.mallocStackNeed
    else if s == 4 then 96 + mcs
    else 0
  let pkPre (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x0] => (CoreCurve.publicKeySerializeSpec m pkPtr dqPk pk pa sa).pre { x0 := x0 }
    | _ => ⌜False⌝
  let pkPost (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) (_ : List (BitVec 64))
      (rs : List (BitVec 64)) : SepProp :=
    match rs with
    | [r0, r1] => (CoreCurve.publicKeySerializeSpec m pkPtr dqPk pk pa sa).post default { x0 := r0, x1 := r1 }
    | _ => ⌜False⌝
  let pkSpec (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 2 (pkPre pkPtr dqPk pk pa sa) (pkPost pkPtr dqPk pk pa sa)
  let allocPre (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [reqBv, alignBv] =>
      (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed).pre
        { x0 := reqBv, x1 := alignBv }
    | _ => ⌜False⌝
  let allocPost (xs rs : List (BitVec 64)) : SepProp :=
    match xs, rs with
    | [reqBv, _], [ptr] =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr reqBv.toNat ∗ m.Block ptr reqBv.toNat ∗
      m.Heap (pa2 - mallocPhysCost reqBv.toNat) (sa2 - mallocSlotsCost reqBv.toNat)
    | _, _ => ⌜False⌝
  let sPk1 := pkSpec ourIkPtr dqOik ourIk.publicKey physAvail slotsAvail
  let sPk2 := pkSpec theirIkPtr dqTik theirIk.publicKey pa1 sa1
  let sPk3 := pkSpec baseKeyPtr dqBk baseKey pa3 sa3
  let ext0 := Arm64EnvCtx.empty symAddr protoSessionNew_ccTable
  let ext1 := ext0.withCall 0 1 sPk1
  let ext2 := ext1.withCall 0 1 sPk2
  let ext3 := ext2.withCall 0 1 sPk3
  let ext4 := ext3.withCall 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  let ext := ext4.withCall 2 3 (mkV4GprSpec 3 2 1 allocPre allocPost)
  have addPk (e : Arm64EnvCtx) (he : Arm64ExtSound onExit ctx e stackOf .sysv)
      (hcc : e.callConvs.lookup 1 = some (aapcs64CallConv 1 2 0 0 false))
      (hsym : e.symAddr 0 = pl.symAddr CoreCurve.publicKeySerializeSym)
      (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
      Arm64ExtSound onExit ctx (e.withCall 0 1 (pkSpec pkPtr dqPk pk pa sa)) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := CoreCurve.publicKeySerializeSpec m pkPtr dqPk pk pa sa)
      he hcc (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by rw [hsym]; exact public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm)
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr protoSessionNew_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    addPk ext0 hExt0 (by rfl) (by rfl) ourIkPtr dqOik ourIk.publicKey physAvail slotsAvail
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    addPk ext1 hExt1 (by rfl) (by rfl) theirIkPtr dqTik theirIk.publicKey pa1 sa1
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    addPk ext2 hExt2 (by rfl) (by rfl) baseKeyPtr dqBk baseKey pa3 sa3
  have hExt4 : Arm64ExtSound onExit ctx ext4 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      hExt3 (by rfl) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
      hExt4 (by rfl) (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ => by
        dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, allocPost, aapcs64GprVals]
        apply pure_sepConj_elim_left; rintro ⟨h1, _, _, h4⟩
        exact pure_sepConj_intro_left ⟨h1, h4⟩ Entails.rfl)
      (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
  let prog := MidProg.add MidProg.empty 4
    { fn := protoSessionNew_l2, cc := 0,
      abPred := FrameChunksAbLayout protoSessionNew_hints.frameSize protoSessionNew_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (by rfl) fun envCtx hSym _ _ hEnvCalls =>
      protoSessionNew_lowerSoundWith_liveVeneers onExit pl ctx envCtx mcs (fun d => stackOf d.sym)
        hcode hven
        (by intro d hd; simp only [protoSessionNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> dsimp [stackOf, mcs] <;> omega)
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [protoSessionNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · refine ⟨rfl, ?_⟩
            rw [show pl.resolveTarget _ 0 = ext.symAddr 0 by
              simp [ext, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty, symAddr, CoreCurve.publicKeySerializeSym]]
            exact hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            rw [show pl.resolveTarget _ 0 = ext.symAddr 1 by
              simp [ext, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty, symAddr, VerifiedLibraries.RustStd.rustNoAllocShimSym]]
            exact hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            rw [show pl.resolveTarget _ 0 = ext.symAddr 2 by
              simp [ext, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty, symAddr, VerifiedLibraries.RustStd.rustAllocSym]]
            exact hEnvCalls 2 3 calleeCc sig spec hcc hsig hcall)
        (fun desc hmem => by
          simp only [protoSessionNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl
          rw [hSym]; simp [ext, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty, symAddr])
  let spec := sessionStateNewSpec m.Heap m.Block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
    dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState physAvail slotsAvail physNeed slotsNeed stackNeed
  let preFn (sretVal : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
    match xs with
    | [x0, x1, x2, x3, x4, x5] =>
      spec.pre { x8 := sretVal, x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5 }
    | _ => ⌜False⌝
  let postFn (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp := spec.post default default
  refine abiCallOk_of_wpProgCall_sret_first (sym := 4) (ccId := 0) (cc := protoSessionNew_cc) (nArgs := 6) (tp := 0#64)
    hLinked (by rfl) (by dsimp [stackOf, mcs, sessionStateNewSpec]; omega)
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sretVal xs hLen
  rcases xs with _ | ⟨x0Val, _ | ⟨x1Val, _ | ⟨x2Val, _ | ⟨x3Val, _ | ⟨x4Val, _ | ⟨x5Val, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen; done)
  dsimp only [preFn, postFn, spec, sessionStateNewSpec]
  refine Entails.trans (sepConj_mono_left _ hcst) ?_
  dsimp only [IdentityKeyAt, RustVecU8Own]
  rw [AtomSep.sepConj_comm (ptsTo (pl.atomAddr cst16_off200AtomId) _ _), sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hx8, hver, hx1, hx2, hx3, hx4, hx5, hrk32, hrkBnd, hsretAl, hsret344, hpAvail, hsAvail⟩
  subst sretVal x1Val x2Val x3Val x4Val x5Val
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply AtomSep.sepExists_elim; intro pqCap
  apply AtomSep.sepExists_elim; intro pqBuf
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  rw [AtomSep.sepConj_comm _ (⌜_⌝ ∗ _)]
  simp only [sepConj_assoc, ↓reduceIte]
  apply pure_sepConj_elim_left; rintro ⟨hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩
  dsimp only [sessionStateNewPhysNeed, sessionStateNewSlotsNeed] at hpn hsln
  have hoik33 : ourIk.publicKey.serialize.length = 33 := by simp [PublicKey.serialize, ourIk.publicKey.bytes.toList_length]
  have htik33 : theirIk.publicKey.serialize.length = 33 := by simp [PublicKey.serialize, theirIk.publicKey.bytes.toList_length]
  have hbk33 : baseKey.serialize.length = 33 := by simp [PublicKey.serialize, baseKey.bytes.toList_length]
  have hCallPk1 : ext.calls 0 1 (mkV4GprSpec 1 1 2 (pkPre ourIkPtr dqOik ourIk.publicKey physAvail slotsAvail)
      (pkPost ourIkPtr dqOik ourIk.publicKey physAvail slotsAvail)) :=
    Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
      (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self ext0 0 1 sPk1))))
  have hCallPk2 : ext.calls 0 1 (mkV4GprSpec 1 1 2 (pkPre theirIkPtr dqTik theirIk.publicKey pa1 sa1)
      (pkPost theirIkPtr dqTik theirIk.publicKey pa1 sa1)) :=
    Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev
      (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self ext1 0 1 sPk2)))
  have hCallPk3 : ext.calls 0 1 (mkV4GprSpec 1 1 2 (pkPre baseKeyPtr dqBk baseKey pa3 sa3)
      (pkPost baseKeyPtr dqBk baseKey pa3 sa3)) :=
    Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCall_self ext2 0 1 sPk3))
  have hPhys1 : mallocPhysCost 33 ≤ physAvail := by omega
  have hSlots1 : mallocSlotsCost 33 ≤ slotsAvail := by omega
  have hPhys2 : mallocPhysCost 33 ≤ pa1 := by dsimp only [pa1]; omega
  have hSlots2 : mallocSlotsCost 33 ≤ sa1 := by dsimp only [sa1]; omega
  have hPhysRk : mallocPhysCost 32 ≤ pa2 := by dsimp only [pa2, pa1]; omega
  have hSlotsRk : mallocSlotsCost 32 ≤ sa2 := by dsimp only [sa2, sa1]; omega
  have hPhys3 : mallocPhysCost 33 ≤ pa3 := by dsimp only [pa3, pa2, pa1]; omega
  have hSlots3 : mallocSlotsCost 33 ≤ sa3 := by dsimp only [sa3, sa2, sa1]; omega
  have hsretOuter : ptsToUninit sretPtr 344 =
      (ptsToUninit (sretPtr + 152#64) 96 ∗ ptsToUninit (sretPtr + 256#64) 40 ∗
       ptsToUninit (sretPtr + 304#64) 24 ∗
       ptsToUninit sretPtr 152 ∗ ptsToUninit (sretPtr + 248#64) 8 ∗
       ptsToUninit (sretPtr + 296#64) 8 ∗ ptsToUninit (sretPtr + 328#64) 16) := by
    simp only [
      ptsToUninit_add (m := 152) (n := 192) (by omega), ptsToUninit_add (m := 96) (n := 96) (by omega),
      ptsToUninit_add (m := 8) (n := 88) (by omega), ptsToUninit_add (m := 40) (n := 48) (by omega),
      ptsToUninit_add (m := 8) (n := 40) (by omega), ptsToUninit_add (m := 24) (n := 16) (by omega),
      BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  rw [hsretOuter]
  prog_materialize (sretPtr + 152#64); intro scTail hscTail
  prog_materialize (sretPtr + 256#64); intro ppkTail hppkTail
  prog_materialize (sretPtr + 304#64); intro pkbTail hpkbTail
  prog_inline; intro ab _
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr2 (xs := [ourIkPtr]) rfl hCallPk1 rfl rfl (by
    dsimp only [pkPre, CoreCurve.publicKeySerializeSpec]
    rw [pure_eq_emp ⟨rfl, hPhys1, hSlots1⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun oikBuf oikLen => ?_
  dsimp only [pkPost, CoreCurve.publicKeySerializeSpec, BoxSliceRegsOwn]
  simp only [hoik33, show ¬(33 = 0) by omega, ↓reduceIte]
  rw [sepConj_assoc (PublicKeyAt _ _ _), AtomSep.sepConj_comm (PublicKeyAt _ _ _)]
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hoikNe, hoikBnd, hoikLenReg⟩
  prog_steps_block
  refine wpProgOps_call_ext_gpr2 (xs := [theirIkPtr]) rfl hCallPk2 rfl rfl (by
    dsimp only [pkPre, CoreCurve.publicKeySerializeSpec]
    rw [pure_eq_emp ⟨rfl, hPhys2, hSlots2⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun tikBuf tikLen => ?_
  dsimp only [pkPost, CoreCurve.publicKeySerializeSpec, BoxSliceRegsOwn]
  simp only [htik33, show ¬(33 = 0) by omega, ↓reduceIte]
  rw [sepConj_assoc (PublicKeyAt _ _ _), AtomSep.sepConj_comm (PublicKeyAt _ _ _)]
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, htikNe, htikBnd, htikLenReg⟩
  prog_steps_block
  prog_ext_call! => _
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [32#64, 1#64]) rfl (Arm64EnvCtx.withCall_self ext4 2 3 _) rfl rfl (by
    dsimp only [allocPre, VerifiedLibraries.RustStd.rdlAllocSpec]
    rw [pure_eq_emp ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by change mallocPhysCost 32 ≤ pa2; exact hPhysRk,
      by change mallocSlotsCost 32 ≤ sa2; exact hSlotsRk⟩, emp_sepConj]
    sep_frame; exact Entails.rfl) fun rkBuf => ?_
  dsimp only [allocPost]; simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hrkNe, hrkBufBnd⟩
  rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hrkBufBnd ⊢
  prog_steps_block
  simp only [beq_eq_false_iff_ne.mpr hrkNe, Bool.false_eq_true, ↓reduceIte]
  have hrkSplit : ptsTo rkPtr dqRk rk =
      (ptsTo rkPtr dqRk (leBytes128 (word128OfBytesLE rk 0)) ∗
       ptsTo (rkPtr + 16#64) dqRk (leBytes128 (word128OfBytesLE rk 16))) := by
    conv_lhs => rw [← leBytes128_pair32 hrk32]
    rw [ptsTo_append (by simp)]; simp
  have hrkBufSplit : ptsToUninit rkBuf 32 =
      (ptsToUninit rkBuf 16 ∗ ptsToUninit (rkBuf + 16#64) 16) :=
    ptsToUninit_add (addr := rkBuf) (m := 16) (n := 16) (by omega)
  rw [hrkSplit, hrkBufSplit]
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr2 (xs := [baseKeyPtr]) rfl hCallPk3 rfl rfl (by
    dsimp only [pkPre, CoreCurve.publicKeySerializeSpec]
    rw [pure_eq_emp ⟨rfl, hPhys3, hSlots3⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun bkBuf bkLen => ?_
  dsimp only [pkPost, CoreCurve.publicKeySerializeSpec, BoxSliceRegsOwn]
  simp only [hbk33, show ¬(33 = 0) by omega, ↓reduceIte]
  rw [sepConj_assoc (PublicKeyAt _ _ _), AtomSep.sepConj_comm (PublicKeyAt _ _ _)]
  simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hbkNe, hbkBnd, hbkLenReg⟩
  have hsplit_sret152 : ptsToUninit sretPtr 152 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
       ptsToUninit (sretPtr + 16#64) 8 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗
       ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 8 ∗
       ptsToUninit (sretPtr + 48#64) 8 ∗ ptsToUninit (sretPtr + 56#64) 8 ∗
       ptsToUninit (sretPtr + 64#64) 16 ∗ ptsToUninit (sretPtr + 80#64) 16 ∗
       ptsToUninit (sretPtr + 96#64) 8 ∗ ptsToUninit (sretPtr + 104#64) 8 ∗
       ptsToUninit (sretPtr + 112#64) 8 ∗ ptsToUninit (sretPtr + 120#64) 16 ∗
       ptsToUninit (sretPtr + 136#64) 8 ∗ ptsToUninit (sretPtr + 144#64) 8) := by
    simp only [
      ptsToUninit_add (m := 8) (n := 144) (by omega), ptsToUninit_add (m := 8) (n := 136) (by omega),
      ptsToUninit_add (m := 8) (n := 128) (by omega), ptsToUninit_add (m := 8) (n := 120) (by omega),
      ptsToUninit_add (m := 8) (n := 112) (by omega), ptsToUninit_add (m := 8) (n := 104) (by omega),
      ptsToUninit_add (m := 8) (n := 96) (by omega), ptsToUninit_add (m := 8) (n := 88) (by omega),
      ptsToUninit_add (m := 16) (n := 72) (by omega), ptsToUninit_add (m := 16) (n := 56) (by omega),
      ptsToUninit_add (m := 8) (n := 48) (by omega), ptsToUninit_add (m := 8) (n := 40) (by omega),
      ptsToUninit_add (m := 8) (n := 32) (by omega), ptsToUninit_add (m := 16) (n := 16) (by omega),
      ptsToUninit_add (m := 8) (n := 8) (by omega), BitVec.add_assoc, BitVec.reduceAdd]
  have hcst128 : cst16_off200Atom.bytes = leBytes128 (0#64 ++ 32#64) := by decide +kernel
  have hpq_hdr16 : (ptsToU64 pqVecPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (pqVecPtr + 8#64) .full pqBuf) =
      ptsTo pqVecPtr .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) := by
    rw [leBytes128_append64, ptsTo_append (by simp)]; rfl
  rw [hsplit_sret152, hcst128]
  rw [← sepConj_assoc (ptsToU64 pqVecPtr _ _), hpq_hdr16]
  generalize hsu328 : ptsToUninit (sretPtr + 328#64) 16 = su328
  prog_steps_block
  have hclean_pq : (ptsTo pqVecPtr .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (pqVecPtr + 16#64) .full (BitVec.ofNat 64 pqState.length)) ⊢ |==> ptsToUninit pqVecPtr 24 := by
    dsimp only [ptsToU64]
    sep_rw [AtomSep.ptsTo_uninit_of_full pqVecPtr (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)),
      AtomSep.ptsTo_uninit_of_full (pqVecPtr + 16#64) (leBytes64 (BitVec.ofNat 64 pqState.length))]
    simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]
    rw [ptsToUninit_add (addr := pqVecPtr) (m := 16) (n := 8) (by omega)]
    exact Entails.trans (by sep_perm) (bupd_intro _)
  refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd _ _ _
    (instElimBupdWpOpsStore (progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)) _ _ _ _ _ _ _ _ _ _))
  refine Entails.trans (by sep_rw [hclean_pq]; exact bupd_intro _) (AtomSep.bupd_mono ?_)
  rw [← hsu328, ptsToUninit_add (addr := sretPtr + 328#64) (m := 8) (n := 8) (by omega),
    BitVec.add_assoc, show (328#64 : BitVec 64) + 8#64 = 336#64 from rfl]
  prog_steps_block
  dsimp only [matchGprList]
  simp only [SessionStructureOwn, protoSessionNew, Val.encodeLE, hoikLenReg, htikLenReg, hbkLenReg]
  have hrk_join : (ptsTo (rkBuf + 16#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗
      ptsTo rkBuf .full (leBytes128 (word128OfBytesLE rk 0))) = ptsTo rkBuf .full rk := by
    rw [AtomSep.sepConj_comm]
    conv_rhs => rw [← leBytes128_pair32 hrk32]
    rw [ptsTo_append (by simp)]; simp
  have hsplit_pair64 : ∀ (p a b : BitVec 64),
      ptsTo p .full (leBytes128 (b ++ a)) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
    intro p a b; rw [leBytes128_append64, ptsTo_append (by simp)]; rfl
  have h8_128 : (8#128 : BitVec 128) = (0#64 : BitVec 64) ++ (8#64 : BitVec 64) := rfl
  have hsplit_ver64 :
      ptsTo (sretPtr + 328#64) .full
        (leBytes64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0Val &&& 255#32)) 0#64)) =
      (ptsToU32 (sretPtr + 328#64) .full (ver.zeroExtend 32) ∗ ptsToU32 (sretPtr + 332#64) .full 0#32) := by
    have hbv : bvInsertBits 32 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0Val &&& 255#32)) 0#64 =
        BitVec.zeroExtend 64 (ver.zeroExtend 32) := by
      rw [← hver]; dsimp only [bvInsertBits]; bv_solve
    have hle : leBytes64 (BitVec.zeroExtend 64 (ver.zeroExtend 32)) =
        leBytes32 (ver.zeroExtend 32) ++ leBytes32 0#32 := by
      have h0 : BitVec.zeroExtend 64 (ver.zeroExtend 32) = (0#32 : BitVec 32) ++ ver.zeroExtend 32 := by bv_solve
      rw [h0]
      have hw : word64OfBytesLE (leBytes32 (ver.zeroExtend 32) ++ leBytes32 0#32) 0 =
          (0#32 : BitVec 32) ++ ver.zeroExtend 32 := by
        simp [word64OfBytesLE, leBytes32]; bv_solve
      rw [← hw, AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.take_of_length_le (by simp)]; rfl
    rw [hbv, hle, ptsTo_append (by simp), BitVec.add_assoc]; rfl
  have hsplit_zero64 : ptsTo (sretPtr + 336#64) .full (leBytes64 0#64) =
      (ptsToU32 (sretPtr + 336#64) .full 0#32 ∗ ptsToU32 (sretPtr + 340#64) .full 0#32) := by
    have hz : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide +kernel
    rw [hz, ptsTo_append (by simp), BitVec.add_assoc]; rfl
  rw [h8_128, hsplit_pair64 (sretPtr + 64#64) 32#64 0#64,
    hsplit_pair64 (sretPtr + 80#64) 8#64 0#64,
    hsplit_pair64 (sretPtr + 120#64) (BitVec.ofNat 64 pqCap) pqBuf,
    hsplit_ver64, hsplit_zero64]
  sep_rw [Entails.of_eq hrk_join]
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord from rfl]
  have hoik_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr) (bufPtr := oikBuf) (bs := ourIk.serialize) (by omega) hoik33 hoikNe hoikBnd
  have htik_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr + 0x18#64) (bufPtr := tikBuf) (bs := theirIk.serialize) (by bv_omega) htik33 htikNe htikBnd
  have hbk_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr + 0x60#64) (bufPtr := bkBuf) (bs := baseKey.serialize) (by bv_omega) hbk33 hbkNe hbkBnd
  have hrk_vec : (ptsToU64 (sretPtr + 0x30#64) .full 32#64 ∗ ptsToU64 (sretPtr + 0x38#64) .full rkBuf ∗
      ptsToU64 (sretPtr + 0x40#64) .full 32#64 ∗ ptsTo rkBuf .full rk ∗ m.Block rkBuf 32) ⊢ RustVecU8Own m.Block (sretPtr + 0x30#64) .full rk := by
    dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ rkBuf)
    simp only [hrk32, show ¬(32 = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 32, by omega, hrkNe, hrkBufBnd⟩, emp_sepConj]; sep_perm
  have hrch_vec : (ptsToU64 (sretPtr + 0x48#64) .full 0#64 ∗ ptsToU64 (sretPtr + 0x50#64) .full 8#64 ∗
      ptsToU64 (sretPtr + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn m.Block (sretPtr + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, emp_sepConj]; sep_perm
  have hpq_vec : (ptsToU64 (sretPtr + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (sretPtr + 0x80#64) .full pqBuf ∗
      ptsToU64 (sretPtr + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗ (ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗ m.Block pqBuf pqCap))) ⊢
      RustVecU8Own m.Block (sretPtr + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ pqCap); refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; sep_perm
  have hsc_none : (ptsToU64 (sretPtr + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x98#64) .full scTail) ⊢ OptProtoChainOwn m.Block (sretPtr + 0x90#64) .full none := by
    dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm
  have hppk_none : (ptsToU64 (sretPtr + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x100#64) .full ppkTail) ⊢ OptPendingPreKeyOwn m.Block (sretPtr + 0xf8#64) .full none := by
    dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ppkTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm
  have hpkb_none : (ptsToU64 (sretPtr + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (sretPtr + 0x130#64) .full pkbTail) ⊢ OptPendingKyberOwn m.Block (sretPtr + 0x128#64) .full none := by
    dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ pkbTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik_vec htik_vec hbk_vec
  dsimp only [ptsToU64] at hoik_vec htik_vec hbk_vec hrk_vec hrch_vec hpq_vec hsc_none hppk_none hpkb_none
  sep_rw [hoik_vec, htik_vec, hrk_vec, hrch_vec, hbk_vec, hpq_vec, hsc_none, hppk_none, hpkb_none]
  refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa4)
  refine Entails.trans ?_ (sepExists_intro _ sa4)
  rw [pure_eq_emp ⟨by dsimp only [pa4, pa3, pa2, pa1]; omega, by dsimp only [sa4, sa3, sa2, sa1]; omega⟩,
    pure_eq_emp hsret344, emp_sepConj]
  sep_cancel

theorem session_state_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateNewPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateNewSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 128 + m.mallocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr sessionStateNewSym) ctx
      (sessionStateNewSpec m.Heap m.Block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
        dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateNewSym = _ from hpl.sym_16]
  exact session_state_new_atom_ok m sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
    dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hsess hrt hm hpn hsln hsn

end LibsignalBinary.Proofs.Protocol.SessionBuild1
