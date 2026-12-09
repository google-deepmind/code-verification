/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
import ProofLib.VDec
import GeneratedLean.VDec.ProtoSessionNewDecomp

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

/-! ## 3. `P072` `SessionState::new` (`0x2664a4`, `64i`) -/

private theorem mask_ver_bit (k : Fin 32) :
    (255#32 : BitVec 32)[k.1] = decide (k.1 < 8) := by
  revert k; decide

private theorem hw_ver_word_eq (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 x))) &&& 1095216660735#64) =
      (x.truncate 8).zeroExtend 32 := by
  ext i hi; simp; rw [mask_ver_bit ⟨i, hi⟩, Bool.and_comm]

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
  simp only [hlen, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl 33, by decide, hne, hbnd⟩, emp_sepConj]
  sep_perm

set_option maxHeartbeats 800000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded sessionNewAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off200AtomId) .discarded cst16_off200Atom.bytes :=
    Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) (cst16_off200_extract pl)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let mcs := 32 + m.mallocStackNeed
  let baseSpec := sessionStateNewSpec m.Heap m.Block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
    dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState physAvail slotsAvail physNeed slotsNeed (96 + mcs)
  let roMem : SepProp := ptsTo (pl.atomAddr cst16_off200AtomId) .discarded cst16_off200Atom.bytes
  let spec0 : AbiSpec := { stackNeed := 96 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
  have hspec0 : AbiCallOk onExit (pl.atomAddr sessionNewAtom.id) ctx spec0 := by
    let callees := VDec.Lift.calleeEnvOfList pl
      GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewMachCFG.symSigs
      [ fun s => ∃ pa sa, s = VDec.Lift.abiCallSpec 2 1 (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
        fun s => s = VDec.Lift.abiCallSpec 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec,
        fun s => ∃ ptr dq pk pa sa,
          s = VDec.Lift.abiCallSpec 1 2 (CoreCurve.publicKeySerializeSpec m ptr dq pk pa sa),
        fun _ => False ]
    have hsym3 : callees.symAddr 3 = pl.atomAddr cst16_off200AtomId := by
      simp only [callees, VDec.Lift.calleeEnvOfList, GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewMachCFG,
        VDec.Lift.symAddrOfSigs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
    refine VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack
      sessionNewAtom GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewMachCFG
      GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewHints
      GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewIR
      callees spec0 6 0 mcs hcode
      GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNew_decompiled
      GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNew_all64
      rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
      (VDec.Lift.calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
            cases h
            exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionNewAtom.id r.offset)
              fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [VerifiedLibraries.RustStd.rdlAllocSpec, mcs]; omega,
                rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
        | 1 => by
            cases h
            exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionNewAtom.id r.offset)
              fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [VerifiedLibraries.RustStd.rustNoAllocShimSpec, mcs]; omega, hshim⟩
        | 2 => by
            cases h
            exact VDec.Lift.calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionNewAtom.id r.offset)
              fun _ ⟨ptr, dq, pk, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [CoreCurve.publicKeySerializeSpec, mcs]; omega,
                public_key_serialize_sym_ok m ptr dq pk pa sa hpl rt hcore hrt hm⟩
        | 3 => by cases h; exact VDec.Lift.calleeEntryOk_data
        | _ + 4 => by cases h)
      ?_
    intro ab args
    rcases hpack : VDec.Lift.packArgsSret 6 args with _ | rb0
    · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 6 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r3 with _ | ⟨v3, r4⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r4 with _ | ⟨v4, r5⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v4 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r5 with _ | ⟨v5, r6⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v5 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r6 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    rename_i sretVal x0Val x1Val x2Val x3Val x4Val x5Val
    change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x8 := sretVal, x0 := x0Val, x1 := x1Val, x2 := x2Val, x3 := x3Val, x4 := x4Val, x5 := x5Val } ∗ emp) _
    dsimp only [spec0, baseSpec, sessionStateNewSpec, IdentityKeyAt, roMem]
    ir_pure_left ⟨hx8, hver, hx1, hx2, hx3, hx4, hx5, hrk32, hrkBnd, hsretAl, hsret344, hpAvail, hsAvail⟩
    subst sretVal x1Val x2Val x3Val x4Val x5Val
    dsimp only [RustVecU8Own]; ir_exists pqCap; ir_exists pqBuf
    ir_pure_left ⟨hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩
    dsimp only [sessionStateNewPhysNeed, sessionStateNewSlotsNeed] at hpn hsln
    have hoik33 : ourIk.publicKey.serialize.length = 33 := by simp [PublicKey.serialize, ourIk.publicKey.bytes.toList_length]
    have htik33 : theirIk.publicKey.serialize.length = 33 := by simp [PublicKey.serialize, theirIk.publicKey.bytes.toList_length]
    have hbk33 : baseKey.serialize.length = 33 := by simp [PublicKey.serialize, baseKey.bytes.toList_length]
    let pa1 := physAvail - mallocPhysCost 33; let sa1 := slotsAvail - mallocSlotsCost 33
    let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
    let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
    let pa4 := pa3 - mallocPhysCost 33; let sa4 := sa3 - mallocSlotsCost 33
    ir_enter; ir_steps
    ir_call (VDec.Lift.abiCallSpec 1 2 (CoreCurve.publicKeySerializeSpec m ourIkPtr dqOik ourIk.publicKey physAvail slotsAvail))
    · dsimp only [BoxSliceRegsOwn]; simp only [hoik33, show ¬(33 = 0) by decide, ↓reduceIte]
      ir_pure_left ⟨_, hoikNe, hoikBnd, hoikLenReg⟩; ir_steps
      ir_call (VDec.Lift.abiCallSpec 1 2 (CoreCurve.publicKeySerializeSpec m theirIkPtr dqTik theirIk.publicKey pa1 sa1))
      · dsimp only [BoxSliceRegsOwn]; simp only [htik33, show ¬(33 = 0) by decide, ↓reduceIte]
        ir_pure_left ⟨_, htikNe, htikBnd, htikLenReg⟩; ir_steps
        ir_call (VDec.Lift.abiCallSpec 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec)
        · ir_steps
          ir_call (VDec.Lift.abiCallSpec 2 1 (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed))
          · let rkBuf := r0
            ir_pure_left ⟨hrkNe, _, hrkBufBnd⟩
            rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; ir_steps
            ir_branch hoom
            · exfalso; simp only [beq_iff_eq] at hoom; exact hrkNe hoom
            · ir_enter; ir_steps
              ir_call (VDec.Lift.abiCallSpec 1 2 (CoreCurve.publicKeySerializeSpec m baseKeyPtr dqBk baseKey pa3 sa3))
              · dsimp only [BoxSliceRegsOwn]; simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte]
                ir_pure_left ⟨_, hbkNe, hbkBnd, hbkLenReg⟩
                have hsplit_sret : ptsToUninit sretPtr 344 =
                    (ptsToUninit sretPtr 120 ∗ ptsToUninit (sretPtr + 0x78#64) 16 ∗
                     ptsToUninit (sretPtr + 0x88#64) 16 ∗ ptsToUninit (sretPtr + 0x98#64) 96 ∗
                     ptsToUninit (sretPtr + 0xf8#64) 8 ∗ ptsToUninit (sretPtr + 0x100#64) 40 ∗
                     ptsToUninit (sretPtr + 0x128#64) 8 ∗ ptsToUninit (sretPtr + 0x130#64) 24 ∗
                     ptsToUninit (sretPtr + 0x148#64) 16) := by
                  rw [ptsToUninit_add (addr := sretPtr) (m := 120) (n := 224) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64) (m := 16) (n := 208) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64) (m := 16) (n := 192) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64 + 16#64) (m := 96) (n := 96) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64 + 16#64 + 96#64) (m := 8) (n := 88) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64 + 16#64 + 96#64 + 8#64) (m := 40) (n := 48) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64 + 16#64 + 96#64 + 8#64 + 40#64) (m := 8) (n := 40) (by decide),
                      ptsToUninit_add (addr := sretPtr + 120#64 + 16#64 + 16#64 + 96#64 + 8#64 + 40#64 + 8#64) (m := 24) (n := 16) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_apply (Entails.of_eq hsplit_sret)
                have hpq_hdr16 : (ptsToU64 pqVecPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (pqVecPtr + 8#64) .full pqBuf) ⊢
                    ptsTo pqVecPtr .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) :=
                  Entails.of_eq (ptsTo_append (addr := pqVecPtr) (dq := .full) (bs1 := leBytes64 _) (bs2 := leBytes64 _) (by simp)).symm
                ir_sep_apply hpq_hdr16
                ir_materialize_uninit (sretPtr + 0x98#64) scTail hscTail
                ir_materialize_uninit (sretPtr + 0x100#64) ppkTail hppkTail
                ir_materialize_uninit (sretPtr + 0x130#64) pkbTail hpkbTail
                ir_steps
                refine VDec.IR.IRReaches.bupd_post ?_
                ir_enter; ir_steps
                simp only [SessionStructureOwn, protoSessionNew]
                have hcst_q0 : leBytes128 (word128OfBytesLE cst16_off200Atom.bytes 0) = leBytes64 32#64 ++ leBytes64 0#64 := by decide
                have hsplit_pair64 : ∀ (p a b : BitVec 64), ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
                  fun p a b => ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
                have hsplit_zero64 : ptsToU64 (sretPtr + 0x150#64) .full 0#64 =
                    (ptsToU32 (sretPtr + 0x150#64) .full 0#32 ∗ ptsToU32 (sretPtr + 0x154#64) .full 0#32) := by
                  have hz : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
                  dsimp only [ptsToU64]; rw [hz, ptsTo_append (addr := sretPtr + 0x150#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by simp)]
                  simp only [BitVec.add_assoc]; rfl
                have hclean_pq : (ptsToU64 pqVecPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (pqVecPtr + 8#64) .full pqBuf ∗
                    ptsToU64 (pqVecPtr + 16#64) .full (BitVec.ofNat 64 pqState.length)) ⊢ |==> ptsToUninit pqVecPtr 24 := by
                  dsimp only [ptsToU64]
                  sep_rw [AtomSep.ptsTo_uninit_of_full pqVecPtr (leBytes64 (BitVec.ofNat 64 pqCap)),
                    AtomSep.ptsTo_uninit_of_full (pqVecPtr + 8#64) (leBytes64 pqBuf),
                    AtomSep.ptsTo_uninit_of_full (pqVecPtr + 16#64) (leBytes64 (BitVec.ofNat 64 pqState.length))]
                  simp only [AtomSep.Pure.leBytes64_length]
                  rw [ptsToUninit_add (addr := pqVecPtr) (m := 8) (n := 16) (by decide),
                    ptsToUninit_add (addr := pqVecPtr + 8#64) (m := 8) (n := 8) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
                have hpq_q : leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) 0) =
                    leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf := by
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
                have hver_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0Val))) &&& 255#32)) = ver.zeroExtend 32 := by
                  rw [← hver]; bv_solve
                simp only [hcst_q0, hpq_q, hoikLenReg, htikLenReg, hbkLenReg, hver_eq,
                  hsplit_pair64, hsplit_zero64, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
                  show BitVec.zeroExtend 64 32#32 = 32#64 from rfl, show BitVec.zeroExtend 64 8#32 = 8#64 from rfl,
                  show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord from rfl]
                have hoik_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr) (bufPtr := _) (bs := ourIk.serialize) (by omega) hoik33 hoikNe hoikBnd
                have htik_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr + 0x18#64) (bufPtr := _) (bs := theirIk.serialize) (by bv_omega) htik33 htikNe htikBnd
                have hbk_vec := box33_to_vecU8 (block := m.Block) (hdrPtr := sretPtr + 0x60#64) (bufPtr := _) (bs := baseKey.serialize) (by bv_omega) hbk33 hbkNe hbkBnd
                have hrk_vec : (ptsToU64 (sretPtr + 0x30#64) .full 32#64 ∗ ptsToU64 (sretPtr + 0x38#64) .full rkBuf ∗
                    ptsToU64 (sretPtr + 0x40#64) .full 32#64 ∗ ptsTo rkBuf .full rk ∗ m.Block rkBuf 32) ⊢ RustVecU8Own m.Block (sretPtr + 0x30#64) .full rk := by
                  dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ rkBuf)
                  simp only [hrk32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
                  rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 32, by decide, hrkNe, hrkBufBnd.2⟩, emp_sepConj]; sep_perm
                have hrch_vec : (ptsToU64 (sretPtr + 0x48#64) .full 0#64 ∗ ptsToU64 (sretPtr + 0x50#64) .full 8#64 ∗
                    ptsToU64 (sretPtr + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn m.Block (sretPtr + 0x48#64) .full [] := by
                  dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
                  simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                  rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; sep_perm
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
                sep_rw [hclean_pq, hoik_vec, htik_vec, hrk_vec, hrch_vec, hbk_vec, hpq_vec, hsc_none, hppk_none, hpkb_none]
                refine Entails.trans ?_ (bupd_intro _)
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun pa => ∃ₛ sa, _) pa4))
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ sa4))
                rw [pure_eq_emp ⟨by dsimp only [pa4, pa3, pa2, pa1]; omega, by dsimp only [sa4, sa3, sa2, sa1]; omega⟩, pure_eq_emp hsret344, emp_sepConj]
                dsimp only [VDec.IR.allocasUninit, GeneratedLean.VDec.ProtoSessionNewDecomp.protoSessionNewIR]; sep_cancel
              · exact ⟨baseKeyPtr, dqBk, baseKey, pa3, sa3, rfl⟩
              · exact ⟨by bv_solve, by omega, by omega⟩
          · exact ⟨pa2, sa2, rfl⟩
          · exact ⟨by decide, by decide, by decide, by decide,
              by change mallocPhysCost 32 ≤ pa2; dsimp only [pa2, pa1]; omega,
              by change mallocSlotsCost 32 ≤ sa2; dsimp only [sa2, sa1]; omega⟩
        · exact rfl
      · exact ⟨theirIkPtr, dqTik, theirIk.publicKey, pa1, sa1, rfl⟩
      · exact ⟨by bv_solve, by dsimp only [pa1]; omega, by dsimp only [sa1]; omega⟩
    · exact ⟨ourIkPtr, dqOik, ourIk.publicKey, physAvail, slotsAvail, rfl⟩
    · exact ⟨by bv_solve, by omega, by omega⟩
  intro rb reqStack hsp hstack_ge
  have h1 := hspec0 rb reqStack hsp (by dsimp only [spec0, mcs, sessionStateNewSpec] at hstack_ge ⊢; omega)
  refine AtomSep.Reaches.with_ctx_ptsTo_discarded hcst ?_
  exact AtomSep.Reaches.mono_pre (by dsimp only [spec0, baseSpec, roMem, sessionStateNewSpec]; sep_perm) h1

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
