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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `OutgoingTripleRatchet::from_session_state` Spec, Soundness, & Error Tails (`Protocol.TripleRatchet4`, `P118`)

Defines the pure extraction/update models, `SessionState`-refinement soundness lemmas, exact
`remote_identity_key` hardware envelope, canonical `AbiSpec`, and error-exit seam lemmas for
`P118` (`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero sepExists_intro pure_sepConj_intro_left sepConj_assoc
  emp_sepConj sepConj_emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (djbType PublicKey PrivateKey KeyPair IdentityKey ChainKey
  SenderChain OutgoingTripleRatchet SignalProtocolError Mut)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag
  SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn RustVecU8Own
  ProtoChainKeyData ProtoChainData ProtoSessionData SessionStructureOwn IdentityKeyAt
  OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Shared Key/Chain Decoders & `SessionState` Soundness Lemmas -/

private theorem getLsbD_bytesToKey32 (bs : List (BitVec 8)) :
    ∀ i < 256, (bytesToKey32 bs).getLsbD i = ((bs[i / 8]?).getD 0#8).getLsbD (i % 8) := by
  induction bs with
  | nil =>
    intro i _
    simp [bytesToKey32]
  | cons b rest ih =>
    intro i hi
    have hstep : (bytesToKey32 (b :: rest)).getLsbD i =
        ((!decide (i < 8) && (bytesToKey32 rest).getLsbD (i - 8)) || b.getLsbD i) := by
      unfold bytesToKey32
      simp only [List.foldr_cons, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [hstep]
    by_cases h8 : i < 8
    · have hdiv : i / 8 = 0 := Nat.div_eq_of_lt h8
      have hmod : i % 8 = i := Nat.mod_eq_of_lt h8
      simp [h8, hdiv, hmod]
    · have hge8 : 8 ≤ i := Nat.le_of_not_lt h8
      have hsub : i - 8 < 256 := by omega
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : i % 8 = (i - 8) % 8 := by omega
      have hb_hi : b.getLsbD i = false := BitVec.getLsbD_of_ge b i hge8
      rw [ih (i - 8) hsub, hdiv, hmod, List.getElem?_cons_succ, hb_hi]
      simp [h8]

@[simp] theorem length_keyToBytes32 (k : BitVec 256) : (keyToBytes32 k).length = 32 := by
  simp [keyToBytes32]

@[simp] theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bytesToKey32 _ i hi]
  have hdiv32 : i / 8 < 32 := by omega
  have hmod8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [keyToBytes32, List.getElem?_ofFn, hdiv32, ↓reduceDIte, Option.getD_some,
    BitVec.getLsbD_extractLsb', hmod8, decide_true, Bool.true_and]
  congr 1
  omega

theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [h]) fun j _ h2 => ?_
  simp only [keyToBytes32, List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hi : 8 * j + b < 256 := by omega
  rw [BitVec.getLsbD_extractLsb', getLsbD_bytesToKey32 bs (8 * j + b) hi]
  have hdiv : (8 * j + b) / 8 = j := by omega
  have hmod : (8 * j + b) % 8 = b := by omega
  simp [hb, hdiv, hmod, h2]

@[simp] theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  simp [PublicKey.serialize, PublicKey.deserialize, hbs, List.take_of_length_le (Nat.le_of_eq hbs)]

@[simp] theorem decodeIdentityKey_serialize (ik : IdentityKey) :
    decodeIdentityKey ik.serialize = .ok ik := by
  rcases ik with ⟨pk⟩
  simp [IdentityKey.serialize, decodeIdentityKey]
  rfl

/-- Curve25519 private-key clamping invariant (`PrivateKey` bytes are already RFC 7748 clamped,
holding for every keypair produced by `KeyPair.generate` or `curveKeyPairDecode`). -/
@[expose] def PrivateKeyClamped (sk : PrivateKey) : Prop :=
  clampScalarBytes sk.bytes.toList = sk.bytes.toList

@[expose] def SenderChainClamped (optSc : Option SenderChain) : Prop :=
  ∀ sc, optSc = some sc → PrivateKeyClamped sc.ratchetKey.privateKey

@[expose] def protoChainKeyDecode : Option ProtoChainKeyData → Option ChainKey
  | none => none
  | some ck =>
    if ck.key.length == 32 then some ⟨bytesToKey32 ck.key, ck.index⟩
    else none

@[simp] theorem protoChainKeyDecode_ofChainKey (ck : ChainKey) :
    protoChainKeyDecode (some (.ofChainKey ck)) = some ck := by
  rcases ck with ⟨k, idx⟩
  simp [protoChainKeyDecode, ProtoChainKeyData.ofChainKey]

@[expose] def protoSenderChainDecode (ch : ProtoChainData) : Option SenderChain :=
  match curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate with
  | .error _ => none
  | .ok kp =>
    match protoChainKeyDecode ch.chainKey with
    | none => none
    | some ck => some ⟨kp, ck⟩

theorem protoSenderChainDecode_ofSenderChain {sc : SenderChain}
    (hclamped : PrivateKeyClamped sc.ratchetKey.privateKey) :
    protoSenderChainDecode (.ofSenderChain sc) = some sc := by
  rcases sc with ⟨⟨pk, ⟨⟨privBs, hpriv32⟩⟩⟩, ck⟩
  have hcl : clampScalarBytes privBs = privBs := hclamped
  simp [protoSenderChainDecode, ProtoChainData.ofSenderChain, curveKeyPairDecode, hpriv32, hcl]

@[expose] def protoSessionVersion (sd : ProtoSessionData) : BitVec 32 :=
  if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion

@[expose] def protoRemoteIkDecode (bs : List (BitVec 8)) :
    Except SignalProtocolError (Option IdentityKey) :=
  if bs.isEmpty then .ok none
  else (decodeIdentityKey bs).map some

@[simp] theorem protoRemoteIkDecode_optSerialize (optIk : Option IdentityKey) :
    protoRemoteIkDecode ((optIk.map IdentityKey.serialize).getD []) = .ok optIk := by
  cases optIk with
  | none => rfl
  | some ik =>
    have hne : ik.serialize.isEmpty = false := by
      rcases ik with ⟨⟨⟨bs, _⟩⟩⟩
      rfl
    simp [protoRemoteIkDecode, hne]
    rfl

/-! ## 2. Exact `SessionState::remote_identity_key` Envelope (`rfl`-Identical to `SessionBuild3`) -/

/-- Exact `56`-byte hardware envelope of `SessionState::remote_identity_key`
(`Result<Option<IdentityKey>, InvalidSessionError>`, `rfl`-identical to
`Protocol.SessionBuild3.RemoteIkExactResultOwn`). -/
@[expose] def RemoteIkExactResultOwn (pl : LinkPlacement)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (Option IdentityKey)) : SepProp :=
  match res with
  | .ok none =>
    ∃ₛ pad54 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad54.length = 54⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 0#8 ∗ ptsTo (sretPtr + 2#64) dq pad54
  | .ok (some ik) =>
    ∃ₛ pad22 : List (BitVec 8), ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad22.length = 22⌝ ∗
      ptsToU8 sretPtr dq 0#8 ∗ ptsToU8 (sretPtr + 1#64) dq 1#8 ∗
      IdentityKeyAt (sretPtr + 2#64) dq ik ∗ ptsTo (sretPtr + 0x22#64) dq pad22
  | .error _ =>
    ∃ₛ pad7 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail32.length = 32⌝ ∗
      ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗
      ptsToU64 (sretPtr + 8#64) dq (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
      ptsToU64 (sretPtr + 16#64) dq 27#64 ∗ ptsTo (sretPtr + 24#64) dq tail32

/-- Exact `AbiSpec` of `SessionState::remote_identity_key` (`rfl`-identical to
`Protocol.SessionBuild3.sessionStateRemoteIkExactSpec`). -/
@[expose] def sessionStateRemoteIkExactSpec (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkExactResultOwn pl sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStateRemoteIkExactSpec_frameX16 (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateRemoteIkExactSpec_frameX30 (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. `P118` Pure Models, Canonical `AbiSpec`, & `LibsignalSession` Soundness -/

/-- Pure result of `OutgoingTripleRatchet::from_session_state` (`P118`, `0x263f50`). -/
@[expose] def otrExtract (sd : ProtoSessionData) :
    Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))) :=
  match sd.senderChain.bind protoSenderChainDecode with
  | none => .error (.invalidSessionStructure .missingSenderChain)
  | some sc =>
    let ver := protoSessionVersion sd
    if 256 ≤ ver.toNat then
      .error (.invalidSessionStructure .versionTooLarge)
    else
      match decodeIdentityKey sd.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sd.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          .ok ⟨sc.ratchetKey, sc.chainKey, sd.previousCounter, sd.pqRatchetState,
            BitVec.ofNat 8 ver.toNat, localIk, remoteIk⟩

/-- Pure mutated `ProtoSessionData` left by `OutgoingTripleRatchet::from_session_state` (`P118`). -/
@[expose] def otrSessionAfter (sd : ProtoSessionData) : ProtoSessionData :=
  match sd.senderChain.bind protoSenderChainDecode with
  | none => sd
  | some _ => { sd with pqRatchetState := [] }

theorem otr_session_after_eq (sd : ProtoSessionData) :
    otrSessionAfter sd = sd ∨ otrSessionAfter sd = { sd with pqRatchetState := [] } := by
  unfold otrSessionAfter
  cases sd.senderChain.bind protoSenderChainDecode with
  | none => exact .inl rfl
  | some _ => exact .inr rfl

private theorem otrFromSessionState_exec_some (ver : BitVec 32) (loc : IdentityKey)
    (rem : Option IdentityKey) (rk : CryptoGames.LibsignalSession.RootKey) (prev : BitVec 32)
    (sc : SenderChain) (rcs : List CryptoGames.LibsignalSession.ReceiverChain)
    (ppk : Bool) (pqr : List (BitVec 8)) :
    Mut.exec OutgoingTripleRatchet.fromSessionState
      { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
        previousCounter := prev, senderChain := some sc, receiverChains := rcs,
        pendingPreKey := ppk, pqRatchetState := pqr } =
      (if 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat then
        .error (.invalidSessionStructure .versionTooLarge)
      else
        match rem with
        | some remote => .ok
          { senderRatchetKey := sc.ratchetKey, senderChainKey := sc.chainKey,
            previousCounter := prev, pqrState := pqr,
            sessionVersion := BitVec.ofNat 8 (if ver = 0#32 then 2#32 else ver).toNat,
            localIdentityKey := loc, remoteIdentityKey := remote }
        | none => .error (.invalidSessionStructure .missingRemoteIdentity),
       { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
         previousCounter := prev, senderChain := some sc, receiverChains := rcs,
         pendingPreKey := ppk, pqRatchetState := [] }) := by
  unfold Mut.exec OutgoingTripleRatchet.fromSessionState
    CryptoGames.LibsignalSession.SessionState.takePqRatchetState
    CryptoGames.LibsignalSession.SessionState.version
  dsimp only [StateT.run, ExceptT.run, Bind.bind, Pure.pure, Functor.map,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.mk, ExceptT.lift,
    StateT.bind, StateT.pure, StateT.map, StateT.get, StateT.modifyGet,
    MonadStateOf.get, MonadStateOf.modifyGet, get, getThe, modifyGet,
    liftM, monadLift, MonadLift.monadLift, throw, throwThe, MonadExcept.throw,
    MonadExceptOf.throw, default]
  have h0 : (0 : BitVec 32) = 0#32 := rfl
  have h2 : (2 : BitVec 32) = 2#32 := rfl
  simp only [h0, h2]
  by_cases hv : 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat
  · simp only [hv, ↓reduceIte]; rfl
  · simp only [hv, ↓reduceIte]; cases rem <;> rfl

/-- Soundness of `otrExtract` against `LibsignalSession.OutgoingTripleRatchet.fromSessionState`. -/
theorem otrExtract_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    otrExtract (.ofSession s) =
      (Mut.exec OutgoingTripleRatchet.fromSessionState s.state).1 := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [otrExtract, ProtoSessionData.ofSession, protoSessionVersion]
  rw [hst]
  cases sc with
  | none => rfl
  | some sc =>
    have hdec : protoSenderChainDecode (.ofSenderChain sc) = some sc :=
      protoSenderChainDecode_ofSenderChain (hcl sc rfl)
    dsimp only [Option.map, Option.bind]
    rw [hdec, decodeIdentityKey_serialize, otrFromSessionState_exec_some]
    by_cases hv : 256 ≤ (if ver = 0#32 then 2#32 else ver).toNat
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      cases rem with
      | none => rfl
      | some r =>
        have hr : protoRemoteIkDecode r.serialize = .ok (some r) :=
          protoRemoteIkDecode_optSerialize (some r)
        dsimp only [Option.getD]
        rw [hr]

/-- Soundness of `otrSessionAfter` against `LibsignalSession.OutgoingTripleRatchet.fromSessionState`. -/
theorem otrSessionAfter_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    otrSessionAfter (.ofSession s) =
      .ofSession { s with state := (Mut.exec OutgoingTripleRatchet.fromSessionState s.state).2 } := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [otrSessionAfter, ProtoSessionData.ofSession]
  rw [hst]
  cases sc with
  | none =>
    have hexec0 : (Mut.exec OutgoingTripleRatchet.fromSessionState
        { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
          previousCounter := prev, senderChain := none, receiverChains := rcs,
          pendingPreKey := ppk, pqRatchetState := pqr }).2 =
        { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
          previousCounter := prev, senderChain := none, receiverChains := rcs,
          pendingPreKey := ppk, pqRatchetState := pqr } := rfl
    rw [hexec0]; rfl
  | some sc =>
    have hdec : protoSenderChainDecode (.ofSenderChain sc) = some sc :=
      protoSenderChainDecode_ofSenderChain (hcl sc rfl)
    dsimp only [Option.map, Option.bind]
    rw [hdec, otrFromSessionState_exec_some]

@[expose] def otrFromPhysNeed : Nat := 0
@[expose] def otrFromSlotsNeed : Nat := 0

@[expose] def otrFromStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  384 + max 176 m.freeStackNeed

/-- Canonical `AbiSpec` for `P118` (`OutgoingTripleRatchet::from_session_state`, `0x263f50`). -/
@[expose] def otrFromSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (otrSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = statePtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 200 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 200 ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      OutgoingTripleRatchetResultOwn block sretPtr .full (otrExtract sd) ∗
      SessionStructureOwn block statePtr .full (otrSessionAfter sd) ∗
      heap pa sa

@[simp] theorem otrFromSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (fExt : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (fAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (otrFromSessionStateSpec heap block fExt fAfter sretPtr statePtr sd pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem otrFromSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (fExt : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))))
    (fAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (otrFromSessionStateSpec heap block fExt fAfter sretPtr statePtr sd pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. `.rodata` & Error-Exit Seam Lemmas for `P118` (`0x263f50`) -/

theorem cst16_off120_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off120Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes :=
  Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off120_le128 :
    leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) := by
  decide

theorem pack_otr_err20 {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {payload40 tail144 : List (BitVec 8)}
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpl40 : payload40.length = 40) (htail144 : tail144.length = 144) :
    (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) ∗
      ptsTo (sretPtr + 0x10#64) .full payload40 ∗
      ptsTo (sretPtr + 0x38#64) .full tail144) ⊢
    OutgoingTripleRatchetResultOwn block sretPtr .full (.error (.invalidSessionStructure r)) := by
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hmatch : SpeMatchesModel (.copy 20 payload40) (.invalidSessionStructure r) := by
    intro _ h; injection h with htag; omega
  have hcopy20 : isSpeCopyTag 20 = true := by decide
  rw [← ptsToU64_pair_eq sretPtr]
  dsimp only [OutgoingTripleRatchetResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorValOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ tail144)
  rw [pure_eq_emp ⟨hsret200, htail144⟩, emp_sepConj]
  refine Entails.trans ?_
    (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (sepExists_intro _ (.copy 20 payload40))))
  dsimp only
  rw [pure_eq_emp hmatch, emp_sepConj, pure_eq_emp ⟨hsret48, hcopy20, hpl40⟩, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat, BitVec.add_assoc]
  sep_frame

theorem reaches_forget_ptsTo_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {bs : List (BitVec 8)} (p p2 : BitVec 64) (m n : Nat)
    {post : BitVec 64 → SepProp}
    (hp2 : p + BitVec.ofNat 64 m = p2) (hmn : m + n ≤ 2 ^ 64) (hlen : bs.length = m)
    (hperm : P ⊢ ptsTo p .full bs ∗ ptsToUninit p2 n ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p (m + n) ∗ R) post) :
    Reaches onExit pc P post := by
  subst hp2
  refine reaches_forget_ptsTo p m hperm hlen ?_
  exact reaches_merge_uninit p m n hmn (by rw [← sepConj_assoc]; exact Entails.rfl) hk

macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n
      (by bv_omega) (by decide) ?_ (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

@[expose] def OtrSavedStack (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 0x120#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 0x130#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spFrame + 0x140#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spFrame + 0x150#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 0x160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

set_option maxHeartbeats 400000 in
/-- Pre-take error exit `+0x19c .. +0x1c8` (`ret`). -/
theorem otr_err_tail_19c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat) (hstack_req : 384 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_19 : rb.x19 = rb0.x8)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 288 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hr : rb = { rb with sp := rb0.sp - 384#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_19 ⊢; rw [e_sp, e_19]
  rw [hr]
  have hsplit200 : ptsToUninit rb0.x8 200 =
      (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 144) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 184) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 144) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit200]
  dsimp only [OtrSavedStack]
  sym_steps to 0x1a4
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x20#64) 16 24
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun payload40 hpl40 => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 144 (by sep_frame; exact Entails.rfl) fun tail144 htail144 => ?_
  sym_stack_free
  rw [cst16_off120_le128]
  have hpack := pack_otr_err20 (block := m.Block) r hsret200 hpl40 htail144
  sep_rw [hpack]
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd
  sym_ret
  sym_pack_post [physAvail, slotsAvail]

set_option maxHeartbeats 400000 in
/-- Pre-take `chain_key` error exit `+0x1e0 .. +0x200 -> +0x1a8 .. +0x1c8` (`ret`). -/
theorem otr_err_tail_1e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat) (hstack_req : 384 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_19 : rb.x19 = rb0.x8)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 288 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hr : rb = { rb with sp := rb0.sp - 384#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_19 ⊢; rw [e_sp, e_19]
  rw [hr]
  have hsplit200 : ptsToUninit rb0.x8 200 =
      (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 144) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 184) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 144) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit200]
  dsimp only [OtrSavedStack]
  sym_steps to 0x1f0
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps
  forget_ptsTo_merge (rb0.x8 + 0x1f#64) (rb0.x8 + 0x20#64) 1 24
  forget_ptsTo_merge (rb0.x8 + 0x1b#64) (rb0.x8 + 0x1f#64) 4 25
  forget_ptsTo_merge (rb0.x8 + 0x1a#64) (rb0.x8 + 0x1b#64) 1 29
  forget_ptsTo_merge (rb0.x8 + 0x18#64) (rb0.x8 + 0x1a#64) 2 30
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x18#64) 8 32
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun payload40 hpl40 => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 144 (by sep_frame; exact Entails.rfl) fun tail144 htail144 => ?_
  sym_stack_free
  rw [cst16_off120_le128]
  have hpack := pack_otr_err20 (block := m.Block) r hsret200 hpl40 htail144
  sep_rw [hpack]
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd
  sym_ret
  sym_pack_post [physAvail, slotsAvail]

set_option maxHeartbeats 400000 in
/-- Post-take dealloc & return tail `+0x50c .. +0x51c -> +0x1ac .. +0x1c8` (`ret`). -/
theorem otr_err_dealloc_50c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + m.freeStackNeed ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_19 : rb.x19 = rb0.x8)
    (e_0 : rb.x0 = pqBuf) (e_1 : rb.x1 = BitVec.ofNat 64 pqCap)
    (e_v0 : rb.simd.v0 = word128OfBytesLE cst16_off120Atom.bytes 0)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x50c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 288 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 16 ∗
        ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 144 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hv_fr := hpl.no_veneers otrFromSessionStateAtom.id 0x518
  let simd' := { rb.simd with v0 := word128OfBytesLE cst16_off120Atom.bytes 0 }
  let rb' : MachineRegs :=
    { rb with
      sp := rb0.sp - 384#64
      x19 := rb0.x8
      x0 := pqBuf
      x1 := BitVec.ofNat 64 pqCap
      simd := simd' }
  have hr : rb = rb' := by
    dsimp only [rb', simd']
    cases rb; rename_i simd; cases simd
    dsimp only at e_sp e_19 e_0 e_1 e_v0 ⊢
    rw [e_sp, e_19, e_0, e_1, e_v0]
  rw [hr]
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun payload40 hpl40 => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 144 (by sep_frame; exact Entails.rfl) fun tail144 htail144 => ?_
  sym_steps to 0x510
  rw [cst16_off120_le128]
  have hpack := pack_otr_err20 (block := m.Block) r hsret200 hpl40 htail144
  sep_rw [hpack]
  by_cases hpq0 : pqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    sym_branch hcbz
    dsimp only [OtrSavedStack]
    sym_steps
    sym_stack_free
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd
    sym_ret
    sym_pack_post [physAvail, slotsAvail]
  · simp only [hpq0, ↓reduceIte]
    sym_branch hcbz
    · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
    · refine reaches_forget_vec_data pqBuf pqCap pqBs hpqLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x518
      sym_bind_regs rPre
      have hsPre : SimdCsEq rb0 rPre := simdCsEq_v8_15 hsimd
      sym_call (dealloc_no_refund_in_runtime_ctx m pqBuf pqCap physAvail slotsAvail hpl hrt hm)
      have hsimd1 := simdCsEq_step hsPre ‹CalleeSavedPreserved _ _›
      dsimp only [OtrSavedStack]
      sym_steps
      sym_stack_free
      obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd1
      sym_ret
      sym_pack_post [physAvail, slotsAvail]

end LibsignalBinary.Proofs.Protocol.TripleRatchet4
