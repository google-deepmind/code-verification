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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `TripleRatchet::from_session_state` Pure Models & `AbiSpec` (`Protocol.TripleRatchet10a`, `P117`)

Defines pure models (`protoReceiverChainDecode?`, `ProtoReceiverChainsWf`, `trExtract`,
`trSessionAfter`), `LibsignalSession` soundness lemmas (`tr_session_after_eq`,
`trExtract_ofSession`, `trSessionAfter_ofSession`), canonical `trFromSessionStateSpec`
(`rfl`-identical to `Cli.ExtDepsProtocol3.trFromSessionStateSpec`), `.rodata` alias, `sret` error
packing, and `TrFromSavedStack` for `P117` (`TripleRatchet::from_session_state`, `0x268954`,
`hpl.sym_38`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet10a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec MachineRegs SepProp Entails emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (maxForwardJumps maxMessageKeys PublicKey IdentityKey
  MessageKeyGenerator SenderChain ReceiverChain RatchetState TripleRatchet
  InvalidSessionReason SignalProtocolError Mut)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.SessionModel (ChainsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag
  SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn RustVecU8Own
  ProtoMessageKeyData ProtoChainData VecProtoChainOwn ProtoSessionData SessionStructureOwn
  TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped
  protoSenderChainDecode protoSenderChainDecode_ofSenderChain
  protoRemoteIkDecode protoRemoteIkDecode_optSerialize
  bytesToKey32_keyToBytes32 publicKey_deserialize_serialize decodeIdentityKey_serialize
  cst16_off120_extract)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

/-! ## 1. Pure Receiver-Chain Decoders, `trExtract`, `trSessionAfter`, & Soundness -/

@[expose] def protoMessageKeyDecode? (mk : ProtoMessageKeyData) : Option MessageKeyGenerator :=
  if mk.cipherKey.isEmpty && mk.macKey.isEmpty && mk.iv.isEmpty then
    some ⟨mk.seed, mk.index⟩
  else none

@[simp] theorem protoMessageKeyDecode_ofGenerator (mkg : MessageKeyGenerator) :
    protoMessageKeyDecode? (.ofGenerator mkg) = some mkg := by
  rcases mkg with ⟨seed, ctr⟩
  rfl

private theorem mapM_protoMessageKeyDecode_ofGenerator :
    ∀ mks : List MessageKeyGenerator,
      (mks.map ProtoMessageKeyData.ofGenerator).mapM protoMessageKeyDecode? = some mks
  | [] => rfl
  | mkg :: rest => by
    simp only [List.map_cons, List.mapM_cons, protoMessageKeyDecode_ofGenerator,
      Option.bind_eq_bind, Option.bind, mapM_protoMessageKeyDecode_ofGenerator rest]
    rfl

private theorem mapM_protoMessageKeyDecode_length :
    ∀ (mks : List ProtoMessageKeyData) (out : List MessageKeyGenerator),
      mks.mapM protoMessageKeyDecode? = some out → out.length = mks.length
  | [], out, h => by simp [List.mapM_nil] at h; subst h; rfl
  | mk :: rest, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hd : protoMessageKeyDecode? mk with
    | none => simp [hd] at h
    | some k =>
      simp only [hd, Option.bind] at h
      cases htl : rest.mapM protoMessageKeyDecode? with
      | none => simp [htl] at h
      | some ks =>
        simp only [htl] at h; injection h with hout; subst hout
        simp [mapM_protoMessageKeyDecode_length rest ks htl]

private theorem mapM_protoMessageKeyDecode_seed :
    ∀ (mks : List ProtoMessageKeyData) (out : List MessageKeyGenerator),
      mks.mapM protoMessageKeyDecode? = some out →
      (∀ mk ∈ mks, mk.seed ≠ []) → ∀ k ∈ out, k.seed ≠ []
  | [], out, h, _ => by simp [List.mapM_nil] at h; subst h; intro _ hk; cases hk
  | mk :: rest, out, h, hne => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hd : protoMessageKeyDecode? mk with
    | none => simp [hd] at h
    | some k =>
      simp only [hd, Option.bind] at h
      cases htl : rest.mapM protoMessageKeyDecode? with
      | none => simp [htl] at h
      | some ks =>
        simp only [htl] at h; injection h with hout; subst hout
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · unfold protoMessageKeyDecode? at hd
          split at hd <;> [injection hd with hk; contradiction]
          subst hk; exact hne mk (.head _)
        · exact mapM_protoMessageKeyDecode_seed rest ks htl (fun m hm => hne m (.tail _ hm)) x hmem

@[expose] def protoReceiverChainDecode? (ch : ProtoChainData) : Option ReceiverChain :=
  match PublicKey.deserialize ch.senderRatchetKey with
  | .error _ => none
  | .ok pk =>
    if ch.senderRatchetKeyPrivate.isEmpty then
      match ch.messageKeys.mapM protoMessageKeyDecode? with
      | none => none
      | some mks =>
        match ch.chainKey with
        | none => some ⟨pk, none, mks⟩
        | some ckData =>
          if ckData.key.length == 32 then
            some ⟨pk, some ⟨bytesToKey32 ckData.key, ckData.index⟩, mks⟩
          else none
    else none

@[simp] theorem protoReceiverChainDecode_ofReceiverChain (rc : ReceiverChain) :
    protoReceiverChainDecode? (.ofReceiverChain rc) = some rc := by
  rcases rc with ⟨pk, optCk, mks⟩
  dsimp only [ProtoChainData.ofReceiverChain, protoReceiverChainDecode?]
  rw [publicKey_deserialize_serialize, mapM_protoMessageKeyDecode_ofGenerator]
  dsimp only [List.isEmpty]
  cases optCk with
  | none => rfl
  | some ck =>
    rcases ck with ⟨k, idx⟩
    simp [DefsLayout.ProtoChainKeyData.ofChainKey, bytesToKey32_keyToBytes32]

@[simp] theorem filterMap_protoReceiverChainDecode_ofReceiverChain :
    ∀ rcs : List ReceiverChain,
      (rcs.map ProtoChainData.ofReceiverChain).filterMap protoReceiverChainDecode? = rcs
  | [] => rfl
  | _ :: rest => by
    simp [filterMap_protoReceiverChainDecode_ofReceiverChain rest]

private theorem protoReceiverChainDecode_chainsOk {ch : ProtoChainData} {rc : ReceiverChain}
    (hch : ch.messageKeys.length ≤ maxMessageKeys ∧ ∀ mk ∈ ch.messageKeys, mk.seed ≠ [])
    (hdec : protoReceiverChainDecode? ch = some rc) :
    rc.messageKeys.length ≤ maxMessageKeys ∧ ∀ k ∈ rc.messageKeys, k.seed ≠ [] := by
  unfold protoReceiverChainDecode? at hdec
  split at hdec
  · contradiction
  · split at hdec
    · split at hdec
      · contradiction
      · rename_i _ _ mks hmap
        have hlen := mapM_protoMessageKeyDecode_length ch.messageKeys mks hmap
        have hseed := mapM_protoMessageKeyDecode_seed ch.messageKeys mks hmap hch.2
        split at hdec
        · injection hdec with hrc; subst hrc; exact ⟨hlen ▸ hch.1, hseed⟩
        · split at hdec
          · injection hdec with hrc; subst hrc; exact ⟨hlen ▸ hch.1, hseed⟩
          · contradiction
    · contradiction

/-- Well-formedness predicate for `sd.receiverChains` matching `RatchetStateOwn` (`DefsLayout.lean`
L761): satisfied unconditionally by `ProtoSessionData.ofSession s`, `protoSessionNew`,
`with_receiver_chain`, and `applyTrProto`. -/
@[expose] def ProtoReceiverChainsWf (chs : List ProtoChainData) : Prop :=
  ∃ rcs : List ReceiverChain, chs = rcs.map .ofReceiverChain

theorem map_ofReceiverChain_filterMap {chs : List ProtoChainData} (h : ProtoReceiverChainsWf chs) :
    (chs.filterMap protoReceiverChainDecode?).map .ofReceiverChain = chs := by
  rcases h with ⟨rcs, rfl⟩
  rw [filterMap_protoReceiverChainDecode_ofReceiverChain]

@[simp] theorem protoReceiverChainsWf_ofSession (s : Session (List (BitVec 8))) :
    ProtoReceiverChainsWf (ProtoSessionData.ofSession s).receiverChains :=
  ⟨s.state.receiverChains, rfl⟩

@[expose] def protoOptSenderChainDecode :
    Option ProtoChainData → Except SignalProtocolError (Option SenderChain)
  | none => .ok none
  | some ch =>
    match protoSenderChainDecode ch with
    | some sc => .ok (some sc)
    | none => .error (.invalidSessionStructure .missingSenderChain)

theorem protoOptSenderChainDecode_ofSenderChain {optSc : Option SenderChain}
    (hclamped : SenderChainClamped optSc) :
    protoOptSenderChainDecode (optSc.map .ofSenderChain) = .ok optSc := by
  cases optSc with
  | none => rfl
  | some sc =>
    dsimp only [Option.map, protoOptSenderChainDecode]
    rw [protoSenderChainDecode_ofSenderChain (hclamped sc rfl)]

@[expose] def trMaxForwardJumps (selfSession : Bool) : Nat :=
  if selfSession then 2 ^ 64 - 1 else maxForwardJumps

/-- Pure result of `TripleRatchet::from_session_state` (`P117`, `0x268954`). -/
@[expose] def trExtract (sd : ProtoSessionData) (selfSession : Bool) :
    Except SignalProtocolError (TripleRatchet (List (BitVec 8))) :=
  if sd.rootKey.length == 32 then
    match protoOptSenderChainDecode sd.senderChain with
    | .error e => .error e
    | .ok optSc =>
      match decodeIdentityKey sd.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sd.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          let rcs := sd.receiverChains.filterMap protoReceiverChainDecode?
          let rs : RatchetState :=
            ⟨bytesToKey32 sd.rootKey, optSc, rcs, sd.previousCounter,
              trMaxForwardJumps selfSession⟩
          .ok ⟨rs, sd.pqRatchetState, localIk, remoteIk⟩
  else
    .error (.invalidSessionStructure .missingSenderChain)

/-- Pure mutated `ProtoSessionData` left by `TripleRatchet::from_session_state` (`P117`).
Unconditionally clears `receiverChains := []` (`mem::take` at `+0x024..+0x048`), and additionally
clears `pqRatchetState := []` (`mem::take` at `+0x1e8..+0x204`) whenever `take_ratchet_state`
succeeds (`rootKey.length == 32` and `protoOptSenderChainDecode sd.senderChain` is `.ok`). -/
@[expose] def trSessionAfter (sd : ProtoSessionData) : ProtoSessionData :=
  if sd.rootKey.length == 32 then
    match protoOptSenderChainDecode sd.senderChain with
    | .error _ => { sd with receiverChains := [] }
    | .ok _ => { sd with receiverChains := [], pqRatchetState := [] }
  else
    { sd with receiverChains := [] }

theorem tr_session_after_eq (sd : ProtoSessionData) :
    trSessionAfter sd = { sd with receiverChains := [] } ∨
    trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
  unfold trSessionAfter
  split
  · cases protoOptSenderChainDecode sd.senderChain with
    | error _ => exact .inl rfl
    | ok _ => exact .inr rfl
  · exact .inl rfl

private theorem trFromSessionState_exec (ver : BitVec 32) (loc : IdentityKey)
    (rem : Option IdentityKey) (rk : CryptoGames.LibsignalSession.RootKey) (prev : BitVec 32)
    (sc : Option SenderChain) (rcs : List ReceiverChain)
    (ppk : Bool) (pqr : List (BitVec 8)) :
    Mut.exec TripleRatchet.fromSessionState
      { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
        previousCounter := prev, senderChain := sc, receiverChains := rcs,
        pendingPreKey := ppk, pqRatchetState := pqr } =
      (match rem with
       | some remote =>
         .ok ⟨⟨rk, sc, rcs, prev, maxForwardJumps⟩, pqr, loc, remote⟩
       | none => .error (.invalidSessionStructure .missingRemoteIdentity),
       { sessionVersion := ver, localIdentity := loc, remoteIdentity := rem, rootKey := rk,
         previousCounter := prev, senderChain := sc, receiverChains := [],
         pendingPreKey := ppk, pqRatchetState := [] }) := by
  unfold Mut.exec TripleRatchet.fromSessionState
    CryptoGames.LibsignalSession.SessionState.takeRatchetState
    CryptoGames.LibsignalSession.SessionState.takePqRatchetState
  cases rem <;> rfl

/-- Soundness of `trExtract` (`selfSession = false`) against `LibsignalSession.TripleRatchet.fromSessionState`. -/
theorem trExtract_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    trExtract (.ofSession s) false =
      (Mut.exec TripleRatchet.fromSessionState s.state).1 := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [trExtract, ProtoSessionData.ofSession, trMaxForwardJumps]
  rw [hst]
  have hrk_len : ((keyToBytes32 rk).length == 32) = true := by simp
  rw [hrk_len]
  dsimp only [↓reduceIte]
  rw [protoOptSenderChainDecode_ofSenderChain hcl, decodeIdentityKey_serialize,
      filterMap_protoReceiverChainDecode_ofReceiverChain, bytesToKey32_keyToBytes32,
      trFromSessionState_exec]
  cases rem with
  | none => rfl
  | some r =>
    have hr : protoRemoteIkDecode r.serialize = .ok (some r) :=
      protoRemoteIkDecode_optSerialize (some r)
    dsimp only [Option.map, Option.getD]
    rw [hr]
    rfl

/-- `trExtract` always produces a `RatchetState` with `maxForwardJumps < 2 ^ 64`. -/
theorem trExtract_maxForwardJumps (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (h : trExtract sd selfS = .ok tr) :
    tr.ratchet.maxForwardJumps < 2 ^ 64 := by
  unfold trExtract at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · contradiction
        · injection h with htr; subst htr; dsimp only [trMaxForwardJumps]; cases selfS <;> decide
  · contradiction

/-- `trExtract` preserves the `ChainsOk` receiver-chain invariant whenever `sd.receiverChains`
satisfies the matching message-key bounds. -/
theorem trExtract_chainsOk (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8)))
    (h : ∀ ch ∈ sd.receiverChains,
      ch.messageKeys.length ≤ maxMessageKeys ∧ ∀ mk ∈ ch.messageKeys, mk.seed ≠ [])
    (htr : trExtract sd selfS = .ok tr) :
    ChainsOk tr.ratchet := by
  unfold trExtract at htr
  split at htr
  · split at htr
    · contradiction
    · split at htr
      · contradiction
      · split at htr
        · contradiction
        · contradiction
        · injection htr with heq; subst heq
          intro rc hrc
          rw [List.mem_filterMap] at hrc
          rcases hrc with ⟨ch, hmem, hdec⟩
          exact protoReceiverChainDecode_chainsOk (h ch hmem) hdec
  · contradiction

/-- Soundness of `trSessionAfter` against `LibsignalSession.TripleRatchet.fromSessionState`. -/
theorem trSessionAfter_ofSession (s : Session (List (BitVec 8)))
    (hclamped : SenderChainClamped s.state.senderChain) :
    trSessionAfter (.ofSession s) =
      .ofSession { s with state := (Mut.exec TripleRatchet.fromSessionState s.state).2 } := by
  rcases hst : s.state with ⟨ver, loc, rem, rk, prev, sc, rcs, ppk, pqr⟩
  have hcl : SenderChainClamped sc := by rwa [hst] at hclamped
  dsimp only [trSessionAfter, ProtoSessionData.ofSession]
  rw [hst]
  have hrk_len : ((keyToBytes32 rk).length == 32) = true := by simp
  rw [hrk_len]
  dsimp only [↓reduceIte]
  rw [protoOptSenderChainDecode_ofSenderChain hcl, trFromSessionState_exec]
  rfl

/-! ## 2. Budgets & Canonical `AbiSpec` (`rfl`-Identical to `Cli.ExtDepsProtocol3`) -/

@[expose] def trFromPhysNeed : Nat := 0
@[expose] def trFromSlotsNeed : Nat := 0

@[expose] def trFromStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  496 + max 176 (96 + m.freeStackNeed)

/-- Canonical `AbiSpec` for `P117` (`TripleRatchet::from_session_state`, `0x268954`),
`rfl`-identical to `Cli.ExtDepsProtocol3.trFromSessionStateSpec`. -/
@[expose] def trFromSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (trExtract : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (trSessionAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = statePtr ∧
      (rb.x1.truncate 32 != 0#32) = selfSession ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 264 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 264 ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      TripleRatchetResultOwn block sretPtr .full (trExtract sd selfSession) ∗
      SessionStructureOwn block statePtr .full (trSessionAfter sd) ∗ heap pa sa

@[simp] theorem trFromSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (fExt : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (fAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) :
    (trFromSessionStateSpec heap block fExt fAfter sretPtr statePtr sd selfSession pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem trFromSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (fExt : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (fAfter : ProtoSessionData → ProtoSessionData)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) :
    (trFromSessionStateSpec heap block fExt fAfter sretPtr statePtr sd selfSession pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. `.rodata` Alias, `sret` Error Packing, & `TrFromSavedStack` -/

theorem cst16_off3a0_ptsTo {pl : LinkPlacement} (hpl : ProtocolPlacementCore pl) :
    RODataAtomLoaded cst16_off120Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes := by
  have heq : pl.atomAddr cst16_off3a0AtomId = pl.atomAddr cst16_off120Atom.id := hpl.ro_cst16_off3a0
  rw [heq]
  exact cst16_off120_extract pl

theorem pack_tr_err20 {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {payload40 tail208 : List (BitVec 8)}
    (r : InvalidSessionReason)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpl40 : payload40.length = 40) (htail208 : tail208.length = 208) :
    (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) ∗
      ptsTo (sretPtr + 0x10#64) .full payload40 ∗
      ptsTo (sretPtr + 0x38#64) .full tail208) ⊢
    TripleRatchetResultOwn block sretPtr .full (.error (.invalidSessionStructure r)) := by
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hmatch : SpeMatchesModel (.copy 20 payload40) (.invalidSessionStructure r) := by
    intro _ h; injection h with htag; omega
  have hcopy20 : isSpeCopyTag 20 = true := by decide
  rw [← ptsToU64_pair_eq sretPtr]
  dsimp only [TripleRatchetResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorValOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ tail208)
  rw [pure_eq_emp ⟨hsret264, htail208⟩, emp_sepConj]
  refine Entails.trans ?_
    (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ (sepExists_intro _ (.copy 20 payload40))))
  dsimp only
  rw [pure_eq_emp hmatch, emp_sepConj, pure_eq_emp ⟨hsret48, hcopy20, hpl40⟩, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat, BitVec.add_assoc]
  sep_frame

@[expose] def TrFromSavedStack (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 0x190#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 0x1a0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spFrame + 0x1b0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spFrame + 0x1c0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 0x1d0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 0x1e0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem pack_empty_vec_u8 (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (hdrPtr + 0x10#64) .full (leBytes64 0#64)) ⊢
    RustVecU8Own block hdrPtr .full [] := by
  rw [← ptsToU64_pair_eq hdrPtr]
  dsimp only [RustVecU8Own, ptsToU64, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte]
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ 0 ∧ 0 < 2 ^ 63 ∧
      (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
    ⟨hhdr24, by omega, by decide, by decide, by decide⟩
  rw [pure_eq_emp hp, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]
  sep_frame

theorem pack_empty_vec_chain (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
      ptsTo (hdrPtr + 0x10#64) .full (leBytes64 0#64)) ⊢
    VecProtoChainOwn block hdrPtr .full [] := by
  rw [← ptsToU64_pair_eq hdrPtr]
  dsimp only [VecProtoChainOwn, ptsToU64, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [↓reduceIte]
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ 0 ∧ 0 < 2 ^ 63 ∧ 104 * 0 < 2 ^ 63 ∧
      (8#64 : BitVec 64) ≠ 0#64 ∧ (8#64 : BitVec 64).toNat % 8 = 0 ∧
      (8#64 : BitVec 64).toNat + 104 * 0 ≤ 2 ^ 64 :=
    ⟨hhdr24, by omega, by decide, by decide, by decide, by decide, by decide⟩
  rw [pure_eq_emp hp, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]
  sep_frame

end LibsignalBinary.Proofs.Protocol.TripleRatchet10a
