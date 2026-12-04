/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord3
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild2
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionBuild4a
import LibsignalBinary.Proofs.Protocol.SessionBuild4c
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild6a
import LibsignalBinary.Proofs.Protocol.SessionBuild6
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Cli.Stores1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3f

/-!
# `SessionState`, `SessionRecord`, & `RawVec::grow_one` Links (`Cli.LinkExtProtocol3f1`)

Proves standalone `0`-`sorry` `SessionState`, `SessionRecord`, and bounded `RawVec::grow_one`
field contracts on `CliMainStartupCtx` with zero `Spqr` subsystem hypotheses, for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1

open Arm64.Process (ProcessOutcome pageAlignUp)
open Carbon (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp
  emp_sepConj ptsTo_nil ptsToU64 ptsToUninit pure_elim pure_intro
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc
  sepConj_elim_left sepConj_elim_right sepConj_mono_left
  sepExists_elim sepExists_intro sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PublicKey SignalProtocolError
)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_protocolExtRo libsignalCliStaticLoaded_to_protocolFull
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_fmtAndErr protocolFullLoadedCtx_to_session
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
  grow_one_message_key_fresh_sym_ok grow_one_message_key_grow_sym_ok
  grow_one_spe_fresh_sym_ok grow_one_spe_grow_sym_ok
  rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq abiCallOk_conseq_with_pre)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (archiveStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  session_record_promote_old_session_sym_ok session_record_promote_state_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateNewPhysNeed sessionStateNewSlotsNeed session_state_new_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild2 (session_state_local_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild4a (session_state_set_unack_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild4c (session_state_unack_items_ts_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (sessionStateWithReceiverChainStackNeed)
open LibsignalBinary.Proofs.Protocol.SessionBuild6 (session_state_with_receiver_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  clear_unack_pre_key_msg_sym_ok set_kyber_ciphertext_sym_ok
  set_session_state_raw_sym_ok set_unack_kyber_pre_key_id_sym_ok
)
open LibsignalBinary.Proofs.Cli.Stores1 (abiCallOk_of_pre_false)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey growOneProtoChainSym growOneProtoMessageKeySym growOneSpeSym
  sessionRecordPromoteOldSessionSym sessionRecordPromoteStateSym
  sessionRecordSetSessionStateSym sessionStateClearUnackSym
  sessionStateLocalIkSym sessionStateNewSym sessionStateRemoteIkSym
  sessionStateSetKyberCtSym sessionStateSetUnackKyberIdSym
  sessionStateSetUnackPreKeyMsgSym sessionStateUnackItemsSym
  sessionStateWithReceiverChainSym sessionStateWithSenderChainSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  clearUnackPreKeyMsgSpec sessionRecordPromoteOldSessionSpec
  sessionRecordPromoteStateSpec sessionStateLocalIkSpec sessionStateNewSpec
  sessionStateRemoteIkSpec sessionStateSetUnackPreKeyMsgSpec
  sessionStateUnackItemsSpec sessionStateWithReceiverChainSpec
  sessionStateWithSenderChainSpec setKyberCiphertextSpec
  setSessionStateRawSpec setUnackKyberPreKeyIdSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (rawVecGrowOneSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (rawVecGrowOnePhys rawVecGrowOneSlots)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliArchiveCurrBounded_implies cliProtocolOps)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cli_memmove_in_buf_ok staticLoaded_to_memmove_memcpy staticLoaded_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  mainCtx_to_mCtx mainCtx_to_maxLogOff mainCtx_to_static
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3f (
  cliMk_stacks cliProtocolSessionRecordCodecs_holds
)

theorem cli_session_state_new_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr oIk tIk rk bk pq : BitVec 64) (dqO dqT dqR dqB : Dfrac) (ver : BitVec 8)
    (ourIk theirIk : IdentityKey) (rkBs : List (BitVec 8)) (baseKey : PublicKey)
    (pqSt : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateNewSym) mainCtx
      (sessionStateNewSpec m.Heap m.Block sretPtr oIk tIk rk bk pq dqO dqT dqR dqB
        ver ourIk theirIk rkBs baseKey pqSt pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨hm1, _, _⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact session_state_new_sym_ok m sretPtr oIk tIk rk bk pq dqO dqT dqR dqB
    ver ourIk theirIk rkBs baseKey pqSt pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (by dsimp only [cliProtocolOps, sessionStateNewPhysNeed]; decide)
    (by dsimp only [cliProtocolOps, sessionStateNewSlotsNeed]; decide)
    (by dsimp only [cliProtocolOps]; rw [hm1]; decide)

theorem cli_session_state_with_send_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr selfPtr kpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac) (sd : ProtoSessionData)
    (kp : KeyPair) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) mainCtx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr kpPtr ckPtr dqKp dqCk
        sd kp ck pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  exact session_state_with_sender_chain_sym_ok m sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck
    pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
    (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_allocDrop hpfull)
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    (by dsimp only [cliProtocolOps, sessionStateWithSenderChainPhysNeed]; decide)
    (by dsimp only [cliProtocolOps, sessionStateWithSenderChainSlotsNeed]; decide)
    (by dsimp only [cliProtocolOps, sessionStateWithSenderChainStackNeed]; rw [hm1, hm3]; decide)

private theorem intro_two_exists {P : SepProp} {α β : Type} {Φ : α → β → SepProp}
    {a : α} {b : β} (h : P ⊢ Φ a b) : P ⊢ ∃ₛ x y, Φ x y :=
  h.trans ((sepExists_intro (fun y => Φ a y) b).trans (sepExists_intro (fun x => ∃ₛ y, Φ x y) a))

theorem cli_session_state_local_ik_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) mainCtx
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  refine abiCallOk_conseq
    (session_state_local_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
      hpl.full.protocolFull.core (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_allocDrop hpfull)
      mainCtx_to_maxLogOff (by dsimp only [cliProtocolOps]; decide)
      hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
  refine sepConj_mono_left _ ?_
  dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey]
  cases (PublicKey.deserialize sd.localIdentityPublic).map IdentityKey.mk with
  | ok _ => exact Entails.refl _
  | error _ => exact sepExists_mono fun _ => sepExists_mono fun _ => intro_two_exists (Entails.refl _)

theorem cli_session_state_remote_ik_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) mainCtx
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  refine abiCallOk_conseq
    (session_state_remote_ik_exact_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
      hpl.full.protocolFull.core (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_allocDrop hpfull)
      mainCtx_to_maxLogOff (by dsimp only [cliProtocolOps]; decide)
      hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => ?_)
  refine sepConj_mono_left _ ?_
  cases h_emp : sd.remoteIdentityPublic.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [decodeIdentityKey, LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey,
      Except.map]
    cases PublicKey.deserialize sd.remoteIdentityPublic with
    | ok _ => exact Entails.refl _
    | error _ =>
      exact sepExists_mono fun _ => sepExists_mono fun _ => intro_two_exists (Entails.refl _)
  · simp only [↓reduceIte]
    exact Entails.refl _

theorem cli_session_state_set_unack_kyber_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (id : BitVec 32) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateSetUnackKyberIdSym) mainCtx
      (setUnackKyberPreKeyIdSpec m.Block selfPtr sd p id) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact set_unack_kyber_pre_key_id_sym_ok m.Block selfPtr sd p id hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_session (libsignalCliStaticLoaded_to_protocolFull hstatic))

theorem cli_session_state_set_kyber_ct_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateSetKyberCtSym) mainCtx
      (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct pa sa m.freeStackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact set_kyber_ciphertext_sym_ok m selfPtr sd ct pa sa hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_session (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_session_state_clear_unack_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateClearUnackSym) mainCtx
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  exact clear_unack_pre_key_msg_sym_ok m selfPtr sd pa sa hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_session (libsignalCliStaticLoaded_to_protocolFull hstatic))
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_session_state_unack_items_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) mainCtx
      (sessionStateUnackItemsSpec m.Block cliProtocolOps.unackEval sretPtr selfPtr dq sd
        cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63
  · have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have hpro := libsignalCliStaticLoaded_to_protocolExtRo hstatic
    refine abiCallOk_conseq
      (session_state_unack_items_ts_sym_ok m.Block sretPtr selfPtr dq sd cliProtocolOps.callStack
        (fun p hp _ => hts p hp) hpl.full.protocolFull.core hrt
        (protocolFullLoadedCtx_to_core hpfull) (protocolFullLoadedCtx_to_session hpfull)
        (protocolFullLoadedCtx_to_fmtAndErr hpfull hpro) (staticLoaded_to_runtime hstatic)
        mainCtx_to_maxLogOff (by dsimp only [cliProtocolOps]; decide)
        hpl.full.protocolFull.ro320_nz hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _⟩ => pure_intro ⟨h1, h2, h3, h4⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans (pure_elim fun ⟨_, _, _, _, h⟩ => pure_intro (hts h))

theorem cli_session_record_set_state_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (recPtr srcPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) mainCtx
      (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  exact set_session_state_raw_sym_ok m recPtr srcPtr prev curr newSd pa sa hpl.full.protocolFull.core
    (protocolFullLoadedCtx_to_allocDrop hpfull) (protocolFullLoadedCtx_to_session hpfull)
    (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx

theorem cli_session_record_promote_state_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (recPtr srcPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) mainCtx
      (sessionRecordPromoteStateSpec m.Heap m.Block cliProtocolOps.promotePrev
        cliProtocolOps.archiveCurrBounded recPtr srcPtr prev curr newSd pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.archiveCurrBounded curr
  · rcases hg with ⟨hnz, hal, hacb⟩
    have ⟨hbnd, hp, hs⟩ := cliArchiveCurrBounded_implies hacb
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := session_record_promote_state_sym_ok m
      (cliProtocolSessionRecordCodecs_holds hpl hrt hwire hload)
      (cli_memmove_in_buf_ok hpl.full hstatic) recPtr srcPtr prev curr newSd pa sa
      cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hnz hal hbnd hp hs
      (by dsimp only [cliProtocolOps, archiveStackNeed]; rw [hm1, hm2, hm3]; decide)
      hpl.full.protocolFull.core (protocolFullLoadedCtx_to_allocDrop hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, _, _, _, h6, h7⟩ =>
      pure_intro ⟨h1, h2, h6, h7⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, h1, h2, h3, _, _⟩ => pure_intro (hg ⟨h1, h2, h3⟩))

theorem cli_session_record_promote_old_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (recPtr srcPtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (idx : Nat) (newSd : ProtoSessionData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) mainCtx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block cliProtocolOps.promoteOld
        cliProtocolOps.archiveCurrBounded recPtr srcPtr prev curr idx newSd pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hg : recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ cliProtocolOps.archiveCurrBounded curr
  · rcases hg with ⟨hnz, hal, hacb⟩
    have ⟨hbnd, hp, hs⟩ := cliArchiveCurrBounded_implies hacb
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := session_record_promote_old_session_sym_ok m
      (cliProtocolSessionRecordCodecs_holds hpl hrt hwire hload)
      (cli_memmove_in_buf_ok hpl.full hstatic) recPtr srcPtr prev curr idx newSd pa sa
      cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hnz hal hbnd hp hs
      (by dsimp only [cliProtocolOps, archiveStackNeed]; rw [hm1, hm2, hm3]; decide)
      hpl.full.protocolFull.core (protocolFullLoadedCtx_to_allocDrop hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
    refine abiCallOk_conseq hok (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.refl _)
    exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, _, _, _, h8, h9⟩ =>
      pure_intro ⟨h1, h2, h3, h4, h8, h9⟩)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, _, _, h1, h2, h3, _, _⟩ => pure_intro (hg ⟨h1, h2, h3⟩))

theorem cli_session_state_with_recv_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr selfPtr ekPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac) (sd : ProtoSessionData)
    (ek : PublicKey) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) mainCtx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr ekPtr ckPtr dqEk dqCk
        sd ek ck pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hlen5 : sd.receiverChains.length ≤ 5
  · have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨hm1, hm2, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := session_state_with_receiver_chain_sym_ok m sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck
      pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack hlen5
      hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (protocolFullLoadedCtx_to_allocDrop hpfull)
      (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx mainCtx_to_maxLogOff
      ((staticLoaded_to_memmove_memcpy hstatic).trans (sepConj_elim_left _ _))
      (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
      (by dsimp only [cliProtocolOps, sessionStateWithReceiverChainStackNeed]; rw [hm1, hm2, hm3]; decide)
      hpl.full.protocolFull.sym_memmove hpl.full.ndef_memcpy
      hpl.full.protocolFull.log_align hpl.full.protocolFull.log_bnd
    exact abiCallOk_conseq hok (Nat.le_refl _)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ => pure_intro ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩))
      (fun _ _ => Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, _, _, h5, _, _, _, _⟩ => pure_intro (hlen5 h5))

/-- Post-seam / ms-identity `SessionState::set_unacknowledged_pre_key_message` contract (`0` `sorry`). -/
theorem cli_session_state_set_unack_prekey_ms_eq_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (selfPtr bkPtr : BitVec 64) (dqBk : Dfrac) (sd : ProtoSessionData)
    (opkId : Option (BitVec 32)) (spkId : BitVec 32) (bk : PublicKey)
    (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa : Nat)
    (hts_eq : tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64 = tvSec) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) mainCtx
      (sessionStateSetUnackPreKeyMsgSpec m.Heap m.Block selfPtr bkPtr dqBk
        sd opkId spkId bk tvSec tvNsec pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  by_cases hb : tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000
  · rcases hb with ⟨hsec, hnsec⟩
    have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
      (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
    have ⟨hm1, _, hm3⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
    have hok := session_state_set_unack_sym_ok m selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec
      pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hsec hnsec hts_eq hpl.full.protocolFull.core hrt (protocolFullLoadedCtx_to_core hpfull)
      (protocolFullLoadedCtx_to_session hpfull) (staticLoaded_to_runtime hstatic) mainCtx_to_mCtx
      (by dsimp only [cliProtocolOps]; decide) (by dsimp only [cliProtocolOps]; decide)
      (by dsimp only [cliProtocolOps]; rw [hm1, hm3]; decide)
    exact abiCallOk_conseq hok (Nat.le_refl _)
      (fun _ => sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩ => pure_intro ⟨h1, h2, h3, h4, h5, h6, h9, h10⟩))
      (fun _ _ => by
        dsimp only [sessionStateSetUnackPreKeyMsgSpec,
          LibsignalBinary.Proofs.Protocol.SessionBuild4a.sessionStateSetUnackPreKeyMsgSpec]
        rw [hts_eq]; exact Entails.refl _)
  · exact abiCallOk_of_pre_false fun _ =>
      (sepConj_elim_left _ _).trans
        (pure_elim fun ⟨_, _, _, _, _, _, h7, h8, _, _⟩ => pure_intro (hb ⟨h7, h8⟩))

private theorem rawVecGrowOne_bounds_of_phys {elemSize cap : Nat} (helem4 : elemSize * 4 ≤ 416)
    (hphys : rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys) :
    elemSize * max 4 (2 * cap) ≤ MAX_MALLOC_REQ ∧
    rawVecGrowOneSlots elemSize cap ≤ cliProtocolOps.callSlots := by
  refine ⟨?_, ?_⟩
  · by_cases hc : cap = 0
    · subst hc; have h4 : max 4 (2 * 0) = 4 := by decide
      rw [h4]; dsimp only [MAX_MALLOC_REQ]; omega
    · simp only [rawVecGrowOnePhys, hc, ↓reduceIte, reallocPhysCost,
        mallocPhysCost, cliProtocolOps] at hphys
      split at hphys
      · dsimp only [MMAP_THRESHOLD, MAX_MALLOC_REQ] at *; omega
      · unfold pageAlignUp at hphys
        dsimp only [Arm64.Obj.pageSize, MAX_MALLOC_REQ] at *; omega
  · unfold rawVecGrowOneSlots reallocSlotsCost mallocSlotsCost
    dsimp only [cliProtocolOps]; split <;> split <;> omega

private theorem intro_exists4 {P : SepProp} {α β γ δ : Type} {Φ : α → β → γ → δ → SepProp}
    (a : α) (b : β) (c : γ) (d : δ) (h : P ⊢ Φ a b c d) : P ⊢ ∃ₛ w x y z, Φ w x y z :=
  h.trans ((sepExists_intro (fun z => Φ a b c z) d).trans
    ((sepExists_intro (fun y => ∃ₛ z, Φ a b y z) c).trans
      ((sepExists_intro (fun x => ∃ₛ y z, Φ a x y z) b).trans
        (sepExists_intro (fun w => ∃ₛ x y z, Φ w x y z) a))))

private theorem cli_rawVecGrowOne_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr sp0 tp : BitVec 64}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64} {sym : String} {elemSize : Nat}
    (hpl : CliStartupPlacement pl entryAddr) (helem1 : 1 ≤ elemSize) (helem4 : elemSize * 4 ≤ 416)
    (hfresh :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ selfPtr oldPtr pa sa,
        AbiCallOk onExit (pl.symAddr sym) mainCtx
          (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr elemSize pa sa m.mallocStackNeed))
    (hgrow :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ∀ selfPtr oldPtr oldCap bs pa sa,
        AbiCallOk onExit (pl.symAddr sym) mainCtx
          (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr elemSize oldCap bs
            pa sa (Nat.max 64 m.reallocStackNeed)))
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat)
    (hphys : rawVecGrowOnePhys elemSize cap ≤ cliProtocolOps.callPhys) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr sym) mainCtx
      (rawVecGrowOneSpec elemSize m.Heap m.Block hdrPtr oldBuf cap used pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have ⟨hmax, hslots⟩ := rawVecGrowOne_bounds_of_phys helem4 hphys
  have ⟨hm1, hm2, _⟩ := cliMk_stacks hpl (sp0 := sp0) i P (phdrAddr := phdrAddr) phnum γ
  by_cases hcap : cap = 0
  · subst hcap
    have hp0 : mallocPhysCost (elemSize * 4) ≤ cliProtocolOps.callPhys := by
      simpa [rawVecGrowOnePhys] using hphys
    have hs0 : mallocSlotsCost (elemSize * 4) ≤ cliProtocolOps.callSlots := by
      simpa [rawVecGrowOneSlots] using hslots
    have hm4 : elemSize * 4 ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
    refine abiCallOk_conseq_with_pre
      (φ := fun rb => rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ used = [] ∧
        cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa)
      (hfresh hdrPtr oldBuf pa sa)
      (by dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneSpec, cliProtocolOps]; rw [hm1]; decide)
      (fun _ => (sepConj_elim_left _ _).trans (pure_elim fun
        ⟨hx0, _, h16, _, hused, _, hpa, hsa⟩ =>
        pure_intro ⟨hx0, h16, List.eq_nil_of_length_eq_zero (by omega), hpa, hsa⟩))
      (fun _ ⟨hx0, h16, _, hpa, hsa⟩ => ?_)
      (fun _ _ ⟨_, _, hnil, _, _⟩ => ?_)
    · dsimp only [rawVecGrowOneSpec, rawVecGrowOneFreshSpec]; simp only [↓reduceIte, emp_sepConj]
      exact sepConj_mono_left _ (pure_elim fun _ =>
        pure_intro ⟨hx0, h16, hm4, Nat.le_trans hp0 hpa, Nat.le_trans hs0 hsa⟩)
    · subst hnil; dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneSpec]
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, hal16, _, hbnd⟩ => ?_
      refine intro_exists4 4 newPtr
        (pa - mallocPhysCost (elemSize * 4)) (sa - mallocSlotsCost (elemSize * 4)) ?_
      simp only [ptsTo_nil, emp_sepConj, List.length_nil, Nat.sub_zero]
      rw [BitVec.add_zero newPtr]
      exact pure_sepConj_intro_left
        ⟨by decide, by decide, by omega, hne, by omega, hbnd,
          Nat.sub_le_sub_left hp0 pa, Nat.sub_le_sub_left hs0 sa⟩ (Entails.refl _)
  · have hcap_eq : rawVecGrowOneCap cap = max 4 (2 * cap) := Nat.max_comm (2 * cap) 4
    have hpg : reallocPhysCost (elemSize * rawVecGrowOneCap cap) ≤ cliProtocolOps.callPhys := by
      rw [hcap_eq]; simpa [rawVecGrowOnePhys, hcap] using hphys
    have hsg : reallocSlotsCost (elemSize * rawVecGrowOneCap cap) ≤ cliProtocolOps.callSlots := by
      rw [hcap_eq]; simpa [rawVecGrowOneSlots, hcap] using hslots
    have hmg : elemSize * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ := by rw [hcap_eq]; exact hmax
    refine abiCallOk_conseq_with_pre
      (φ := fun rb => rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ used.length ≤ elemSize * cap ∧
        cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa ∧ oldBuf ≠ 0#64)
      (hgrow hdrPtr oldBuf cap used pa sa)
      (by dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneSpec, cliProtocolOps]; rw [hm2]; decide)
      (fun _ => ?_) (fun _ ⟨hx0, h16, hused, hpa, hsa, hold_ne⟩ => ?_) (fun _ _ _ => ?_)
    · dsimp only [rawVecGrowOneSpec]; simp only [hcap, ↓reduceIte]
      refine pure_sepConj_elim_left fun ⟨hx0, _, h16, _, hused, _, hpa, hsa⟩ => ?_
      have hblk : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full oldBuf ∗
          (Carbon.ptsTo oldBuf .full used ∗
            ptsToUninit (oldBuf + BitVec.ofNat 64 used.length) (elemSize * cap - used.length) ∗
            m.Block oldBuf (elemSize * cap)) ∗
          m.Heap pa sa) ⊢ m.Block oldBuf (elemSize * cap) :=
        (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
          ((sepConj_elim_left _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _))))
      refine hblk.trans ?_
      change MallocngBlock γ oldBuf (elemSize * cap) ⊢ _
      unfold MallocngBlock
      exact sepExists_elim fun _ => sepExists_elim fun _ =>
        (sepConj_elim_left _ _).trans (pure_elim fun hb =>
          pure_intro ⟨hx0, h16, hused, hpa, hsa, hb.1⟩)
    · dsimp only [rawVecGrowOneSpec, rawVecGrowOneGrowSpec]
      simp only [hcap, ↓reduceIte, sepConj_assoc]
      exact sepConj_mono_left _ (pure_elim fun _ =>
        pure_intro ⟨hx0, h16, Nat.pos_of_ne_zero hcap, hold_ne, hused, hmg,
          Nat.le_trans hpg hpa, Nat.le_trans hsg hsa⟩)
    · dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneSpec]
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, hal16, _, hbnd⟩ => ?_
      have hgt : cap < rawVecGrowOneCap cap := by rw [hcap_eq]; omega
      have hlt63_mul : elemSize * rawVecGrowOneCap cap < 2 ^ 63 := by
        dsimp only [MAX_MALLOC_REQ] at hmg; omega
      have hlt63_cap : rawVecGrowOneCap cap < 2 ^ 63 := by
        have hle := Nat.mul_le_mul_right (rawVecGrowOneCap cap) helem1; omega
      refine intro_exists4 (rawVecGrowOneCap cap) newPtr
        (pa - reallocPhysCost (elemSize * rawVecGrowOneCap cap) +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund (elemSize * cap))
        (sa - reallocSlotsCost (elemSize * rawVecGrowOneCap cap)) ?_
      exact pure_sepConj_intro_left
        ⟨hgt, hlt63_cap, hlt63_mul, hne, by omega, hbnd,
          Nat.le_trans (Nat.sub_le_sub_left hpg pa) (Nat.le_add_right _ _),
          Nat.sub_le_sub_left hsg sa⟩ (Entails.refl _)

/-- Post-seam `0-sorry` bounded `RawVec<ProtoChainData>::grow_one` (`104`-B elements). -/
theorem cli_grow_one_chain_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat)
    (hphys : rawVecGrowOnePhys 104 cap ≤ cliProtocolOps.callPhys) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr growOneProtoChainSym) mainCtx
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hadrop := protocolFullLoadedCtx_to_allocDrop (libsignalCliStaticLoaded_to_protocolFull hstatic)
  have hrt_ctx := staticLoaded_to_runtime hstatic
  exact cli_rawVecGrowOne_bounded_ok hpl (by decide) (by decide)
    (fun s o p0 s0 => grow_one_chain_fresh_sym_ok m s o p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    (fun s o oc b p0 s0 => grow_one_chain_grow_sym_ok m s o oc b p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    hdrPtr oldBuf cap used pa sa hphys

/-- Post-seam `0-sorry` bounded `RawVec<ProtoMessageKeyData>::grow_one` (`104`-B elements). -/
theorem cli_grow_one_mk_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat)
    (hphys : rawVecGrowOnePhys 104 cap ≤ cliProtocolOps.callPhys) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) mainCtx
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hadrop := protocolFullLoadedCtx_to_allocDrop (libsignalCliStaticLoaded_to_protocolFull hstatic)
  have hrt_ctx := staticLoaded_to_runtime hstatic
  exact cli_rawVecGrowOne_bounded_ok hpl (by decide) (by decide)
    (fun s o p0 s0 => grow_one_message_key_fresh_sym_ok m s o p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    (fun s o oc b p0 s0 => grow_one_message_key_grow_sym_ok m s o oc b p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    hdrPtr oldBuf cap used pa sa hphys

/-- Post-seam `0-sorry` bounded `RawVec<SignalProtocolError>::grow_one` (`48`-B elements). -/
theorem cli_grow_one_spe_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx] {i : Inputs} {P : Outcome → Prop}
    {phnum : Nat} {γ : GName} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat)
    (hphys : rawVecGrowOnePhys 48 cap ≤ cliProtocolOps.callPhys) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr growOneSpeSym) mainCtx
      (rawVecGrowOneSpec 48 m.Heap m.Block hdrPtr oldBuf cap used pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (m := m) (sp0 := sp0) (i := i) (entryAddr := entryAddr)
    (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hadrop := protocolFullLoadedCtx_to_allocDrop (libsignalCliStaticLoaded_to_protocolFull hstatic)
  have hrt_ctx := staticLoaded_to_runtime hstatic
  exact cli_rawVecGrowOne_bounded_ok hpl (by decide) (by decide)
    (fun s o p0 s0 => grow_one_spe_fresh_sym_ok m s o p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    (fun s o oc b p0 s0 => grow_one_spe_grow_sym_ok m s o oc b p0 s0
      hpl.full.protocolFull.core hadrop hrt_ctx mainCtx_to_mCtx)
    hdrPtr oldBuf cap used pa sa hphys

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3f1
