/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompClosed
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Preservation of Triple Ratchet Invariants Across Non-Ratchet Transitions

Defines `TrDHS.InertOnNonTR` for composed-trace predicates invariant under network, random, and
PQXDH entries, discharging all non-ratchet branches of `composed_reachable_induction`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (SessionInfo TREvent)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt)

end DY.Libsignal.Composed

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse DY.DiffieHellman DY.KdfExtract DY.Literal DY.Concat
open DY.Libsignal.TripleRatchet (SessionInfo createChain kdfCk chainKeyAt)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent BundleHandles BobKeyHandles AliceHandshakeOut
  BobHandshakeOut aliceHandshake bobHandshake guardTrace registerIdentity registerCorruptIdentity
  genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK
  compromiseOPK breakDH breakKEM invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent messageEncrypt messageEncryptAbort messageDecrypt
  messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompTrace

namespace TrDHS

/-- Trace predicate `Inv` is preserved by appending network, random, PQXDH, or composed-event
entries. -/
structure InertOnNonTR (Inv : ExecTrace → Prop) : Prop where
  append_net : ∀ tr m, Inv tr → Inv (tr.append (NetE m))
  append_rnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n))
  append_pqxEv : ∀ tr ev, Inv tr → Inv (tr.append (PQEvE ev))
  append_cEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev))
  append_pqxSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st))

namespace InertOnNonTR
open Symbolic.Proofs.DyWP
variable {Inv : ExecTrace → Prop} (hI : InertOnNonTR Inv)
include hI
theorem preserves_sendMessage (m : Bytes) : Preserves Inv (Network.sendMessage m) :=
  CompStepWP.preserves_sendMessage hI.append_net m
theorem preserves_genRand (n : Nat) : Preserves Inv (Random.genRand n) := CompStepWP.preserves_genRand hI.append_rnd n
theorem preserves_logPQX (ev : PQXDHEvent) : Preserves Inv (ProtocolEvent.logEvent ev) :=
  CompStepWP.preserves_logEvent_pq (hI.append_pqxEv · ev)
theorem preserves_storePQX (p : Participant) (st : PQXDHState) :
    Preserves Inv (PersistentLocalState.storeLocalState p st) :=
  CompStepWP.preserves_storeLocalState_pq (hI.append_pqxSt · p st)

omit hI in
theorem preserves_getKey (p : Participant) (stateIdx : Nat) (kind : DY.Libsignal.PQXDH.KeyKind) :
    Preserves Inv (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  CompStepWP.preserves_getKey p stateIdx kind
theorem preserves_registerIdentity (p : Participant) : Preserves Inv (registerIdentity p) :=
  CompStepWP.preserves_registerIdentity hI.append_net hI.append_rnd
    (fun tr p ik vk => hI.append_pqxEv tr (.IdentityRegistered p ik vk true))
    (fun tr p sk => hI.append_pqxSt tr p { kind := .identity, sk }) p
theorem preserves_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    Preserves Inv (registerCorruptIdentity p skIdx) :=
  CompStepWP.preserves_registerCorruptIdentity
    (fun tr p ik vk => hI.append_pqxEv tr (.IdentityRegistered p ik vk false))
    (fun tr p ik => hI.append_pqxEv tr (.CompromisedIK p ik)) p skIdx
theorem preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    Preserves Inv (genSignedPrekey b idStateIdx) :=
  CompStepWP.preserves_genSignedPrekey hI.append_net hI.append_rnd
    (fun tr b spk => hI.append_pqxEv tr (.SignedPrekeyPublished b spk))
    (fun tr b sk => hI.append_pqxSt tr b { kind := .signedPrekey, sk }) b idStateIdx
theorem preserves_genPQPrekey (b : Participant) (idStateIdx : Nat) : Preserves Inv (genPQPrekey b idStateIdx) :=
  CompStepWP.preserves_genPQPrekey hI.append_net hI.append_rnd
    (fun tr b pqpk => hI.append_pqxEv tr (.PQPrekeyPublished b pqpk))
    (fun tr b sk => hI.append_pqxSt tr b { kind := .pqPrekey, sk }) b idStateIdx
theorem preserves_genOneTimePrekey (b : Participant) : Preserves Inv (genOneTimePrekey b) :=
  CompStepWP.preserves_genOneTimePrekey hI.append_net hI.append_rnd
    (fun tr b opk => hI.append_pqxEv tr (.OneTimePrekeyPublished b opk))
    (fun tr b sk => hI.append_pqxSt tr b { kind := .oneTimePrekey, sk }) b
theorem preserves_compromiseIK (p : Participant) (stateIdx : Nat) : Preserves Inv (compromiseIK p stateIdx) :=
  CompStepWP.preserves_compromiseIK hI.append_net (fun tr p ik => hI.append_pqxEv tr (.CompromisedIK p ik)) p stateIdx
theorem preserves_compromiseSPK (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseSPK b stateIdx) :=
  CompStepWP.preserves_compromiseSPK hI.append_net (fun tr b spk => hI.append_pqxEv tr (.CompromisedSPK b spk)) b stateIdx
theorem preserves_compromisePQSPK (b : Participant) (stateIdx : Nat) : Preserves Inv (compromisePQSPK b stateIdx) :=
  CompStepWP.preserves_compromisePQSPK hI.append_net (fun tr b pqpk => hI.append_pqxEv tr (.CompromisedPQSPK b pqpk)) b stateIdx
theorem preserves_compromiseOPK (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseOPK b stateIdx) :=
  CompStepWP.preserves_compromiseOPK hI.append_net (fun tr b opk => hI.append_pqxEv tr (.CompromisedOPK b opk)) b stateIdx
theorem preserves_breakDH : Preserves Inv breakDH :=
  CompStepWP.preserves_breakDH (fun tr => hI.append_pqxEv tr .BrokenDH)
theorem preserves_breakKEM : Preserves Inv breakKEM :=
  CompStepWP.preserves_breakKEM (fun tr => hI.append_pqxEv tr .BrokenKEM)
theorem preserves_invertDH (pkIdx : Nat) : Preserves Inv (invertDH pkIdx) :=
  CompStepWP.preserves_invertDH hI.append_net pkIdx
theorem preserves_invertKEM (pkIdx : Nat) : Preserves Inv (invertKEM pkIdx) :=
  CompStepWP.preserves_invertKEM hI.append_net pkIdx
theorem preserves_messageEncryptAbort (me : Participant) (stH : Nat) : Preserves Inv (messageEncryptAbort me stH) :=
  CompStepWP.preserves_messageEncryptAbort hI.append_rnd me stH
theorem bind_aliceHandshake {α : Type} (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : ∀ o : AliceHandshakeOut,
      Inv ((f o).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) :=
  bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hInv (hI.append_rnd tr 32 hInv)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hf _

omit hI in
theorem bind_bobHandshake {α : Type} (b a : Participant) (kh : BobKeyHandles) (regIdxA ekIdx ctIdx : Nat)
    {f : BobHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ o : BobHandshakeOut, Inv ((f o).run tr).2.val) :
    Inv (((bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run tr).2.val) :=
  bind_bobHandshake_at b a kh regIdxA ekIdx ctIdx tr hInv fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hf _
theorem reachable_induction (hBase : Inv Trace.nil)
    (hAliceStart : ∀ a b idStateIdx regIdxB bh, Preserves Inv (aliceStart a b idStateIdx regIdxB bh))
    (hBobStart : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx, Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx))
    (hMsgEnc : ∀ me stH coinsLen pqIdx, Preserves Inv (messageEncrypt me stH coinsLen pqIdx))
    (hMsgDec : ∀ me stH msgH pqIdx spqrMsgIdx, Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx))
    (hMsgDecSkip : ∀ me stH msgH evH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx))
    (hExpKey : ∀ me stH k, Preserves Inv (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves Inv (exposeSpqr me stH)) (hExpSkip : ∀ evH, Preserves Inv (exposeSkipped evH))
    {tr : ExecTrace} (hReach : tr.Reachable DY.Libsignal.Composed.reachability) :
    Inv tr :=
  composed_reachable_induction hBase (fun msg t _ hInv => hI.append_net t msg hInv) hI.preserves_registerIdentity
    hI.preserves_registerCorruptIdentity
    hI.preserves_genSignedPrekey
    hI.preserves_genPQPrekey
    hI.preserves_genOneTimePrekey
    hAliceStart
    hBobStart
    hMsgEnc
    hI.preserves_messageEncryptAbort
    hMsgDec
    hMsgDecSkip
    hExpKey
    hExpSpqr
    hExpSkip
    hI.preserves_compromiseIK
    hI.preserves_compromiseSPK
    hI.preserves_compromisePQSPK
    hI.preserves_compromiseOPK
    hI.preserves_breakDH
    hI.preserves_breakKEM
    hI.preserves_invertDH
    hI.preserves_invertKEM
    hReach

end InertOnNonTR

end TrDHS

open TrDHS

end Symbolic.Swarm.COMPOSED.CompRatchet
