/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureA -- proof-setup: allow-public-import
import Init.Data.String
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Refinement.ExecBridgeSendCtOS
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Refinement.LemmasPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- shake: keep
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.PureCanon
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB -- proof-setup: allow-public-import

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr newRandoms_append_rnd runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

cref_open
open DY.Libsignal.Refinement (sha256CompressFunction x25519PublicKeySymbol aesCbcEncryptSymbol)
open DY.Libsignal.TripleRatchet
open CryptoVerification
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.TRREF.SpqrSemOf (saltToBytes spqrKeyBytes_saltToBytes)

section EvalSendWireBridge
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec senderChainToChainRec receiverChainToChainRec)

section FoldInstances
variable (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
instance : DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction concretizeLit (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction concretizeConcat (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSym interpretation) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeKdf interpretation) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeDhPk interpretation) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction concretizeTrunc (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSpqrInit S) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSpqrSendState S) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSpqrSendKey S) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSpqrSendMsg S) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeSpqrChainKey S) (concretizeAll interpretation S g) := inferInstance
instance : DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll interpretation S g) := inferInstance
end FoldInstances

abbrev gamma_litOf := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_litOf
abbrev gamma_concat_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_concat_tr
abbrev gamma_symEnc_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_symEnc_tr
abbrev gamma_kdfExtract_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_kdfExtract_tr
abbrev gamma_trunc8_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trunc8_tr
abbrev gamma_litByte_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_litByte_tr
abbrev gamma_whisperMessageKeys_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_whisperMessageKeys_tr
abbrev gamma_hkdfBlock1_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock1_tr
abbrev gamma_hkdfBlock2_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock2_tr
abbrev gamma_hkdfBlock3_tr := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hkdfBlock3_tr
abbrev gamma_hmac_pqSalt_eq_hkdfExtract := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_hmac_pqSalt_eq_hkdfExtract
abbrev gamma_trMsgKeys_append_eq_hkdfExpand := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trMsgKeys_append_eq_hkdfExpand
abbrev gamma_trMsgKeys_eq_generateKeys := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.gamma_trMsgKeys_eq_generateKeys
abbrev eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR := @Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR

theorem stateRel_sessionToRecordRec_extract_TR
    (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost) (st : TRState)
    (s : Session (List (BitVec 8))) (hrel : StateRel interpretation S g st (sessionToRecordRec s)) :
    let gam := gamma interpretation S g; let sk := clamp (gam st.dhs)
    s.state.sessionVersion = 4#32 ∧ s.state.previousCounter = st.pn.toBitVec ∧ s.state.pqRatchetState = gam st.spqr ∧
    s.state.localIdentity.serialize = serializedKey ((gam st.myIk).drop 1) ∧
    (∃ remote : IdentityKey, s.state.remoteIdentity = some remote ∧ remote.serialize = serializedKey ((gam st.peerIk).drop 1)) ∧
    (∃ sc : SenderChain, s.state.senderChain = some sc ∧
      sc.ratchetKey.publicKey.serialize = serializedKey ((interpretation x25519PublicKeySymbol [sk]).getD []) ∧
      sc.ratchetKey.privateKey.bytes.toList = sk ∧ sc.chainKey.index = st.ns.toBitVec ∧
      CryptoGames.HMAC.keyToBytes32 sc.chainKey.key = gam st.cks) := by
  dsimp only; have heq := hrel.2
  change eraseSkipped (eraseUnmodelled (sessionToSessionRec s)) = sessionOf interpretation (gamma interpretation S g) st at heq
  rw [eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR] at heq; unfold sessionOf at heq
  injection heq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨h1, h5, h13, h2, ?_, ?_⟩
  · cases hrem : s.state.remoteIdentity with
    | none => rw [hrem] at h3; simp [ecKey] at h3
    | some rem => rw [hrem] at h3; exact ⟨rem, rfl, h3⟩
  · cases hsc : s.state.senderChain with
    | none => rw [hsc] at h6; simp at h6
    | some sc =>
      rw [hsc] at h6; dsimp only [Option.map_some, senderChainToChainRec] at h6
      injection h6 with hchain_eq; injection hchain_eq with hpub hpriv hck _
      injection hck with hpair; injection hpair with hidx hkey; exact ⟨sc, rfl, hpub, hpriv, hidx, hkey⟩

abbrev spqrSemOf := compSemOf

end EvalSendWireBridge
end Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
