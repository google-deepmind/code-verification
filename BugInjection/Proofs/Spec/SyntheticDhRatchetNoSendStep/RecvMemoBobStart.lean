/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvDagDefs
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvCleanExplain
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Actions.Network
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman

/-!
# Receiver Collision Discharger for `DhRatchetNoSendStepCli` Call 2 (`RecvMemoBobStart.lean`)

1. Trace-free forms of `HonestSession` handshake/encrypt terms (`o1Pure`, `stA0Pure`, `key0Pure`,
   `pqMsgPure`, `encWirePure`, `encMacPure`, `encOutPure`).
2. Single-pass real-primitive DAG walk `dagWalk_real` over all 181 nodes in `RecvDagData`.
3. Discharges `pins_of_real_spqr`, `not_kyberMismatchOn_clean2_real`,
   `not_bobStartCollides_clean2_real`, `xClean_mem_real`, `explains_clean2_real`, and
   `not_nextEventCollides_ev2_real`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart

unseal DY.Bytes

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.PQXDH.Refinement
  (wirePrekeyTag kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg kdfCk trMsgKeys computeMac trHonestWireMsg parseTrSignalMsg spqrA2B)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   gamma gamma' spqrKeyBytes ofByteArray kyberEncapsBytes kyberDecapsBytes
   randTerm setupTrace setupPublic received rngEntry kyberCoinEntries aliceVis
   newRandoms encDraws nextBundleIds inputKind runWrapped stepView runTrace lastSent
   GhostAndSemMatchSetup BytesMatchEntry OutputsMatch RunMatches MatchesEventsAt Explains
   getMessageSentAt_attackerKnows preKeyRepresentationsOn honestSaltsOf
   MacTagForgeryOrCollision BobSessionStartCollidesOrImplicitRejectsOn)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides ReadCollisionCli RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
  (encPreSaltTr encSalt encWire encMac encOut encSt encNextTr)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (encParsedMsg parseTrSignalMsg_encOut faithfulInner_of_gamma_encOut_generic)
open Symbolic.Swarm.CREF
  (setupPublic_4 setupTrace_at?_14 setupTrace_at?_15 setupTrace_at?_20 setupTrace_at?_21)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m0_ok_false m0_next_false vis_m0_false visStep visEncStep)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (length_append_entry_eq getMessageSentAt_eq_at?)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tSSendM)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_preKeyStartCollidesOrRejects_of_clean not_nextEventCollides_accepted_prekey)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhAesPt0 CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain

/-! ## 0. Trace-Free Forms of `HonestSession` Handshake & Encrypt Terms -/

@[expose] public def o1Pure : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  let ek := randTerm 22 32
  let e := randTerm 23 32
  let ikBPk := DY.DiffieHellman.dhPk HonestSession.ikB
  let spkPk := DY.DiffieHellman.dhPk HonestSession.spkB
  let pqPk := DY.PQKem.kemPk HonestSession.pqskB
  { ikA := DY.DiffieHellman.dhPk HonestSession.ikA, ikB := ikBPk,
    spk := spkPk, pqpk := pqPk, opk := none, ek := DY.DiffieHellman.dhPk ek,
    ct := (DY.Libsignal.PQXDH.aliceAgreement HonestSession.ikA ek ikBPk spkPk pqPk none e).1,
    keys := (DY.Libsignal.PQXDH.aliceAgreement HonestSession.ikA ek ikBPk spkPk pqPk none e).2 }

public theorem o1_eq : HonestSession.o1 = o1Pure := by
  unfold HonestSession.o1 o1Pure
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd randTerm
  rw [HonestSession.t4_length]

public theorem keys1_eq : HonestSession.keys1 = o1Pure.keys := by
  unfold HonestSession.keys1; rw [o1_eq]

@[expose] public def stA0Pure : TRState :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt "bob" o1Pure HonestSession.dhsA

public theorem stA0_eq : HonestSession.stA0 = stA0Pure := by
  unfold HonestSession.stA0 stA0Pure; rw [o1_eq]

@[expose] public def key0Pure : DY.Bytes :=
  DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩)

public theorem key0_eq : HonestSession.key0 = key0Pure := by
  unfold HonestSession.key0 key0Pure; rw [stA0_eq]
  exact Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas.spqrSend_key_init
    o1Pure.keys.pqr spqrA2B HonestSession.coins0

private theorem encSalt_clean_eq (cl : Nat) :
    encSalt HonestSession.t5 HonestSession.stA0 cl 33 = key0Pure := by
  have hs : encSalt HonestSession.t5 HonestSession.stA0 cl (HonestSession.t5.length + 2) =
      (DY.Spqr.spqrSend HonestSession.stA0.spqr (randTerm (HonestSession.t5.length + 1) cl)).2.1 :=
    Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encSalt_self
      HonestSession.t5 HonestSession.stA0 cl
  rw [HonestSession.t5_length] at hs; rw [hs, stA0_eq]
  exact Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas.spqrSend_key_init
    o1Pure.keys.pqr spqrA2B (randTerm 32 cl)

@[expose] public def pqMsgPure (cl : Nat) : DY.Bytes :=
  (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 cl)).2.2

@[expose] public def encWirePure (cl : Nat) : DY.Bytes :=
  let keys := trMsgKeys key0Pure (kdfCk stA0Pure.cks).2
  trHonestWireMsg (DY.DiffieHellman.dhPk stA0Pure.dhs) 0 0
    (DY.SymEnc.symEnc keys.cipherKey keys.iv HonestSession.m0) (pqMsgPure cl)

@[expose] public def encMacPure (cl : Nat) : DY.Bytes :=
  let keys := trMsgKeys key0Pure (kdfCk stA0Pure.cks).2
  computeMac keys.macKey stA0Pure.myIk stA0Pure.peerIk (encWirePure cl)

@[expose] public def encOutPure (cl : Nat) : DY.Bytes :=
  DY.Concat.concat (encWirePure cl) (encMacPure cl)

public theorem encWire_clean_eq (cl : Nat) :
    encWire HonestSession.t5 HonestSession.stA0 cl 33 = encWirePure cl := by
  unfold encWire encWirePure pqMsgPure HonestSession.m0 Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd
  rw [encSalt_clean_eq, HonestSession.t5_length, stA0_eq]; rfl

public theorem encMac_clean_eq (cl : Nat) :
    encMac HonestSession.t5 HonestSession.stA0 cl 33 = encMacPure cl := by
  unfold encMac encMacPure; rw [encSalt_clean_eq, encWire_clean_eq, stA0_eq]

public theorem encOut_clean_eq (cl : Nat) :
    encOut HonestSession.t5 HonestSession.stA0 cl 33 = encOutPure cl := by
  unfold encOut encOutPure; rw [encWire_clean_eq, encMac_clean_eq]

public abbrev pts0 : List DY.Bytes := [HonestSession.m0]

/-! ## 1. Single-Pass Real-Primitive DAG Walk Over `RecvDagData` -/

private theorem ofByteArray_zero32_pub :
    ofByteArray { data := Array.replicate 32 0 } = bytesOf zero32Id := by decide +kernel

private theorem ofByteArray_ff32_pub :
    ofByteArray { data := Array.replicate 32 255 } = bytesOf ff32Id := by decide +kernel

private theorem normalizeX25519Key_dhPk (a : DY.Bytes) :
    DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk a) = DY.DiffieHellman.dhPk a := by
  dsimp only [DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

private theorem agree_dhPk (a b : DY.Bytes) :
    DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b := by
  unfold DY.Libsignal.PQXDH.agree; rw [normalizeX25519Key_dhPk]

private structure DagWalk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) : Prop where
  b00 : TermAtFor true interp S (gClean 64) pts0 spqrA2B b00Id
  ikA : TermAtFor true interp S (gClean 64) pts0 HonestSession.ikA ikAId
  ikB : TermAtFor true interp S (gClean 64) pts0 HonestSession.ikB ikBId
  spkB : TermAtFor true interp S (gClean 64) pts0 HonestSession.spkB spkBId
  pqskB : TermAtFor true interp S (gClean 64) pts0 HonestSession.pqskB pqskBId
  pk2 : TermAtFor true interp S (gClean 64) pts0 (DY.DiffieHellman.dhPk HonestSession.spkB) pk2Id
  ik0s : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA)) ik0sId
  ik1s : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)) ik1sId
  r22 : TermAtFor true interp S (gClean 64) pts0 (randTerm 22 32) r22Id
  r23 : TermAtFor true interp S (gClean 64) pts0 (randTerm 23 32) r23Id
  dhsA : TermAtFor true interp S (gClean 64) pts0 HonestSession.dhsA dhsAId
  ek : TermAtFor true interp S (gClean 64) pts0 o1Pure.ek ekId
  ctKem : TermAtFor true interp S (gClean 64) pts0 o1Pure.ct ctKemId
  keys_rk : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.rk rkInitId
  keys_ck : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.ck ckInitId
  keys_pqr : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.pqr pqrInitId
  sid : TermAtFor true interp S (gClean 64) pts0 stA0Pure.sid sidId
  stA0_rk : TermAtFor true interp S (gClean 64) pts0 stA0Pure.rk stA0RkId
  stA0_cks : TermAtFor true interp S (gClean 64) pts0 stA0Pure.cks stA0CksId
  nck0 : TermAtFor true interp S (gClean 64) pts0 (kdfCk stA0Pure.cks).1 nck0Id
  coins64 : TermAtFor true interp S (gClean 64) pts0 (randTerm 32 64) (91 + 64)
  ckey0 : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey ckey0Id
  mkey0 : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey mkey0Id
  iv0 : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv iv0Id
  mac0 : TermAtFor true interp S (gClean 64) pts0 (encMacPure 64) mac0Id
  out0 : TermAtFor true interp S (gClean 64) pts0 (encOutPure 64) wmac0Id
  zckey : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey zCkeyId
  zmkey : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey zMkeyId
  ziv : TermAtFor true interp S (gClean 64) pts0 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv zIvId
  zmac : TermAtFor true interp S (gClean 64) pts0
    (computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA))
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB))
      (encWirePure 64)) zMacId

private theorem dagWalk_real {interp : ExternInterpretation} (hI : InterpMode true interp)
    {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    DagWalk interp S := by
  have tb00 : TermAtFor true interp S (gClean 64) pts0 spqrA2B b00Id := termAtFor_litByteArray (bs := [0#8]) rfl
  have tb01 : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.TripleRatchet.litByte 1) b01Id := termAtFor_litByteArray (bs := [1#8]) rfl
  have tb02 : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.TripleRatchet.litByte 2) b02Id := termAtFor_litByteArray (bs := [2#8]) rfl
  have tb03 : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.TripleRatchet.litByte 3) b03Id := termAtFor_litByteArray (bs := [3#8]) rfl
  have tb05 : TermAtFor true interp S (gClean 64) pts0 (DY.Literal.literalToBytes ⟨#[5]⟩) b05Id := termAtFor_litByteArray (bs := [5#8]) rfl
  have tu32_1 : TermAtFor true interp S (gClean 64) pts0 (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩) u32_1Id :=
    termAtFor_litByteArray (bs := [1#8, 0#8, 0#8, 0#8]) rfl
  have tff32 : TermAtFor true interp S (gClean 64) pts0 DY.Libsignal.PQXDH.discontinuity ff32Id := termAtFor_litByteArray ofByteArray_ff32_pub
  have tzSalt : TermAtFor true interp S (gClean 64) pts0 DY.Libsignal.TripleRatchet.zeroSalt zero32Id := termAtFor_litByteArray ofByteArray_zero32_pub
  have tzKey : TermAtFor true interp S (gClean 64) pts0 DY.Spqr.zeroKey zero32Id := termAtFor_litByteArray ofByteArray_zero32_pub
  have twrLbl : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") wrLblId :=
    termAtFor_litByteArray ofByteArray_whisperRatchet
  have twmkLbl : TermAtFor true interp S (gClean 64) pts0 (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") wmkLblId :=
    termAtFor_litByteArray ofByteArray_whisperMsgKeys
  have tpqLbl : TermAtFor true interp S (gClean 64) pts0 DY.Libsignal.PQXDH.pqxdhLabel pqxdhLblId :=
    termAtFor_litByteArray ofByteArray_pqxdhLabel
  have twmk1 := termAtFor_concat (id := wmkInfo1Id) (by decide) (by decide) twmkLbl tb01
  have twmk2 := termAtFor_concat (id := wmkInfo2Id) (by decide) (by decide) twmkLbl tb02
  have twmk3 := termAtFor_concat (id := wmkInfo3Id) (by decide) (by decide) twmkLbl tb03
  have twr1 := termAtFor_concat (id := wrInfo1Id) (by decide) (by decide) twrLbl tb01
  have twr2 := termAtFor_concat (id := wrInfo2Id) (by decide) (by decide) twrLbl tb02
  have tpqi1 := termAtFor_concat (id := pqxdhInfo1Id) (by decide) (by decide) tpqLbl tb01
  have tpqi2 := termAtFor_concat (id := pqxdhInfo2Id) (by decide) (by decide) tpqLbl tb02
  have tpqi3 := termAtFor_concat (id := pqxdhInfo3Id) (by decide) (by decide) tpqLbl tb03
  have tikA : TermAtFor true interp S (gClean 64) pts0 HonestSession.ikA ikAId :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := ikAId) (by decide)).symm
  have tikB : TermAtFor true interp S (gClean 64) pts0 HonestSession.ikB ikBId :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := ikBId) (by decide)).symm
  have tspkB : TermAtFor true interp S (gClean 64) pts0 HonestSession.spkB spkBId :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := spkBId) (by decide)).symm
  have tpqskB : TermAtFor true interp S (gClean 64) pts0 HonestSession.pqskB pqskBId :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := pqskBId) (by decide)).symm
  have tpk0 := termAtFor_dhPk (id := pk0Id) hI (by decide) (by decide) tikA
  have tpk1 := termAtFor_dhPk (id := pk1Id) hI (by decide) (by decide) tikB
  have tpk2 := termAtFor_dhPk (id := pk2Id) hI (by decide) (by decide) tspkB
  have tik0s : TermAtFor true interp S (gClean 64) pts0
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA)) ik0sId :=
    termAtFor_concat (by decide) (by decide) tb05 tpk0
  have tik1s : TermAtFor true interp S (gClean 64) pts0
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)) ik1sId :=
    termAtFor_concat (by decide) (by decide) tb05 tpk1
  have tr22 : TermAtFor true interp S (gClean 64) pts0 (randTerm 22 32) r22Id :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := r22Id) (by decide)).symm
  have tr23 : TermAtFor true interp S (gClean 64) pts0 (randTerm 23 32) r23Id :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := r23Id) (by decide)).symm
  have tdhsA : TermAtFor true interp S (gClean 64) pts0 HonestSession.dhsA dhsAId :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := dhsAId) (by decide)).symm
  have tek : TermAtFor true interp S (gClean 64) pts0 o1Pure.ek ekId := termAtFor_dhPk hI (by decide) (by decide) tr22
  have tpk4 := termAtFor_dhPk (id := pk4Id) hI (by decide) (by decide) tdhsA
  have tpqpk : TermAtFor true interp S (gClean 64) pts0 (DY.PQKem.kemPk HonestSession.pqskB) pqpkId := by
    obtain ⟨hsh, hsm⟩ := opaqueFor_kemPk tpqskB.2.2.2
    have hgam : gamma interp S (gClean 64) (DY.PQKem.kemPk HonestSession.pqskB) = bOfFor true pqpkId := by
      unfold gamma DY.PQKem.kemPk
      show ((({ sk := HonestSession.pqskB } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))).bytes = _
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk, DY.Libsignal.Composed.Refinement.opaqueNode]
      change S.kemPk (gamma' interp S (gClean 64) HonestSession.pqskB).bytes = _
      rw [tpqskB.2.1, bOfFor_eq_bytesOf true (by decide), hpqpk, ← bOfFor_eq_bytesOf true (by decide)]
    exact termAtFor_of_opaque_pinned (bs := bytesOf pqpkId) (by decide +kernel) (by decide) hsh hgam hsm
  have tctKem : TermAtFor true interp S (gClean 64) pts0 o1Pure.ct ctKemId :=
    termAtFor_kemEncap hI (by decide) (by decide) tpqpk tr23
  have tssKem := termAtFor_kemSS (id := ssKemId) hI (by decide) (by decide) tpqpk tr23
  have tdh02 := termAtFor_congr (agree_dhPk _ _)
    (termAtFor_dh_dhPk (id := dh02Id) hI (by decide) (by decide) (fun _ => by decide +kernel)
      shapeOf_rand shapeOf_rand tspkB tpk2 tikA tpk0)
  have tdh13 := termAtFor_congr ((agree_dhPk _ _).trans (DY.DiffieHellman.dh_commutes _ _))
    (termAtFor_dh_dhPk (id := dh13Id) hI (by decide) (by decide) (fun _ => by decide +kernel)
      shapeOf_rand shapeOf_rand tr22 tek tikB tpk1)
  have tdh23 := termAtFor_congr ((agree_dhPk _ _).trans (DY.DiffieHellman.dh_commutes _ _))
    (termAtFor_dh_dhPk (id := dh23Id) hI (by decide) (by decide) (fun _ => by decide +kernel)
      shapeOf_rand shapeOf_rand tr22 tek tspkB tpk2)
  have tprkPq := termAtFor_kdf (id := prkPqId) hI (by decide) (by decide) tzSalt
    (termAtFor_concat (id := ikmId) (by decide) (by decide) tff32
      (termAtFor_concat (id := c1Id) (by decide) (by decide) tdh02
        (termAtFor_concat (id := c2Id) (by decide) (by decide) tdh13
          (termAtFor_concat (id := c3Id) (by decide) (by decide) tdh23 tssKem))))
  have trk0 : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.rk rkInitId :=
    termAtFor_kdf hI (by decide) (by decide) tprkPq tpqi1
  have tck0 : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.ck ckInitId :=
    termAtFor_kdf hI (by decide) (by decide) tprkPq (termAtFor_concat (id := pqi2CId) (by decide) (by decide) trk0 tpqi2)
  have tpqr0 : TermAtFor true interp S (gClean 64) pts0 o1Pure.keys.pqr pqrInitId :=
    termAtFor_kdf hI (by decide) (by decide) tprkPq (termAtFor_concat (id := pqi3CId) (by decide) (by decide) tck0 tpqi3)
  have tsid : TermAtFor true interp S (gClean 64) pts0 stA0Pure.sid sidId :=
    termAtFor_concat (by decide) (by decide) tpk4 trk0
  have tdh24 := termAtFor_congr (DY.DiffieHellman.dh_commutes _ _)
    (termAtFor_dh_dhPk (id := dh24Id) hI (by decide) (by decide) (fun _ => by decide +kernel)
      shapeOf_rand shapeOf_rand tdhsA tpk4 tspkB tpk2)
  have tprkA := termAtFor_kdf (id := prkAId) hI (by decide) (by decide) trk0 tdh24
  have tstA0_rk : TermAtFor true interp S (gClean 64) pts0 stA0Pure.rk stA0RkId := by
    unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree
    dsimp only [o1Pure]; rw [normalizeX25519Key_dhPk]
    exact termAtFor_kdf hI (by decide) (by decide) tprkA twr1
  have tstA0_cks : TermAtFor true interp S (gClean 64) pts0 stA0Pure.cks stA0CksId := by
    have hrk := tstA0_rk
    unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree at hrk ⊢
    dsimp only [o1Pure] at hrk ⊢; rw [normalizeX25519Key_dhPk] at hrk ⊢
    exact termAtFor_kdf hI (by decide) (by decide) tprkA (termAtFor_concat (id := wri2CId) (by decide) (by decide) hrk twr2)
  have tseed0 := termAtFor_kdf (id := seed0Id) hI (by decide) (by decide) tstA0_cks tb01
  have tnck0 := termAtFor_kdf (id := nck0Id) hI (by decide) (by decide) tstA0_cks tb02
  have tcoins64 : TermAtFor true interp S (gClean 64) pts0 (randTerm 32 64) (91 + 64) :=
    termAtFor_rand (by decide) (by decide)
      (by rw [bOfFor_eq_bytesOf true (by decide)]; unfold gClean; simp; decide +kernel)
  have tkey0 : TermAtFor true interp S (gClean 64) pts0 key0Pure pqKey0Id := by
    obtain ⟨hsh, hsm, _⟩ := opaqueFor_spqrChainKey tpqr0.2.2.2 tb00.2.2.2 tu32_1.2.2.2
    have hgam : gamma interp S (gClean 64) key0Pure = bOfFor true pqKey0Id := by
      unfold gamma key0Pure DY.Spqr.spqrChainKey
      show ((({ authKey := o1Pure.keys.pqr, params := spqrA2B, idx := DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩ } :
          DY.Spqr.ChainKey.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))).bytes = _
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey,
        DY.Libsignal.Composed.Refinement.spqrKeyNode, DY.Libsignal.Composed.Refinement.opaqueNode]
      change spqrKeyBytes (S.chainKey (gamma' interp S (gClean 64) o1Pure.keys.pqr).bytes
        (gamma' interp S (gClean 64) spqrA2B).bytes
        (gamma' interp S (gClean 64) (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩)).bytes) = _
      rw [tpqr0.2.1, tb00.2.1, tu32_1.2.1,
          bOfFor_eq_bytesOf true (by decide), bOfFor_eq_bytesOf true (by decide),
          bOfFor_eq_bytesOf true (by decide), bOfFor_eq_bytesOf true (by decide),
          show bytesOf b00Id = [0#8] by decide +kernel,
          show bytesOf u32_1Id = [1#8, 0#8, 0#8, 0#8] by decide +kernel, hck]
    exact termAtFor_of_opaque_pinned (bs := bytesOf pqKey0Id) (by decide +kernel) (by decide) hsh hgam hsm
  have tpqMsg0 : TermAtFor true interp S (gClean 64) pts0 (pqMsgPure 64) pqMsg0Id := by
    obtain ⟨hsh, hsm⟩ := opaqueFor_spqrSendMsg (safeMemoFor_spqrInit tpqr0.2.2.2 tb00.2.2.2) tcoins64.2.2.2
    have hgam : gamma interp S (gClean 64) (pqMsgPure 64) = bOfFor true pqMsg0Id := by
      unfold pqMsgPure stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt; dsimp only
      rw [show (DY.Spqr.spqrSend (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) (randTerm 32 64)).2.2 =
          tSSendM (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) (randTerm 32 64) from rfl]
      unfold gamma gamma' tSSendM
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg,
        DY.Libsignal.Composed.Refinement.opaqueNode, DY.Spqr.spqrInit]
      rw [show (((({ authKey := o1Pure.keys.pqr, params := spqrA2B } : DY.Spqr.InitState.SubF DY.Bytes).pack).rec
          (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))).bytes) =
          S.init (bytesOf pqrInitId) (bytesOf b00Id) from by
        rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S)
          (DY.Libsignal.Composed.Refinement.concretizeAll interp S (gClean 64))]
        dsimp only [DY.Libsignal.Composed.Refinement.concretizeSpqrInit, DY.Libsignal.Composed.Refinement.opaqueNode]
        change S.init (gamma' interp S (gClean 64) o1Pure.keys.pqr).bytes (gamma' interp S (gClean 64) spqrA2B).bytes = _
        rw [tpqr0.2.1, tb00.2.1, bOfFor_eq_bytesOf true (by decide), bOfFor_eq_bytesOf true (by decide)]]
      change S.sendMsg (S.init (bytesOf pqrInitId) (bytesOf b00Id))
        (gamma' interp S (gClean 64) (randTerm 32 64)).bytes = _
      have hc64 : (gamma' interp S (gClean 64) (randTerm 32 64)).bytes = dhEv1CoinsFast.take 64 :=
        tcoins64.2.1.trans ((bOfFor_eq_bytesOf true (by decide)).trans (by decide +kernel))
      rw [show bytesOf b00Id = [0#8] by decide +kernel, hc64, bOfFor_eq_bytesOf true (by decide), hpqm]
    exact termAtFor_of_opaque_pinned (bs := bytesOf pqMsg0Id) (by decide +kernel) (by decide) hsh hgam hsm
  have tprk0 := termAtFor_kdf (id := prk0Id) hI (by decide) (by decide) tkey0 tseed0
  have tckey0 := termAtFor_kdf (id := ckey0Id) hI (by decide) (by decide) tprk0 twmk1
  have tmkey0 := termAtFor_kdf (id := mkey0Id) hI (by decide) (by decide) tprk0
    (termAtFor_concat (id := wmki2_0Id) (by decide) (by decide) tckey0 twmk2)
  have tiv0 := termAtFor_kdf (id := iv0Id) hI (by decide) (by decide) tprk0
    (termAtFor_concat (id := wmki3_0Id) (by decide) (by decide) tmkey0 twmk3)
  have tct0 := termAtFor_symEncPt (id := ct0Id) (ts := 31) hI (by decide +kernel) (by decide)
    tckey0 tiv0 List.mem_cons_self rfl
  have twire0 := termAtFor_trWire (id := wire0Id) (ver := 4) (cnt := 0) (prev := 0) (addr := pqAddrBytes)
    (by decide +kernel) (by decide) tpk4 tct0 tpqMsg0 pqAddrBytes_eq_serialize
  have tmi0 := termAtFor_concat (id := mi0Id) (by decide) (by decide) tik0s
    (termAtFor_concat (id := miR0Id) (by decide) (by decide) tik1s twire0)
  have tmac0 := termAtFor_trunc8 (id := mac0Id) (by decide) (by decide)
    (termAtFor_kdf (id := fmac0Id) hI (by decide) (by decide) tmkey0 tmi0)
  have tout0 := termAtFor_concat (id := wmac0Id) (by decide) (by decide) twire0 tmac0
  have tzprk := termAtFor_kdf (id := zPrkId) hI (by decide) (by decide) tzKey tseed0
  have tzckey := termAtFor_kdf (id := zCkeyId) hI (by decide) (by decide) tzprk twmk1
  have tzmkey := termAtFor_kdf (id := zMkeyId) hI (by decide) (by decide) tzprk
    (termAtFor_concat (id := zWmki2Id) (by decide) (by decide) tzckey twmk2)
  have tziv := termAtFor_kdf (id := zIvId) hI (by decide) (by decide) tzprk
    (termAtFor_concat (id := zWmki3Id) (by decide) (by decide) tzmkey twmk3)
  have tzmac := termAtFor_trunc8 (id := zMacId) (by decide) (by decide)
    (termAtFor_kdf (id := zFmacId) hI (by decide) (by decide) tzmkey tmi0)
  exact ⟨tb00, tikA, tikB, tspkB, tpqskB, tpk2, tik0s, tik1s, tr22, tr23, tdhsA, tek, tctKem,
    trk0, tck0, tpqr0, tsid, tstA0_rk, tstA0_cks, tnck0, tcoins64, tckey0, tmkey0, tiv0,
    tmac0, tout0, tzckey, tzmkey, tziv, tzmac⟩

/-! ## 2. Real SPQR Pinning -/

private def spqrInitSt0 : HwBytes :=
  Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast (bytesOf pqrInitId) [0#8]

private def spqrCoins0 : HwBytes := dhEv1CoinsFast.take 64

private theorem spqrSendFuelOk_initSt0 :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFuelOk 16 spqrInitSt0 spqrCoins0 = true := by
  decide +kernel

private theorem spqrSendMsgFast_initSt0 :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendMsgFast 16 spqrInitSt0 spqrCoins0 = bytesOf pqMsg0Id := by
  decide +kernel

private theorem spqrChainKeyFast_pqrInit :
    spqrKeyBytes (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast
      (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id := by
  decide +kernel

public theorem pins_of_real_spqr {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hfit : CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hSpqr : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.RealSpqrSemantics S)
    (hcompat : GhostAndSemMatchSetup iw.1 r S g) :
    S.kemPk (bytesOf pqskBId) = bytesOf pqpkId ∧
    spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id ∧
    S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id := by
  have hgc := gClean_compat_real 64 hfit hcompat
  obtain ⟨⟨⟨hwf, _, _, _, _, _, _, _, _, _, ho6, _, _, _, _, _⟩, _, _⟩, _, _⟩ := hfit
  have hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId := by
    have h6 : gamma iw.1 S (gClean 64) (setupPublic r 6) =
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup.kyberPk :=
      (hgc.2.1 r.pqpkPubTerm (by simp)).trans ho6
    rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_6 hwf.1] at h6
    have hg_kem : gamma iw.1 S (gClean 64) (DY.PQKem.kemPk (randTerm 16 64)) = S.kemPk (bytesOf pqskBId) := by
      unfold gamma DY.PQKem.kemPk
      show ((({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
        (DY.Libsignal.Composed.Refinement.concretizeAll iw.1 S (gClean 64))).bytes = _
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
        (DY.Libsignal.Composed.Refinement.concretizeAll iw.1 S (gClean 64))]
      dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk, DY.Libsignal.Composed.Refinement.opaqueNode]
      have hsk : TermAtFor true iw.1 S (gClean 64) pts0 HonestSession.pqskB pqskBId :=
        termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := pqskBId) (by decide)).symm
      exact congrArg S.kemPk (hsk.2.1.trans (bOfFor_eq_bytesOf true (by decide)))
    exact hg_kem.symm.trans (h6.trans (by decide +kernel))
  have hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id := by
    have h1 := (congrFun (congrFun (congrFun
      (hSpqr.2.1.trans Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrChainKey_eq_spqrChainKeyB)
      (bytesOf pqrInitId)) [0#8]) [1#8, 0#8, 0#8, 0#8]).trans
      (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast_eq_real _ _ _).symm
    exact (congrArg spqrKeyBytes h1).trans spqrChainKeyFast_pqrInit
  have hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id := by
    have hinit := (congrFun (congrFun
      (hSpqr.1.trans Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrInit_eq_spqrInitB)
      (bytesOf pqrInitId)) [0#8]).trans
      (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast_eq_real _ _).symm
    have hsend := (congrFun (congrFun
      (hSpqr.2.2.2.2.1.trans Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg_eq_spqrSendMsgB)
      spqrInitSt0) spqrCoins0).trans
      (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendMsgFast_eq_real_of_ok spqrSendFuelOk_initSt0).symm
    exact (congrArg (fun st => S.sendMsg st spqrCoins0) hinit).trans (hsend.trans spqrSendMsgFast_initSt0)
  exact ⟨hpqpk, hck, hpqm⟩

/-! ## 3. `SafeMemoFor`, Kyber Non-Mismatch, and Receiver Collision Discharger -/

private theorem safeMemo_trState_clean {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (dw : DagWalk interp S) {st : TRState}
    (hpart : st.peer = "bob" ∧ st.myIk = stA0Pure.myIk ∧ st.peerIk = stA0Pure.peerIk ∧
      st.rk = stA0Pure.rk ∧ st.dhs = HonestSession.dhsA ∧ (st.ns = 0 ∨ st.ns = 1 ∨ st.ns = 2) ∧
      st.pn = 0 ∧ st.sid = stA0Pure.sid ∧ st.recv = [{ ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }])
    (hcks : SafeMemoFor true interp S (gClean 64) pts0 st.cks) (hspqr : SafeMemoFor true interp S (gClean 64) pts0 st.spqr) :
    SafeMemoFor true interp S (gClean 64) pts0 (DY.Comparse.serialize ({ participant := "alice", state := st } : DY.PersistentLocalState.LocalState TRState)) := by
  obtain ⟨hpeer, hmIk, hpIk, hrk, hdhs, hns, hpn, hsid, hrecv⟩ := hpart
  let ls : DY.PersistentLocalState.LocalState TRState := { participant := "alice", state := st }
  have hanc_eq : stateAnchorPair ls = (o1Pure.keys.ck, recvTailTerm { ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }) := by
    unfold stateAnchorPair; dsimp only [ls]; rw [hrecv]; rfl
  obtain ⟨hrt_safe, u, hu, hrt_gam⟩ := safeMemoFor_recvTailTerm_0_1 (real := true) (interp := interp) (S := S) (g := gClean 64) (pts := pts0) (DY.DiffieHellman.dhPk HonestSession.spkB) o1Pure.keys.ck
  refine safeMemoFor_trState_of_noAiSuffix (ls := ls) ?_ (fun p hp => ?_)
  · rw [hanc_eq]; dsimp only; rw [gamma_of_termAtFor dw.keys_ck, bOfFor_eq_bytesOf true (by decide), hrt_gam]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact noAiSuffixFor_of_gt32 true (by decide +kernel) (by decide)
  · unfold trStateProxyRoots at hp; rw [hanc_eq] at hp; dsimp only [ls] at hp
    rw [hpeer, hmIk, hpIk, hrk, hdhs, hpn, hsid, hrecv] at hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.mem_append] at hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact (safeMemoFor_mem_bool true h1).1
    · exact (safeMemoFor_mem_bool false h2).1
    · exact (safeMemoFor_mem_slowString (by rw [ofByteArray_alice]; exact notAnyAiNodeBytesFor_of_lt8 true (by decide +kernel) (by decide)) (by rw [ofByteArray_alice]; decide +kernel) h3).1
    · exact (safeMemoFor_mem_slowString (by rw [ofByteArray_bob]; exact notAnyAiNodeBytesFor_of_lt8 true (by decide +kernel) (by decide)) (by rw [ofByteArray_bob]; decide +kernel) h4).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl; exact dw.ik0s.2.2.2; exact dw.ik1s.2.2.2; exact dw.stA0_rk.2.2.2; exact dw.dhsA.2.2.2; exact hcks
    · exact (safeMemoFor_mem_uint32_small hns h6).1
    · exact (safeMemoFor_mem_uint32_small (Or.inl rfl) h7).1
    · rcases List.mem_singleton.mp h8 with rfl; exact dw.sid.2.2.2
    · exact (safeMemoFor_mem_slowNat _ h9).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
      rcases h10 with rfl | rfl | rfl | rfl; exact hspqr; exact safeMemoFor_bytesLike_empty.1; exact dw.keys_ck.2.2.2; exact hrt_safe
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11; rcases h11 with rfl | rfl; exact dw.pk2.2.2.2; exact dw.keys_ck.2.2.2
    · exact (safeMemoFor_mem_uint32_small (Or.inl rfl) h12).1
    · exact (safeMemoFor_mem_slowNat _ h13).1

/-- Alias for `DY.Libsignal.Composed.Refinement.KyberMismatchOn`. -/
public abbrev KyberMismatchOn := DY.Libsignal.Composed.Refinement.KyberMismatchOn

public theorem not_kyberMismatchOn_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean 64) dhP0 (xClean 64) := by
  obtain ⟨⟨⟨hwf, _, _, _, _, _, _, _, _, _, ho6, _, hksec, _, _, _⟩, _, hReal⟩, _, _⟩ := hfit
  rintro ⟨eTerm, ct, ss, hct_eq, _, _, henc', hndec'⟩
  have hpqpk_eq : r.pqpkPubTerm = DY.PQKem.kemPk HonestSession.pqskB := by
    change setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64)
    rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupPublic_6 hwf.1, ← Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupSecret_4 hwf.1]
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF)
    ((show (xClean 64).ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 by dsimp only [xClean]; rw [o1_eq, hpqpk_eq]; rfl).symm.trans hct_eq)
  dsimp only [DY.PQKem.kemEncap] at hv; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub; have heTerm_eq : randTerm 23 32 = eTerm := congrArg DY.PQKem.Encap.SubF.entropy hsub; subst heTerm_eq
  have hpk : r.opaqueBytes r.pqpkPubTerm = Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk := by
    change r.opaqueBytes (setupPublic r 6) = _; rw [ho6]; decide +kernel
  have hsk : r.kyberSecB.drop 1 = Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberSk := by rw [hksec]; decide +kernel
  have tr23 : TermAtFor true iw.1 S (gClean 64) pts0 (randTerm 23 32) r23Id :=
    termAtFor_rand (by decide) (by decide) (bOfFor_eq_bytesOf true (id := r23Id) (by decide)).symm
  have he : gamma iw.1 S (gClean 64) (randTerm 23 32) = Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberE0 := by
    rw [gamma_of_termAtFor tr23, bOfFor_eq_bytesOf true (by decide)]; decide +kernel
  obtain ⟨hEnc0, hDec0⟩ := Symbolic.BugInjection.Proofs.RealPrims.KyberEval.compKyberRow0_encaps_decaps
  let pkV : List.Vector (BitVec 8) 1568 := ⟨Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberE0, by decide⟩
  let skV : List.Vector (BitVec 8) 3168 := ⟨Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberSk, by decide⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0_length⟩
  have henc_i : iw.1 kyberEncapsSymbol [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberPk, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberE0] =
      some (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 ++ Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberSs0) := by
    have h := hReal.2.2.2.2.2.1 pkV eV
    change iw.1 kyberEncapsSymbol [_, _] = some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++ (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at h
    unfold CryptoGames.MLKEM.kyber1024EncapsVec at h; dsimp only [pkV, eV, List.Vector.toList] at h; rw [congrArg Prod.fst hEnc0, congrArg Prod.snd hEnc0] at h; exact h
  have hdec_i : iw.1 kyberDecapsSymbol [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberSk, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0] =
      some Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberSs0 := by
    have h := hReal.2.2.2.2.2.2 skV ctV; change iw.1 kyberDecapsSymbol [_, _] = some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at h
    unfold CryptoGames.MLKEM.kyber1024DecapsVec at h; dsimp only [skV, ctV, List.Vector.toList] at h; rw [hDec0] at h; exact h
  unfold kyberEncapsBytes at henc'; rw [hpk, he, henc_i] at henc'
  simp only [Option.map_some, List.take_left' Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0_length,
    List.drop_left' Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0_length, Option.some.injEq, Prod.mk.injEq] at henc'
  rcases henc' with ⟨rfl, rfl⟩; apply hndec'; unfold kyberDecapsBytes; rw [hsk, hdec_i]

public theorem not_bobStartCollides_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S (gClean 64)
      (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64)) dhP0 (xClean 64) := by
  have dw := dagWalk_real hfit.1.2.2 hpqpk hck hpqm
  have ha := hfit.2.2.1; have hb := hfit.2.2.2; have hopk := hfit.1.1.2.1
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  rw [show parseTrSignalMsg (xClean 64).msg = some (encParsedMsg HonestSession.t5 HonestSession.stA0 64 33) from parseTrSignalMsg_encOut HonestSession.t5 HonestSession.stA0 64 33]; dsimp only
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2 ha hb hopk (t6Clean 64), honestSaltsOf_ssClean2 ha hb hopk, bobTrialTerms_clean2]
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_clean2_real hfit hkm
  · refine not_memoCollisionOn_of_safeMemoFor (real := true) (pts := pts0) (plaintextTerms_visClean2 64) (fun t ht => ?_) (fun ls hls => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hmemo
    · rw [sendTerms_visClean2, o1_eq] at ht; simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl; exact dw.ek.2.2.2; exact dw.ctKem.2.2.2; exact dw.out0.2.2.2
    · rw [storedStates_t6Clean ha hb hopk] at hls; simp only [storedStatesClean, List.mem_cons, List.not_mem_nil, or_false] at hls
      have hspqr0 := safeMemoFor_spqrInit dw.keys_pqr.2.2.2 dw.b00.2.2.2
      rcases hls with rfl | rfl
      · rw [stA0_eq]; exact safeMemo_trState_clean dw ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩ dw.stA0_cks.2.2.2 hspqr0
      · unfold encSt; rw [HonestSession.t5_length, stA0_eq]
        exact safeMemo_trState_clean dw ⟨rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩ dw.nck0.2.2.2 (safeMemoFor_spqrSendState hspqr0 dw.coins64.2.2.2)
    · rw [storedSecrets_t6Clean] at ht; dsimp only [storedSecretsClean, Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.pqSecretsList] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      have hsec : ∀ {p : String} {k : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes} {id : Nat},
          notAnyAiNodeBytesFor true (ofByteArray p.toUTF8) = true → 0 < (ofByteArray p.toUTF8).length → TermAtFor true iw.1 S (gClean 64) pts0 sk id →
          id < zPrkId → noStrictAiSuffix (bytesOf id) = true → 32 ≤ (bytesOf id).length →
          SafeMemoFor true iw.1 S (gClean 64) pts0 (DY.Comparse.serialize (⟨p, { kind := k, sk := sk }⟩ : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)) :=
        fun hno hpos hta hlt hsfx hge => safeMemoFor_serialize_local_pqxdh _ hno hpos hta.2.2.2
          (by dsimp only; rw [gamma_of_termAtFor hta, bOfFor_eq_bytesOf true hlt]; exact noStrictAiSuffixFor_of_ge32 true hsfx hge)
      have halice : notAnyAiNodeBytesFor true (ofByteArray "alice".toUTF8) = true ∧ 0 < (ofByteArray "alice".toUTF8).length :=
        ⟨by rw [ofByteArray_alice]; exact notAnyAiNodeBytesFor_of_lt8 true (by decide +kernel) (by decide), by rw [ofByteArray_alice]; decide +kernel⟩
      have hbob : notAnyAiNodeBytesFor true (ofByteArray "bob".toUTF8) = true ∧ 0 < (ofByteArray "bob".toUTF8).length :=
        ⟨by rw [ofByteArray_bob]; exact notAnyAiNodeBytesFor_of_lt8 true (by decide +kernel) (by decide), by rw [ofByteArray_bob]; decide +kernel⟩
      rcases ht with rfl | rfl | rfl | rfl
      · exact hsec halice.1 halice.2 dw.ikA (by decide) (by decide +kernel) (by decide)
      · exact hsec hbob.1 hbob.2 dw.ikB (by decide) (by decide +kernel) (by decide)
      · exact hsec hbob.1 hbob.2 dw.spkB (by decide) (by decide +kernel) (by decide)
      · exact hsec hbob.1 hbob.2 dw.pqskB (by decide) (by decide +kernel) (by decide)
    · rcases List.mem_singleton.mp ht with rfl; exact safeMemoFor_plaintext List.mem_cons_self rfl
    · dsimp only [bobTrialTermsClean, xClean, encParsedMsg] at ht
      rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at ht
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dw.ek.2.2.2
      · exact dw.ctKem.2.2.2
      · exact dw.out0.2.2.2
      · exact dw.keys_rk.2.2.2
      · exact dw.keys_ck.2.2.2
      · exact dw.keys_pqr.2.2.2
      · exact dw.stA0_cks.2.2.2
      · exact dw.nck0.2.2.2
      · exact dw.zckey.2.2.2
      · exact dw.zmkey.2.2.2
      · exact dw.ziv.2.2.2
      · exact dw.zmac.2.2.2
      · exact dw.ckey0.2.2.2
      · exact dw.mkey0.2.2.2
      · exact dw.iv0.2.2.2
      · exact dw.mac0.2.2.2
      · exact safeMemoFor_plaintext List.mem_cons_self rfl
  · rcases hmac with ⟨ctx, hctx, _, _, k, hk, _, _, hall⟩ | ⟨ctx, hctx, s1, hs1, _, _, _, c0, hc0, s0, hs0, hne, _⟩
    · rcases List.mem_singleton.mp hctx with rfl; dsimp only [bobCtxClean] at hk; rcases List.mem_singleton.mp hk with rfl
      exact hall HonestSession.key0 (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    · rcases List.mem_singleton.mp hctx with rfl; rcases List.mem_singleton.mp hc0 with rfl
      exact hne (congrArg (gamma iw.1 S (gClean 64)) (Option.some.inj (hs1.symm.trans hs0)))

/-! ## 4. Representation Membership, `Explains`, and Call-2 Non-Collision -/

private theorem getMessageSentAt_le {tr₁ tr₂ : ExecTrace} {i : Nat} {m : DY.Bytes} (hle : tr₁ ≤ tr₂) (h : tr₁.getMessageSentAt i = some m) :
    tr₂.getMessageSentAt i = some m := by
  rw [getMessageSentAt_eq_at?] at h ⊢
  rcases hat : (tr₁.at? i : Option DY.Network.ExecEntryT) with _ | ⟨x⟩ <;> rw [hat] at h
  · cases h
  · injection h with hx; rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle hat]; exact congrArg some hx

public theorem xClean_mem_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    xClean 64 ∈ preKeyRepresentationsOn iw.1 r S (gClean 64) (runTrace r (ssClean2 64)) (wirePrekeyTag :: dhEv1OutFast.tail) := by
  obtain ⟨⟨⟨_, hopk, _, _, hspkId, hkpkId, hs0, _, _, _, _, _, _, _, _, _⟩, _, hReal⟩, _, ⟨ha, hb⟩⟩ := hfit
  have dw := dagWalk_real hReal hpqpk hck hpqm; rw [runTrace_ssClean2 ha hb hopk]
  have hle : HonestSession.t5 ≤ t6Clean 64 := by
    unfold t6Clean encNextTr encPreSaltTr
    iterate 6 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  have hat_eq : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) {i : Nat}, tr.length = i → ((tr.append e).at? i : Option E) = some e := by
    intro _ _ tr e i hi; subst hi; exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_here tr e
  have hs25 : HonestSession.t5.getMessageSentAt 25 = some HonestSession.o1.ek := by
    rw [getMessageSentAt_eq_at?]; unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt; dsimp only
    iterate 5 rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length]; omega)]
    rw [hat_eq _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length])]
  have hs26 : HonestSession.t5.getMessageSentAt 26 = some HonestSession.o1.ct := by
    rw [getMessageSentAt_eq_at?]; unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt; dsimp only
    iterate 4 rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length]; omega)]
    rw [hat_eq _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length])]
  have hkmsg : (xClean 64).msg.AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64; unfold lastSent at hls; split at hls; exact getMessageSentAt_attackerKnows hls; cases hls
  have hek_gam : gamma iw.1 S (gClean 64) (xClean 64).ek = bytesOf ekId := by dsimp only [xClean]; rw [o1_eq]; exact (gamma_of_termAtFor dw.ek).trans (bOfFor_eq_bytesOf true (by decide))
  have hct_gam : gamma iw.1 S (gClean 64) (xClean 64).ct = bytesOf ctKemId := by dsimp only [xClean]; rw [o1_eq]; exact (gamma_of_termAtFor dw.ctKem).trans (bOfFor_eq_bytesOf true (by decide))
  have hmsg_gam : gamma iw.1 S (gClean 64) (xClean 64).msg = bytesOf wmac0Id := by dsimp only [xClean]; rw [encOut_clean_eq]; exact (gamma_of_termAtFor dw.out0).trans (bOfFor_eq_bytesOf true (by decide))
  exact ⟨getMessageSentAt_attackerKnows (getMessageSentAt_le hle hs25), getMessageSentAt_attackerKnows (getMessageSentAt_le hle hs26), hkmsg,
    ⟨dhP0, parse_dhEv2_cons, by rw [hek_gam, dhP0_baseKey]; decide +kernel, by rw [hct_gam, dhP0_kyberCt]; rfl, by rw [hmsg_gam, dhP0_msg_eq], dhP0_version,
     by rw [dhP0_spkId, hspkId]; rfl, by rw [dhP0_kpkId, hkpkId]; rfl,
     by unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes; rw [hs0, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.pubBytes_of_realPrimsMatch hReal (by decide), dhP0_identityKey]; decide +kernel,
     ⟨false, dhP0, parse_dhEv2_cons, dhP0_preKeyId⟩⟩,
    ⟨dhP0, parse_dhEv2_cons, faithfulInner_of_gamma_encOut_generic iw.1 S (gClean 64) HonestSession.t5 HonestSession.stA0 64 33 dhP0 rfl rfl (hmsg_gam.trans dhP0_msg_eq.symm) dhP0_innerCanonical⟩⟩

private def initCoinsPieces : List HwBytes :=
  [bytesOf r22Id] ++ ((List.range 32).map fun j => (dhEv0CoinsFast.drop (32 + 4 * j)).take 4) ++ [bytesOf dhsAId]

private theorem initCoinsPieces_spec :
    initCoinsPieces.all (· != []) = true ∧ initCoinsPieces.flatten = dhEv0CoinsFast ∧
    ((List.range 32).all fun j => let p := (dhEv0CoinsFast.drop (32 + 4 * j)).take 4; (p.length == 4) && (p.head? == (bytesOf r23Id)[j]?)) = true := by decide +kernel

private theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons h h₁, h₂ => .cons h (forall₂_append h₁ h₂)

public theorem explains_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hex : Explains iw.1 r S g ss vis [.run dhEv0, .run dhEv1])
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    Explains iw.1 r S (gClean 64) (ssClean2 64) (visClean2 64) [.run dhEv0, .run dhEv1] := by
  have hgc := gClean_compat_real 64 hfit hex.1; have hopk := hfit.1.1.2.1
  obtain ⟨⟨⟨hwf, _, hregA, _, _, _, hs0, _, _, ho5, ho6, ho7, _, _, _, _⟩, _, hReal⟩, _, ⟨ha, hb⟩⟩ := hfit
  have dw := dagWalk_real hReal hpqpk hck hpqm; have hst_eq := setupTrace_eq_t4 ha hb hopk
  have hrm0 : RunMatches iw.1 r S (gClean 64) (setupTrace r) (m0Of false) dhEv0 (stepView (m0Of false) HonestSession.t4 false) none := by
    have hrec_eq : received HonestSession.t4 [14, 15, 20, 21] = [setupPublic r 4, setupPublic r 5, setupPublic r 6, setupPublic r 7] := by
      rw [← hst_eq]; simp [received, getMessageSentAt_eq_at?, setupTrace_at?_14 r hwf.1, setupTrace_at?_15 r hwf.1, setupTrace_at?_20 r hwf.1, setupTrace_at?_21 r hwf.1]
    let inp0 : VisEntry := ⟨.recv, [setupPublic r 4, setupPublic r 5, setupPublic r 6, setupPublic r 7], .bundle, none⟩
    let drs0 : List VisEntry := [rngEntry (randTerm 22 32)] ++ kyberCoinEntries (randTerm 23 32) ++
      [{ rngEntry HonestSession.dhsA with anchor := DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isAliceDone HonestSession.t4 HonestSession.t5 }]
    have hvis0 : stepView (m0Of false) HonestSession.t4 false = inp0 :: (drs0 ++ []) := by
      rw [vis_m0_false, List.append_nil]; unfold visStep; rw [exposures_t4_t5, List.append_nil]
      simp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis, HonestSession.bh1, Option.toList, List.append_nil]
      rw [hrec_eq, show (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) = [randTerm 22 32, randTerm 23 32, HonestSession.dhsA] by rw [newRandoms_t4_t5]; rfl]; rfl
    refine ⟨rfl, rfl, trivial, hb.symm, by rw [hst_eq]; exact m0_ok_false, ⟨[], rfl⟩,
      by rw [hst_eq, vis_m0_false (runWrapped dhEv0), vis_m0_false false], inp0, drs0, [], hvis0, ?_, ?_, rfl, trivial, fun _ _ => trivial⟩
    · refine ⟨by rw [inputKind, dhEv0_cmd], ?_, by rw [dhEv0_inp_eq]; decide +kernel⟩; rw [dhEv0_inp_eq]
      exact ⟨by decide +kernel,
        by rw [setupPublic_4 r hwf.1]; change _ = DY.Libsignal.Composed.Refinement.ecKey (gamma iw.1 S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.spkB)); rw [(gamma_of_termAtFor dw.pk2).trans (bOfFor_eq_bytesOf true (by decide))]; decide +kernel,
        by change _ = gamma iw.1 S (gClean 64) r.spkSigTerm; rw [(hgc.2.1 r.spkSigTerm (by simp)).trans ho5]; decide +kernel,
        by change _ = DY.Libsignal.Composed.Refinement.kyberKey (gamma iw.1 S (gClean 64) r.pqpkPubTerm); rw [(hgc.2.1 r.pqpkPubTerm (by simp)).trans ho6]; decide +kernel,
        by change _ = gamma iw.1 S (gClean 64) r.pqpkSigTerm; rw [(hgc.2.1 r.pqpkSigTerm (by simp)).trans ho7]; decide +kernel⟩
    · refine ⟨initCoinsPieces, fun p hp => bne_iff_ne.mp (List.all_eq_true.mp initCoinsPieces_spec.1 p hp), by rw [dhEv0_coins_eq, initCoinsPieces_spec.2.1], ?_⟩
      dsimp only [initCoinsPieces, drs0]
      have hr22 := (gamma_of_termAtFor dw.r22).trans (bOfFor_eq_bytesOf true (by decide))
      have hr23 := (gamma_of_termAtFor dw.r23).trans (bOfFor_eq_bytesOf true (by decide))
      have hdhs := (gamma_of_termAtFor dw.dhsA).trans (bOfFor_eq_bytesOf true (by decide))
      refine forall₂_append (forall₂_append (.cons ⟨rfl, by simp [rngEntry, hr22]⟩ .nil) ?_) (.cons ⟨rfl, by simp [rngEntry, hdhs]⟩ .nil)
      unfold kyberCoinEntries; rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj; have hok := List.all_eq_true.mp initCoinsPieces_spec.2.2 j hj; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨rfl, hok.1, randTerm 23 32, rfl, by rw [hr23]; decide +kernel, by rw [hr23]; exact hok.2⟩
  have hrm1 : RunMatches iw.1 r S (gClean 64) ((m0Of false).next (setupTrace r)) (m1Clean 64) dhEv1 (stepView (m1Clean 64) HonestSession.t5 true) (some (none, 7#32, 9#32)) := by
    have htr1 : (m0Of false).next (setupTrace r) = HonestSession.t5 := by rw [hst_eq, m0_next_false]
    have hw1 : runWrapped dhEv1 = true := by unfold runWrapped; rw [dhEv1_cmd, dhEv1_exit_eq]; decide +kernel
    let inp1 : VisEntry := ⟨.pt, [HonestSession.m0], .single, none⟩
    let drs1 : List VisEntry := [rngEntry (randTerm 32 64)]
    let out1 : VisEntry := ⟨.send, [HonestSession.o1.ek, HonestSession.o1.ct, (xClean 64).msg], .preKeySend, none⟩
    have hvis1 : stepView (m1Clean 64) HonestSession.t5 true = inp1 :: (drs1 ++ [out1]) := by
      rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean, exposures_t5_t6Clean, List.append_nil]
      unfold encDraws; simp [inp1, drs1, out1, HonestSession.m0, Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd, randTerm]
    have hc64_gam : gamma iw.1 S (gClean 64) (randTerm 32 64) = dhEv1CoinsFast.take 64 :=
      (gamma_of_termAtFor dw.coins64).trans ((bOfFor_eq_bytesOf true (by decide)).trans (by decide +kernel))
    refine ⟨rfl, rfl, trivial, trivial, by rw [htr1]; exact m1Clean_ok 64, ⟨dhEv1OutFast, dhEv1_exit_eq⟩,
      by rw [htr1, hw1], inp1, drs1, [out1], hvis1, ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
    · refine ⟨by rw [inputKind, dhEv1_cmd], ?_⟩; rw [dhEv1_inp_eq, dhEv1InpFast_eq_pt0]
      have hm0_gam : gamma iw.1 S (gClean 64) HonestSession.m0 = dhAesPt0 :=
        congrArg (·.bytes) (gamma'_plaintext_eq_for (interp := iw.1) (ts := 31) (g := gClean 64) (S := S) rfl)
      simp [inp1, hm0_gam]
    · refine ⟨[dhEv1CoinsFast.take 64], (fun p hp => by rcases List.mem_singleton.mp hp with rfl; intro hempty; have hlen := congrArg List.length hempty; rw [List.length_take, dhEv1CoinsFast_len] at hlen; cases hlen),
        by rw [dhEv1_coins_eq, List.flatten_singleton]; exact List.take_prefix 64 dhEv1CoinsFast, .cons ⟨rfl, by simp [rngEntry, hc64_gam]⟩ .nil⟩
    · dsimp only [OutputsMatch]; rw [dhEv1_exit_eq, dhEv1_cmd]; refine ⟨out1, rfl, rfl, none, 7#32, 9#32, rfl, ?_⟩
      unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
      rw [show gamma iw.1 S (gClean 64) HonestSession.o1.ek = bytesOf ekId by rw [o1_eq]; exact (gamma_of_termAtFor dw.ek).trans (bOfFor_eq_bytesOf true (by decide)),
          show gamma iw.1 S (gClean 64) HonestSession.o1.ct = bytesOf ctKemId by rw [o1_eq]; exact (gamma_of_termAtFor dw.ctKem).trans (bOfFor_eq_bytesOf true (by decide)),
          show gamma iw.1 S (gClean 64) (xClean 64).msg = bytesOf wmac0Id by dsimp only [xClean]; rw [encOut_clean_eq]; exact (gamma_of_termAtFor dw.out0).trans (bOfFor_eq_bytesOf true (by decide)),
          hregA, hs0, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.pubBytes_of_realPrimsMatch hReal (by decide)]; decide +kernel
  refine ⟨hgc, ghostWF_clean2 (Nat.le_refl 64), modelRunWF_clean2 ha hb hopk 64 (Or.inr (Or.inr rfl)), ?_⟩
  have hnil : MatchesEventsAt iw.1 r S (gClean 64) (nextBundleIds (some (none, 7#32, 9#32)) dhEv1) ((m1Clean 64).next ((m0Of false).next (setupTrace r))) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have h1 := matchesEvents_run1 hrm1 hnil
  rw [List.append_nil, ← show nextBundleIds none dhEv0 = some ((none, 7#32, 9#32) : BundlePreKeyIds) by rw [nextBundleIds, dhEv0_cmd, dhEv0_inp_eq]; decide +kernel] at h1
  exact matchesEvents_run1 hrm0 h1

/-- Unconditional real-primitive + `RealSpqrSemantics` receiver collision refutation at Call 2 (`dhEv2`). -/
public theorem not_nextEventCollides_ev2_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r)
    (hSpqr : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.RealSpqrSemantics S)
    (hex : Explains iw.1 r S g ss vis [.run dhEv0, .run dhEv1]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run dhEv0, .run dhEv1] dhEv2 := by
  obtain ⟨hpqpk, hck, hpqm⟩ := pins_of_real_spqr hfit hSpqr hex.1
  have hno_rc : ¬ ReadCollisionCli iw.1 r S (gClean 64) (ssClean2 64) [.run dhEv0, .run dhEv1] := by
    rintro ⟨_, ev, _, _, _, _, _, _, heq, _, ⟨_, hcmd⟩, _, _⟩
    have hmem : CliEvent.run ev ∈ ([.run dhEv0, .run dhEv1] : List CliEvent) := by rw [heq]; simp
    rcases List.mem_cons.mp hmem with h0 | h1
    · injection h0 with hev; subst hev; rw [dhEv0_cmd] at hcmd; cases hcmd
    · rcases List.mem_singleton.mp h1 with h1'; injection h1' with hev; subst hev; rw [dhEv1_cmd] at hcmd; cases hcmd
  exact not_nextEventCollides_accepted_prekey rfl dhEv2_inp_cons parse_dhEv2_cons (not_knownBaseKeyOn_of_no_recv hfit.1.1.1 hex (by decide))
    (not_preKeyStartCollidesOrRejects_of_clean (explains_clean2_real hfit hex hpqpk hck hpqm) hno_rc
      (xClean_mem_real hfit hpqpk hck hpqm) (not_bobStartCollides_clean2_real hfit hpqpk hck hpqm))

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
