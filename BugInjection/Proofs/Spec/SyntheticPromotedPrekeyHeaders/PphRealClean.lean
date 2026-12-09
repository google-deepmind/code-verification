/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.NoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
# Real-Primitive Split 3, Split 4, and `¬ Explains` for `PromotedPrekeyHeadersCli`

Proves:
- `not_nextEventCollides_ev3_real` (delegated to `SyntheticSkippedKeyReplay.not_nextEventCollides_ev3_real`
  since `PromotedPrekeyHeadersCli.setup` and its first 4 events match `SkippedKeyReplayCli`),
- `knownBaseKeyOn_of_explains_ev0123_real` (`o.ek` logged in `BobDone` on `ev3`),
- `not_nextEventCollides_ev4Pph_real` (Split 4: mutated `PreKeySignalMessage` with forged outer
  `identityKey` after `[.run ev0, .run ev1, .run ev2, .run ev3]`), and
- `not_explains_promoEvents_real` (unconditional refutation of `Explains` on the 5-event trace
  under `CliSetupMatchesRealPinned`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection (fillFresh hexBytes)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (x25519PubBytesFast interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding CliSetupMatchesRealPinned
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.Swarm.COMPOSED

def hexBytesCharsPph (cs : List Char) : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) cs

private theorem hexBytes_ofList_pph (cs : List Char) :
    hexBytes (String.ofList cs) = hexBytesCharsPph cs := by
  change hexBytesCharsPph (String.ofList cs).toList = hexBytesCharsPph cs
  rw [String.toList_ofList]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-- Exact 5th `RunEvent` extracted directly from `PromotedPrekeyHeadersCli.trace`. -/
def ev4Pph : RunEvent :=
  match PromotedPrekeyHeadersCli.trace with
  | _ :: _ :: _ :: _ :: .run ev :: _ => ev
  | _ => ev3

theorem pphTrace_eq :
    PromotedPrekeyHeadersCli.trace = [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4Pph] := rfl

def ev4PphHexStr : String :=
  "03441221058f077b99cf18821ee2ae965c81e489c17be92f1ee6982468852daa25f2d076381a21054242424242424242424242424242424242424242424242424242424242424202228f01440a210527165deb729563ad8d9111749def188cef2c168ff56fbe8a4acd3e13f020e04a100018002210f6d1587ca74787803f3db7a7acff53d12a25010101010071d6b872735413d1bcb9aa636938b24b4812a7e80062872644bb494a914638b03224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f60119bd0c2d2712bcb728d7083007380942a10c080ba7d6fd3f62f6a80c1a195beec298e88f40c26ca538dbed93d1830b9eaec0571d5922e6f60e5e1d7010ef61cecf39106a693dcb46d49111b7e59bf1044882d30bff77d2168716247565c42d7e1630febf9ecbedca70b61f295d6168431aebe2daae25af729942c40d209a1af850ac355fd2d3306e37ba1d3cc6f7a537db53c754d0b86b1336e2a8e301dbdfb8f4e7901cb050c4a5dc7988511a0fb173046e2ebe09968a11c8140c83632a4fd0e522dd4cd9af5200cb90b3bb0e8613b1dd5b88e45c3c1948c0e315068c0bb0302e2c98b00be8632db7bbba7d4ecefb430db4e2110a9c4c5d74e29885fbbee77d9666b2476cc4ae5a0db9315ae503b391178267d0a7250840fb5225ade383afc517a656141068514c1174bee65ae062c9a9b34c0a338a0d57cd718779c8b1263b319d7802de87cf5c54829c71e9931207448683fb291deeb555a56477346d625e88c6cb5a1ea8ddf96a05ad11fa0b97222277efbcb6b5cdc5eb7de32e36d34a68e2c9761ff0fb1117378f92188bd7e56b4dcc0099edd41ddd6706d11571f706bc8c9d69753f5e6684a4cf63c937cc4e90f0a6edea6f0867f8dfa3db0fe9f8d1b4b85dafb0911ce568a76f17c166b0c9c1c30ed0923227ae2bee62ae39e5094b6ecc69157ada3335f27533853663e338d1a8d43cd0b0987f9e336a17bb0ae9bc5c6c67002686fad3623b27bb9cbe970416c048278e4036949737f0a734d0ffae6ec152261b654fcb7ad3881bc426a4ec4f3021906ec452641bd0d1de6b77b3176d68f1a763f559218dcca1af53ec2b336148b079e3d238465b00d78a9873f2db3c131a834f303760c371100459c276eb0049d2f00d691b8faaec0e8f973a5201d166ebb88f4134d9ae0457962bf94435e47a92caf1ad05f7f75c431c8b487225c3437e91b2553068c85592f655a26b1bf8083efe7d404485cf6f34d09b9d36d00c1bb0efa48f9c59633105de574625ab87089eb9b25b2a528f6f352ceabf0bc4c1029c499997eb33139d1365964d2eb5e5116e799a9ee51bb2846ae0dd1da7f6c74d4135925d31790636ec3b3cd715c6656adf9e1ba4b6a3cc83533a088ad85a5420930ac391365772931ec9cef55e588856f3bd5a677f364e034e426e73b420ad86117f68fe13825b34d3e2b7a2f09d7a10a3ac28752b44aed49bc294e2b64583449d28701e9d2004acbd09780def8e6f24e61ace09439f8811134f43bd48d009a993437296d96b94561ce718e0b47273ba19292c5e8ac3cd013d8b8a8df98d6fcff61a996593af684aeec792292f7751c8087c5c5cbcb3531cc3ecec89068db7e454f8014678a0c7eeaae541a436ed5b27929360716a31e99a5d5da2d8c499e1ac7962ab6d7bcab7e723a298ffa568fc1f55a52b4eea4d763e190ac1cf59d622ea97123bbb5f08d96cfa32bbe4ab88d15a0502e1993b6ce84aa9b99debabeee58e2ffd2008873ff3a8c9ad0dbb1117a922d9bd4ff8334261f37c4d2288ddd8eda7f6beb35b674cd0bc9934fbb7813f4992ffad01bb61dd1db4219133f0b77703c30bdb110d392daa3703c24e66cb0c99841b384f80c335aaf371137e3a5316ce3067f9f8a68e3a5cf5115c9c3753bdcd015b93da513c116e051eeb0417c6daaa499130a2009a473da36bd87e0aa384a8061edc500bbc32721ca18228780ba8e8cbc1ed873b99ba0698006fc8aca98c7374e9ac16f0a40d2744ae5f2372b7b020ae553aea72132e14d6ac6c3e597f1aaa8615218c66068565c0011e5d1c661997698cdd3bfda3c02e10a56107cced7731ef6d4b77745d5680bcdf322ede616661d114edac92b2696dbd77b94b9ba282545a7b39dd899f8db6f667d83ca1af5cb48ac7d3cb5db6e8c47cba6c0baacdf138ed09ad6e228ded241c67d2e423c42c66c52b323545f13eb77db040d486cb19f201636dd78f0c192d26e9c57e5e70e3c9ae1516e19a82b21fa606afe90911db0c70fd96731d40c72b0a37319cb02a273d9423a68ca8049ff59b5de1ddcbeff367c4309627dba2d195b804c5048a89d72003109bc5edcbc8d5fe7c61f5416c618a5a90d8ae7aa0d59844c22589ba566c8258ea39aa9c4ee9ab470bea26275b643217bdba58075e94d2058b8da3377e822eb5f3fa9693a40b465dc2f43466575a5cdd5b2d36c9c8f3383705166f867cee25f6a17f44743fa68ac622bf9aa3e82219542ec4"

theorem ev4Pph_input_eq_hex : ev4Pph.input = hexBytes ev4PphHexStr := rfl

def ev4PphChars : List Char :=
  c1Chars.take 80 ++
    ['4','2','4','2','4','2','4','2','4','2','4','2','4','2','4','2',
     '4','2','4','2','4','2','4','2','4','2','4','2','4','2','4','2',
     '4','2','4','2','4','2','4','2','4','2','4','2','4','2','4','2',
     '4','2','4','2','4','2','4','2','4','2','4','2','4','2','0','2'] ++
    c1Chars.drop 144

theorem ev4PphHexStr_eq : ev4PphHexStr = String.ofList ev4PphChars := rfl

def ev4PphFast : HwBytes := hexBytesCharsPph ev4PphChars

theorem ev4Pph_input_eq_fast : ev4Pph.input = ev4PphFast := by
  rw [ev4Pph_input_eq_hex, ev4PphHexStr_eq, hexBytes_ofList_pph]; rfl

theorem parsePreKeyWire_ev4PphFast_isSome :
    (parsePreKeyWire ev4PphFast).isSome = true := by
  decide +kernel

def p_mut : PreKeyFields :=
  (parsePreKeyWire ev4PphFast).get parsePreKeyWire_ev4PphFast_isSome

theorem parsePreKeyWire_ev4Pph :
    parsePreKeyWire ev4Pph.input = some p_mut := by
  rw [ev4Pph_input_eq_fast]
  exact (Option.some_get parsePreKeyWire_ev4PphFast_isSome).symm

theorem p_mut_baseKey_eq :
    p_mut.baseKey = p_c2.baseKey := by
  decide +kernel

theorem p_mut_idKey_ne_alice :
    p_mut.identityKey.take 33 ≠ ecKey (x25519PubBytesFast PromotedPrekeyHeadersCli.setup.aliceId) :=
  bne_iff_ne.mp (by rfl_kernel)

theorem runWrapped_ev4Pph : runWrapped ev4Pph = true := by
  show (ev4Pph.input.head? != some wireWhisperTag) = true
  rw [ev4Pph_input_eq_fast]
  decide +kernel

theorem pph_setup_eq_skr :
    PromotedPrekeyHeadersCli.setup.aliceId = setup.aliceId ∧
    PromotedPrekeyHeadersCli.setup.bobId = setup.bobId ∧
    PromotedPrekeyHeadersCli.setup.spk = setup.spk ∧
    PromotedPrekeyHeadersCli.setup.spkSig = setup.spkSig ∧
    PromotedPrekeyHeadersCli.setup.kyberPk = setup.kyberPk ∧
    PromotedPrekeyHeadersCli.setup.kyberPkSig = setup.kyberPkSig ∧
    PromotedPrekeyHeadersCli.setup.kyberSec = setup.kyberSec ∧
    PromotedPrekeyHeadersCli.setup.regIdA = setup.regIdA ∧
    PromotedPrekeyHeadersCli.setup.regIdB = setup.regIdB ∧
    PromotedPrekeyHeadersCli.setup.spkId = setup.spkId ∧
    PromotedPrekeyHeadersCli.setup.kpkId = setup.kpkId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 1. Extracted `ProtocolSetup` Pins & Split 3 Delegation -/

structure PphRealPins (interp : ExternInterpretation) (r : ProtocolSetup) : Prop where
  hwf : ProtocolSetupWF r
  ha : r.alice = "alice"
  hb : r.bob = "bob"
  hopk : r.withOpk = false
  hregA : r.regIdA = setup.regIdA
  hregB : r.regIdB = setup.regIdB
  hspkId : r.spkId = setup.spkId
  hkpkId : r.kpkId = setup.kpkId
  hsec0 : secretBytes r 0 = setup.aliceId
  hsec1 : secretBytes r 1 = setup.bobId
  hsec2 : secretBytes r 2 = setup.spk
  hsec3 : secretBytes r 3 = fillFresh 11 64
  hsec4 : secretBytes r 4 = fillFresh 16 64
  hsec5 : secretBytes r 5 = fillFresh 17 64
  hspkSig : r.opaqueBytes (setupPublic r 5) = setup.spkSig
  hpqpkPub : r.opaqueBytes (setupPublic r 6) = setup.kyberPk
  hpqpkSig : r.opaqueBytes (setupPublic r 7) = setup.kyberPkSig
  hkyberSec : r.kyberSecB = setup.kyberSec
  hc : ExternContractsHoldCli interp
  hReal : RealPrimsMatch interp

theorem pphRealPins_of_fits {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r) :
    PphRealPins interp r := by
  obtain ⟨⟨hwf, hopk, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hks, _⟩,
    hc, hReal⟩ := hfits.1
  obtain ⟨⟨hs3, hs4, hs5⟩, ha, hb⟩ := hfits.2
  have heq := pph_setup_eq_skr
  exact
    { hwf := hwf, ha := ha, hb := hb, hopk := hopk
      hregA := hregA.trans heq.2.2.2.2.2.2.2.1
      hregB := hregB.trans heq.2.2.2.2.2.2.2.2.1
      hspkId := hspkId.trans heq.2.2.2.2.2.2.2.2.2.1
      hkpkId := hkpkId.trans heq.2.2.2.2.2.2.2.2.2.2
      hsec0 := hs0.trans heq.1, hsec1 := hs1.trans heq.2.1, hsec2 := hs2.trans heq.2.2.1
      hsec3 := hs3, hsec4 := hs4, hsec5 := hs5
      hspkSig := ho5.trans heq.2.2.2.1
      hpqpkPub := ho6.trans heq.2.2.2.2.1
      hpqpkSig := ho7.trans heq.2.2.2.2.2.1
      hkyberSec := hks.trans heq.2.2.2.2.2.2.1
      hc := hc, hReal := hReal }

private theorem cliSetupMatchesRealPinned_skr_of_pph {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r) :
    CliSetupMatchesRealPinned setup (interp, W) r := by
  obtain ⟨⟨hwf, hopk, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hks, hopkM⟩,
    hc, hReal⟩ := hfits.1
  exact ⟨⟨⟨hwf, hopk, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hks, hopkM⟩,
    hc, hReal⟩, hfits.2⟩

/-- Split 3 (`ev3`, Bob's first receive on `c2` after `[.run ev0, .run ev1, .run ev2]`): refuted
under `CliSetupMatchesRealPinned` and `RealSpqrMatch` by delegation to `SyntheticSkippedKeyReplay`. -/
theorem not_nextEventCollides_ev3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1, .run ev2] ev3 :=
  Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.not_nextEventCollides_ev3_real
    (cliSetupMatchesRealPinned_skr_of_pph hfits) hSpqr hex

/-! ## 2. `KnownBaseKeyOn` After `ev3`, Split 4 (`ev4Pph`), and `¬ Explains` -/

private theorem matchesEventsAt_run_pph
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    {ev : RunEvent} {evs : List CliEvent} {initIds : Option BundlePreKeyIds}
    (hNotRej : ¬ RunRejected ev)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧ vis = v ++ vs ∧ (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hRej _ => exact False.elim (hNotRej hRej)
  | run1 hInv hRun hRest => exact ⟨_, _, _, _, _, rfl, rfl, hInv, hRun, hRest⟩

private theorem bobStart_ev3_logs_bobDone_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr3 : ExecTrace} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx3 : Nat} {spqrIdx3 : UInt32}
    {v3 : List VisEntry} {initIds3 : Option BundlePreKeyIds}
    (hRun : RunMatches interp r S g tr3
      (.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3) ev3 v3 initIds3) :
    ∃ b a ikB ikA spk pqpk opk ek ct keys i,
      ((Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      p_mut.baseKey.take 33 = ecKey (gamma interp S g ek) := by
  have hokStep := hRun.2.2.2.2.1
  have hok : ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).1.isSome = true := by
    rwa [show (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).ok tr3 =
      ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).1.isSome from
      stepIn_ok bobStart.reachability ("bob", "alice", kh, regIdxA, mh, pqIdx3, spqrIdx3) tr3] at hokStep
  have hnext : (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3 =
      ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).2.val :=
    stepIn_next bobStart.reachability ("bob", "alice", kh, regIdxA, mh, pqIdx3, spqrIdx3) tr3
  unfold bobStart at hok hnext
  obtain ⟨o, ho, h1, htr1⟩ := run_bind_isSome hok
  rw [bobHandshake_trace] at h1 htr1
  obtain ⟨hekAt, hctAt⟩ := bobHandshake_ek_at? ho
  obtain ⟨msg3, hmsg3, h2, htr2⟩ := run_bind_isSome h1
  obtain ⟨raw3, hrawAt, _, hmsgTr⟩ := receiveSignalMsg_some hmsg3
  rw [hmsgTr] at h2 htr2
  rcases hRun with ⟨_, _, _, _, hokS, _, hvEq, inp, drs, outs, hvCons, _, _, _, hRead, _⟩
  unfold stepView at hvEq; simp only [hokS, ↓reduceIte] at hvEq
  unfold bobVis received at hvEq
  simp only [List.filterMap_cons, List.filterMap_nil,
    getMessageSentAt_eq_of_at? hekAt, getMessageSentAt_eq_of_at? hctAt,
    getMessageSentAt_eq_of_at? hrawAt, List.cons_append] at hvEq
  rw [hvCons] at hvEq; injection hvEq with hinp _; subst hinp
  rcases hRead with ⟨_, _, _, ⟨p3', hp3', hbk3, _⟩, _⟩
  rw [parsePreKeyWire_ev3] at hp3'; injection hp3' with hp3'; subst hp3'
  have hekEq : p_mut.baseKey.take 33 = ecKey (gamma interp S g o.ek) := by
    rw [p_mut_baseKey_eq, hbk3]
  obtain ⟨pending, _, h3, htr3⟩ := run_bind_isSome h2
  set trDec := ((DY.Libsignal.TripleRatchet.decryptInMemory _ msg3 pqIdx3 spqrIdx3).run tr3).2.val
  have ⟨trOpk, htr4⟩ :
      ∃ trOpk : ExecTrace,
        (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3 =
          ((do
              let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
              DY.ProtocolEvent.logEvent
                (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
              pending.logRatchet "bob"
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo "bob") doneIdx)
              pending.commit "bob").run trOpk).2.val := by
    rw [hnext, htr1, htr2, htr3]
    cases hopk : o.opk with
    | none => exact ⟨trDec, rfl⟩
    | some opk =>
      rw [hopk] at h3
      obtain ⟨_, hgO, _, htr3a⟩ := run_bind_isSome h3
      rw [(guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hgO⟩)).2] at htr3a
      conv_rhs at htr3a =>
        rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trDec).1, (logEvent_pq_run _ trDec).2]
        dsimp only
      exact ⟨trDec.append (CompTrace.PQEvE (.OPKUsed "bob" opk)), htr3a⟩
  have htl : (DY.Libsignal.TripleRatchet.traceLength.run trOpk).1 = some trOpk.length ∧
      (DY.Libsignal.TripleRatchet.traceLength.run trOpk).2.val = trOpk := by
    unfold DY.Libsignal.TripleRatchet.traceLength; rw [DY.Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rw [CompTrace.run_bind_snd, htl.1, htl.2] at htr4; dsimp only at htr4
  rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trOpk).1, (logEvent_pq_run _ trOpk).2] at htr4
  dsimp only at htr4
  set trBD := trOpk.append (CompTrace.PQEvE
    (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))
  set rest := (do
    pending.logRatchet "bob"
    DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo "bob") trOpk.length)
    pending.commit "bob")
  refine ⟨"bob", "alice", o.ikB, o.ikA, o.spk, o.pqpk, o.opk, o.ek, o.ct, o.keys, trOpk.length, ?_, hekEq⟩
  rw [htr4]
  exact CompTrace.eventLoggedAt_mono (rest.run trBD).2.property (CompTrace.eventLoggedAt_here trOpk _)

private theorem eventLoggedAt_runSteps_invisible_pph
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {i : Nat} {ss : List Step} {tr : ExecTrace}
    (hInv : ∀ x ∈ ss, x.cls = .invisible) (h : tr.EventLoggedAt ev i) :
    (runSteps ss tr).EventLoggedAt ev i := by
  induction ss generalizing tr with
  | nil => exact h
  | cons s ss ih =>
    apply ih (fun x hx => hInv x (List.mem_cons_of_mem s hx))
    obtain ⟨t, rfl⟩ := invisible_step_eq_network (hInv s List.mem_cons_self)
    rw [show (Step.network t).next tr = ((DY.Network.sendMessage t).run tr).2.val from
      stepIn_next DY.Network.reachability t tr, (sendMessage_run t tr).2]
    exact CompTrace.eventLoggedAt_mono (Trace.append_le tr _) h

theorem knownBaseKeyOn_of_explains_ev0123_real {interp : ExternInterpretation}
    {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3]) :
    KnownBaseKeyOn interp S g (runTrace r ss) p_mut := by
  rcases hex with ⟨_, _, _, hM⟩
  obtain ⟨pre0, s0, ss1, _, _, rfl, _, hInv0, hRun0, hM1⟩ :=
    matchesEventsAt_run_pph no_runRejected_ev0 hM
  have hNoBob0' := noBobBefore3_alice_step
    (.inl (step_of_init_alice hb hRun0.2.1 (fun _ _ h => h ▸ hRun0.2.2.1) hRun0.2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv0 (noBobBefore3_setupTrace r))
  obtain ⟨pre1, s1, ss2, _, _, rfl, _, hInv1, hRun1, hM2⟩ :=
    matchesEventsAt_run_pph no_runRejected_ev1 hM1
  have hNoBob1' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun1.2.1 hRun1.2.2.1))
    (noBobBefore3_runSteps_invisible hInv1 hNoBob0')
  obtain ⟨pre2, s2, ss3, _, _, rfl, _, hInv2, hRun2, hM3⟩ :=
    matchesEventsAt_run_pph no_runRejected_ev2 hM2
  have hNoBob2' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun2.2.1 hRun2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv2 hNoBob1')
  obtain ⟨pre3, s3, ss4, _, _, rfl, _, hInv3, hRun3, hM4⟩ :=
    matchesEventsAt_run_pph no_runRejected_ev3 hM3
  set tr3 := runSteps pre3 (s2.next (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r)))))))
  have hNoBob3 : NoBobBefore3 tr3 := noBobBefore3_runSteps_invisible hInv3 hNoBob2'
  have hBD3 : ∃ b a ikB ikA spk pqpk opk ek ct keys i,
      (s3.next tr3).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      p_mut.baseKey.take 33 = ecKey (gamma interp S g ek) := by
    rcases step_of_recv_bob ha hRun3.2.1 hRun3.2.2.1 hRun3.2.2.2.1 with
      ⟨kh, regIdxA, mh, pqIdx3, spqrIdx3, rfl⟩ |
      ⟨stIdx, msgIdx, pqIdx3, spqrIdx3, rfl⟩ |
      ⟨stIdx, msgIdx, skIdx, pqIdx3, spqrIdx3, rfl⟩
    · exact bobStart_ev3_logs_bobDone_real hRun3
    · exfalso
      have hok3 := hRun3.2.2.2.2.1
      rw [show (Step.messageDecrypt "bob" stIdx msgIdx pqIdx3 spqrIdx3).ok tr3 =
        ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx3 spqrIdx3).run tr3).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
          ("bob", stIdx, msgIdx, pqIdx3, spqrIdx3) tr3] at hok3
      unfold DY.Libsignal.TripleRatchet.messageDecrypt at hok3
      obtain ⟨st, hst, _, _⟩ := run_bind_isSome hok3
      exact hNoBob3.1 stIdx st (getLocalState_tr_some hst)
    · exfalso
      have hok3 := hRun3.2.2.2.2.1
      rw [show (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx3 spqrIdx3).ok tr3 =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
          "bob" stIdx msgIdx skIdx pqIdx3 spqrIdx3).run tr3).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          ("bob", stIdx, msgIdx, skIdx, pqIdx3, spqrIdx3) tr3] at hok3
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok3
      obtain ⟨st, hst, _, _⟩ := run_bind_isSome hok3
      exact hNoBob3.1 stIdx st (getLocalState_tr_some hst)
  obtain ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, hi, hek⟩ := hBD3
  have hInv4 : ∀ x ∈ ss4, x.cls = .invisible := by cases hM4 with | nil hp => exact hp
  have hRunTrace :
      runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: (pre3 ++ s3 :: ss4)))) =
        runSteps ss4 (s3.next tr3) := by
    unfold runTrace tr3
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; rfl
  rw [hRunTrace]
  exact ⟨ek, mem_bobDoneBaseKeys_of_loggedAt (eventLoggedAt_runSteps_invisible_pph hInv4 hi), hek⟩

/-- Split 4 (`ev4Pph`, mutated `PreKeySignalMessage` with forged `identityKey`): refuted under
`CliSetupMatchesRealPinned`. -/
theorem not_nextEventCollides_ev4Pph_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3] ev4Pph := by
  have hp := pphRealPins_of_fits hfits
  have hKnown := knownBaseKeyOn_of_explains_ev0123_real hp.ha hp.hb hex
  have hikA_pub : pubBytes interp (secretBytes r 0) =
      x25519PubBytesFast PromotedPrekeyHeadersCli.setup.aliceId := by
    change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (secretBytes r 0)]).getD [] = _
    rw [hp.hsec0, ← pph_setup_eq_skr.1]
    exact interp_x25519Pub_real hp.hReal (by decide)
  intro hcol
  have hcmd : ev4Pph.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold NextEventCollides at hcol; rw [hcmd] at hcol
  rcases hcol with ⟨_, hbody⟩
  cases hinp : ev4Pph.input with
  | nil => have hp4 := parsePreKeyWire_ev4Pph; rw [hinp] at hp4; cases hp4
  | cons tag body =>
    rw [hinp] at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_parse, hcases⟩
    · have hp4 := parsePreKeyWire_ev4Pph
      rw [hinp, htag] at hp4; unfold parsePreKeyWire wireWhisperTag wirePrekeyTag at hp4; simp at hp4
    · have hp4 := parsePreKeyWire_ev4Pph
      rw [hinp] at hp4
      have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans hp4); subst hp_eq
      rcases hcases with ⟨_, _, hid_eq, _⟩ | ⟨hNotKnown, _⟩
      · rw [hikA_pub] at hid_eq; exact p_mut_idKey_ne_alice hid_eq
      · exact hNotKnown hKnown

private theorem no_runRejected_ev4Pph : ¬ RunRejected ev4Pph :=
  fun hRej => hRej _ (show ev4Pph.exit = some (0, _) from rfl)

/-- Unconditional refutation of `Explains` on `PromotedPrekeyHeadersCli.trace` under
`CliSetupMatchesRealPinned`. -/
theorem not_explains_promoEvents_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r) :
    ¬ Explains interp r S g ss vis PromotedPrekeyHeadersCli.trace := by
  have hp := pphRealPins_of_fits hfits
  have hikA_pub : pubBytes interp (secretBytes r 0) =
      x25519PubBytesFast PromotedPrekeyHeadersCli.setup.aliceId := by
    change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (secretBytes r 0)]).getD [] = _
    rw [hp.hsec0, ← pph_setup_eq_skr.1]
    exact interp_x25519Pub_real hp.hReal (by decide)
  intro hex
  rw [pphTrace_eq] at hex
  rcases hex with ⟨_, _, _, hM0⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hM1⟩ := matchesEventsAt_run_pph no_runRejected_ev0 hM0
  obtain ⟨_, _, _, _, _, _, _, _, _, hM2⟩ := matchesEventsAt_run_pph no_runRejected_ev1 hM1
  obtain ⟨_, _, _, _, _, _, _, _, _, hM3⟩ := matchesEventsAt_run_pph no_runRejected_ev2 hM2
  obtain ⟨_, _, _, _, _, _, _, _, _, hM4⟩ := matchesEventsAt_run_pph no_runRejected_ev3 hM3
  obtain ⟨pre4, s4, _, v4, _, _, _, _, hRun4, _⟩ := matchesEventsAt_run_pph no_runRejected_ev4Pph hM4
  set tr4 := runSteps pre4 _
  have hparty4 : ev4Pph.party = "bob" := rfl
  have hcmd4 : ev4Pph.cmd = ev3.cmd := rfl
  rcases hRun4 with ⟨_, hParty, hCmd, hPeer, hokS, _, hvEq, inp, drs, outs, hvCons, hbme, _⟩
  rw [hparty4] at hParty; rw [hcmd4] at hCmd
  rcases step_of_recv_bob hp.ha hParty hCmd hPeer with
    ⟨kh, regIdxA, mh, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, skIdx, pqIdx, spqrIdx, rfl⟩
  · unfold stepView at hvEq; simp only [hokS, ↓reduceIte] at hvEq
    unfold bobVis at hvEq; rw [List.cons_append, hvCons] at hvEq
    injection hvEq with hinp _; subst hinp
    rcases hbme with ⟨_, hpkr⟩
    obtain ⟨ek, ct, msg, hpr⟩ :
        ∃ ek ct msg, PreKeyRecvMatches interp r S g ev4Pph.input [ek, ct, msg] := by
      dsimp only at hpkr; unfold PreKeyRecvOpkMatches at hpkr
      split at hpkr
      · exact ⟨_, _, _, hpkr.1⟩
      · exact ⟨_, _, _, hpkr.1⟩
      · exact False.elim hpkr
    rcases hpr with ⟨p, hp_parse, _, _, _, _, _, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq
    change p_mut.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)) at hid_eq
    rw [hikA_pub] at hid_eq; exact p_mut_idKey_ne_alice hid_eq
  · unfold stepView at hvEq; simp only [hokS, ↓reduceIte, runWrapped_ev4Pph] at hvEq
    unfold decVis at hvEq
    have hok_run : ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).run tr4).1.isSome = true := by
      rwa [show (Step.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).ok tr4 =
        ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).run tr4).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
          ("bob", stIdx, msgIdx, pqIdx, spqrIdx) tr4] at hokS
    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hok_run
    obtain ⟨_, _, h1, _⟩ := run_bind_isSome hok_run
    rw [CompTrace.getLocalState_tr_snd] at h1
    obtain ⟨_, hmsg, _, _⟩ := run_bind_isSome h1
    obtain ⟨raw, hrawAt, _, _⟩ := receiveSignalMsg_some hmsg
    rw [getMessageSentAt_eq_of_at? hrawAt] at hvEq
    simp only [Option.map_some, Option.toList_some, ↓reduceIte, List.cons_append, hvCons] at hvEq
    injection hvEq with hinp _; subst hinp
    rcases hbme with ⟨_, _, p, _, hp_parse, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq; rw [hikA_pub] at hid_eq; exact p_mut_idKey_ne_alice hid_eq
  · unfold stepView at hvEq; simp only [hokS, ↓reduceIte, runWrapped_ev4Pph] at hvEq
    unfold decVis at hvEq
    have hok_run : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx spqrIdx).run tr4).1.isSome = true := by
      rwa [show (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx spqrIdx).ok tr4 =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx spqrIdx).run tr4).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          ("bob", stIdx, msgIdx, skIdx, pqIdx, spqrIdx) tr4] at hokS
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok_run
    obtain ⟨_, _, h1, _⟩ := run_bind_isSome hok_run
    rw [CompTrace.getLocalState_tr_snd] at h1
    obtain ⟨_, hmsg, _, _⟩ := run_bind_isSome h1
    obtain ⟨raw, hrawAt, _, _⟩ := receiveSignalMsg_some hmsg
    rw [getMessageSentAt_eq_of_at? hrawAt] at hvEq
    simp only [Option.map_some, Option.toList_some, ↓reduceIte, List.cons_append, hvCons] at hvEq
    injection hvEq with hinp _; subst hinp
    rcases hbme with ⟨_, _, p, _, hp_parse, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq; rw [hikA_pub] at hid_eq; exact p_mut_idKey_ne_alice hid_eq

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
