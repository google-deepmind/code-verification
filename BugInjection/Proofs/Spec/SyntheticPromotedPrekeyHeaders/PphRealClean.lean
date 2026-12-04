/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDag
public import BugInjection.Mutants.Synthetic.Bug06.Witness

/-!
# Real-Primitive Split 3, Split 4, and `¬ Explains` for `PromotedPrekeyHeadersCli`

Proves:
- `not_nextEventCollides_ev3_real` (Split 3: Bob's initial `PreKeySignalMessage` `c2` after
  `[.run ev0, .run ev1, .run ev2]`) under `CliSetupMatchesRealPinned` and `RealSpqrMatch`,
- `knownBaseKeyOn_of_explains_ev0123_real` (`o.ek` logged in `BobDone` on `ev3`),
- `not_nextEventCollides_ev4Mut_real` (Split 4: mutated `PreKeySignalMessage` with forged
  outer `identityKey` after `[.run ev0, .run ev1, .run ev2, .run ev3]`), and
- `not_explains_promoEvents_real` (unconditional refutation of `Explains` on the 5-event trace
  under `CliSetupMatchesRealPinned`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields wirePrekeyTag kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion spqrA2B spqrB2A lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection (fillFresh hexBytes)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberSk compKyberE1 compKyberCt1 compKyberCt1_length compKyberSs1)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (x25519PubBytesFast interp_x25519Pub_real
   gamma'_randTerm_nz gamma_randTerm_nz gamma_concat gamma_hmac_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Tests.Shared.Composed.Runs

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
    PromotedPrekeyHeadersCli.trace = [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4Pph] := by
  rfl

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

private theorem alicePubFast_eq_dagBytes27 :
    x25519PubBytesFast PromotedPrekeyHeadersCli.setup.aliceId = dagBytes 27 := by
  have ha : PromotedPrekeyHeadersCli.setup.aliceId = dagBytes 26 := by decide +kernel
  have h27 : realNodeOk157 27 = true := pph_nodes_ok 27 (by decide)
  unfold realNodeOk157 at h27
  have hop : pphOp 27 = .dhPk 26 := rfl
  have hb27 : pphBytes 27 = dagBytes 27 := rfl
  have hb26 : pphBytes 26 = dagBytes 26 := rfl
  rw [hop] at h27
  simp only [hb27, hb26, Bool.and_eq_true, beq_iff_eq] at h27
  rw [ha, ← x25519PubBytesFast443_eq, ← h27.2.2]

theorem p_mut_idKey_ne_alice :
    p_mut.identityKey.take 33 ≠ ecKey (x25519PubBytesFast PromotedPrekeyHeadersCli.setup.aliceId) := by
  rw [alicePubFast_eq_dagBytes27]
  decide +kernel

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

/-! ## 1. Extracted `ProtocolSetup` Pins under `CliSetupMatchesRealPinned` -/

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
    { hwf := hwf
      ha := ha
      hb := hb
      hopk := hopk
      hregA := hregA.trans heq.2.2.2.2.2.2.2.1
      hregB := hregB.trans heq.2.2.2.2.2.2.2.2.1
      hspkId := hspkId.trans heq.2.2.2.2.2.2.2.2.2.1
      hkpkId := hkpkId.trans heq.2.2.2.2.2.2.2.2.2.2
      hsec0 := hs0.trans heq.1
      hsec1 := hs1.trans heq.2.1
      hsec2 := hs2.trans heq.2.2.1
      hsec3 := hs3
      hsec4 := hs4
      hsec5 := hs5
      hspkSig := ho5.trans heq.2.2.2.1
      hpqpkPub := ho6.trans heq.2.2.2.2.1
      hpqpkSig := ho7.trans heq.2.2.2.2.2.1
      hkyberSec := hks.trans heq.2.2.2.2.2.2.1
      hc := hc
      hReal := hReal }

theorem setupTrace_eq_of_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) :
    setupTrace r = setupTrace r0 :=
  setupTrace_eq_of_parties hp.ha hp.hb hp.hopk

theorem setupRandomsAt_eq_of_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) :
    setupRandomsAt r = setupRandomsAt r0 := by
  unfold setupRandomsAt
  rw [setupTrace_eq_of_pins hp]

theorem setupPublic_eq_of_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) (k : Nat) :
    setupPublic r k = setupPublic r0 k := by
  unfold setupPublic setupSent
  rw [setupTrace_eq_of_pins hp]

theorem secretBytes_at_of_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) :
    r.fresh 0 32 = setup.aliceId ∧
    r.fresh 5 32 = setup.bobId ∧
    r.fresh 10 32 = setup.spk ∧
    r.fresh 11 64 = fillFresh 11 64 ∧
    r.fresh 16 64 = fillFresh 16 64 ∧
    r.fresh 17 64 = fillFresh 17 64 := by
  have h0 := hp.hsec0; have h1 := hp.hsec1; have h2 := hp.hsec2
  have h3 := hp.hsec3; have h4 := hp.hsec4; have h5 := hp.hsec5
  unfold secretBytes at h0 h1 h2 h3 h4 h5
  rw [setupRandomsAt_eq_of_pins hp, setupRandomsAt_r0_eq] at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem gamma'_rand_lt22_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) {ts sz : Nat} (ht : ts < 22) :
    gamma' interp S (gClean g) (randTerm ts sz) = gamma' interp S g (randTerm ts sz) := by
  by_cases hsz : sz = 0
  · subst hsz
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_randTerm_zero,
        Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_randTerm_zero]
  · rw [gamma'_randTerm_nz interp S (gClean g) hsz, gamma'_randTerm_nz interp S g hsz,
        gClean_σ_lt22 g ht]

private theorem gamma'_lit_eq_gClean_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (ba : ByteArray) :
    gamma' interp S (gClean g) (DY.Literal.literalToBytes ba) =
      gamma' interp S g (DY.Literal.literalToBytes ba) := by
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes,
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes]

private theorem gamma'_concat_eq_of_eq_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {a b : DY.Bytes}
    (ha : gamma' interp S g₁ a = gamma' interp S g₂ a)
    (hb : gamma' interp S g₁ b = gamma' interp S g₂ b) :
    gamma' interp S g₁ (DY.Concat.concat a b) = gamma' interp S g₂ (DY.Concat.concat a b) := by
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_concat,
      Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_concat, ha, hb]

private theorem gamma'_dhPk_eq_of_eq_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {s : DY.Bytes}
    (hs : gamma' interp S g₁ s = gamma' interp S g₂ s) :
    gamma' interp S g₁ (DY.DiffieHellman.dhPk s) =
      gamma' interp S g₂ (DY.DiffieHellman.dhPk s) := by
  unfold gamma'
  rw [show DY.DiffieHellman.dhPk s = ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp) (concretizeAll interp S g₂)]
  unfold DY.Libsignal.Composed.Refinement.concretizeDhPk
  dsimp only
  have hs' : DY.Bytes.rec (concretizeAll interp S g₁) s =
      DY.Bytes.rec (concretizeAll interp S g₂) s := hs
  rw [hs']

private theorem gamma'_kemPk_eq_of_eq_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {s : DY.Bytes}
    (hs : gamma' interp S g₁ s = gamma' interp S g₂ s) :
    gamma' interp S g₁ (DY.PQKem.kemPk s) = gamma' interp S g₂ (DY.PQKem.kemPk s) := by
  unfold gamma'
  rw [show DY.PQKem.kemPk s = ({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S) (concretizeAll interp S g₂)]
  unfold DY.Libsignal.Composed.Refinement.concretizeKemPk
  dsimp only
  have hs' : DY.Bytes.rec (concretizeAll interp S g₁) s =
      DY.Bytes.rec (concretizeAll interp S g₂) s := hs
  rw [hs']

private theorem gamma'_sign_eq_of_eq_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {sk n m : DY.Bytes}
    (hsk : gamma' interp S g₁ sk = gamma' interp S g₂ sk)
    (hn : gamma' interp S g₁ n = gamma' interp S g₂ n)
    (hm : gamma' interp S g₁ m = gamma' interp S g₂ m) :
    gamma' interp S g₁ (DY.Signature.sign sk n m) =
      gamma' interp S g₂ (DY.Signature.sign sk n m) := by
  unfold gamma'
  rw [show DY.Signature.sign sk n m = ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSign S) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSign S) (concretizeAll interp S g₂)]
  unfold DY.Libsignal.Composed.Refinement.concretizeSign
  dsimp only
  have hsk' : DY.Bytes.rec (concretizeAll interp S g₁) sk =
      DY.Bytes.rec (concretizeAll interp S g₂) sk := hsk
  have hn' : DY.Bytes.rec (concretizeAll interp S g₁) n =
      DY.Bytes.rec (concretizeAll interp S g₂) n := hn
  have hm' : DY.Bytes.rec (concretizeAll interp S g₁) m =
      DY.Bytes.rec (concretizeAll interp S g₂) m := hm
  rw [hsk', hn', hm']

theorem ghostAndSemMatchSetup_gClean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : PphRealPins interp r) (hc : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean g) := by
  refine ⟨?_, ?_, hc.2.2⟩
  · intro p hp_mem
    have hp_r0 : p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
      rwa [setupRandomsAt_eq_of_pins hp, setupRandomsAt_r0_eq] at hp_mem
    have hlt : p.1 < 22 := by
      rcases List.mem_cons.mp hp_r0 with rfl | h1
      · decide
      · rcases List.mem_cons.mp h1 with rfl | h2
        · decide
        · rcases List.mem_cons.mp h2 with rfl | h3
          · decide
          · rcases List.mem_cons.mp h3 with rfl | h4
            · decide
            · rcases List.mem_cons.mp h4 with rfl | h5
              · decide
              · rcases List.mem_singleton.mp h5 with rfl; decide
    rw [gClean_σ_lt22 g hlt]
    exact hc.1 p hp_mem
  · intro t ht
    have h1 := hc.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    suffices hEq : gamma' interp S (gClean g) t = gamma' interp S g t by
      unfold gamma at h1 ⊢; rw [hEq]; exact h1
    rcases ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm
      rw [setupPublic_eq_of_pins hp 5, setupPublic_r0_5]
      exact gamma'_sign_eq_of_eq_real S (gClean g) g (gamma'_rand_lt22_real S g (by decide))
        (gamma'_rand_lt22_real S g (by decide))
        (gamma'_concat_eq_of_eq_real S (gClean g) g (gamma'_lit_eq_gClean_real S g _)
          (gamma'_dhPk_eq_of_eq_real S (gClean g) g (gamma'_rand_lt22_real S g (by decide))))
    · unfold ProtocolSetup.pqpkPubTerm
      rw [setupPublic_eq_of_pins hp 6, setupPublic_r0_6]
      exact gamma'_kemPk_eq_of_eq_real S (gClean g) g (gamma'_rand_lt22_real S g (by decide))
    · unfold ProtocolSetup.pqpkSigTerm
      rw [setupPublic_eq_of_pins hp 7, setupPublic_r0_7]
      exact gamma'_sign_eq_of_eq_real S (gClean g) g (gamma'_rand_lt22_real S g (by decide))
        (gamma'_rand_lt22_real S g (by decide))
        (gamma'_concat_eq_of_eq_real S (gClean g) g (gamma'_lit_eq_gClean_real S g _)
          (gamma'_kemPk_eq_of_eq_real S (gClean g) g (gamma'_rand_lt22_real S g (by decide))))

theorem pphCleanHyp_64_0_of_realSpqr {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hp : PphRealPins interp r) (hcompat : GhostAndSemMatchSetup interp r S g)
    (hSpqr : RealSpqrMatch S)
    (hpt1 : randTerm 31 32 ∈ pts) (hpt2 : randTerm 38 32 ∈ pts) :
    PphCleanHyp interp S (gClean g) pts pqpkBClean
      (salt1Clean 64) (pqm1Clean 64) (salt2Clean 64 0) (pqm2Clean 64 0) ∧
    gamma interp S (gClean g) (salt2Clean 64 0) = dagBytes 23 ∧
    gamma interp S (gClean g)
      (DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)) = dagBytes 23 := by
  have hc' := ghostAndSemMatchSetup_gClean_real hp hcompat
  obtain ⟨hf0, hf5, hf10, hf11, hf16, hf17⟩ := secretBytes_at_of_pins hp
  have hmemR : ∀ p ∈ ([(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] : List (Nat × Nat)),
      p ∈ setupRandomsAt r := by
    intro p hp0; rwa [setupRandomsAt_eq_of_pins hp, setupRandomsAt_r0_eq]
  have hσ_0 : (gClean g).σ 0 32 = pphBytes 26 := by
    rw [hc'.1 (0, 32) (hmemR _ (by simp)), hf0]; decide +kernel
  have hσ_5 : (gClean g).σ 5 32 = pphBytes 29 := by
    rw [hc'.1 (5, 32) (hmemR _ (by simp)), hf5]; decide +kernel
  have hσ_10 : (gClean g).σ 10 32 = pphBytes 32 := by
    rw [hc'.1 (10, 32) (hmemR _ (by simp)), hf10]; decide +kernel
  have hσ_11 : (gClean g).σ 11 64 = pphBytes 34 := by
    rw [hc'.1 (11, 64) (hmemR _ (by simp)), hf11]; decide +kernel
  have hσ_16 : (gClean g).σ 16 64 = pphBytes 35 := by
    rw [hc'.1 (16, 64) (hmemR _ (by simp)), hf16]; decide +kernel
  have hσ_17 : (gClean g).σ 17 64 = pphBytes 36 := by
    rw [hc'.1 (17, 64) (hmemR _ (by simp)), hf17]; decide +kernel
  have hpqpk_gamma : (gamma' interp S (gClean g) pqpkBClean).bytes = pphBytes 25 := by
    have hpub := hc'.2.1 r.pqpkPubTerm (by simp)
    unfold ProtocolSetup.pqpkPubTerm at hpub
    rw [hp.hpqpkPub, setupPublic_eq_of_pins hp 6, setupPublic_r0_6] at hpub
    exact hpub.trans (by decide +kernel)
  have hpqsk_safe : PphSafeMemo interp S (gClean g) pts pqskBClean :=
    (pphTermAt_rand (id := 35) (by decide) rfl hσ_16).safeMemo
  have hpqpk_op : PphOpaqueAt interp S (gClean g) pts pqpkBClean 25 :=
    pphOpaqueAt_kemPk hpqpk_gamma hpqsk_safe
  have hw₀ : PphCleanHyp interp S (gClean g) pts pqpkBClean
      (DY.Libsignal.Composed.Refinement.litOf (pphBytes 21))
      (DY.Libsignal.Composed.Refinement.litOf (pphBytes 22))
      (DY.Libsignal.Composed.Refinement.litOf (pphBytes 23))
      (DY.Libsignal.Composed.Refinement.litOf (pphBytes 24)) :=
    { hc := hp.hc
      hReal := hp.hReal
      hσ_0_32 := hσ_0, hσ_5_32 := hσ_5, hσ_10_32 := hσ_10
      hσ_11_64 := hσ_11, hσ_16_64 := hσ_16, hσ_17_64 := hσ_17
      hσ_22_32 := rfl, hσ_23_32 := rfl, hσ_24_32 := rfl
      hσ_32_32 := by change List.take 32 ev1.coins = pphBytes 93; decide +kernel
      hσ_32_64 := by change List.take 64 ev1.coins = pphBytes 94; decide +kernel
      hσ_39_32 := by change List.take 32 ev2.coins = pphBytes 95; decide +kernel
      hσ_39_64 := by change List.take 64 ev2.coins = pphBytes 96; decide +kernel
      hσ_pt1 := rfl, hpt1_mem := hpt1
      hσ_pt2 := rfl, hpt2_mem := hpt2
      haddr := fun _ => rfl
      hzero := pphOpaqueAt_zeroKey
      hpqpk := hpqpk_op
      hsalt1 := pphOpaqueAt_litOf (by decide) (pphOp_lit_eq rfl (by decide +kernel))
      hpqm1 := pphOpaqueAt_litOf (by decide) (pphOp_lit_eq rfl (by decide +kernel))
      hsalt2 := pphOpaqueAt_litOf (by decide) (pphOp_lit_eq rfl (by decide +kernel))
      hpqm2 := pphOpaqueAt_litOf (by decide) (pphOp_lit_eq rfl (by decide +kernel)) }
  have hpqr_t := (pphTermAt_oClean hw₀).2.2.2.2
  have hpqr_g : gamma interp S (gClean g) oClean.keys.pqr = dagBytes 86 := hpqr_t.2.1
  obtain ⟨hsalt1, hpqm1, hsalt2, hpqm2, hck2⟩ := spqr_pins_64_0_of_realSpqr hSpqr hpqr_g
  have hspqr0_safe : PphSafeMemo interp S (gClean g) pts stA0Clean.spqr :=
    pphSafeMemo_spqrInit hpqr_t.safeMemo (pphSafeMemo_lit_short (by decide))
  obtain ⟨hc1_safe, hc2_safe⟩ := pphSafeMemo_coinsClean hw₀
  obtain ⟨hspqr1_safe, hsalt1_safe, hpqm1_safe⟩ :=
    pphSafeMemo_spqrSend hspqr0_safe (hc1_safe 64 (Or.inr (Or.inr rfl)))
  obtain ⟨_, hsalt2_safe, hpqm2_safe⟩ :=
    pphSafeMemo_spqrSend hspqr1_safe (hc2_safe 0 (Or.inl rfl))
  refine ⟨{ hw₀ with
    hsalt1 := ⟨hsalt1, (shape_eq_litOf_spqrSend_key_real _ _).trans (congrArg _ hsalt1), hsalt1_safe⟩
    hpqm1 := ⟨hpqm1, (shape_eq_litOf_spqrSend_msg_real _ _).trans (congrArg _ hpqm1), hpqm1_safe⟩
    hsalt2 := ⟨hsalt2, (shape_eq_litOf_spqrSend_key_real _ _).trans (congrArg _ hsalt2), hsalt2_safe⟩
    hpqm2 := ⟨hpqm2, (shape_eq_litOf_spqrSend_msg_real _ _).trans (congrArg _ hpqm2), hpqm2_safe⟩ },
    hsalt2, hck2⟩

/-! ## 2. Clean 3-Step Prefix Steps, Views, `storedStates`, and `Explains` -/

local macro "at?_localEncTr_pph" : tactic =>
  `(tactic| (dsimp only [localEncTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

noncomputable def s0CleanPph : Step :=
  .aliceStart "alice" "bob" 4 6 ⟨14, 15, 20, 21, none⟩

noncomputable def s1CleanPph (cl1 : Nat) : Step :=
  .messageEncrypt "alice" 30 cl1 33

noncomputable def s2CleanPph (cl2 : Nat) : Step :=
  .messageEncrypt "alice" 36 cl2 40

noncomputable def ss3CleanPph (cl1 cl2 : Nat) : List Step :=
  [s0CleanPph, s1CleanPph cl1, s2CleanPph cl2]

theorem s0CleanPph_runs :
    s0CleanPph.ok (setupTrace r0) = true ∧ s0CleanPph.next (setupTrace r0) = tr1Clean := by
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, registerIdentityTr, DY.Trace.length_eq_1]
  have hl2 : setupTr2.length = 10 := by unfold setupTr2 registerIdentityTr; simp [hl1]
  have hl3 : setupTr3.length = 16 := by unfold setupTr3 genSignedPrekeyTr; simp [hl2]
  have hat4 : (setupTrace r0).at? 4 =
      some (StP "alice" { kind := .identity, sk := ikASkClean }) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 registerIdentityTr
    dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    unfold setupTr1 registerIdentityTr; dsimp only
    rw [DY.Trace.length_eq_1]
    exact at?_append_eq_of_eq _ _ (by simp only [DY.Trace.length_eq_1, length_append_entry])
  have hat6 : (setupTrace r0).at? 6 =
      some (EvP (.IdentityRegistered "bob" ikBPkClean (DY.Signature.vk ikBSkClean) true)) := by
    rw [setupTrace_r0_eq]
    unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)])
    unfold setupTr2 registerIdentityTr; dsimp only; rw [hl1]
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    exact at?_append_eq_of_eq _ _ (by simp only [hl1, length_append_entry])
  have hat14 : (setupTrace r0).at? 14 = some (NetE spkBPkClean) := by
    rw [setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  have hat15 : (setupTrace r0).at? 15 = some (NetE (setupPublic r0 5)) := by
    rw [setupPublic_r0_5, setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  have hat20 : (setupTrace r0).at? 20 = some (NetE pqpkBClean) := by
    rw [setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
  have hat21 : (setupTrace r0).at? 21 = some (NetE (setupPublic r0 7)) := by
    rw [setupPublic_r0_7, setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
  have hv_spk : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeEC spkBPkClean) (setupPublic r0 5) = true := by
    rw [setupPublic_r0_5]; exact DY.Signature.verify_sign _ _ _
  have hv_pq : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeKEM pqpkBClean) (setupPublic r0 7) = true := by
    rw [setupPublic_r0_7]; exact DY.Signature.verify_sign _ _ _
  have hlow : DY.X25519.x25519LowOrder spkBPkClean = false := by
    change DY.X25519.x25519LowOrder (DY.DiffieHellman.dhPk spkBSkClean) = false
    have hv_var : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    have hv_lit : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.Literal.Literal.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
        ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    unfold DY.X25519.x25519LowOrder DY.X25519.normalizeX25519Key
    simp only [DY.Literal.bytesToLiteral]
    rw [hv_var, hv_lit]
  have hrun := Runs.aliceStart (h := (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    hat4 hat6 hat14 hat15 hat20 hat21 hv_spk hv_pq rfl hlow
  have hok_eq := stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles)) (setupTrace r0)
  have hnext_eq := stepIn_next DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles)) (setupTrace r0)
  have h1 : ((DY.Libsignal.Composed.aliceStart "alice" "bob" 4 6 ⟨14, 15, 20, 21, none⟩).run (setupTrace r0)).1.isSome = true := by
    rw [hrun.1]; rfl
  exact ⟨hok_eq.trans h1, hnext_eq.trans hrun.2⟩

private theorem messageEncrypt_clean_runs_pph {tr : ExecTrace} {me : DY.Participant}
    {stIdx cl pqIdx : Nat} {st : TRState}
    (hst : (tr.at? stIdx : Option CompTrace.TRStEntry) = some (CompTrace.TRStE me st))
    (hns : st.ns ≠ DY.Libsignal.TripleRatchet.u32Max)
    (hpq : pqIdx = tr.length + 2) :
    (Step.messageEncrypt me stIdx cl pqIdx).ok tr = true ∧
    (Step.messageEncrypt me stIdx cl pqIdx).next tr =
      localEncTr tr me stIdx cl st (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
  have hok_eq := stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr
  have hnext_eq := stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stIdx, cl, pqIdx) tr
  set pqSalt := (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
  have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE pqSalt)).at? pqIdx = some (NetE pqSalt) := by
    subst hpq
    exact at?_append_eq_of_eq _ _ (by simp only [RndE, length_append_entry])
  have hrun : Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx) tr
      (tr.length + 6) (localEncTr tr me stIdx cl st pqSalt) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    refine Runs.bind (Runs.getLocalState hst) ?_
    refine Runs.bind (Runs.guard _ hns) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    dsimp only
    have hr1 : rnd (tr.length + 1) cl = randTerm (tr.length + 1) cl := rfl
    have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := length_append_entry tr _
    rw [hl1, hr1]
    refine Runs.bind (Runs.sendMessage _ _) ?_
    refine Runs.bind (Runs.receiveMessage hpq_at) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_
    have hdone := Runs.sendMessage
      ((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE cl)).append
        (CompTrace.NetE pqSalt)).append
        (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)))).append
        (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
          (kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
        (CompTrace.TRStE me (localEncState st (randTerm (tr.length + 1) cl))))
      (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt (randTerm tr.length 32))
    have hlen6 : ((((((tr.append (CompTrace.RndE 32)).append (CompTrace.RndE cl)).append
        (CompTrace.NetE pqSalt)).append
        (CompTrace.TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)))).append
        (CompTrace.TREvE (.MessageKey (st.sessionInfo me) .sender
          (kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
        (CompTrace.TRStE me (localEncState st (randTerm (tr.length + 1) cl)))).length = tr.length + 6 := by
      simp only [length_append_entry]
    rw [hlen6] at hdone
    exact hdone
  have h1 : ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).1.isSome = true := by
    rw [hrun.1]; rfl
  exact ⟨hok_eq.trans h1, hnext_eq.trans hrun.2⟩

theorem s1CleanPph_runs (cl1 : Nat) :
    (s1CleanPph cl1).ok tr1Clean = true ∧ (s1CleanPph cl1).next tr1Clean = tr2Clean cl1 := by
  have hst : (tr1Clean.at? 30 : Option CompTrace.TRStEntry) = some (CompTrace.TRStE "alice" stA0Clean) := by
    unfold tr1Clean localAliceStartTr stA0Clean
    exact at?_append_eq_of_eq _ _ (by simp [setupTrace_r0_len])
  have h := messageEncrypt_clean_runs_pph (cl := cl1) (pqIdx := 33) hst (by decide)
    (by rw [tr1Clean_len])
  simpa [s1CleanPph, tr2Clean, salt1Clean, coins1Clean, tr1Clean_len] using h

theorem s2CleanPph_runs (cl1 cl2 : Nat) :
    (s2CleanPph cl2).ok (tr2Clean cl1) = true ∧ (s2CleanPph cl2).next (tr2Clean cl1) = tr3Clean cl1 cl2 := by
  have hst : ((tr2Clean cl1).at? 36 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "alice" (stA1Clean cl1)) := by
    have h36 : 36 = tr1Clean.length + 5 := by rw [tr1Clean_len]
    rw [h36]; unfold tr2Clean stA1Clean coins1Clean
    have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
    rw [h32]; at?_localEncTr_pph
  have hns : (stA1Clean cl1).ns ≠ DY.Libsignal.TripleRatchet.u32Max := by
    change (1 : UInt32) ≠ DY.Libsignal.TripleRatchet.u32Max; decide
  have h := messageEncrypt_clean_runs_pph (cl := cl2) (pqIdx := 40) hst hns
    (by rw [tr2Clean_len])
  have h39 : (tr2Clean cl1).length + 1 = 39 := by rw [tr2Clean_len]
  have hs : (DY.Spqr.spqrSend (stA1Clean cl1).spqr (randTerm ((tr2Clean cl1).length + 1) cl2)).2.1 =
      salt2Clean cl1 cl2 := by rw [h39]; rfl
  rw [hs] at h
  exact h

theorem runTrace_ss3CleanPph {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) (cl1 cl2 : Nat) :
    runTrace r (ss3CleanPph cl1 cl2) = tr3Clean cl1 cl2 := by
  unfold runTrace ss3CleanPph
  rw [setupTrace_eq_of_pins hp]
  dsimp only [runSteps]
  rw [s0CleanPph_runs.2, (s1CleanPph_runs cl1).2, (s2CleanPph_runs cl1 cl2).2]

theorem honestSaltsOf_ss3CleanPph {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) (cl1 cl2 : Nat) :
    honestSaltsOf r (ss3CleanPph cl1 cl2) = [DY.Spqr.zeroKey, salt1Clean cl1, salt2Clean cl1 cl2] := by
  unfold honestSaltsOf ss3CleanPph
  rw [setupTrace_eq_of_pins hp]
  rw [honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_1]
  rw [s0CleanPph_runs.2, (s1CleanPph_runs cl1).2]
  have hp0 : s0CleanPph.publishedSpqrKey? (setupTrace r0) = none := rfl
  have hp1 : (s1CleanPph cl1).publishedSpqrKey? tr1Clean = some (salt1Clean cl1) := by
    have hnext1 := (s1CleanPph_runs cl1).2
    dsimp only [s1CleanPph] at hnext1 ⊢
    unfold Step.publishedSpqrKey? encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx
    dsimp only
    rw [hnext1, tr1Clean_len]
    simp only [show ¬ (33 = 31 + 3) by decide, ↓reduceIte, DY.Trace.getMessageSentAt_eq_1]
    have hat : ((tr2Clean cl1).at? 33 : Option DY.Network.ExecEntryT) =
        some (CompTrace.NetE (salt1Clean cl1)) := by
      have h33 : 33 = tr1Clean.length + 2 := by rw [tr1Clean_len]
      rw [h33]; unfold tr2Clean salt1Clean coins1Clean
      have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
      rw [h32]; at?_localEncTr_pph
    simp [hat, CompTrace.NetE]
  have hp2 : (s2CleanPph cl2).publishedSpqrKey? (tr2Clean cl1) = some (salt2Clean cl1 cl2) := by
    have hnext2 := (s2CleanPph_runs cl1 cl2).2
    dsimp only [s2CleanPph] at hnext2 ⊢
    unfold Step.publishedSpqrKey? encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx
    dsimp only
    rw [hnext2, tr2Clean_len]
    simp only [show ¬ (40 = 38 + 3) by decide, ↓reduceIte, DY.Trace.getMessageSentAt_eq_1]
    have hat : ((tr3Clean cl1 cl2).at? 40 : Option DY.Network.ExecEntryT) =
        some (CompTrace.NetE (salt2Clean cl1 cl2)) := by
      have h40 : 40 = (tr2Clean cl1).length + 2 := by rw [tr2Clean_len]
      rw [h40]; unfold tr3Clean salt2Clean coins2Clean
      have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
      rw [h39]; at?_localEncTr_pph
    simp [hat, CompTrace.NetE]
  simp [hp0, hp1, hp2]

noncomputable def vis3CleanPph (cl1 cl2 : Nat) : List VisEntry :=
  stepView s0CleanPph (setupTrace r0) (runWrapped ev0) ++
  stepView (s1CleanPph cl1) tr1Clean (runWrapped ev1) ++
  stepView (s2CleanPph cl2) (tr2Clean cl1) (runWrapped ev2)

private theorem filterMap_congr_pph {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (.head _), filterMap_congr_pph (fun y hy => h y (.tail _ hy))]

theorem pendingPreKey_tr1Clean_pph :
    pendingPreKey tr1Clean 30 = some (oClean.ek, oClean.ct) := by
  have hat30 : tr1Clean.getLocalStateAt TRState 30 = some ⟨"alice", stA0Clean⟩ := by
    unfold DY.ExecTrace.getLocalStateAt tr1Clean stA0Clean
    have h : ((localAliceStartTr (setupTrace r0) "alice" "bob" oClean).at? 30 : Option CompTrace.TRStEntry) =
        some (CompTrace.TRStE "alice" (localAliceStartState (setupTrace r0) "bob" oClean)) := by
      unfold localAliceStartTr
      exact at?_append_eq_of_eq _ _ (by simp only [setupTrace_r0_len, length_append_entry])
    rw [h]; rfl
  have htr_ev : ∀ j < 30, (tr1Clean.at? j : Option CompTrace.TREntry) =
      if j = 28 then some (CompTrace.TREvE (.InitSession "alice" "bob"
        (DY.DiffieHellman.dhPk (randTerm 24 32)) oClean.spk))
      else none := by
    intro j hj
    unfold tr1Clean localAliceStartTr
    rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]
    by_cases hj28 : j = 28
    · subst hj28; simp only [↓reduceIte]
      have heq : ((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
          (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
          (CompTrace.NetE oClean.ct)).append
          (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
          (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).at? 28 =
          some (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk)) := by
        refine at?_append_eq_of_eq _ _ ?_
        have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega
      rw [heq, setupTrace_r0_len]
    · simp only [hj28, ↓reduceIte]
      by_cases hj29 : j = 29
      · subst hj29
        exact Symbolic.Swarm.CREF.at?_ge_length _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [setupTrace_r0_eq]
        unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
        repeat rw [at?_append_other_eq _ _ rfl]
        exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
          (by simp [DY.Trace.length_eq_1])
  have hdecF : sessionHasDecrypted tr1Clean (stA0Clean.sessionInfo "alice") 30 = false := by
    unfold sessionHasDecrypted; rw [List.any_eq_false]; intro j hj
    simp only [DY.Trace.getEventAt_eq_1, htr_ev j (List.mem_range.mp hj)]
    split_ifs <;> simp
  have hpq27 : tr1Clean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 27 =
      some (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (setupTrace r0) "alice" "bob" oClean).2.2.2.2.2.1
    rw [setupTrace_r0_len] at hp; exact hp
  have hce_only : ∀ i < 31, tr1Clean.getEventAt DY.Libsignal.Composed.ComposedEvent i =
      if i = 29 then some (.HandshakeSession (stA0Clean.sessionInfo "alice") 27) else none := by
    intro i hi
    simp only [DY.Trace.getEventAt_eq_1]
    have hat : (tr1Clean.at? i : Option CompTrace.CEntry) =
        if i = 29 then some (CompTrace.CEvE (.HandshakeSession (stA0Clean.sessionInfo "alice") 27))
        else none := by
      unfold tr1Clean localAliceStartTr stA0Clean
      rw [at?_append_other_eq _ _ rfl]
      by_cases h29 : i = 29
      · subst h29; simp only [↓reduceIte]
        have heq : (((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
            (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
            (CompTrace.NetE oClean.ct)).append
            (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
            (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).append
            (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5)))).at? 29 =
            some (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5))) := by
          refine at?_append_eq_of_eq _ _ ?_
          have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega
        rw [heq, setupTrace_r0_len]
      · simp only [h29, ↓reduceIte]
        by_cases h30 : i = 30
        · subst h30
          exact Symbolic.Swarm.CREF.at?_ge_length _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
          rw [setupTrace_r0_eq]
          unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
          repeat rw [at?_append_other_eq _ _ rfl]
          exact Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
            (by simp [DY.Trace.length_eq_1])
    rw [hat]; split_ifs <;> rfl
  unfold pendingPreKey; rw [hat30]; dsimp only; rw [hdecF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold sessionHandshakeEvents; rw [tr1Clean_len]
  refine (congrArg (List.findSome? _) (filterMap_congr_pph (g := fun i =>
    if i = 29 then some (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys)
    else none) fun i hi => ?_)).trans rfl
  rw [hce_only i (List.mem_range.mp hi)]
  by_cases hx : i = 29 <;> simp [hx, hpq27]

theorem pendingPreKey_tr2Clean_pph (cl1 : Nat) :
    pendingPreKey (tr2Clean cl1) 36 = some (oClean.ek, oClean.ct) := by
  have hat36 : (tr2Clean cl1).getLocalStateAt TRState 36 = some ⟨"alice", stA1Clean cl1⟩ := by
    unfold DY.ExecTrace.getLocalStateAt
    have h36 : 36 = tr1Clean.length + 5 := by rw [tr1Clean_len]
    have h : ((tr2Clean cl1).at? 36 : Option CompTrace.TRStEntry) =
        some (CompTrace.TRStE "alice" (stA1Clean cl1)) := by
      rw [h36]; unfold tr2Clean stA1Clean coins1Clean
      have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
      rw [h32]; at?_localEncTr_pph
    rw [h]; rfl
  have hsinfo : (stA1Clean cl1).sessionInfo "alice" = stA0Clean.sessionInfo "alice" := rfl
  have hdec2F : sessionHasDecrypted (tr2Clean cl1) (stA0Clean.sessionInfo "alice") 36 = false := by
    unfold sessionHasDecrypted; rw [List.any_eq_false]; intro j hj
    have hj36 : j < 36 := List.mem_range.mp hj
    simp only [DY.Trace.getEventAt_eq_1]
    by_cases hj30 : j < 30
    · have hlt : j < tr1Clean.length := by rw [tr1Clean_len]; omega
      have hat : ((tr2Clean cl1).at? j : Option CompTrace.TREntry) = (tr1Clean.at? j : Option CompTrace.TREntry) := by
        unfold tr2Clean localEncTr
        repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
        exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt
      rw [hat]; unfold tr1Clean localAliceStartTr
      rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl]
      by_cases hj28 : j = 28
      · subst hj28
        have heq : ((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
            (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
            (CompTrace.NetE oClean.ct)).append
            (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
            (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).at? 28 =
            some (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk)) := by
          refine at?_append_eq_of_eq _ _ ?_
          have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega
        rw [heq]; simp
      · by_cases hj29 : j = 29
        · subst hj29
          rw [Symbolic.Swarm.CREF.at?_ge_length _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]; simp
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
            (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [setupTrace_r0_eq]
          unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])]; simp
    · have hcases : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · have hlt : 30 < tr1Clean.length := by rw [tr1Clean_len]; decide
        have hat : ((tr2Clean cl1).at? 30 : Option CompTrace.TREntry) = (tr1Clean.at? 30 : Option CompTrace.TREntry) := by
          unfold tr2Clean localEncTr
          repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
          exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt
        rw [hat]; unfold tr1Clean localAliceStartTr; rw [at?_append_other_eq _ _ rfl]
        rw [Symbolic.Swarm.CREF.at?_ge_length _ (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]; simp
      · have t : ((tr2Clean cl1).at? 31 : Option CompTrace.TREntry) = none := by
          rw [show 31 = tr1Clean.length from tr1Clean_len.symm]; unfold tr2Clean; at?_localEncTr_pph
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 32 : Option CompTrace.TREntry) = none := by
          rw [show 32 = tr1Clean.length + 1 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_pph
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 33 : Option CompTrace.TREntry) = none := by
          rw [show 33 = tr1Clean.length + 2 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_pph
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 34 : Option CompTrace.TREntry) =
            some (CompTrace.TREvE (.Sent "alice" "bob" (DY.DiffieHellman.dhPk stA0Clean.dhs) 0 (randTerm tr1Clean.length 32))) := by
          rw [show 34 = tr1Clean.length + 3 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_pph
        rw [t]; simp
      · have t : ((tr2Clean cl1).at? 35 : Option CompTrace.TREntry) =
            some (CompTrace.TREvE (.MessageKey (stA0Clean.sessionInfo "alice") .sender (kdfCk stA0Clean.cks).2 (salt1Clean cl1) 0 stA0Clean.rIdx 30)) := by
          rw [show 35 = tr1Clean.length + 4 by rw [tr1Clean_len]]; unfold tr2Clean; at?_localEncTr_pph
        rw [t]; simp
  have hpq27 : (tr2Clean cl1).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 27 =
      some (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (setupTrace r0) "alice" "bob" oClean).2.2.2.2.2.1
    rw [setupTrace_r0_len] at hp
    simp only [DY.Trace.getEventAt_eq_1] at hp ⊢
    have hat : ((tr2Clean cl1).at? 27 : Option CompTrace.PQXDHEntry) =
        (tr1Clean.at? 27 : Option CompTrace.PQXDHEntry) := by
      unfold tr2Clean localEncTr; repeat rw [at?_append_other_eq _ _ rfl]
    rw [hat]; exact hp
  have hce2_only : ∀ i < 38, (tr2Clean cl1).getEventAt DY.Libsignal.Composed.ComposedEvent i =
      if i = 29 then some (.HandshakeSession (stA0Clean.sessionInfo "alice") 27) else none := by
    intro i hi
    simp only [DY.Trace.getEventAt_eq_1]
    have hat0 : ((tr2Clean cl1).at? i : Option CompTrace.CEntry) =
        (tr1Clean.at? i : Option CompTrace.CEntry) := by
      unfold tr2Clean localEncTr; repeat rw [at?_append_other_eq _ _ rfl]
    rw [hat0]; unfold tr1Clean localAliceStartTr stA0Clean; rw [at?_append_other_eq _ _ rfl]
    by_cases h29 : i = 29
    · subst h29; simp only [↓reduceIte]
      have heq : (((((((((setupTrace r0).append (CompTrace.RndE 32)).append (CompTrace.RndE 32)).append
          (CompTrace.RndE 32)).append (CompTrace.NetE oClean.ek)).append
          (CompTrace.NetE oClean.ct)).append
          (CompTrace.PQEvE (.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys))).append
          (CompTrace.TREvE (.InitSession "alice" "bob" (DY.DiffieHellman.dhPk (randTerm ((setupTrace r0).length + 2) 32)) oClean.spk))).append
          (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5)))).at? 29 =
          some (CompTrace.CEvE (.HandshakeSession ((localAliceStartState (setupTrace r0) "bob" oClean).sessionInfo "alice") ((setupTrace r0).length + 5))) := by
        refine at?_append_eq_of_eq _ _ ?_
        have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega
      rw [heq, setupTrace_r0_len]
    · simp only [h29, ↓reduceIte]
      by_cases hge30 : 30 ≤ i
      · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
      · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
          (by have hlen0 := setupTrace_r0_len; simp only [length_append_entry]; omega)]
        rw [setupTrace_r0_eq]
        unfold setupTr0 genPQPrekeyTr setupTr3 genSignedPrekeyTr setupTr2 setupTr1 registerIdentityTr
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])]
  unfold pendingPreKey; rw [hat36]; dsimp only; rw [hsinfo, hdec2F]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold sessionHandshakeEvents; rw [tr2Clean_len]
  refine (congrArg (List.findSome? _) (filterMap_congr_pph (g := fun i =>
    if i = 29 then some (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone "alice" "bob" oClean.ikA oClean.ikB oClean.spk oClean.pqpk oClean.opk oClean.ek oClean.ct oClean.keys)
    else none) fun i hi => ?_)).trans rfl
  rw [hce2_only i (List.mem_range.mp hi)]
  by_cases hx : i = 29 <;> simp [hx, hpq27]

theorem stepView_s0CleanPph_eq :
    stepView s0CleanPph (setupTrace r0) (runWrapped ev0) =
      { kind := .recv,
        terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]) := by
  unfold stepView
  simp only [s0CleanPph_runs.1, ↓reduceIte, s0CleanPph_runs.2]
  dsimp only [s0CleanPph]; unfold tr1Clean
  rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr, setupTrace_r0_len]
  have hrec : received (setupTrace r0) [14, 15, 20, 21] =
      [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7] := by
    have hl1 : setupTr1.length = 5 := by simp [setupTr1, registerIdentityTr, DY.Trace.length_eq_1]
    have hl2 : setupTr2.length = 10 := by unfold setupTr2 registerIdentityTr; simp [hl1]
    have hl3 : setupTr3.length = 16 := by unfold setupTr3 genSignedPrekeyTr; simp [hl2]
    have h14 : (setupTrace r0).getMessageSentAt 14 = some spkBPkClean := by
      simp only [DY.Trace.getMessageSentAt_eq_1]
      rw [setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only
      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
      unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
      rw [at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])]; rfl
    have h15 : (setupTrace r0).getMessageSentAt 15 = some (setupPublic r0 5) := by
      simp only [DY.Trace.getMessageSentAt_eq_1]
      rw [setupPublic_r0_5, setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only
      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
      unfold setupTr3 genSignedPrekeyTr; dsimp only; rw [hl2]
      rw [at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])]; rfl
    have h20 : (setupTrace r0).getMessageSentAt 20 = some pqpkBClean := by
      simp only [DY.Trace.getMessageSentAt_eq_1]
      rw [setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
      rw [at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])]; rfl
    have h21 : (setupTrace r0).getMessageSentAt 21 = some (setupPublic r0 7) := by
      simp only [DY.Trace.getMessageSentAt_eq_1]
      rw [setupPublic_r0_7, setupTrace_r0_eq]; unfold setupTr0 genPQPrekeyTr; dsimp only; rw [hl3]
      rw [at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])]; rfl
    simp [received, h14, h15, h20, h21]
  change ({ kind := .recv, terms := received (setupTrace r0) [14, 15, 20, 21], layout := .bundle, anchor := none } : VisEntry) :: _ = _
  rw [hrec]

theorem stepView_s1CleanPph_eq (cl1 : Nat) :
    stepView (s1CleanPph cl1) tr1Clean (runWrapped ev1) =
      (⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m1Clean cl1], .preKeySend, none⟩]) := by
  unfold stepView
  simp only [(s1CleanPph_runs cl1).1, ↓reduceIte, (s1CleanPph_runs cl1).2]
  dsimp only [s1CleanPph]; unfold tr2Clean
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr1Clean_len, runWrapped_ev1_fast]
  unfold encDraws encSendEntry
  rw [lastSent_localEncTr, tr1Clean_len, pendingPreKey_tr1Clean_pph]; rfl

theorem stepView_s2CleanPph_eq (cl1 cl2 : Nat) :
    stepView (s2CleanPph cl2) (tr2Clean cl1) (runWrapped ev2) =
      (⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeySend, none⟩]) := by
  unfold stepView
  simp only [(s2CleanPph_runs cl1 cl2).1, ↓reduceIte, (s2CleanPph_runs cl1 cl2).2]
  dsimp only [s2CleanPph]; unfold tr3Clean
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr2Clean_len, runWrapped_ev2_fast]
  unfold encDraws encSendEntry
  rw [lastSent_localEncTr, tr2Clean_len, pendingPreKey_tr2Clean_pph]; rfl

theorem plaintextTerms_vis3CleanPph (cl1 cl2 : Nat) :
    plaintextTerms (vis3CleanPph cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis3CleanPph
  rw [stepView_s0CleanPph_eq, stepView_s1CleanPph_eq, stepView_s2CleanPph_eq]
  have hv0 : List.filter (·.kind == .pt)
      (({ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
          layout := .bundle, anchor := none } : VisEntry) :: rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++ [({ rngEntry (randTerm 24 32) with anchor := some 27 } : VisEntry)])) = [] := by
    rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · simp
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · simp [rngEntry]
      · rcases List.mem_append.mp hw2 with hkc | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
        · rcases List.mem_singleton.mp hdhs with rfl; simp [rngEntry]
  have hv1 : ((⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m1Clean cl1], .preKeySend, none⟩])).filter (·.kind == .pt) =
      [(⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry)] := by
    simp only [List.filter_cons, show (VisEventKind.pt == VisEventKind.pt) = true from rfl, ↓reduceIte]
    congr 1; rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_append.mp hw with hrng | hse
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; simp [rngEntry]
    · rcases List.mem_singleton.mp hse with rfl; simp
  have hv2 : ((⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeySend, none⟩])).filter (·.kind == .pt) =
      [(⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry)] := by
    simp only [List.filter_cons, show (VisEventKind.pt == VisEventKind.pt) = true from rfl, ↓reduceIte]
    congr 1; rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_append.mp hw with hrng | hse
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; simp [rngEntry]
    · rcases List.mem_singleton.mp hse with rfl; simp
  rw [List.filter_append, List.filter_append, hv0, hv1, hv2]; rfl

theorem sendTerms_vis3CleanPph (cl1 cl2 : Nat) :
    ((vis3CleanPph cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis3CleanPph
  rw [stepView_s0CleanPph_eq, stepView_s1CleanPph_eq, stepView_s2CleanPph_eq]
  have hv0 : List.filter (·.kind == .send)
      (({ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
          layout := .bundle, anchor := none } : VisEntry) :: rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++ [({ rngEntry (randTerm 24 32) with anchor := some 27 } : VisEntry)])) = [] := by
    rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · simp
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · simp [rngEntry]
      · rcases List.mem_append.mp hw2 with hkc | hdhs
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; simp
        · rcases List.mem_singleton.mp hdhs with rfl; simp [rngEntry]
  have hf1 : ((⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)).filter (·.kind == .send) = [] := by
    rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_cons.mp hw with rfl | hmr
    · simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmr; simp [rngEntry]
  have hf2 : ((⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)).filter (·.kind == .send) = [] := by
    rw [List.filter_eq_nil_iff]; intro w hw
    rcases List.mem_cons.mp hw with rfl | hmr
    · simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmr; simp [rngEntry]
  rw [List.filter_append, List.filter_append, hv0, List.nil_append, List.flatMap_append]
  rw [show (⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m1Clean cl1], .preKeySend, none⟩]) =
      ((⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
        ([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m1Clean cl1], .preKeySend, none⟩] from List.cons_append ..]
  rw [show (⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeySend, none⟩]) =
      ((⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
        ([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeySend, none⟩] from List.cons_append ..]
  rw [List.filter_append, hf1, List.nil_append, List.filter_append, hf2, List.nil_append]
  rfl

private theorem filterMap_newIndices_trSt_append_pph {E : Type} [DY.ExecTraceTypes.Has E]
    (tr0 tr : ExecTrace) (e : E) (hle : tr0.length ≤ tr.length) :
    (newIndices tr0 (tr.append e)).filterMap (ExecTrace.getLocalStateAt TRState (tr.append e)) =
      (newIndices tr0 tr).filterMap (ExecTrace.getLocalStateAt TRState tr) ++
        match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
            Option CompTrace.TRStEntry) with
        | none => []
        | some entry => [entry.st] := by
  have hcongr : ∀ (l : List Nat) (f g : Nat → Option (DY.PersistentLocalState.LocalState TRState)),
      (∀ i ∈ l, f i = g i) → l.filterMap f = l.filterMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hfg x (.head _), ih (fun i hi => hfg i (.tail _ hi))]
  have hni : newIndices tr0 (tr.append e) = newIndices tr0 tr ++ [tr.length] := by
    unfold newIndices
    have hsub : (tr.append e : ExecTrace).length - tr0.length = (tr.length - tr0.length) + 1 := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    rw [hsub, List.range'_concat]; simp [Nat.add_sub_of_le hle]
  rw [hni, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  congr 1
  · refine hcongr _ _ _ fun i hi => ?_
    unfold newIndices at hi; simp only [List.mem_range'_1] at hi
    have hlt : i < tr.length := by omega
    have hlt2 : i < (tr.append e : ExecTrace).length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    unfold ExecTrace.getLocalStateAt
    simp only [DY.Trace.at?, hlt, hlt2, ↓reduceDIte,
      DY.Trace.at_le tr (tr.append e) i hlt (DY.Trace.append_le tr e)]
  · unfold ExecTrace.getLocalStateAt
    simp only [DY.Trace.at?, DY.Trace.append_eq_1,
      DY.Trace.length_eq_2, Nat.lt_succ_self, ↓reduceDIte,
      DY.Trace.at_eq_2]
    cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) <;> rfl

theorem storedStates_tr3Clean_eq_pph (cl1 cl2 : Nat) :
    storedStates r0 (tr3Clean cl1 cl2) =
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean cl1⟩, ⟨"alice", stA2Clean cl1 cl2⟩] := by
  have hself : (newIndices (setupTrace r0) (setupTrace r0)).filterMap
      (ExecTrace.getLocalStateAt TRState (setupTrace r0)) = [] := by simp [newIndices]
  have hstep : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
      (h : (setupTrace r0).length ≤ tr.length),
      (newIndices (setupTrace r0) (tr.append e)).filterMap
        (ExecTrace.getLocalStateAt TRState (tr.append e)) =
      (newIndices (setupTrace r0) tr).filterMap
        (ExecTrace.getLocalStateAt TRState tr) ++
        match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
            Option CompTrace.TRStEntry) with
        | none => []
        | some entry => [entry.st] :=
    fun tr e h => filterMap_newIndices_trSt_append_pph (setupTrace r0) tr e h
  have htrst : ∀ p st,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.TRStE p st) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [⟨p, st⟩] := fun _ _ => rfl
  have hrnd : ∀ n,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.RndE n) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [] := fun _ => rfl
  have hnet : ∀ m,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.NetE m) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [] := fun _ => rfl
  have hpq : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.PQEvE ev) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [] := fun _ => rfl
  have htr : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.TREvE ev) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [] := fun _ => rfl
  have hce : ∀ ev,
      (match (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (CompTrace.CEvE ev) : ExecTrace.Entry) :
          Option CompTrace.TRStEntry) with
       | none => []
       | some entry => [entry.st]) = [] := fun _ => rfl
  unfold storedStates tr3Clean
  have hlen2 := tr2Clean_len cl1
  unfold localEncTr; dsimp only
  repeat rw [hstep _ _ (by have hlen1 := tr1Clean_len; simp (config := { failIfUnchanged := false }) only [tr2Clean, tr1Clean, localEncTr, localAliceStartTr, DY.Trace.append_eq_1, DY.Trace.length_eq_2, setupTrace_r0_len]; omega)]
  unfold tr2Clean
  have hlen1 := tr1Clean_len
  unfold localEncTr; dsimp only
  repeat rw [hstep _ _ (by simp (config := { failIfUnchanged := false }) only [tr1Clean, localAliceStartTr, DY.Trace.append_eq_1, DY.Trace.length_eq_2, setupTrace_r0_len]; omega)]
  unfold tr1Clean localAliceStartTr; dsimp only
  repeat rw [hstep _ _ (by simp (config := { failIfUnchanged := false }) only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, setupTrace_r0_len]; omega)]
  rw [hself]
  simp only [htrst, hrnd, hnet, hpq, htr, hce, List.append_nil, List.nil_append, List.cons_append]
  have he1 : localEncState stA0Clean (randTerm (tr1Clean.length + 1) cl1) = stA1Clean cl1 := by
    rw [tr1Clean_len]; rfl
  have he2 : localEncState (stA1Clean cl1) (randTerm ((tr2Clean cl1).length + 1) cl2) = stA2Clean cl1 cl2 := by
    rw [tr2Clean_len]; rfl
  change [(⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState),
          ⟨"alice", localEncState stA0Clean (randTerm (tr1Clean.length + 1) cl1)⟩,
          ⟨"alice", localEncState (stA1Clean cl1) (randTerm ((tr2Clean cl1).length + 1) cl2)⟩] = _
  rw [he1, he2]

private theorem randTerm_inj_pph {t1 n1 t2 n2 : Nat}
    (h : randTerm t1 n1 = randTerm t2 n2) : t1 = t2 ∧ n1 = n2 := by
  have hv := congrArg (fun t : DY.Bytes => t.view? DY.Random.Random) h
  dsimp only [randTerm] at hv
  simp only [_root_.DY.BytesView.view_pack, Option.some.injEq] at hv
  exact ⟨congrArg DY.Random.Random.timestamp hv, congrArg DY.Random.Random.size hv⟩

private theorem cleanAddrBs_eq_serializeAddresses_pph :
    cleanAddrBs = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ := by
  decide +kernel

theorem ghostWF_gClean_vis3CleanPph (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis3CleanPph cl1 cl2) := by
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses_pph, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis3CleanPph at hv
    rw [stepView_s0CleanPph_eq, stepView_s1CleanPph_eq, stepView_s2CleanPph_eq] at hv
    rcases List.mem_append.mp hv with hv01 | hv2
    · rcases List.mem_append.mp hv01 with hv0 | hv1
      · rcases List.mem_cons.mp hv0 with rfl | hv0'
        · cases hkind
        · rcases List.mem_cons.mp hv0' with rfl | hv0''
          · simp only [rngEntry, List.mem_singleton] at hmem
            obtain ⟨rfl, rfl⟩ := randTerm_inj_pph hmem
            change (dagBytes 67).length = 32; decide +kernel
          · rcases List.mem_append.mp hv0'' with hkc | hdhs
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkc
              simp only [List.mem_singleton] at hmem
              obtain ⟨rfl, rfl⟩ := randTerm_inj_pph hmem
              change (dagBytes 69).length = 32; decide +kernel
            · rcases List.mem_singleton.mp hdhs with rfl
              simp only [rngEntry, List.mem_singleton] at hmem
              obtain ⟨rfl, rfl⟩ := randTerm_inj_pph hmem
              change (dagBytes 72).length = 32; decide +kernel
      · rcases List.mem_cons.mp hv1 with rfl | hv1'
        · cases hkind
        · rcases List.mem_append.mp hv1' with hrng1 | hsend1
          · obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hrng1
            have hp_eq : p = (randTerm 32 cl1, cl1) := List.mem_singleton.mp (List.mem_filter.mp hp_mem).1
            subst hp_eq
            simp only [rngEntry, List.mem_singleton] at hmem
            obtain ⟨rfl, rfl⟩ := randTerm_inj_pph hmem
            rcases hcl1 with rfl | rfl | rfl
            · exact absurd rfl hne
            · change (ev1.coins.take 32).length = 32; decide +kernel
            · change (ev1.coins.take 64).length = 64; decide +kernel
          · rcases List.mem_singleton.mp hsend1 with rfl; cases hkind
    · rcases List.mem_cons.mp hv2 with rfl | hv2'
      · cases hkind
      · rcases List.mem_append.mp hv2' with hrng2 | hsend2
        · obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hrng2
          have hp_eq : p = (randTerm 39 cl2, cl2) := List.mem_singleton.mp (List.mem_filter.mp hp_mem).1
          subst hp_eq
          simp only [rngEntry, List.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := randTerm_inj_pph hmem
          rcases hcl2 with rfl | rfl | rfl
          · exact absurd rfl hne
          · change (ev2.coins.take 32).length = 32; decide +kernel
          · change (ev2.coins.take 64).length = 64; decide +kernel
        · rcases List.mem_singleton.mp hsend2 with rfl; cases hkind
  · intro v hv hkind
    refine ⟨fun _ _ _ _ _ _ _ => cleanAddrBs_eq_serializeAddresses_pph, fun hwh => ?_⟩
    exfalso
    unfold vis3CleanPph at hv
    rw [stepView_s0CleanPph_eq, stepView_s1CleanPph_eq, stepView_s2CleanPph_eq] at hv
    rcases List.mem_append.mp hv with hv01 | hv2
    · rcases List.mem_append.mp hv01 with hv0 | hv1
      · rcases List.mem_cons.mp hv0 with rfl | hv0'
        · cases hkind
        · rcases List.mem_cons.mp hv0' with rfl | hv0''
          · cases hkind
          · rcases List.mem_append.mp hv0'' with hkc | hdhs
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; cases hkind
            · rcases List.mem_singleton.mp hdhs with rfl; cases hkind
      · rcases List.mem_cons.mp hv1 with rfl | hv1'
        · cases hkind
        · rcases List.mem_append.mp hv1' with hrng1 | hsend1
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng1; cases hkind
          · rcases List.mem_singleton.mp hsend1 with rfl; cases hwh
    · rcases List.mem_cons.mp hv2 with rfl | hv2'
      · cases hkind
      · rcases List.mem_append.mp hv2' with hrng2 | hsend2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng2; cases hkind
        · rcases List.mem_singleton.mp hsend2 with rfl; cases hwh

private theorem forall2_append_pph {α β : Type _} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

private def ev0CoinsHexStrPph : String :=
  "88ef4feb90ec69ba4b03602e8598de9c67586885aa24c66e7fabfd4b50fe9fd4ff91d5721bf86f00fecbae95097de418882e165dddb43f523ab6a064d0532ae296ac2db9bfb580a6d27dfe1834fd212e60f6c946b15100bfd1f8edb4ba40bf1ed23026698c9c94e50d3c44d7dd6de1b16b8ef87ab00d185968c0ea13679592542dc069155c69f909d7890acd2148bd09c81f2ef6641feb397c9d9022a1bb8ef7252906877bd8902b3e109ef6a906769994a821adacd827f6f247ecc436154612"

private def ev0CoinsCharsPph : List Char :=
  ['8','8','e','f','4','f','e','b', '9','0','e','c','6','9','b','a', '4','b','0','3','6','0','2','e', '8','5','9','8','d','e','9','c',
   '6','7','5','8','6','8','8','5', 'a','a','2','4','c','6','6','e', '7','f','a','b','f','d','4','b', '5','0','f','e','9','f','d','4',
   'f','f','9','1','d','5','7','2', '1','b','f','8','6','f','0','0', 'f','e','c','b','a','e','9','5', '0','9','7','d','e','4','1','8',
   '8','8','2','e','1','6','5','d', 'd','d','b','4','3','f','5','2', '3','a','b','6','a','0','6','4', 'd','0','5','3','2','a','e','2',
   '9','6','a','c','2','d','b','9', 'b','f','b','5','8','0','a','6', 'd','2','7','d','f','e','1','8', '3','4','f','d','2','1','2','e',
   '6','0','f','6','c','9','4','6', 'b','1','5','1','0','0','b','f', 'd','1','f','8','e','d','b','4', 'b','a','4','0','b','f','1','e',
   'd','2','3','0','2','6','6','9', '8','c','9','c','9','4','e','5', '0','d','3','c','4','4','d','7', 'd','d','6','d','e','1','b','1',
   '6','b','8','e','f','8','7','a', 'b','0','0','d','1','8','5','9', '6','8','c','0','e','a','1','3', '6','7','9','5','9','2','5','4',
   '2','d','c','0','6','9','1','5', '5','c','6','9','f','9','0','9', 'd','7','8','9','0','a','c','d', '2','1','4','8','b','d','0','9',
   'c','8','1','f','2','e','f','6', '6','4','1','f','e','b','3','9', '7','c','9','d','9','0','2','2', 'a','1','b','b','8','e','f','7',
   '2','5','2','9','0','6','8','7', '7','b','d','8','9','0','2','b', '3','e','1','0','9','e','f','6', 'a','9','0','6','7','6','9','9',
   '9','4','a','8','2','1','a','d', 'a','c','d','8','2','7','f','6', 'f','2','4','7','e','c','c','4', '3','6','1','5','4','6','1','2']

private theorem ev0CoinsHexStrPph_eq : ev0CoinsHexStrPph = String.ofList ev0CoinsCharsPph := rfl

private def ev0CoinsFastPph : HwBytes := hexBytesCharsPph ev0CoinsCharsPph

private theorem ev0_coins_eq_fast_pph : ev0.coins = ev0CoinsFastPph := by
  have h : ev0.coins = hexBytes ev0CoinsHexStrPph := rfl
  rw [h, ev0CoinsHexStrPph_eq, hexBytes_ofList_pph]; rfl

theorem drawsMatch_s0CleanPph (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean g)
      (rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++
          [{ rngEntry (randTerm 24 32) with anchor := some 27 }]))
      ev0.coins := by
  let kcPieces : List HwBytes := (List.range 32).map fun j => (ev0CoinsFastPph.drop (32 + 4 * j)).take 4
  refine ⟨[dagBytes 67] ++ kcPieces ++ [dagBytes 72], ?_, ?_, ?_⟩
  · intro p hp
    have hne_all : ∀ q ∈ ([dagBytes 67] ++ kcPieces ++ [dagBytes 72] : List HwBytes), q ≠ [] := by
      decide +kernel
    exact hne_all p hp
  · rw [ev0_coins_eq_fast_pph]; refine ⟨[], ?_⟩; rw [List.append_nil]; decide +kernel
  · simp only [List.singleton_append]
    refine List.Forall₂.cons ?_ ?_
    · refine ⟨rfl, ?_⟩
      simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
    · have hkc : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean g) .rng p v)
          kcPieces (kyberCoinEntries (randTerm 23 32)) := by
        unfold kcPieces kyberCoinEntries
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun j hj => ?_
        refine ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
        · have hlen_all : ∀ k ∈ List.range 32, ((ev0CoinsFastPph.drop (32 + 4 * k)).take 4).length = 4 := by
            decide +kernel
          exact hlen_all j hj
        · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
          change (dagBytes 69).length = 32; decide +kernel
        · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
          change ((ev0CoinsFastPph.drop (32 + 4 * j)).take 4).head? = (dagBytes 69)[j]?
          have hhd_all : ∀ k ∈ List.range 32,
              ((ev0CoinsFastPph.drop (32 + 4 * k)).take 4).head? = (dagBytes 69)[k]? := by
            decide +kernel
          exact hhd_all j hj
      have hdhs : List.Forall₂ (fun p v => BytesMatchEntry interp r S (gClean g) .rng p v)
          [dagBytes 72] [{ rngEntry (randTerm 24 32) with anchor := some 27 }] := by
        refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
        simp only [rngEntry, List.map_cons, List.map_nil]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
      exact forall2_append_pph hkc hdhs

theorem drawsMatch_s1CleanPph (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) {cl1 : Nat} (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) :
    DrawsMatch interp r S (gClean g)
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)
      ev1.coins := by
  rcases hcl1 with rfl | hcl_pos
  · exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), ⟨ev1.coins, rfl⟩, .nil⟩
  · have hne0 : cl1 ≠ 0 := by rcases hcl_pos with rfl | rfl <;> decide
    have hbne : (cl1 != 0) = true := bne_iff_ne.mpr hne0
    simp only [List.filter_cons, List.filter_nil, hbne, ↓reduceIte, List.map_cons, List.map_nil]
    refine ⟨[ev1.coins.take cl1], ?_, ⟨ev1.coins.drop cl1, by simp [List.take_append_drop]⟩,
      List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
    · intro p hp; rcases List.mem_singleton.mp hp with rfl
      rcases hcl_pos with rfl | rfl <;> decide +kernel
    · simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) hne0]; rfl

theorem drawsMatch_s2CleanPph (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) {cl2 : Nat} (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    DrawsMatch interp r S (gClean g)
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map fun r => rngEntry r.1)
      ev2.coins := by
  rcases hcl2 with rfl | hcl_pos
  · exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), ⟨ev2.coins, rfl⟩, .nil⟩
  · have hne0 : cl2 ≠ 0 := by rcases hcl_pos with rfl | rfl <;> decide
    have hbne : (cl2 != 0) = true := bne_iff_ne.mpr hne0
    simp only [List.filter_cons, List.filter_nil, hbne, ↓reduceIte, List.map_cons, List.map_nil]
    refine ⟨[ev2.coins.take cl2], ?_, ⟨ev2.coins.drop cl2, by simp [List.take_append_drop]⟩,
      List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
    · intro p hp; rcases List.mem_singleton.mp hp with rfl
      rcases hcl_pos with rfl | rfl <;> decide +kernel
    · simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) hne0]; rfl

private theorem spqrHeaded_computeMac_false_pph (mk a b w : DY.Bytes) :
    spqrHeaded (computeMac mk a b w) = false := by
  let sub : DY.Trunc.Trunc8.SubF DY.Bytes :=
    { input := hmac mk (DY.Concat.concat a (DY.Concat.concat b w)) }
  change spqrHeaded sub.pack = false
  unfold spqrHeaded
  rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF sub,
      DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF sub]
  rfl

private theorem isCurrentSnapshot_tr1Clean_pph :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr1Clean 30 = true := by
  rw [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  have hst : (tr1Clean.at? 30 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "alice" stA0Clean) := by
    unfold tr1Clean localAliceStartTr stA0Clean
    exact at?_append_eq_of_eq _ _ (by simp [setupTrace_r0_len])
  rw [hst, tr1Clean_len]; rfl

private theorem isCurrentSnapshot_tr2Clean_pph (cl1 : Nat) :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot (tr2Clean cl1) 36 = true := by
  rw [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  have hst : ((tr2Clean cl1).at? 36 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "alice" (stA1Clean cl1)) := by
    have h36 : 36 = tr1Clean.length + 5 := by rw [tr1Clean_len]
    rw [h36]; unfold tr2Clean stA1Clean coins1Clean
    have h32 : 32 = tr1Clean.length + 1 := by rw [tr1Clean_len]
    rw [h32]; at?_localEncTr_pph
  have hat37 : ((tr2Clean cl1).at? 37 : Option CompTrace.TRStEntry) = none := by
    unfold tr2Clean localEncTr; rw [at?_append_other_eq _ _ rfl]
    exact Symbolic.Swarm.CREF.at?_ge_length _
      (by have hlen1 := tr1Clean_len; simp only [length_append_entry]; omega)
  rw [hst, tr2Clean_len]
  have hrange : List.range' (36 + 1) (38 - (36 + 1)) = [37] := rfl
  rw [hrange]; dsimp only [List.all_cons, List.all_nil]; rw [hat37]; rfl

private theorem stepsWF_ss3CleanPph {interp : ExternInterpretation} {r : ProtocolSetup}
    (hp : PphRealPins interp r) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    StepsWF (ss3CleanPph cl1 cl2) (setupTrace r) := by
  rw [setupTrace_eq_of_pins hp]; unfold ss3CleanPph
  refine ⟨?_, trivial, ?_⟩
  · exact Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
      DY.Libsignal.Composed.aliceStart.reachability
      ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
      (setupTrace r0) trivial
  · rw [s0CleanPph_runs.2]
    refine ⟨?_, ⟨hcl1, Or.inl (by unfold encryptOwnSpqrKeyIdx; rw [tr1Clean_len])⟩, ?_⟩
    · exact Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        ("alice", 30, cl1, 33) tr1Clean isCurrentSnapshot_tr1Clean_pph
    · rw [(s1CleanPph_runs cl1).2]
      refine ⟨?_, ⟨hcl2, Or.inl (by unfold encryptOwnSpqrKeyIdx; rw [tr2Clean_len])⟩, trivial⟩
      exact Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        ("alice", 36, cl2, 40) (tr2Clean cl1) (isCurrentSnapshot_tr2Clean_pph cl1)

private theorem stepsStateFaithful_ss3CleanPph (r : ProtocolSetup) (cl1 cl2 : Nat) :
    StepsStateFaithful r (ss3CleanPph cl1 cl2) := by
  intro i j si sj p k b hij hsi hsj hl1 _ hl2
  have hj_lt : j < 3 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp [ss3CleanPph]; omega)] at hsj
    cases hsj
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · simp [ss3CleanPph, s0CleanPph, Step.stateLoad?] at hsi hl1; subst hsi; cases hl1
  · have hj2 : j = 2 := by omega
    subst hj2
    simp only [ss3CleanPph, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
    subst hsi hsj
    simp [s1CleanPph, s2CleanPph, Step.stateLoad?] at hl1 hl2
    omega

private theorem attackerKnows_c2_tr3Clean_pph (cl1 cl2 : Nat) :
    oClean.ek.AttackerKnows (tr3Clean cl1 cl2) ∧
    oClean.ct.AttackerKnows (tr3Clean cl1 cl2) ∧
    (m2Clean cl1 cl2).AttackerKnows (tr3Clean cl1 cl2) := by
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr me stIdx cl st pqSalt i e h; unfold localEncTr
    exact at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph
      (at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph
        (at?_append_of_some_pph h))))))
  have hat25_1 : (tr1Clean.at? 25 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ek) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph
      (at?_append_of_some_pph (at?_append_of_some_pph ?_))))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  have hat26_1 : (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ct) := by
    unfold tr1Clean localAliceStartTr
    refine at?_append_of_some_pph (at?_append_of_some_pph (at?_append_of_some_pph
      (at?_append_of_some_pph ?_)))
    exact at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)
  have hat44_3 : ((tr3Clean cl1 cl2).at? 44 : Option DY.Network.ExecEntryT) =
      some (CompTrace.NetE (m2Clean cl1 cl2)) := by
    have h44 : 44 = (tr2Clean cl1).length + 6 := by rw [tr2Clean_len]
    rw [h44]; unfold tr3Clean m2Clean coins2Clean
    have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
    have h38 : 38 = (tr2Clean cl1).length := (tr2Clean_len cl1).symm
    rw [h39, h38]; unfold localEncTr
    exact at?_append_eq_of_eq _ _ (by simp only [length_append_entry])
  refine ⟨DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 25
            (by rw [DY.Trace.MessageSentAt_eq_1]; exact liftEnc (liftEnc hat25_1)),
          DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 26
            (by rw [DY.Trace.MessageSentAt_eq_1]; exact liftEnc (liftEnc hat26_1)),
          DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 44
            (by rw [DY.Trace.MessageSentAt_eq_1]; exact hat44_3)⟩

theorem explains_clean_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hp : PphRealPins interp r) (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss3CleanPph 64 0) (vis3CleanPph 64 0)
      [.run ev0, .run ev1, .run ev2] ∧
    (⟨oClean.ek, oClean.ct, m2Clean 64 0⟩ : PreKeyRep) ∈
      preKeyRepresentationsOn interp r S (gClean g) (runTrace r (ss3CleanPph 64 0)) ev3.input := by
  let pts : List DY.Bytes := [randTerm 31 32, randTerm 38 32]
  obtain ⟨hw, _, _⟩ := pphCleanHyp_64_0_of_realSpqr (pts := pts) hp hex.1 hSpqr
    (by simp [pts]) (by simp [pts])
  obtain ⟨hek0, hct0, _, _, _⟩ := pphTermAt_oClean hw
  obtain ⟨_, _, _, _, hcks1, hm1, _, hm2⟩ := pphTermAt_aliceRatchetAndMsgs hw
  have hek_g : gamma interp S (gClean g) oClean.ek = dagBytes 68 := hek0.2.1
  have hct_g : gamma interp S (gClean g) oClean.ct = dagBytes 70 := hct0.2.1
  have hm1_g : gamma interp S (gClean g) (m1Clean 64) = dagBytes 111 := hm1.2.1
  have hm2_g : gamma interp S (gClean g) (m2Clean 64 0) = dagBytes 126 := hm2.2.1
  have hc' := ghostAndSemMatchSetup_gClean_real hp hex.1
  have hspkSig_g : gamma interp S (gClean g) (setupPublic r0 5) = setup.spkSig := by
    have h5 := hc'.2.1 r.spkSigTerm (by simp)
    unfold ProtocolSetup.spkSigTerm at h5
    rwa [hp.hspkSig, setupPublic_eq_of_pins hp 5] at h5
  have hpqpk_g : gamma interp S (gClean g) pqpkBClean = setup.kyberPk := by
    have h6 := hc'.2.1 r.pqpkPubTerm (by simp)
    unfold ProtocolSetup.pqpkPubTerm at h6
    rwa [hp.hpqpkPub, setupPublic_eq_of_pins hp 6, setupPublic_r0_6] at h6
  have hpqpkSig_g : gamma interp S (gClean g) (setupPublic r0 7) = setup.kyberPkSig := by
    have h7 := hc'.2.1 r.pqpkSigTerm (by simp)
    unfold ProtocolSetup.pqpkSigTerm at h7
    rwa [hp.hpqpkSig, setupPublic_eq_of_pins hp 7] at h7
  have hspk_g : gamma interp S (gClean g) spkBPkClean = dagBytes 33 := (pphN_33 hw).2.1
  have hikA_pub : pubBytes interp r.ikASecBytes = x25519PubBytesFast setup.aliceId := by
    change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (secretBytes r 0)]).getD [] = _
    rw [hp.hsec0]
    exact interp_x25519Pub_real hp.hReal (by decide)
  have hcl1 : (64 : Nat) = 0 ∨ 64 = 32 ∨ 64 = 64 := Or.inr (Or.inr rfl)
  have hcl2 : (0 : Nat) = 0 ∨ 0 = 32 ∨ 0 = 64 := Or.inl rfl
  refine ⟨?_, ?_⟩
  · refine ⟨hc', ghostWF_gClean_vis3CleanPph g hcl1 hcl2,
            ⟨hex.2.2.1.1, hex.2.2.1.2.1, stepsWF_ss3CleanPph hp hcl1 hcl2,
              stepsStateFaithful_ss3CleanPph r 64 0⟩, ?_⟩
    unfold MatchesEvents
    rw [setupTrace_eq_of_pins hp]
    set v0 := stepView s0CleanPph (setupTrace r0) (runWrapped ev0)
    set v1 := stepView (s1CleanPph 64) tr1Clean (runWrapped ev1)
    set v2 := stepView (s2CleanPph 0) (tr2Clean 64) (runWrapped ev2)
    have hvis_eq : vis3CleanPph 64 0 = v0 ++ (v1 ++ (v2 ++ [])) := by
      simp [vis3CleanPph, v0, v1, v2, List.append_assoc]
    have hss_eq : ss3CleanPph 64 0 =
        ([] : List Step) ++ s0CleanPph :: (([] : List Step) ++ s1CleanPph 64 :: (([] : List Step) ++ s2CleanPph 0 :: [])) := rfl
    rw [hvis_eq, hss_eq]
    have hRun0 : RunMatches interp r S (gClean g) (setupTrace r0) s0CleanPph ev0 v0 none := by
      refine ⟨rfl, rfl, trivial, hp.hb.symm,
              s0CleanPph_runs.1, ⟨hexBytes "", rfl⟩, rfl, ?_⟩
      refine ⟨{ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
                layout := .bundle, anchor := none },
              rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++
                [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
              [], ?_, ?_, drawsMatch_s0CleanPph interp r S g, rfl, trivial, fun _ _ => trivial⟩
      · rw [List.append_nil]; exact stepView_s0CleanPph_eq
      · refine ⟨rfl, ?_⟩
        dsimp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch]
        rw [ev0_input_eq_fast, hspk_g, hspkSig_g, hpqpk_g, hpqpkSig_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun0 ?_
    dsimp only [runSteps, nextBundleIds]
    rw [s0CleanPph_runs.2]
    have hRun1 : RunMatches interp r S (gClean g) tr1Clean (s1CleanPph 64) ev1 v1
        (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, trivial, trivial,
              (s1CleanPph_runs 64).1, ⟨c1Fast, ev1_exit_eq_fast⟩, rfl, ?_⟩
      refine ⟨⟨.pt, [randTerm 31 32], .single, none⟩,
              ([(randTerm 32 64, 64)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1),
              [⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩],
              stepView_s1CleanPph_eq 64, ?_, drawsMatch_s1CleanPph interp r S g hcl1, ?_,
              trivial, fun _ _ => trivial⟩
      · refine ⟨rfl, ?_⟩
        dsimp only [List.map]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
      · unfold OutputsMatch
        have hcmd1 : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
        rw [ev1_exit_eq_fast, hcmd1]
        refine ⟨⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩, rfl, rfl, ?_⟩
        dsimp only [SendMatches]
        refine ⟨(bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1, (bundlePreKeyIds ev0InFast).2.2,
          by rw [bundlePreKeyIds_ev0], ?_⟩
        rw [hp.hregA, hikA_pub, hek_g, hct_g, hm1_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun1 ?_
    dsimp only [runSteps, nextBundleIds]
    rw [(s1CleanPph_runs 64).2]
    have hRun2 : RunMatches interp r S (gClean g) (tr2Clean 64) (s2CleanPph 0) ev2 v2
        (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, trivial, trivial,
              (s2CleanPph_runs 64 0).1, ⟨c2Fast, ev2_exit_eq_fast⟩, rfl, ?_⟩
      refine ⟨⟨.pt, [randTerm 38 32], .single, none⟩,
              ([(randTerm 39 0, 0)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1),
              [⟨.send, [oClean.ek, oClean.ct, m2Clean 64 0], .preKeySend, none⟩],
              stepView_s2CleanPph_eq 64 0, ?_, drawsMatch_s2CleanPph interp r S g hcl2, ?_,
              trivial, fun _ _ => trivial⟩
      · refine ⟨rfl, ?_⟩
        dsimp only [List.map]
        rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
      · unfold OutputsMatch
        have hcmd2 : ev2.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
        rw [ev2_exit_eq_fast, hcmd2]
        refine ⟨⟨.send, [oClean.ek, oClean.ct, m2Clean 64 0], .preKeySend, none⟩, rfl, rfl, ?_⟩
        dsimp only [SendMatches]
        refine ⟨(bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1, (bundlePreKeyIds ev0InFast).2.2,
          by rw [bundlePreKeyIds_ev0], ?_⟩
        rw [hp.hregA, hikA_pub, hek_g, hct_g, hm2_g]
        decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun2 ?_
    exact MatchesEventsAt.nil (fun _ h => nomatch h)
  · rw [runTrace_ss3CleanPph hp]
    obtain ⟨hak_ek, hak_ct, hak_m2⟩ := attackerKnows_c2_tr3Clean_pph 64 0
    refine ⟨hak_ek, hak_ct, hak_m2, ?_, p_c2, parsePreKeyWire_ev3, msg2Clean 64 0,
            parse_m2Clean 64 0, ?_⟩
    · refine ⟨p_c2, parsePreKeyWire_ev3, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_,
              false, ⟨p_c2, parsePreKeyWire_ev3, by simp only [Bool.false_eq_true, ↓reduceIte]; decide +kernel⟩⟩
      · dsimp only; rw [hek_g]; decide +kernel
      · dsimp only; rw [hct_g]; decide +kernel
      · dsimp only; rw [hm2_g]; decide +kernel
      · rw [hp.hspkId]; decide +kernel
      · rw [hp.hkpkId]; decide +kernel
      · rw [hikA_pub]; decide +kernel
    · have hdhsPk : PphTermAt interp S (gClean g) pts (DY.DiffieHellman.dhPk stA0Clean.dhs) 73 := by
        unfold stA0Clean localAliceStartState; dsimp only; rw [setupTrace_r0_len]; exact pphN_73 hw
      have hseed2 : PphTermAt interp S (gClean g) pts (kdfCk (stA1Clean 64).cks).2 112 :=
        pphTermAt_kdf hw.hReal (id := 112) (by decide) rfl hcks1 (pphN_2 hw)
      obtain ⟨tck2, tmk2, tiv2⟩ := pphTermAt_trMsgKeys hw.hReal
        (prk_id := 114) (ck_id := 115) (c2_id := 116) (mk_id := 117) (c3_id := 118) (iv_id := 119)
        (pphN_15 hw) (pphN_16 hw) (pphN_17 hw)
        ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
        ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
        (pphN_23 hw) hseed2
      have hct2 := pphTermAt_symEncPt hw.hReal (id := 120) (by decide)
        (congrArg (DagOp.symEncPt 115 119 38) (by decide +kernel) : pphOp 120 = .symEncPt 115 119 38 ev2.input)
        tck2 tiv2 hw.hpt2_mem hw.hσ_pt2 (by decide +kernel)
      have hwire2 := pphTermAt_trWire (id := 121) (by decide)
        (congrArg (DagOp.trWire messageVersion 73 1 0 120 24) (by decide +kernel) :
          pphOp 121 = .trWire messageVersion 73 1 0 120 24 cleanAddrBs)
        hdhsPk hct2 (pphN_24 hw) (hw.haddr _)
      have hmac2 := pphTermAt_computeMac hw.hReal
        (c1_id := 122) (c2_id := 123) (h_id := 124) (t_id := 125)
        ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩
        tmk2 (pphN_28 hw) (pphN_31 hw) hwire2
      have hw_g : gamma interp S (gClean g) (msg2Clean 64 0).wire = dagBytes 121 := hwire2.2.1
      have hm_g : gamma interp S (gClean g) (msg2Clean 64 0).mac = dagBytes 125 := hmac2.2.1
      have hc_g : gamma interp S (gClean g) (msg2Clean 64 0).ciphertext = dagBytes 120 := hct2.2.1
      have hr_g : gamma interp S (gClean g) (msg2Clean 64 0).ratchetKey = dagBytes 73 := hdhsPk.2.1
      have hp_g : gamma interp S (gClean g) (msg2Clean 64 0).pqRatchet = pphBytes 24 := hw.hpqm2.1
      refine ⟨?_, ?_, spqrHeaded_computeMac_false_pph _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw_g]; decide +kernel
      · rw [hm_g]; decide +kernel
      · rw [hc_g]; decide +kernel
      · rw [hr_g]; decide +kernel
      · rw [hp_g]; decide +kernel
      · change (1 : UInt32).toNat = p_c2.inner.counter.toNat; decide +kernel
      · change messageVersion.toNat = p_c2.inner.messageVersion.toNat; decide +kernel

/-! ## 3. Refutation of `BobSessionStartCollidesOrImplicitRejectsOn` & Split 3 (`ev3`) -/

theorem not_readCollisionCli_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g' : Ghost} :
    ¬ ReadCollisionCli interp r S g' (ss3CleanPph 64 0) [.run ev0, .run ev1, .run ev2] := by
  rintro ⟨_, _, _, ss₁, _, m, ss₂, _, _, hss_eq, _, _, _, hmatch⟩
  have hm : m ∈ ss3CleanPph 64 0 := by
    rw [hss_eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [ss3CleanPph, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact hmatch

theorem not_kyberMismatchOn_c2_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (hp : PphRealPins interp r) :
    ¬ KyberMismatchOn interp r S (gClean g) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 0⟩ := by
  rintro ⟨eTerm, ct', ss', hct_eq, _, _, henc', hndec'⟩
  have hp6 : r.pqpkPubTerm = pqpkBClean := by
    unfold ProtocolSetup.pqpkPubTerm
    rw [setupPublic_eq_of_pins hp 6, setupPublic_r0_6]
  have hct_clean : oClean.ct = (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).1 := by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement
    dsimp only; rw [setupTrace_r0_len]; rfl
  rw [hct_clean, hp6] at hct_eq
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) hct_eq
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub
  have he_eq : randTerm 23 32 = eTerm := congrArg DY.PQKem.Encap.SubF.entropy hsub
  subst he_eq
  have he_gam : gamma interp S (gClean g) (randTerm 23 32) = compKyberE1 := by
    rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
    change dagBytes 69 = compKyberE1
    decide +kernel
  have ho6_eq : r.opaqueBytes r.pqpkPubTerm = compKyberPk := by
    unfold ProtocolSetup.pqpkPubTerm
    exact hp.hpqpkPub.trans (by decide +kernel)
  have hsk_eq : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hp.hkyberSec]; decide +kernel
  unfold DY.Libsignal.Composed.Refinement.kyberEncapsBytes at henc'
  rw [ho6_eq, he_gam, interp_kyberEncaps_row1 hp.hReal] at henc'
  dsimp only [Option.map] at henc'
  rw [List.take_left' compKyberCt1_length, List.drop_left' compKyberCt1_length] at henc'
  injection henc' with hpair
  injection hpair with hct'_eq hss'_eq
  subst hct'_eq hss'_eq
  unfold kyberDecapsBytes at hndec'
  rw [hsk_eq, interp_kyberDecaps_row1 hp.hReal] at hndec'
  exact hndec' rfl

private theorem gamma_trMsgKeys_congr_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (hReal : RealPrimsMatch interp)
    {s₁ s₂ seed : DY.Bytes} (hs : gamma interp S g s₁ = gamma interp S g s₂) :
    (gamma interp S g (trMsgKeys s₁ seed).cipherKey,
     gamma interp S g (trMsgKeys s₁ seed).macKey,
     gamma interp S g (trMsgKeys s₁ seed).iv) =
    (gamma interp S g (trMsgKeys s₂ seed).cipherKey,
     gamma interp S g (trMsgKeys s₂ seed).macKey,
     gamma interp S g (trMsgKeys s₂ seed).iv) := by
  have hkdf_congr : ∀ {a₁ a₂ b₁ b₂ : DY.Bytes},
      gamma interp S g a₁ = gamma interp S g a₂ →
      gamma interp S g b₁ = gamma interp S g b₂ →
      gamma interp S g (hmac a₁ b₁) = gamma interp S g (hmac a₂ b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb
    unfold hmac gamma
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_kdfExtract_real S g hReal,
        Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_kdfExtract_real S g hReal]
    dsimp only [DY.Libsignal.Composed.Refinement.node]
    unfold gamma at ha hb
    rw [ha, hb]
  have hprk : gamma interp S g (hmac s₁ seed) = gamma interp S g (hmac s₂ seed) :=
    hkdf_congr hs rfl
  have hb1 : gamma interp S g (trMsgKeys s₁ seed).cipherKey =
      gamma interp S g (trMsgKeys s₂ seed).cipherKey := by
    dsimp only [trMsgKeys, hkdfBlock1]
    exact hkdf_congr hprk rfl
  have hb2 : gamma interp S g (trMsgKeys s₁ seed).macKey =
      gamma interp S g (trMsgKeys s₂ seed).macKey := by
    have hb1' := hb1
    dsimp only [trMsgKeys] at hb1' ⊢
    unfold hkdfBlock2
    refine hkdf_congr hprk ?_
    simp only [gamma_concat interp S g, hb1']
  have hb3 : gamma interp S g (trMsgKeys s₁ seed).iv =
      gamma interp S g (trMsgKeys s₂ seed).iv := by
    have hb2' := hb2
    dsimp only [trMsgKeys] at hb2' ⊢
    unfold hkdfBlock3
    refine hkdf_congr hprk ?_
    simp only [gamma_concat interp S g, hb2']
  rw [hb1, hb2, hb3]

theorem not_bobSessionStartCollides_c2_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : PphRealPins interp r) (hcompat : GhostAndSemMatchSetup interp r S g)
    (hSpqr : RealSpqrMatch S) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean g)
        (runTrace r (ss3CleanPph 64 0)) (vis3CleanPph 64 0)
        (honestSaltsOf r (ss3CleanPph 64 0)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 0⟩ := by
  rw [runTrace_ss3CleanPph hp, honestSaltsOf_ss3CleanPph hp]
  unfold BobSessionStartCollidesOrImplicitRejectsOn
  dsimp only
  rw [parse_m2Clean]
  set pts := plaintextTerms (vis3CleanPph 64 0) ++ ([] : List DY.Bytes)
  have hpts_eq : pts = [randTerm 31 32, randTerm 38 32] := by
    simp [pts, plaintextTerms_vis3CleanPph]
  obtain ⟨hw, hsalt2, hck2⟩ := pphCleanHyp_64_0_of_realSpqr (pts := pts) hp hcompat hSpqr
    (by rw [hpts_eq]; simp) (by rw [hpts_eq]; simp)
  obtain ⟨hek0, hct0, _, _, _⟩ := pphTermAt_oClean hw
  obtain ⟨_, _, _, _, _, hm1, _, hm2⟩ := pphTermAt_aliceRatchetAndMsgs hw
  obtain ⟨hsa0, hsa1, hsa2⟩ := pphSafeMemo_aliceStates (Or.inr (Or.inr rfl)) (Or.inl rfl) hw
  have hsec := pphSafeMemo_storedSecrets_tr3Clean hw
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_c2_real hp hkm
  · refine not_memoCollisionOn_of_pphSafeMemo ?_ ?_ hmemo
    · intro t ht
      unfold prefixTerms principalTerms at ht
      rcases List.mem_append.mp ht with hprin | hpt
      · rcases List.mem_append.mp hprin with h12 | hs_mem
        · rcases List.mem_append.mp h12 with hsend | hst
          · rw [sendTerms_vis3CleanPph] at hsend
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
            rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hek0.safeMemo
            · exact hct0.safeMemo
            · exact hm1.safeMemo
            · exact hek0.safeMemo
            · exact hct0.safeMemo
            · exact hm2.safeMemo
          · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk, storedStates_tr3Clean_eq_pph] at hst
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl
            · exact hsa0
            · exact hsa1
            · exact hsa2
        · exact hsec t hs_mem
      · rw [plaintextTerms_vis3CleanPph] at hpt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
        rcases hpt with rfl | rfl
        · exact pphSafeMemo_plaintext (by change randTerm 31 32 ∈ pts; rw [hpts_eq]; simp)
            (by rw [hw.hσ_pt1]; decide +kernel)
        · exact pphSafeMemo_plaintext (by change randTerm 38 32 ∈ pts; rw [hpts_eq]; simp)
            (by rw [hw.hσ_pt2]; decide +kernel)
    · intro t ht
      rcases List.mem_append.mp ht with hhead | htr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl
        · exact hek0.safeMemo
        · exact hct0.safeMemo
        · exact hm2.safeMemo
      · exact pphSafeMemo_bobTrials_c2 hp.ha hp.hb hp.hopk hw t htr
  · obtain ⟨b, hb_eq⟩ := bobTrials_r0_c2_eq (tr := tr3Clean 64 0) (cl1 := 64) (cl2 := 0)
    rw [bobTrials_eq_of_parties hp.ha hp.hb hp.hopk _ _ _ _ (by decide), hb_eq] at hmac
    cases b with
    | true =>
      simp only [↓reduceIte] at hmac
      rcases hmac with ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩ <;> exact List.not_mem_nil hmem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hmac
      rcases hmac with hguess | hseed_col
      · obtain ⟨ctx, hctx, seed, _, k, hk, _, _, hne⟩ := hguess
        rw [List.mem_singleton] at hctx; subst hctx
        dsimp only at hk
        rw [List.mem_singleton] at hk; subst hk
        exact hne (salt2Clean 64 0) (by simp)
          (gamma_trMsgKeys_congr_real hp.hReal (hsalt2.trans hck2.symm))
      · obtain ⟨ctx, hctx, seed, hs, _, _, _, ctx₀, hctx₀, seed₀, hs₀, hne_seed, _⟩ := hseed_col
        rw [List.mem_singleton] at hctx hctx₀
        subst hctx hctx₀
        have heq : seed = seed₀ := Option.some.inj (hs.symm.trans hs₀)
        exact hne_seed (congrArg _ heq)

private theorem matchesEventsAt_run_pph
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    {ev : RunEvent} {evs : List CliEvent} {initIds : Option BundlePreKeyIds}
    (hNotRej : ¬ RunRejected ev)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hRej _ => exact False.elim (hNotRej hRej)
  | run1 hInv hRun hRest => exact ⟨_, _, _, _, _, rfl, rfl, hInv, hRun, hRest⟩

private theorem bobDoneBaseKeys_nil_of_noBobBefore3_pph {tr : ExecTrace}
    (hNoBob : NoBobBefore3 tr) :
    bobDoneBaseKeys tr = [] := by
  unfold bobDoneBaseKeys
  rw [List.filterMap_eq_nil_iff]
  intro i _
  split
  · rename_i b a ikB ikA spk pqpk opk ek ct keys h
    exfalso
    rw [DY.Trace.getEventAt_eq_1] at h
    cases hat : (tr.at? i : Option CompTrace.PQXDHEntry) with
    | none => rw [hat] at h; cases h
    | some entry =>
      rcases entry with ⟨ev⟩
      rw [hat] at h; injection h with h; subst h
      have hlog : tr.EventLoggedAt
          (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i := by
        rw [DY.Trace.EventLoggedAt_eq_1]; exact hat
      exact hNoBob.2.2 i b a ikB ikA spk pqpk opk ek ct keys hlog
  · rfl

theorem noBobBefore3_of_explains_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hb : r.bob = "bob")
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    NoBobBefore3 (runTrace r ss) ∧
      ¬ KnownBaseKeyOn interp S g (runTrace r ss) p_c2 := by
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
  have hInv3 : ∀ x ∈ ss3, x.cls = .invisible := by cases hM3 with | nil hp => exact hp
  have hRunTrace :
      runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: ss3))) =
        runSteps ss3 (s2.next (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))) := by
    unfold runTrace
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; rfl
  have hNB : NoBobBefore3 (runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: ss3)))) := by
    rw [hRunTrace]; exact noBobBefore3_runSteps_invisible hInv3 hNoBob2'
  refine ⟨hNB, ?_⟩
  rintro ⟨ek, hek, _⟩
  rw [bobDoneBaseKeys_nil_of_noBobBefore3_pph hNB] at hek
  exact List.not_mem_nil hek

/-- Split 3 (`ev3`, Bob's first receive on `c2` after `[.run ev0, .run ev1, .run ev2]`): refuted
under `CliSetupMatchesRealPinned` and `RealSpqrMatch`. -/
theorem not_nextEventCollides_ev3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1, .run ev2] ev3 := by
  have hp := pphRealPins_of_fits hfits
  have ⟨_, hNotKnown⟩ := noBobBefore3_of_explains_ev012_real hp.hb hex
  obtain ⟨hex_clean, hrep_clean⟩ := explains_clean_ev012_real hp hSpqr hex
  intro hcol
  have hcmd : ev3.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  rcases hcol with ⟨_, hbody⟩
  cases hinp : ev3.input with
  | nil =>
    have hp3 := parsePreKeyWire_ev3
    rw [hinp] at hp3; cases hp3
  | cons tag body =>
    rw [hinp] at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_parse, hcases⟩
    · have hp3 := parsePreKeyWire_ev3
      rw [hinp, htag] at hp3
      unfold parsePreKeyWire wireWhisperTag wirePrekeyTag at hp3
      simp at hp3
    · have hp3 := parsePreKeyWire_ev3
      rw [hinp] at hp3
      have hp_eq : p = p_c2 := Option.some.inj (hp_parse.symm.trans hp3)
      subst hp_eq
      rcases hcases with ⟨hKnown, _⟩ | ⟨_, _, hall⟩
      · exact hNotKnown hKnown
      · rw [← hinp] at hall
        exact not_bobSessionStartCollides_c2_real hp hex.1 hSpqr
          (hall (gClean g) (ss3CleanPph 64 0) (vis3CleanPph 64 0) hex_clean
            not_readCollisionCli_ev012_real _ hrep_clean)

/-! ## 4. `KnownBaseKeyOn` After `ev3`, Split 4 (`ev4Pph`), and `¬ Explains` -/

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
  unfold stepView at hvEq
  simp only [hokS, ↓reduceIte] at hvEq
  unfold bobVis received at hvEq
  simp only [List.filterMap_cons, List.filterMap_nil,
    getMessageSentAt_eq_of_at? hekAt, getMessageSentAt_eq_of_at? hctAt,
    getMessageSentAt_eq_of_at? hrawAt, List.cons_append] at hvEq
  rw [hvCons] at hvEq
  injection hvEq with hinp _
  subst hinp
  unfold ReadsFaithfully at hRead
  rcases hRead with ⟨_, _, _, hPkr, _⟩
  rcases hPkr with ⟨p3', hp3', hbk3, _⟩
  rw [parsePreKeyWire_ev3] at hp3'
  injection hp3' with hp3'; subst hp3'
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
      have hgOTr := (guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hgO⟩)).2
      rw [hgOTr] at htr3a
      conv_rhs at htr3a =>
        rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trDec).1, (logEvent_pq_run _ trDec).2]
        dsimp only
      exact ⟨trDec.append (CompTrace.PQEvE (.OPKUsed "bob" opk)), htr3a⟩
  have htl : (DY.Libsignal.TripleRatchet.traceLength.run trOpk).1 = some trOpk.length ∧
      (DY.Libsignal.TripleRatchet.traceLength.run trOpk).2.val = trOpk := by
    unfold DY.Libsignal.TripleRatchet.traceLength; rw [DY.Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rw [CompTrace.run_bind_snd, htl.1, htl.2] at htr4
  dsimp only at htr4
  rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trOpk).1, (logEvent_pq_run _ trOpk).2] at htr4
  dsimp only at htr4
  set trBD := trOpk.append (CompTrace.PQEvE
    (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))
  have hBD : trBD.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) trOpk.length :=
    CompTrace.eventLoggedAt_here trOpk _
  set rest := (do
    pending.logRatchet "bob"
    DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo "bob") trOpk.length)
    pending.commit "bob")
  refine ⟨"bob", "alice", o.ikB, o.ikA, o.spk, o.pqpk, o.opk, o.ek, o.ct, o.keys, trOpk.length, ?_, hekEq⟩
  rw [htr4]
  exact CompTrace.eventLoggedAt_mono (rest.run trBD).2.property hBD

private theorem eventLoggedAt_runSteps_invisible_pph
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {i : Nat} {ss : List Step} {tr : ExecTrace}
    (hInv : ∀ x ∈ ss, x.cls = .invisible)
    (h : tr.EventLoggedAt ev i) :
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
  have hs3Cases := step_of_recv_bob ha hRun3.2.1 hRun3.2.2.1 hRun3.2.2.2.1
  have hBD3 : ∃ b a ikB ikA spk pqpk opk ek ct keys i,
      (s3.next tr3).EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      p_mut.baseKey.take 33 = ecKey (gamma interp S g ek) := by
    rcases hs3Cases with ⟨kh, regIdxA, mh, pqIdx3, spqrIdx3, rfl⟩ |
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
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  rcases hcol with ⟨_, hbody⟩
  cases hinp : ev4Pph.input with
  | nil =>
    have hp4 := parsePreKeyWire_ev4Pph
    rw [hinp] at hp4; cases hp4
  | cons tag body =>
    rw [hinp] at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p, hp_parse, hcases⟩
    · have hp4 := parsePreKeyWire_ev4Pph
      rw [hinp, htag] at hp4
      unfold parsePreKeyWire wireWhisperTag wirePrekeyTag at hp4
      simp at hp4
    · have hp4 := parsePreKeyWire_ev4Pph
      rw [hinp] at hp4
      have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans hp4)
      subst hp_eq
      rcases hcases with ⟨_, _, hid_eq, _⟩ | ⟨hNotKnown, _⟩
      · rw [hikA_pub] at hid_eq
        exact p_mut_idKey_ne_alice hid_eq
      · exact hNotKnown hKnown

private theorem no_runRejected_ev4Pph : ¬ RunRejected ev4Pph := by
  intro hRej
  have hexit : ∃ out, ev4Pph.exit = some (0, out) := by
    unfold ev4Pph PromotedPrekeyHeadersCli.trace
    exact ⟨_, rfl⟩
  obtain ⟨out, hout⟩ := hexit
  exact hRej out hout

/-- Unconditional refutation of `Explains` on `PromotedPrekeyHeadersCli.trace` under
`CliSetupMatchesRealPinned`: `ev4Pph` carries `badIdentityKey ≠ ecKey (pubBytes interp aliceId)`,
which refutes `BytesMatchEntry` across every Bob receive step (`.bobStart`, `.messageDecrypt`,
and `.messageDecryptSkipped`). -/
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
  rw [hparty4] at hParty
  rw [hcmd4] at hCmd
  rcases step_of_recv_bob hp.ha hParty hCmd hPeer with
    ⟨kh, regIdxA, mh, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, skIdx, pqIdx, spqrIdx, rfl⟩
  · unfold stepView at hvEq
    simp only [hokS, ↓reduceIte] at hvEq
    unfold bobVis at hvEq
    rw [List.cons_append, hvCons] at hvEq
    injection hvEq with hinp _
    subst hinp
    rcases hbme with ⟨_, hpkr⟩
    obtain ⟨ek, ct, msg, hpr⟩ :
        ∃ ek ct msg, PreKeyRecvMatches interp r S g ev4Pph.input [ek, ct, msg] := by
      dsimp only at hpkr
      unfold PreKeyRecvOpkMatches at hpkr
      split at hpkr
      · exact ⟨_, _, _, hpkr.1⟩
      · exact ⟨_, _, _, hpkr.1⟩
      · exact False.elim hpkr
    rcases hpr with ⟨p, hp_parse, _, _, _, _, _, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq
    change p_mut.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)) at hid_eq
    rw [hikA_pub] at hid_eq
    exact p_mut_idKey_ne_alice hid_eq
  · unfold stepView at hvEq
    simp only [hokS, ↓reduceIte, runWrapped_ev4Pph] at hvEq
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
    injection hvEq with hinp _
    subst hinp
    rcases hbme with ⟨_, _, p, _, hp_parse, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq
    rw [hikA_pub] at hid_eq
    exact p_mut_idKey_ne_alice hid_eq
  · unfold stepView at hvEq
    simp only [hokS, ↓reduceIte, runWrapped_ev4Pph] at hvEq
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
    injection hvEq with hinp _
    subst hinp
    rcases hbme with ⟨_, _, p, _, hp_parse, _, hid_eq, _⟩
    have hp_eq : p = p_mut := Option.some.inj (hp_parse.symm.trans parsePreKeyWire_ev4Pph)
    subst hp_eq
    rw [hikA_pub] at hid_eq
    exact p_mut_idKey_ne_alice hid_eq

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
