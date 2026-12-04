/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscDefs
import DY.Bytes.Basic

/-!
# Shared Concrete `Val` DAG & `ValCovers` Proofs for `RealBsc40` and `RealBsc81`

Builds the zero-NTT DAG-shared `Val` representations and `bscShapeFn` shape map covering all
protocol terms, `TRState` proxy roots, `PQXDHState` secrets, and `bobTerms` trial blocks at both
Split 40 (`Call 3`) and Split 81 (`Call 6`) of `Cheval26WeakStateIdx1`.
-/

public section
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals

open scoped DY.Libsignal.Composed

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

unseal DY.Bytes

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut HandshakeKeys PQXDHState agree aliceAgreement discontinuity encodeEC
   pqxdhIkm pqxdhKdf pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (MessageKeys RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte parseTrSignalMsg skippedSeeds
   spqrA2B spqrB2A trHonestWireMsg trMsgKeys zeroSalt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (Compat Ghost OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup bobChain bobKeys
   bobTerms gamma gamma' ofByteArray parsePreKeyWire plaintextTerms randTerm setupPublic
   setupSecret spqrIdx spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberCt2 compKyberCt2_length
   compKyberE1 compKyberE2 compKyberPk compKyberPk_length compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_append listCovers_mono listCovers_nil)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
  (encMac encOut encSalt encSt encWire iniAliceOut iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40 (sendAt37_eq_fast sendAt37_parses)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs (bobSt81 serBob)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix40EnumDefs (serAlice)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wireAt wireAt40_eq_fast wireAt40_parses wireAt81_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
  (sendAt80_eq_fast sendAt80_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
  (compKyberE1_length compKyberE2_length compKyberRow1_encaps_decaps compKyberRow2_encaps_decaps)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Raw `setup`-Normalized Symbolic Helpers -/

@[expose] def rawOut (tr : ExecTrace) : AliceHandshakeOut :=
  iniAliceOut tr (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32))
    (DY.DiffieHellman.dhPk (randTerm 10 32)) (DY.PQKem.kemPk (randTerm 16 64)) none

@[expose] def rawSt0 (tr : ExecTrace) : TRState :=
  iniAliceStartState tr "bob" (rawOut tr)

@[expose] def rawEncWire (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  let (_, key, pqMsg) := DY.Spqr.spqrSend stA.spqr (randTerm (tr.length + 1) cl)
  let (_, seed) := kdfCk stA.cks
  let keys := trMsgKeys key seed
  trHonestWireMsg (DY.DiffieHellman.dhPk stA.dhs) stA.ns stA.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr.length 32)) pqMsg

@[expose] def rawEncMac (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  let (_, key, _) := DY.Spqr.spqrSend stA.spqr (randTerm (tr.length + 1) cl)
  let (_, seed) := kdfCk stA.cks
  let keys := trMsgKeys key seed
  computeMac keys.macKey stA.myIk stA.peerIk (rawEncWire tr stA cl)

@[expose] def rawEncOut (tr : ExecTrace) (stA : TRState) (cl : Nat) : DY.Bytes :=
  DY.Concat.concat (rawEncWire tr stA cl) (rawEncMac tr stA cl)

theorem iniAliceOut_eq_rawOut {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) (tr : ExecTrace) :
    iniAliceOut tr (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none =
      rawOut tr := by
  rw [CompMemoInjGt.setupSecret_0 hNe, CompMemoInjGt.setupPublic_2 hNe,
      CompMemoInjGt.setupPublic_4 hNe, CompMemoInjGt.setupPublic_6 hNe]
  rfl

theorem iniAliceStartState_eq_rawSt0 {r : ProtocolSetup} (hNe : r.alice ≠ r.bob)
    (hbob : r.bob = "bob") (tr : ExecTrace) :
    iniAliceStartState tr r.bob
      (iniAliceOut tr (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) =
      rawSt0 tr := by
  rw [iniAliceOut_eq_rawOut hNe, hbob]
  rfl

theorem encWire_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encWire tr stA cl (tr.length + 2) = rawEncWire tr stA cl := by
  unfold encWire rawEncWire
  rw [WsIdx1Split40OwnSalt.encSalt_self]

theorem encMac_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encMac tr stA cl (tr.length + 2) = rawEncMac tr stA cl := by
  unfold encMac rawEncMac
  rw [WsIdx1Split40OwnSalt.encSalt_self, encWire_self_eq_raw]

theorem encOut_self_eq_raw (tr : ExecTrace) (stA : TRState) (cl : Nat) :
    encOut tr stA cl (tr.length + 2) = rawEncOut tr stA cl := by
  unfold encOut rawEncOut
  rw [encWire_self_eq_raw, encMac_self_eq_raw]

private theorem rawEncWire_rawSt0_eq (tr tr' : ExecTrace) (cl : Nat) :
    rawEncWire tr' (rawSt0 tr) cl =
      DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion
        (DY.DiffieHellman.dhPk (rawSt0 tr).dhs) (rawSt0 tr).ns (rawSt0 tr).pn
        (DY.SymEnc.symEnc
          (trMsgKeys
            (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
            (kdfCk (rawSt0 tr).cks).2).cipherKey
          (trMsgKeys
            (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
            (kdfCk (rawSt0 tr).cks).2).iv
          (randTerm tr'.length 32))
        (DY.Spqr.spqrSend (rawSt0 tr).spqr (randTerm (tr'.length + 1) cl)).2.2
        DY.TrWire.canonicalVariation := by
  unfold rawEncWire
  change DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion
    (DY.DiffieHellman.dhPk (rawSt0 tr).dhs) (rawSt0 tr).ns (rawSt0 tr).pn
    (DY.SymEnc.symEnc
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
        (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).cipherKey
      (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
        (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).iv
      (randTerm tr'.length 32))
    (DY.Spqr.spqrSend (rawSt0 tr).spqr (randTerm (tr'.length + 1) cl)).2.2
    DY.TrWire.canonicalVariation = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]

private theorem rawEncMac_rawSt0_eq (tr tr' : ExecTrace) (cl : Nat) :
    rawEncMac tr' (rawSt0 tr) cl =
      computeMac
        (trMsgKeys
          (DY.Spqr.spqrChainKey (rawOut tr).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr).cks).2).macKey
        (rawSt0 tr).myIk (rawSt0 tr).peerIk (rawEncWire tr' (rawSt0 tr) cl) := by
  unfold rawEncMac
  change computeMac
    (trMsgKeys (DY.Spqr.spqrSend (DY.Spqr.spqrInit (rawOut tr).keys.pqr spqrA2B)
      (randTerm (tr'.length + 1) cl)).2.1 (kdfCk (rawSt0 tr).cks).2).macKey
    (rawSt0 tr).myIk (rawSt0 tr).peerIk (rawEncWire tr' (rawSt0 tr) cl) = _
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq]

/-! ## 2. Reusable Protocol `Val` Builders & `ValCovers` Proofs -/

private theorem ofByteArray_b0 : ofByteArray ⟨#[0]⟩ = [0#8] := by decide +kernel
private theorem ofByteArray_b1 : ofByteArray ⟨#[1]⟩ = [1#8] := by decide +kernel
private theorem ofByteArray_b2 : ofByteArray ⟨#[2]⟩ = [2#8] := by decide +kernel
private theorem ofByteArray_b3 : ofByteArray ⟨#[3]⟩ = [3#8] := by decide +kernel
private theorem ofByteArray_b5 : ofByteArray ⟨#[5]⟩ = [5#8] := by decide +kernel
private theorem ofByteArray_zero32 : ofByteArray ⟨Array.replicate 32 0⟩ = zeroSaltBytes := by
  decide +kernel
private theorem ofByteArray_ff32 : ofByteArray ⟨Array.replicate 32 0xFF⟩ = ff32Bytes := by
  decide +kernel
private theorem ofByteArray_idx1 : ofByteArray ⟨#[1, 0, 0, 0]⟩ = [1#8, 0#8, 0#8, 0#8] := by
  decide +kernel
private theorem ofByteArray_idx2 : ofByteArray ⟨#[2, 0, 0, 0]⟩ = [2#8, 0#8, 0#8, 0#8] := by
  decide +kernel

@[expose] def vSerializedIk (pk : Val) : Val := vConcat (vLit [5#8]) pk

theorem covers_vSerializedIk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {pk : Val} {tpk : DY.Bytes}
    (hpk : ValCovers interp S g pts shapeFn pk tpk) :
    ValCovers interp S g pts shapeFn (vSerializedIk pk) (serializedIk tpk) :=
  covers_vConcat (covers_vLitBytes ofByteArray_b5) hpk

theorem covers_vHandshakeKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {baseTag ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat}
    {ikA ikB spkB pqpk ekSk ent : Val}
    {tikA tikB tspkB tpqpk tek tent : DY.Bytes}
    {ctBs ssBs : HwBytes}
    (hikA : ValCovers interp S g pts shapeFn ikA tikA)
    (hikB : ValCovers interp S g pts shapeFn ikB tikB)
    (hspkB : ValCovers interp S g pts shapeFn spkB tspkB)
    (hpqpk : ValCovers interp S g pts shapeFn pqpk tpqpk)
    (hekSk : ValCovers interp S g pts shapeFn ekSk tek)
    (hent : ValCovers interp S g pts shapeFn ent tent)
    (hikA_len : ikA.1.length = 32) (hikB_len : ikB.1.length = 32)
    (hspkB_len : spkB.1.length = 32) (hek_len : ekSk.1.length = 32)
    (hpqpk_len : pqpk.1.length = 1568) (hent_len : ent.1.length = 32)
    (hct_len : ctBs.length = 1568)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pqpk.1 ent.1 = (ctBs, ssBs))
    (hikAPk_sh : ikAPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikA)).shape = shapeFn ikAPkTag)
    (hikBPk_sh : ikBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikB)).shape = shapeFn ikBPkTag)
    (hspkBPk_sh : spkBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tspkB)).shape = shapeFn spkBPkTag)
    (hekPk_sh : ekPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tek)).shape = shapeFn ekPkTag)
    (hdh1_sh : dh1Tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tikA)).shape = shapeFn dh1Tag)
    (h0_sh : baseTag + 0 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tikB) tek)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tek)).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (DY.PQKem.kemEncap tpqpk tent).2).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (hmac zeroSalt
        (pqxdhIkm (agree (DY.DiffieHellman.dhPk tspkB) tikA)
          (agree (DY.DiffieHellman.dhPk tikB) tek)
          (agree (DY.DiffieHellman.dhPk tspkB) tek) none
          (DY.PQKem.kemEncap tpqpk tent).2))).shape = shapeFn (baseTag + 3))
    (h4_sh : baseTag + 4 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.rk).shape = shapeFn (baseTag + 4))
    (h5_sh : baseTag + 5 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.ck).shape = shapeFn (baseTag + 5))
    (h6_sh : baseTag + 6 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.pqr).shape = shapeFn (baseTag + 6)) :
    let v := vHandshakeKeys baseTag ikA ikB spkB pqpk ekSk ent ssBs
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag
    let keys := (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
      (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2
    ValCovers interp S g pts shapeFn v.1 keys.rk ∧
    ValCovers interp S g pts shapeFn v.2.1 keys.ck ∧
    ValCovers interp S g pts shapeFn v.2.2 keys.pqr := by
  dsimp only [vHandshakeKeys]
  have hdh1 := covers_vAgreeDhPk hc hReal hdh1_sh hikAPk_sh hspkBPk_sh hikA hspkB hikA_len hspkB_len
  have hdh2 := covers_vAgreeDhPk hc hReal h0_sh hekPk_sh hikBPk_sh hekSk hikB hek_len hikB_len
  have hdh3 := covers_vAgreeDhPk hc hReal h1_sh hekPk_sh hspkBPk_sh hekSk hspkB hek_len hspkB_len
  have hss := covers_vKemEncapSndKnown hReal h2_sh hpqpk hent hpqpk_len hent_len hct_len hEnc
  have hikm := covers_vConcat (covers_vLitBytes ofByteArray_ff32)
    (covers_vConcat hdh1 (covers_vConcat hdh2 (covers_vConcat hdh3 hss)))
  have hprk := valCovers_dedup (covers_vKdf hReal h3_sh (covers_vLitBytes ofByteArray_zero32) hikm)
  have hinfo : ValCovers interp S g pts shapeFn (vLit pqxdhLabelBytes) pqxdhLabel :=
    covers_vLitBytes pqxdhLabelBytes_eq
  have hb1 := valCovers_dedup (covers_vKdf hReal h4_sh hprk
    (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b1)))
  have hb2 := valCovers_dedup (covers_vKdf hReal h5_sh hprk
    (covers_vConcat hb1 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b2))))
  have hb3 := valCovers_dedup (covers_vKdf hReal h6_sh hprk
    (covers_vConcat hb2 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b3))))
  exact ⟨hb1, hb2, hb3⟩

theorem covers_vHandshakeKeysKnown {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {baseTag ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat}
    {ikA ikB spkB pqpk ekSk ent : Val}
    {tikA tikB tspkB tpqpk tek tent : DY.Bytes}
    {ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ctBs ssBs : HwBytes}
    {c : HkCert}
    (hikA : ValCovers interp S g pts shapeFn ikA tikA)
    (hikB : ValCovers interp S g pts shapeFn ikB tikB)
    (hspkB : ValCovers interp S g pts shapeFn spkB tspkB)
    (hpqpk : ValCovers interp S g pts shapeFn pqpk tpqpk)
    (hekSk : ValCovers interp S g pts shapeFn ekSk tek)
    (hent : ValCovers interp S g pts shapeFn ent tent)
    (hikA_len : ikA.1.length = 32) (hikB_len : ikB.1.length = 32)
    (hspkB_len : spkB.1.length = 32) (hek_len : ekSk.1.length = 32)
    (hpqpk_len : pqpk.1.length = 1568) (hent_len : ent.1.length = 32)
    (hct_len : ctBs.length = 1568)
    (hpk_ikA : x25519PubBytesFast ikA.1 = ikAPkBs)
    (hpk_ikB : x25519PubBytesFast ikB.1 = ikBPkBs)
    (hpk_spkB : x25519PubBytesFast spkB.1 = spkBPkBs)
    (hpk_ek : x25519PubBytesFast ekSk.1 = ekPkBs)
    (hdh1_eq : x25519DhBytesFast ikA.1 spkBPkBs = dh1Bs)
    (hdh2_eq : x25519DhBytesFast ekSk.1 ikBPkBs = dh2Bs)
    (hdh3_eq : x25519DhBytesFast ekSk.1 spkBPkBs = dh3Bs)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pqpk.1 ent.1 = (ctBs, ssBs))
    (hcOk : HkCertOk dh1Bs dh2Bs dh3Bs ssBs c)
    (hikAPk_sh : ikAPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikA)).shape = shapeFn ikAPkTag)
    (hikBPk_sh : ikBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tikB)).shape = shapeFn ikBPkTag)
    (hspkBPk_sh : spkBPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tspkB)).shape = shapeFn spkBPkTag)
    (hekPk_sh : ekPkTag ≠ 0 →
      (gamma' interp S g (DY.DiffieHellman.dhPk tek)).shape = shapeFn ekPkTag)
    (hdh1_sh : dh1Tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tikA)).shape = shapeFn dh1Tag)
    (h0_sh : baseTag + 0 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tikB) tek)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tspkB) tek)).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (DY.PQKem.kemEncap tpqpk tent).2).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (hmac zeroSalt
        (pqxdhIkm (agree (DY.DiffieHellman.dhPk tspkB) tikA)
          (agree (DY.DiffieHellman.dhPk tikB) tek)
          (agree (DY.DiffieHellman.dhPk tspkB) tek) none
          (DY.PQKem.kemEncap tpqpk tent).2))).shape = shapeFn (baseTag + 3))
    (h4_sh : baseTag + 4 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.rk).shape = shapeFn (baseTag + 4))
    (h5_sh : baseTag + 5 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.ck).shape = shapeFn (baseTag + 5))
    (h6_sh : baseTag + 6 ≠ 0 →
      (gamma' interp S g (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
        (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2.pqr).shape = shapeFn (baseTag + 6)) :
    let v := vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBs c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag
    let keys := (aliceAgreement tikA tek (DY.DiffieHellman.dhPk tikB)
      (DY.DiffieHellman.dhPk tspkB) tpqpk none tent).2
    ValCovers interp S g pts shapeFn v.1 keys.rk ∧
    ValCovers interp S g pts shapeFn v.2.1 keys.ck ∧
    ValCovers interp S g pts shapeFn v.2.2 keys.pqr := by
  dsimp only [vHandshakeKeysKnown]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcOk
  have hdh1 := covers_vAgreeDhPkKnown hc hReal hdh1_sh hikAPk_sh hspkBPk_sh
    hikA hspkB hikA_len hspkB_len hpk_ikA hpk_spkB hdh1_eq
  have hdh2 := covers_vAgreeDhPkKnown hc hReal h0_sh hekPk_sh hikBPk_sh
    hekSk hikB hek_len hikB_len hpk_ek hpk_ikB hdh2_eq
  have hdh3 := covers_vAgreeDhPkKnown hc hReal h1_sh hekPk_sh hspkBPk_sh
    hekSk hspkB hek_len hspkB_len hpk_ek hpk_spkB hdh3_eq
  have hss := covers_vKemEncapSndKnown hReal h2_sh hpqpk hent hpqpk_len hent_len hct_len hEnc
  have hikm := covers_vConcat (covers_vLitBytes ofByteArray_ff32)
    (covers_vConcat hdh1 (covers_vConcat hdh2 (covers_vConcat hdh3 hss)))
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h3_sh
    (covers_vLitBytes ofByteArray_zero32) hikm hc0)
  have hinfo : ValCovers interp S g pts shapeFn (vLit pqxdhLabelBytes) pqxdhLabel :=
    covers_vLitBytes pqxdhLabelBytes_eq
  have hb1 := valCovers_dedup (covers_vKdfKnown (outBs := c.rk) hReal h4_sh hprk
    (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hb2 := valCovers_dedup (covers_vKdfKnown (outBs := c.ck) hReal h5_sh hprk
    (covers_vConcat hb1 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  have hb3 := valCovers_dedup (covers_vKdfKnown (outBs := c.pqr) hReal h6_sh hprk
    (covers_vConcat hb2 (covers_vConcat hinfo (covers_vLitBytes ofByteArray_b3)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc3))
  exact ⟨hb1, hb2, hb3⟩

@[expose] def withHandshakeKeysKnown {α : Type} (baseTag : Nat)
    (ikA ikB spkB pqpk ekSk ent : Val)
    (ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes)
    (c : HkCert)
    (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat)
    (k : Val → Val → Val → α) : α :=
  let dh1 := vAgreeDhPkKnown dh1Tag ikAPkTag spkBPkTag ikA spkB ikAPkBs spkBPkBs dh1Bs
  let dh2 := vAgreeDhPkKnown (baseTag + 0) ekPkTag ikBPkTag ekSk ikB ekPkBs ikBPkBs dh2Bs
  let dh3 := vAgreeDhPkKnown (baseTag + 1) ekPkTag spkBPkTag ekSk spkB ekPkBs spkBPkBs dh3Bs
  let ss := vKemEncapSndKnown (baseTag + 2) pqpk ent ssBytes
  let ikm := vConcat (vLit ff32Bytes) (vConcat dh1 (vConcat dh2 (vConcat dh3 ss)))
  withVal (vKdfKnown (baseTag + 3) (vLit zeroSaltBytes) ikm c.prk) fun prk =>
  let info := vLit pqxdhLabelBytes
  withVal (vKdfKnown (baseTag + 4) prk (vConcat info (vLit [1#8])) c.rk) fun b1 =>
  withVal (vKdfKnown (baseTag + 5) prk (vConcat b1 (vConcat info (vLit [2#8]))) c.ck) fun b2 =>
  withVal (vKdfKnown (baseTag + 6) prk (vConcat b2 (vConcat info (vLit [3#8])) ) c.pqr) fun b3 =>
    k b1 b2 b3

theorem withHandshakeKeysKnown_eq {α : Type} (baseTag : Nat)
    (ikA ikB spkB pqpk ekSk ent : Val)
    (ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes)
    (c : HkCert)
    (ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat)
    (k : Val → Val → Val → α) :
    withHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag k =
    let v := vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag
    k v.1 v.2.1 v.2.2 := by
  unfold withHandshakeKeysKnown vHandshakeKeysKnown
  simp only [withVal_eq]

theorem step_withHandshakeKeysKnown {α : Type} {baseTag : Nat}
    {ikA ikB spkB pqpk ekSk ent : Val}
    {ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes : HwBytes}
    {c : HkCert}
    {ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag : Nat}
    {rk ck pqr : Val}
    (h : vHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
           ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
           ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag = (rk, ck, pqr))
    (k : Val → Val → Val → α) :
    withHandshakeKeysKnown baseTag ikA ikB spkB pqpk ekSk ent
      ikAPkBs ikBPkBs spkBPkBs ekPkBs dh1Bs dh2Bs dh3Bs ssBytes c
      ikAPkTag ikBPkTag spkBPkTag ekPkTag dh1Tag k = k rk ck pqr := by
  rw [withHandshakeKeysKnown_eq]; dsimp only; rw [h]

@[expose] def vKdfRk (baseTag : Nat) (rk dhOut : Val) (c : RkCert) : Val × Val :=
  let prk := vDedup (vKdfKnown (baseTag + 0) rk dhOut c.prk)
  let wr := vLit whisperRatchetBytes
  let b1 := vDedup (vKdfKnown (baseTag + 1) prk (vConcat wr (vLit [1#8])) c.b1)
  let b2 := vDedup (vKdfKnown (baseTag + 2) prk (vConcat b1 (vConcat wr (vLit [2#8]))) c.b2)
  (b1, b2)

theorem covers_vKdfRk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat} {rk dhOut : Val} {trk tdh : DY.Bytes}
    {rkBs dhBs : HwBytes} {c : RkCert}
    (hrk : ValCovers interp S g pts shapeFn rk trk)
    (hdh : ValCovers interp S g pts shapeFn dhOut tdh)
    (hrk_bs : rk.1 = rkBs) (hdh_bs : dhOut.1 = dhBs)
    (hcOk : RkCertOk rkBs dhBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac trk tdh)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 → (gamma' interp S g (kdfRk trk tdh).1).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 → (gamma' interp S g (kdfRk trk tdh).2).shape = shapeFn (baseTag + 2)) :
    ValCovers interp S g pts shapeFn (vKdfRk baseTag rk dhOut c).1 (kdfRk trk tdh).1 ∧
    ValCovers interp S g pts shapeFn (vKdfRk baseTag rk dhOut c).2 (kdfRk trk tdh).2 := by
  dsimp only [vKdfRk]
  obtain ⟨hc0, hc1, hc2⟩ := hcOk
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h0_sh hrk hdh
    (by rw [hrk_bs, hdh_bs]; exact hc0))
  have hwr : ValCovers interp S g pts shapeFn (vLit whisperRatchetBytes) (lit "WhisperRatchet") :=
    covers_vLitBytes whisperRatchetBytes_eq
  have hb1 := valCovers_dedup (covers_vKdfKnown (outBs := c.b1) hReal h1_sh hprk
    (covers_vConcat hwr (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hb2 := valCovers_dedup (covers_vKdfKnown (outBs := c.b2) hReal h2_sh hprk
    (covers_vConcat hb1 (covers_vConcat hwr (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  exact ⟨hb1, hb2⟩

@[expose] def vKdfCk (ckTag seedTag : Nat) (ck : Val) (c : CkCert) : Val × Val :=
  (vDedup (vKdfKnown ckTag ck (vLit [2#8]) c.c1),
   vDedup (vKdfKnown seedTag ck (vLit [1#8]) c.c2))

theorem covers_vKdfCk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {ckTag seedTag : Nat} {ck : Val} {tck : DY.Bytes}
    {ckBs : HwBytes} {c : CkCert}
    (hck : ValCovers interp S g pts shapeFn ck tck)
    (hck_bs : ck.1 = ckBs)
    (hcOk : CkCertOk ckBs c)
    (h1_sh : ckTag ≠ 0 → (gamma' interp S g (kdfCk tck).1).shape = shapeFn ckTag)
    (h2_sh : seedTag ≠ 0 → (gamma' interp S g (kdfCk tck).2).shape = shapeFn seedTag) :
    ValCovers interp S g pts shapeFn (vKdfCk ckTag seedTag ck c).1 (kdfCk tck).1 ∧
    ValCovers interp S g pts shapeFn (vKdfCk ckTag seedTag ck c).2 (kdfCk tck).2 :=
  ⟨valCovers_dedup (covers_vKdfKnown (outBs := c.c1) hReal h1_sh hck (covers_vLitBytes ofByteArray_b2)
    (by dsimp only [vLit]; rw [hck_bs]; exact hcOk.1)),
   valCovers_dedup (covers_vKdfKnown (outBs := c.c2) hReal h2_sh hck (covers_vLitBytes ofByteArray_b1)
    (by dsimp only [vLit]; rw [hck_bs]; exact hcOk.2))⟩

@[expose] def vTrMsgKeys (baseTag : Nat) (salt seed : Val) (c : MkCert) : Val × Val × Val :=
  let prk := vDedup (vKdfKnown (baseTag + 0) salt seed c.prk)
  let wm := vLit whisperMsgKeysBytes
  let ck := vDedup (vKdfKnown (baseTag + 1) prk (vConcat wm (vLit [1#8])) c.ck)
  let mk := vDedup (vKdfKnown (baseTag + 2) prk (vConcat ck (vConcat wm (vLit [2#8]))) c.macKey)
  let iv := vDedup (vKdfKnown (baseTag + 3) prk (vConcat mk (vConcat wm (vLit [3#8]))) c.iv)
  (ck, mk, iv)

theorem covers_vTrMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat} {salt seed : Val} {tsalt tseed : DY.Bytes}
    {saltBs seedBs : HwBytes} {c : MkCert}
    (hsalt : ValCovers interp S g pts shapeFn salt tsalt)
    (hseed : ValCovers interp S g pts shapeFn seed tseed)
    (hsalt_bs : salt.1 = saltBs) (hseed_bs : seed.1 = seedBs)
    (hcOk : MkCertOk saltBs seedBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac tsalt tseed)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).cipherKey).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).macKey).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).iv).shape = shapeFn (baseTag + 3)) :
    let v := vTrMsgKeys baseTag salt seed c
    let mk := trMsgKeys tsalt tseed
    ValCovers interp S g pts shapeFn v.1 mk.cipherKey ∧
    ValCovers interp S g pts shapeFn v.2.1 mk.macKey ∧
    ValCovers interp S g pts shapeFn v.2.2 mk.iv := by
  dsimp only [vTrMsgKeys]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcOk
  have hprk := valCovers_dedup (covers_vKdfKnown (outBs := c.prk) hReal h0_sh hsalt hseed
    (by rw [hsalt_bs, hseed_bs]; exact hc0))
  have hwm : ValCovers interp S g pts shapeFn (vLit whisperMsgKeysBytes) (lit "WhisperMessageKeys") :=
    covers_vLitBytes whisperMsgKeysBytes_eq
  have hck := valCovers_dedup (covers_vKdfKnown (outBs := c.ck) hReal h1_sh hprk
    (covers_vConcat hwm (covers_vLitBytes ofByteArray_b1))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, id_eq]; exact hc1))
  have hmk := valCovers_dedup (covers_vKdfKnown (outBs := c.macKey) hReal h2_sh hprk
    (covers_vConcat hck (covers_vConcat hwm (covers_vLitBytes ofByteArray_b2)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc2))
  have hiv := valCovers_dedup (covers_vKdfKnown (outBs := c.iv) hReal h3_sh hprk
    (covers_vConcat hmk (covers_vConcat hwm (covers_vLitBytes ofByteArray_b3)))
    (by dsimp only [vDedup, vConcat, vLit]; rw [forceListBV8_eq, forceListBV8_eq, id_eq]; exact hc3))
  exact ⟨hck, hmk, hiv⟩

@[expose] def vComputeMac (hmacTag macTag : Nat) (macKey senderIk receiverIk wire : Val)
    (hmacBs : HwBytes) : Val :=
  vDedup (vTrunc8 macTag
    (vKdfKnown hmacTag macKey (vConcat senderIk (vConcat receiverIk wire)) hmacBs))

theorem covers_vComputeMac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {hmacTag macTag : Nat}
    {macKey senderIk receiverIk wire : Val} {tmk tsik trik twire : DY.Bytes}
    {mkBs sikBs rikBs wireBs hmacBs : HwBytes}
    (hmk : ValCovers interp S g pts shapeFn macKey tmk)
    (hsik : ValCovers interp S g pts shapeFn senderIk tsik)
    (hrik : ValCovers interp S g pts shapeFn receiverIk trik)
    (hwire : ValCovers interp S g pts shapeFn wire twire)
    (hmk_bs : macKey.1 = mkBs) (hsik_bs : senderIk.1 = sikBs)
    (hrik_bs : receiverIk.1 = rikBs) (hwire_bs : wire.1 = wireBs)
    (hhmac : hmacSha256Fast mkBs (sikBs ++ (rikBs ++ wireBs)) = hmacBs)
    (hh_sh : hmacTag ≠ 0 →
      (gamma' interp S g (hmac tmk (DY.Concat.concat tsik (DY.Concat.concat trik twire)))).shape =
        shapeFn hmacTag)
    (hm_sh : macTag ≠ 0 →
      (gamma' interp S g (computeMac tmk tsik trik twire)).shape = shapeFn macTag) :
    ValCovers interp S g pts shapeFn (vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs)
      (computeMac tmk tsik trik twire) :=
  valCovers_dedup <| covers_vTrunc8 hm_sh <|
    covers_vKdfKnown (outBs := hmacBs) hReal hh_sh hmk (covers_vConcat hsik (covers_vConcat hrik hwire))
      (by dsimp only [vConcat]; rw [hmk_bs, hsik_bs, hrik_bs, hwire_bs]; exact hhmac)

/-- 4-element `Val` list `[mk.cipherKey, mk.macKey, mk.iv, computeMac ...]` using 6 tags
`baseTag + 0 .. baseTag + 5`. -/
@[expose] def vTrialFour (baseTag : Nat) (salt seed senderIk receiverIk wire : Val)
    (c : TrialCert) : List Val :=
  let (ck, mk, iv) := vTrMsgKeys baseTag salt seed c.keys
  [ck, mk, iv, vComputeMac (baseTag + 4) (baseTag + 5) mk senderIk receiverIk wire c.hmac]

theorem covers_vTrialFour {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp) {baseTag : Nat}
    {salt seed senderIk receiverIk wire : Val} {tsalt tseed tsik trik twire : DY.Bytes}
    {saltBs seedBs sikBs rikBs wireBs : HwBytes} {c : TrialCert}
    (hsalt : ValCovers interp S g pts shapeFn salt tsalt)
    (hseed : ValCovers interp S g pts shapeFn seed tseed)
    (hsik : ValCovers interp S g pts shapeFn senderIk tsik)
    (hrik : ValCovers interp S g pts shapeFn receiverIk trik)
    (hwire : ValCovers interp S g pts shapeFn wire twire)
    (hsalt_bs : salt.1 = saltBs) (hseed_bs : seed.1 = seedBs)
    (hsik_bs : senderIk.1 = sikBs) (hrik_bs : receiverIk.1 = rikBs)
    (hwire_bs : wire.1 = wireBs)
    (hcOk : TrialCertOk saltBs seedBs sikBs rikBs wireBs c)
    (h0_sh : baseTag + 0 ≠ 0 → (gamma' interp S g (hmac tsalt tseed)).shape = shapeFn (baseTag + 0))
    (h1_sh : baseTag + 1 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).cipherKey).shape = shapeFn (baseTag + 1))
    (h2_sh : baseTag + 2 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).macKey).shape = shapeFn (baseTag + 2))
    (h3_sh : baseTag + 3 ≠ 0 →
      (gamma' interp S g (trMsgKeys tsalt tseed).iv).shape = shapeFn (baseTag + 3))
    (h4_sh : baseTag + 4 ≠ 0 →
      (gamma' interp S g (hmac (trMsgKeys tsalt tseed).macKey
        (DY.Concat.concat tsik (DY.Concat.concat trik twire)))).shape = shapeFn (baseTag + 4))
    (h5_sh : baseTag + 5 ≠ 0 →
      (gamma' interp S g (computeMac (trMsgKeys tsalt tseed).macKey tsik trik twire)).shape =
        shapeFn (baseTag + 5)) :
    let mk := trMsgKeys tsalt tseed
    List.Forall₂ (ValCovers interp S g pts shapeFn)
      (vTrialFour baseTag salt seed senderIk receiverIk wire c)
      [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey tsik trik twire] := by
  obtain ⟨hck, hmk, hiv⟩ := covers_vTrMsgKeys hReal hsalt hseed hsalt_bs hseed_bs hcOk.1
    h0_sh h1_sh h2_sh h3_sh
  have hmac := covers_vComputeMac hReal hmk hsik hrik hwire
    (forceListBV8_eq _ _) hsik_bs hrik_bs hwire_bs hcOk.2 h4_sh h5_sh
  exact .cons hck (.cons hmk (.cons hiv (.cons hmac .nil)))

@[expose] def withKdfRk {α : Type} (baseTag : Nat) (rk dhOut : Val) (c : RkCert)
    (k : Val → Val → α) : α :=
  withVal (vKdfKnown (baseTag + 0) rk dhOut c.prk) fun prk =>
  let wr := vLit whisperRatchetBytes
  withVal (vKdfKnown (baseTag + 1) prk (vConcat wr (vLit [1#8])) c.b1) fun b1 =>
  withVal (vKdfKnown (baseTag + 2) prk (vConcat b1 (vConcat wr (vLit [2#8]))) c.b2) fun b2 =>
    k b1 b2

theorem withKdfRk_eq {α : Type} (baseTag : Nat) (rk dhOut : Val) (c : RkCert)
    (k : Val → Val → α) :
    withKdfRk baseTag rk dhOut c k = k (vKdfRk baseTag rk dhOut c).1 (vKdfRk baseTag rk dhOut c).2 := by
  unfold withKdfRk vKdfRk
  simp only [withVal_eq]

theorem step_withKdfRk {α : Type} {baseTag : Nat} {rk dhOut b1 b2 : Val} {c : RkCert}
    (h : vKdfRk baseTag rk dhOut c = (b1, b2)) (k : Val → Val → α) :
    withKdfRk baseTag rk dhOut c k = k b1 b2 := by
  rw [withKdfRk_eq, h]

@[expose] def withKdfCk {α : Type} (ckTag seedTag : Nat) (ck : Val) (c : CkCert)
    (k : Val → Val → α) : α :=
  withVal (vKdfKnown ckTag ck (vLit [2#8]) c.c1) fun c1 =>
  withVal (vKdfKnown seedTag ck (vLit [1#8]) c.c2) fun c2 =>
    k c1 c2

theorem withKdfCk_eq {α : Type} (ckTag seedTag : Nat) (ck : Val) (c : CkCert)
    (k : Val → Val → α) :
    withKdfCk ckTag seedTag ck c k =
      k (vKdfCk ckTag seedTag ck c).1 (vKdfCk ckTag seedTag ck c).2 := by
  unfold withKdfCk vKdfCk
  simp only [withVal_eq]

theorem step_withKdfCk {α : Type} {ckTag seedTag : Nat} {ck c1 c2 : Val} {c : CkCert}
    (h : vKdfCk ckTag seedTag ck c = (c1, c2)) (k : Val → Val → α) :
    withKdfCk ckTag seedTag ck c k = k c1 c2 := by
  rw [withKdfCk_eq, h]

@[expose] def withTrMsgKeys {α : Type} (baseTag : Nat) (salt seed : Val) (c : MkCert)
    (k : Val → Val → Val → α) : α :=
  withVal (vKdfKnown (baseTag + 0) salt seed c.prk) fun prk =>
  let wm := vLit whisperMsgKeysBytes
  withVal (vKdfKnown (baseTag + 1) prk (vConcat wm (vLit [1#8])) c.ck) fun ck =>
  withVal (vKdfKnown (baseTag + 2) prk (vConcat ck (vConcat wm (vLit [2#8]))) c.macKey) fun mk =>
  withVal (vKdfKnown (baseTag + 3) prk (vConcat mk (vConcat wm (vLit [3#8]))) c.iv) fun iv =>
    k ck mk iv

theorem withTrMsgKeys_eq {α : Type} (baseTag : Nat) (salt seed : Val) (c : MkCert)
    (k : Val → Val → Val → α) :
    withTrMsgKeys baseTag salt seed c k =
      let v := vTrMsgKeys baseTag salt seed c
      k v.1 v.2.1 v.2.2 := by
  unfold withTrMsgKeys vTrMsgKeys
  simp only [withVal_eq]

theorem step_withTrMsgKeys {α : Type} {baseTag : Nat} {salt seed ck mk iv : Val} {c : MkCert}
    (h : vTrMsgKeys baseTag salt seed c = (ck, mk, iv))
    (k : Val → Val → Val → α) :
    withTrMsgKeys baseTag salt seed c k = k ck mk iv := by
  rw [withTrMsgKeys_eq]; dsimp only; rw [h]

@[expose] def withComputeMac {α : Type} (hmacTag macTag : Nat)
    (macKey senderIk receiverIk wire : Val) (hmacBs : HwBytes) (k : Val → α) : α :=
  withVal (vTrunc8 macTag
    (vKdfKnown hmacTag macKey (vConcat senderIk (vConcat receiverIk wire)) hmacBs)) k

theorem withComputeMac_eq {α : Type} (hmacTag macTag : Nat)
    (macKey senderIk receiverIk wire : Val) (hmacBs : HwBytes) (k : Val → α) :
    withComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs k =
      k (vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs) := by
  unfold withComputeMac vComputeMac
  rw [withVal_eq]

theorem step_withComputeMac {α : Type} {hmacTag macTag : Nat}
    {macKey senderIk receiverIk wire m : Val} {hmacBs : HwBytes}
    (h : vComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs = m)
    (k : Val → α) :
    withComputeMac hmacTag macTag macKey senderIk receiverIk wire hmacBs k = k m := by
  rw [withComputeMac_eq, h]

@[expose] def withTrialFour {α : Type} (baseTag : Nat)
    (salt seed senderIk receiverIk wire : Val) (c : TrialCert) (k : List Val → α) : α :=
  withTrMsgKeys baseTag salt seed c.keys fun ck mk iv =>
  withComputeMac (baseTag + 4) (baseTag + 5) mk senderIk receiverIk wire c.hmac fun mac =>
    k [ck, mk, iv, mac]

theorem withTrialFour_eq {α : Type} (baseTag : Nat)
    (salt seed senderIk receiverIk wire : Val) (c : TrialCert) (k : List Val → α) :
    withTrialFour baseTag salt seed senderIk receiverIk wire c k =
      k (vTrialFour baseTag salt seed senderIk receiverIk wire c) := by
  unfold withTrialFour vTrialFour
  rw [withTrMsgKeys_eq]
  dsimp only
  rw [withComputeMac_eq]

/-! ## 3. Unified `bscShapeFn` (`1..124`) & Concrete `Val` DAG -/

@[expose] def trialShapeAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed senderIk receiverIk wire : DY.Bytes) : Nat → DY.Bytes
  | 0 => (gamma' i S g (hmac salt seed)).shape
  | 1 => (gamma' i S g (trMsgKeys salt seed).cipherKey).shape
  | 2 => (gamma' i S g (trMsgKeys salt seed).macKey).shape
  | 3 => (gamma' i S g (trMsgKeys salt seed).iv).shape
  | 4 => (gamma' i S g (hmac (trMsgKeys salt seed).macKey
            (DY.Concat.concat senderIk (DY.Concat.concat receiverIk wire)))).shape
  | 5 => (gamma' i S g (computeMac (trMsgKeys salt seed).macKey senderIk receiverIk wire)).shape
  | _ => Comparse.BytesLike.empty

@[expose] def bscShapeFn (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) (tag : Nat) : DY.Bytes :=
  let o₁ := rawOut tr₁
  let stA₁ := rawSt0 tr₁
  let stA₁' := encSt tr₂ stA₁ cl₁
  let salt₁ := DY.Spqr.spqrChainKey o₁.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let seed₁ := (kdfCk stA₁.cks).2
  let mk₁ := trMsgKeys salt₁ seed₁
  let wire₁ := rawEncWire tr₂ stA₁ cl₁
  let salt₂ := (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.1
  let seed₂ := (kdfCk stA₁'.cks).2
  let mk₂ := trMsgKeys salt₂ seed₂
  let wire₂ := rawEncWire tr₃ stA₁' cl₂
  let dhsB := randTerm tr_bob.length 32
  let dhB := agree (DY.DiffieHellman.dhPk stA₁.dhs) dhsB
  let o₂ := rawOut tr₄
  let stA₂ := rawSt0 tr₄
  let salt₅ := DY.Spqr.spqrChainKey o₂.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let seed₅ := (kdfCk stA₂.cks).2
  let mk₅ := trMsgKeys salt₅ seed₅
  let wire₅ := rawEncWire tr₅ stA₂ cl₅
  let dh_s1 := agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA₁.dhs
  let c81Ck := (kdfRk o₂.keys.rk dh_s1).2
  let seed₈₁ := (kdfCk c81Ck).2
  match tag with
  | 1 => randTerm 0 32
  | 2 => randTerm 5 32
  | 3 => randTerm 10 32
  | 4 => randTerm 16 64
  | 5 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 0 32))).shape
  | 6 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 5 32))).shape
  | 7 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 10 32))).shape
  | 8 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))).shape
  | 10 => randTerm tr₁.length 32
  | 11 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm tr₁.length 32))).shape
  | 12 => randTerm (tr₁.length + 1) 32
  | 13 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (tr₁.length + 1) 32)).1).shape
  | 14 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 5 32))
            (randTerm tr₁.length 32))).shape
  | 15 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32))
            (randTerm tr₁.length 32))).shape
  | 16 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (tr₁.length + 1) 32)).2).shape
  | 17 => (gamma' i S g (hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32)) none
              (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
                (randTerm (tr₁.length + 1) 32)).2))).shape
  | 18 => (gamma' i S g o₁.keys.rk).shape
  | 19 => (gamma' i S g o₁.keys.ck).shape
  | 20 => (gamma' i S g o₁.keys.pqr).shape
  | 21 => randTerm (tr₁.length + 2) 32
  | 22 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32))).shape
  | 23 => (gamma' i S g dh_s1).shape
  | 24 => (gamma' i S g (hmac o₁.keys.rk dh_s1)).shape
  | 25 => (gamma' i S g stA₁.rk).shape
  | 26 => (gamma' i S g stA₁.cks).shape
  | 27 => (gamma' i S g (kdfCk stA₁.cks).1).shape
  | 28 => (gamma' i S g seed₁).shape
  | 29 => (gamma' i S g (kdfCk stA₁'.cks).1).shape
  | 30 => (gamma' i S g seed₂).shape
  | 31 => randTerm tr₂.length 32
  | 32 => randTerm (tr₂.length + 1) cl₁
  | 33 => (gamma' i S g (hmac salt₁ seed₁)).shape
  | 34 => (gamma' i S g mk₁.cipherKey).shape
  | 35 => (gamma' i S g mk₁.macKey).shape
  | 36 => (gamma' i S g mk₁.iv).shape
  | 37 => (gamma' i S g (DY.SymEnc.symEnc mk₁.cipherKey mk₁.iv (randTerm tr₂.length 32))).shape
  | 38 => (gamma' i S g (hmac mk₁.macKey
            (DY.Concat.concat stA₁.myIk (DY.Concat.concat stA₁.peerIk wire₁)))).shape
  | 39 => (gamma' i S g (computeMac mk₁.macKey stA₁.myIk stA₁.peerIk wire₁)).shape
  | 40 => randTerm tr₃.length 32
  | 41 => randTerm (tr₃.length + 1) cl₂
  | 42 => (gamma' i S g (hmac salt₂ seed₂)).shape
  | 43 => (gamma' i S g mk₂.cipherKey).shape
  | 44 => (gamma' i S g mk₂.macKey).shape
  | 45 => (gamma' i S g mk₂.iv).shape
  | 46 => (gamma' i S g (DY.SymEnc.symEnc mk₂.cipherKey mk₂.iv (randTerm tr₃.length 32))).shape
  | 47 => (gamma' i S g (hmac mk₂.macKey
            (DY.Concat.concat stA₁.myIk (DY.Concat.concat stA₁.peerIk wire₂)))).shape
  | 48 => (gamma' i S g (computeMac mk₂.macKey stA₁.myIk stA₁.peerIk wire₂)).shape
  | 50 | 51 | 52 | 53 | 54 | 55 =>
    trialShapeAt i S g DY.Spqr.zeroKey seed₂ stA₁.myIk stA₁.peerIk wire₂ (tag - 50)
  | 56 | 57 | 58 | 59 | 60 | 61 =>
    trialShapeAt i S g salt₁ seed₂ stA₁.myIk stA₁.peerIk wire₂ (tag - 56)
  | 62 => dhsB
  | 63 => (gamma' i S g (DY.DiffieHellman.dhPk dhsB)).shape
  | 64 => (gamma' i S g dhB).shape
  | 65 => (gamma' i S g (hmac stA₁.rk dhB)).shape
  | 66 => (gamma' i S g (kdfRk stA₁.rk dhB).1).shape
  | 67 => (gamma' i S g (kdfRk stA₁.rk dhB).2).shape
  | 68 => randTerm tr₄.length 32
  | 69 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm tr₄.length 32))).shape
  | 70 => randTerm (tr₄.length + 1) 32
  | 71 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (tr₄.length + 1) 32)).1).shape
  | 72 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 5 32))
            (randTerm tr₄.length 32))).shape
  | 73 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32))
            (randTerm tr₄.length 32))).shape
  | 74 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
            (randTerm (tr₄.length + 1) 32)).2).shape
  | 75 => (gamma' i S g (hmac zeroSalt
            (pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₄.length 32))
              (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₄.length 32)) none
              (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64))
                (randTerm (tr₄.length + 1) 32)).2))).shape
  | 76 => (gamma' i S g o₂.keys.rk).shape
  | 77 => (gamma' i S g o₂.keys.ck).shape
  | 78 => (gamma' i S g o₂.keys.pqr).shape
  | 79 => randTerm (tr₄.length + 2) 32
  | 80 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm (tr₄.length + 2) 32))).shape
  | 81 => (gamma' i S g (agree (DY.DiffieHellman.dhPk (randTerm 10 32))
            (randTerm (tr₄.length + 2) 32))).shape
  | 82 => (gamma' i S g (hmac o₂.keys.rk
            (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₄.length + 2) 32)))).shape
  | 83 => (gamma' i S g stA₂.rk).shape
  | 84 => (gamma' i S g stA₂.cks).shape
  | 85 => (gamma' i S g (kdfCk stA₂.cks).1).shape
  | 86 => (gamma' i S g seed₅).shape
  | 87 => randTerm tr₅.length 32
  | 88 => randTerm (tr₅.length + 1) cl₅
  | 89 => (gamma' i S g (hmac salt₅ seed₅)).shape
  | 90 => (gamma' i S g mk₅.cipherKey).shape
  | 91 => (gamma' i S g mk₅.macKey).shape
  | 92 => (gamma' i S g mk₅.iv).shape
  | 93 => (gamma' i S g (DY.SymEnc.symEnc mk₅.cipherKey mk₅.iv (randTerm tr₅.length 32))).shape
  | 94 => (gamma' i S g (hmac mk₅.macKey
            (DY.Concat.concat stA₂.myIk (DY.Concat.concat stA₂.peerIk wire₅)))).shape
  | 95 => (gamma' i S g (computeMac mk₅.macKey stA₂.myIk stA₂.peerIk wire₅)).shape
  | 96 => (gamma' i S g (hmac o₂.keys.rk dh_s1)).shape
  | 97 => (gamma' i S g (kdfRk o₂.keys.rk dh_s1).1).shape
  | 98 => (gamma' i S g c81Ck).shape
  | 99 => (gamma' i S g (kdfCk c81Ck).1).shape
  | 100 => (gamma' i S g seed₈₁).shape
  | 101 | 102 | 103 | 104 | 105 | 106 =>
    trialShapeAt i S g DY.Spqr.zeroKey seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 101)
  | 107 | 108 | 109 | 110 | 111 | 112 =>
    trialShapeAt i S g salt₁ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 107)
  | 113 | 114 | 115 | 116 | 117 | 118 =>
    trialShapeAt i S g salt₂ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 113)
  | 119 | 120 | 121 | 122 | 123 | 124 =>
    trialShapeAt i S g salt₅ seed₈₁ stA₁.myIk stA₁.peerIk wire₁ (tag - 119)
  | _ => Comparse.BytesLike.empty

/-! ### Concrete `Val` Nodes (DAG-Forced via `vDedup`) -/

@[expose] def vIkA : Val := vRand 1 false aliceIdFast
@[expose] def vIkB : Val := vRand 2 false bobIdFast
@[expose] def vSpkB : Val := vRand 3 false spkFast
@[expose] def vPqsk : Val := vRand 4 false pqskFast

@[expose] def vIkAPk : Val := vDedup (vDhPkKnown 5 vIkA ikAPkCert)
@[expose] def vIkBPk : Val := vDedup (vDhPkKnown 6 vIkB ikBPkCert)
@[expose] def vSpkBPk : Val := vDedup (vDhPkKnown 7 vSpkB spkBPkCert)
@[expose] def vPqpk : Val := vDedup (vKemPk vPqsk compKyberPk)
@[expose] def vSerIkA : Val := vDedup (vSerializedIk vIkAPk)
@[expose] def vSerIkB : Val := vDedup (vSerializedIk vIkBPk)
@[expose] def vZeroKey : Val := vLit zeroSaltBytes
@[expose] def vSpqrA2B : Val := vLit [0#8]
@[expose] def vSpqrB2A : Val := vLit [1#8]
@[expose] def vSpqrIdx1 : Val := vLit [1#8, 0#8, 0#8, 0#8]

@[expose] def vSecrets4 : List Val :=
  [vSerializePqxdh true .identity vIkA,
   vSerializePqxdh false .identity vIkB,
   vSerializePqxdh false .signedPrekey vSpkB,
   vSerializePqxdh false .pqPrekey vPqsk]

@[expose] def withSecrets4 {α : Type} (ikA ikB spkB pqsk : Val) (k : List Val → α) : α :=
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.identity.toBits
    vConcatPrefixes (vParticipant true ++ (vBool b1 ++ vBool b2)) ikA) fun s0 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.identity.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) ikB) fun s1 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.signedPrekey.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) spkB) fun s2 =>
  withVal (let (b1, b2) := DY.Libsignal.PQXDH.KeyKind.pqPrekey.toBits
    vConcatPrefixes (vParticipant false ++ (vBool b1 ++ vBool b2)) pqsk) fun s3 =>
    k [s0, s1, s2, s3]

theorem withSecrets4_eq {α : Type} (k : List Val → α) :
    withSecrets4 vIkA vIkB vSpkB vPqsk k = k vSecrets4 := by
  unfold withSecrets4 vSecrets4 vSerializePqxdh
  simp only [withVal_eq]

-- Session 1
@[expose] def vEk1Sk : Val := vRand 10 false rng1Fast
@[expose] def vEk1Pk : Val := vDedup (vDhPkKnown 11 vEk1Sk ek1PkCert)
@[expose] def vEnt1 : Val := vRand 12 false compKyberE1
@[expose] def vCt1 : Val := vDedup (vKemEncapFstKnown 13 vPqpk vEnt1 compKyberCt1)
@[expose] def vKeys1 : Val × Val × Val :=
  vHandshakeKeysKnown 14 vIkA vIkB vSpkB vPqpk vEk1Sk vEnt1
    ikAPkCert ikBPkCert spkBPkCert ek1PkCert dh1Cert dh2_s1Cert dh3_s1Cert compKyberSs1 hk1Cert
    5 6 7 11 8
@[expose] def vRk1 : Val := vKeys1.1
@[expose] def vCk1 : Val := vKeys1.2.1
@[expose] def vPqr1 : Val := vKeys1.2.2

@[expose] def vDhs1 : Val := vRand 21 false rng34Fast
@[expose] def vDhs1Pk : Val := vDedup (vDhPkKnown 22 vDhs1 dhs1PkCert)
@[expose] def vDhS1 : Val := vDedup (vAgreeDhPkKnown 23 22 7 vDhs1 vSpkB dhs1PkCert spkBPkCert dhS1Cert)
@[expose] def vChain1 : Val × Val := vKdfRk 24 vRk1 vDhS1 chain1Cert
@[expose] def vStA1Rk : Val := vChain1.1
@[expose] def vStA1Cks : Val := vChain1.2
@[expose] def vSid1 : Val := vDedup (vConcat vDhs1Pk vRk1)

@[expose] def vStep1 : Val × Val := vKdfCk 27 28 vStA1Cks step1Cert
@[expose] def vStA1'Cks : Val := vStep1.1
@[expose] def vSeed1 : Val := vStep1.2

@[expose] def vStep2 : Val × Val := vKdfCk 29 30 vStA1'Cks step2Cert
@[expose] def vStA1''Cks : Val := vStep2.1
@[expose] def vSeed2 : Val := vStep2.2

@[expose] def vSpqrSt0_s1 : Val := vDedup (vSpqrInitKnown vPqr1 vSpqrA2B st0Cert_s1)
@[expose] def vSalt1_s1 : Val := vDedup (vSpqrChainKeyKnown vPqr1 vSpqrA2B vSpqrIdx1 ck1Cert_s1)
@[expose] def vPt1 : Val := vRand 31 true pt35Fast
@[expose] def vCoins1 : Val := vRand 32 false rng36Fast
@[expose] def vSpqrSt1_s1 : Val := vDedup (vSpqrSendStateKnown vSpqrSt0_s1 vCoins1 st1Cert_s1)
@[expose] def vPqMsg1_s1 : Val := vDedup (vSpqrSendMsgKnown vSpqrSt0_s1 vCoins1 pqMsg1Cert_s1)

@[expose] def vMk1 : Val × Val × Val := vTrMsgKeys 33 vSalt1_s1 vSeed1 mk1Cert
@[expose] def vSym1 : Val := vDedup (vSymEncKnown 37 vMk1.1 vMk1.2.2 vPt1 sym1Cert)
@[expose] def vWire1 (wire1Bs : HwBytes) : Val :=
  vDedup (vTrWireKnown vDhs1Pk vSym1 vPqMsg1_s1 wire1Bs)
@[expose] def vMac1 (wire1Bs : HwBytes) : Val :=
  vComputeMac 38 39 vMk1.2.1 vSerIkA vSerIkB (vWire1 wire1Bs) mac1HmacCert
@[expose] def vEncOut1 (wire1Bs : HwBytes) : Val :=
  vDedup (vConcat (vWire1 wire1Bs) (vMac1 wire1Bs))

@[expose] def vPt2 : Val := vRand 40 true pt38Fast
@[expose] def vSpqrSt2_s1 : Val := vDedup (st2Cert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)
@[expose] def vSalt2_s1 : Val :=
  vDedup (spqrKeyBytes salt2RawCert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)
@[expose] def vPqMsg2_s1 : Val := vDedup (pqMsg2Cert_s1, vSpqrSt1_s1.2 ++ coins2ExtraCands 41)

@[expose] def vMk2 : Val × Val × Val := vTrMsgKeys 42 vSalt2_s1 vSeed2 mk2Cert
@[expose] def vSym2 : Val := vDedup (vSymEncKnown 46 vMk2.1 vMk2.2.2 vPt2 sym2Cert)
@[expose] def vWire2 : Val := vDedup (vTrWireKnown vDhs1Pk vSym2 vPqMsg2_s1 innerWire40Fast)
@[expose] def vMac2 : Val := vComputeMac 47 48 vMk2.2.1 vSerIkA vSerIkB vWire2 mac2HmacCert
@[expose] def vEncOut2 : Val := vDedup (vConcat vWire2 vMac2)

-- Split-40 Bob trial list
@[expose] def vBobTerms40 : List Val :=
  [vRk1, vCk1, vPqr1, vStA1Cks, vStA1''Cks, vSeed1, vPt2] ++
  vTrialFour 50 vZeroKey vSeed2 vSerIkA vSerIkB vWire2 trZ40Cert ++
  vTrialFour 56 vSalt1_s1 vSeed2 vSerIkA vSerIkB vWire2 trS1_40Cert ++
  [vMk2.1, vMk2.2.1, vMk2.2.2, vMac2]

-- Bob Call 3 (`bobSt81`)
@[expose] def vDhsBob : Val := vRand 62 false rng41Fast
@[expose] def vDhsBobPk : Val := vDedup (vDhPkKnown 63 vDhsBob dhsBobPkCert)
@[expose] def vDhBob : Val :=
  vDedup (vAgreeDhPkKnown 64 63 22 vDhsBob vDhs1 dhsBobPkCert dhs1PkCert dhBobCert)
@[expose] def vChainBob : Val × Val := vKdfRk 65 vStA1Rk vDhBob chainBobCert
@[expose] def vBobRk2 : Val := vChainBob.1
@[expose] def vBobCks : Val := vChainBob.2
@[expose] def vSpqrBob0_s1 : Val := vDedup (vSpqrInitKnown vPqr1 vSpqrB2A st0BobCert_s1)
@[expose] def vSpqrBob1_s1 : Val :=
  vDedup (vSpqrRecvStateKnown vSpqrBob0_s1 vPqMsg2_s1 stBCert_s1)

-- Session 2
@[expose] def vEk2Sk : Val := vRand 68 false rng44Fast
@[expose] def vEk2Pk : Val := vDedup (vDhPkKnown 69 vEk2Sk ek2PkCert)
@[expose] def vEnt2 : Val := vRand 70 false compKyberE2
@[expose] def vCt2 : Val := vDedup (vKemEncapFstKnown 71 vPqpk vEnt2 compKyberCt2)
@[expose] def vKeys2 : Val × Val × Val :=
  vHandshakeKeysKnown 72 vIkA vIkB vSpkB vPqpk vEk2Sk vEnt2
    ikAPkCert ikBPkCert spkBPkCert ek2PkCert dh1Cert dh2_s2Cert dh3_s2Cert compKyberSs2 hk2Cert
    5 6 7 69 8
@[expose] def vRk2 : Val := vKeys2.1
@[expose] def vCk2 : Val := vKeys2.2.1
@[expose] def vPqr2 : Val := vKeys2.2.2

@[expose] def vDhs2 : Val := vRand 79 false rng77Fast
@[expose] def vDhs2Pk : Val := vDedup (vDhPkKnown 80 vDhs2 dhs2PkCert)
@[expose] def vDhS2 : Val :=
  vDedup (vAgreeDhPkKnown 81 80 7 vDhs2 vSpkB dhs2PkCert spkBPkCert dhS2Cert)
@[expose] def vChain2 : Val × Val := vKdfRk 82 vRk2 vDhS2 chain2Cert
@[expose] def vStA2Rk : Val := vChain2.1
@[expose] def vStA2Cks : Val := vChain2.2
@[expose] def vSid2 : Val := vDedup (vConcat vDhs2Pk vRk2)

@[expose] def vStep5 : Val × Val := vKdfCk 85 86 vStA2Cks step5Cert
@[expose] def vStA2'Cks : Val := vStep5.1
@[expose] def vSeed5 : Val := vStep5.2

@[expose] def vSpqrSt0_s2 : Val := vDedup (vSpqrInitKnown vPqr2 vSpqrA2B st0Cert_s2)
@[expose] def vSalt5_s2 : Val := vDedup (vSpqrChainKeyKnown vPqr2 vSpqrA2B vSpqrIdx1 ck1Cert_s2)
@[expose] def vPt5 : Val := vRand 87 true pt78Fast
@[expose] def vCoins5 : Val := vRand 88 false rng79Fast
@[expose] def vSpqrSt1_s2 : Val := vDedup (vSpqrSendStateKnown vSpqrSt0_s2 vCoins5 st1Cert_s2)
@[expose] def vPqMsg1_s2 : Val := vDedup (vSpqrSendMsgKnown vSpqrSt0_s2 vCoins5 pqMsg1Cert_s2)

@[expose] def vMk5 : Val × Val × Val := vTrMsgKeys 89 vSalt5_s2 vSeed5 mk5Cert
@[expose] def vSym5 : Val := vDedup (vSymEncKnown 93 vMk5.1 vMk5.2.2 vPt5 sym5Cert)
@[expose] def vWire5 : Val := vDedup (vTrWireKnown vDhs2Pk vSym5 vPqMsg1_s2 innerWire80Fast)
@[expose] def vMac5 : Val := vComputeMac 94 95 vMk5.2.1 vSerIkA vSerIkB vWire5 mac5HmacCert
@[expose] def vEncOut5 : Val := vDedup (vConcat vWire5 vMac5)

-- Split-81 spliced Bob chain & trial list
@[expose] def vChain81 : Val × Val := vKdfRk 96 vRk2 vDhS1 chain81Cert
@[expose] def vC81Ck : Val := vChain81.2
@[expose] def vStep81 : Val × Val := vKdfCk 99 100 vC81Ck step81Cert
@[expose] def vC81'Ck : Val := vStep81.1
@[expose] def vSeed81 : Val := vStep81.2

@[expose] def vBobTerms81 : List Val :=
  let w1 := vWire1 innerWire81Fast
  [vRk2, vCk2, vPqr2, vC81Ck, vC81'Ck, vPt1] ++
  vTrialFour 101 vZeroKey vSeed81 vSerIkA vSerIkB w1 trZ81Cert ++
  vTrialFour 107 vSalt1_s1 vSeed81 vSerIkA vSerIkB w1 trS1_81Cert ++
  vTrialFour 113 vSalt2_s1 vSeed81 vSerIkA vSerIkB w1 trS2_81Cert ++
  vTrialFour 119 vSalt5_s2 vSeed81 vSerIkA vSerIkB w1 trS5_81Cert

/-! ## 4. Setup & Session-1 `ValCovers` Bundle -/

private theorem aliceIdFast_len : aliceIdFast.length = 32 := by decide +kernel
private theorem bobIdFast_len : bobIdFast.length = 32 := by decide +kernel
private theorem spkFast_len : spkFast.length = 32 := by decide +kernel
private theorem rng1Fast_len : rng1Fast.length = 32 := by decide +kernel
private theorem rng34Fast_len : rng34Fast.length = 32 := by decide +kernel
private theorem rng41Fast_len : rng41Fast.length = 32 := by decide +kernel
private theorem rng44Fast_len : rng44Fast.length = 32 := by decide +kernel
private theorem rng77Fast_len : rng77Fast.length = 32 := by decide +kernel

theorem vSerIkA_fst : vSerIkA.1 = serIkACert := by
  dsimp only [vSerIkA, vSerializedIk, vIkAPk, vDedup, vConcat, vLit, vDhPkKnown]
  rw [forceListBV8_eq, forceListBV8_eq, id_eq]; rfl

theorem vSerIkB_fst : vSerIkB.1 = serIkBCert := by
  dsimp only [vSerIkB, vSerializedIk, vIkBPk, vDedup, vConcat, vLit, vDhPkKnown]
  rw [forceListBV8_eq, forceListBV8_eq, id_eq]; rfl

private theorem spqrKeyBytes_ck1_s1 : spqrKeyBytes ck1Cert_s1 = ck1Cert_s1 := by decide +kernel
private theorem spqrKeyBytes_salt2_s1 : spqrKeyBytes salt2RawCert_s1 = ck2Cert_s1 := by
  decide +kernel
private theorem spqrKeyBytes_ck1_s2 : spqrKeyBytes ck1Cert_s2 = ck1Cert_s2 := by decide +kernel

theorem vSalt1_s1_fst : vSalt1_s1.1 = ck1Cert_s1 :=
  (forceListBV8_eq _ _).trans spqrKeyBytes_ck1_s1
theorem vSalt2_s1_fst : vSalt2_s1.1 = ck2Cert_s1 :=
  (forceListBV8_eq _ _).trans spqrKeyBytes_salt2_s1
theorem vSalt5_s2_fst : vSalt5_s2.1 = ck1Cert_s2 :=
  (forceListBV8_eq _ _).trans spqrKeyBytes_ck1_s2

private theorem vRk1_fst : vRk1.1 = hk1Cert.rk := forceListBV8_eq _ _
theorem pqr1Cert_eq_vPqr1 : vPqr1.1 = pqr1Cert := (forceListBV8_eq _ _).trans rfl
theorem pqr2Cert_eq_vPqr2 : vPqr2.1 = pqr2Cert := (forceListBV8_eq _ _).trans rfl
private theorem vDhS1_fst : vDhS1.1 = dhS1Cert := forceListBV8_eq _ _
private theorem vStA1Rk_fst : vStA1Rk.1 = chain1Cert.b1 := forceListBV8_eq _ _
private theorem vStA1Cks_fst : vStA1Cks.1 = chain1Cert.b2 := forceListBV8_eq _ _
private theorem vStA1'Cks_fst : vStA1'Cks.1 = step1Cert.c1 := forceListBV8_eq _ _
private theorem vSeed1_fst : vSeed1.1 = step1Cert.c2 := forceListBV8_eq _ _
theorem vSeed2_fst : vSeed2.1 = step2Cert.c2 := forceListBV8_eq _ _
private theorem vMk1_ck_fst : vMk1.1.1 = mk1Cert.ck := forceListBV8_eq _ _
private theorem vMk1_mk_fst : vMk1.2.1.1 = mk1Cert.macKey := forceListBV8_eq _ _
private theorem vMk1_iv_fst : vMk1.2.2.1 = mk1Cert.iv := forceListBV8_eq _ _
private theorem vMk2_ck_fst : vMk2.1.1 = mk2Cert.ck := forceListBV8_eq _ _
private theorem vMk2_mk_fst : vMk2.2.1.1 = mk2Cert.macKey := forceListBV8_eq _ _
private theorem vMk2_iv_fst : vMk2.2.2.1 = mk2Cert.iv := forceListBV8_eq _ _
theorem vWire2_fst : vWire2.1 = innerWire40Cert :=
  (forceListBV8_eq _ _).trans innerWire40Fast_eq_cert
private theorem vDhBob_fst : vDhBob.1 = dhBobCert := forceListBV8_eq _ _
private theorem vRk2_fst : vRk2.1 = hk2Cert.rk := forceListBV8_eq _ _
private theorem vDhS2_fst : vDhS2.1 = dhS2Cert := forceListBV8_eq _ _
private theorem vStA2Cks_fst : vStA2Cks.1 = chain2Cert.b2 := forceListBV8_eq _ _
private theorem vSeed5_fst : vSeed5.1 = step5Cert.c2 := forceListBV8_eq _ _
private theorem vMk5_ck_fst : vMk5.1.1 = mk5Cert.ck := forceListBV8_eq _ _
private theorem vMk5_mk_fst : vMk5.2.1.1 = mk5Cert.macKey := forceListBV8_eq _ _
private theorem vMk5_iv_fst : vMk5.2.2.1 = mk5Cert.iv := forceListBV8_eq _ _
private theorem vWire5_fst : vWire5.1 = innerWire80Cert :=
  (forceListBV8_eq _ _).trans innerWire80Fast_eq_cert
private theorem vC81Ck_fst : vC81Ck.1 = chain81Cert.b2 := forceListBV8_eq _ _
theorem vSeed81_fst : vSeed81.1 = step81Cert.c2 := forceListBV8_eq _ _

private theorem vPqpk_fst : vPqpk.1 = compKyberPk := forceListBV8_eq _ _
private theorem vPqpk_len : vPqpk.1.length = 1568 :=
  (congrArg List.length vPqpk_fst).trans compKyberPk_length
private theorem vPqpk_enc1 :
    CryptoGames.MLKEM.kyber1024Encaps vPqpk.1 vEnt1.1 = (compKyberCt1, compKyberSs1) :=
  (congrArg (fun pk => CryptoGames.MLKEM.kyber1024Encaps pk compKyberE1) vPqpk_fst).trans
    compKyberRow1_encaps_decaps.1
private theorem vPqpk_enc2 :
    CryptoGames.MLKEM.kyber1024Encaps vPqpk.1 vEnt2.1 = (compKyberCt2, compKyberSs2) :=
  (congrArg (fun pk => CryptoGames.MLKEM.kyber1024Encaps pk compKyberE2) vPqpk_fst).trans
    compKyberRow2_encaps_decaps.1
private theorem vPqr1_init_a2b :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast vPqr1.1 vSpqrA2B.1 = st0Cert_s1 :=
  (congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [0#8])
    pqr1Cert_eq_vPqr1).trans st0Cert_s1_eq
private theorem vPqr1_ck1_a2b :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast
      vPqr1.1 vSpqrA2B.1 vSpqrIdx1.1 = ck1Cert_s1 :=
  (congrArg (fun p =>
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast p [0#8] [1#8, 0#8, 0#8, 0#8])
    pqr1Cert_eq_vPqr1).trans ck1Cert_s1_eq
private theorem vSpqrSt0_s1_fst : vSpqrSt0_s1.1 = st0Cert_s1 := forceListBV8_eq _ _
private theorem vSpqrSt0_s1_send_state :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState vSpqrSt0_s1.1 vCoins1.1 =
      st1Cert_s1 :=
  (congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState s rng36Fast)
    vSpqrSt0_s1_fst).trans send1_s1_real_state
private theorem vSpqrSt0_s1_send_msg :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg vSpqrSt0_s1.1 vCoins1.1 =
      pqMsg1Cert_s1 :=
  (congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg s rng36Fast)
    vSpqrSt0_s1_fst).trans send1_s1_real_msg
private theorem vSpqrSt1_s1_fst : vSpqrSt1_s1.1 = st1Cert_s1 := forceListBV8_eq _ _
private theorem vMk1_ck_len : vMk1.1.1.length = 32 :=
  (congrArg List.length vMk1_ck_fst).trans (by decide)
private theorem vMk1_iv_len : 16 ≤ vMk1.2.2.1.length := by
  rw [vMk1_iv_fst]; decide
private theorem vMk2_ck_len : vMk2.1.1.length = 32 :=
  (congrArg List.length vMk2_ck_fst).trans (by decide)
private theorem vMk2_iv_len : 16 ≤ vMk2.2.2.1.length := by
  rw [vMk2_iv_fst]; decide
private theorem vPqr1_init_b2a :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast vPqr1.1 vSpqrB2A.1 =
      st0BobCert_s1 :=
  (congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [1#8])
    pqr1Cert_eq_vPqr1).trans st0BobCert_s1_eq
private theorem vSpqrBob0_s1_fst : vSpqrBob0_s1.1 = st0BobCert_s1 := forceListBV8_eq _ _
private theorem vPqMsg2_s1_fst : vPqMsg2_s1.1 = pqMsg2Cert_s1 := forceListBV8_eq _ _
private theorem vSpqrBob0_recv_fuel :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvFuelOk
      Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel
      vSpqrBob0_s1.1 vPqMsg2_s1.1 = true :=
  (congrArg₂
    (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvFuelOk
      Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel)
    vSpqrBob0_s1_fst vPqMsg2_s1_fst).trans recvB_s1_fuelOk
private theorem vSpqrBob0_recv_state :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvStateFast
      Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel
      vSpqrBob0_s1.1 vPqMsg2_s1.1 = stBCert_s1 :=
  (congrArg₂
    (Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrRecvStateFast
      Symbolic.BugInjection.Proofs.RealPrims.KyberEval.defaultKyberFuel)
    vSpqrBob0_s1_fst vPqMsg2_s1_fst).trans recvB_s1_state
private theorem vPqr2_init_a2b :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast vPqr2.1 vSpqrA2B.1 = st0Cert_s2 :=
  (congrArg (fun p => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrInitFast p [0#8])
    pqr2Cert_eq_vPqr2).trans st0Cert_s2_eq
private theorem vPqr2_ck1_a2b :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast
      vPqr2.1 vSpqrA2B.1 vSpqrIdx1.1 = ck1Cert_s2 :=
  (congrArg (fun p =>
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrChainKeyFast p [0#8] [1#8, 0#8, 0#8, 0#8])
    pqr2Cert_eq_vPqr2).trans ck1Cert_s2_eq
private theorem vSpqrSt0_s2_fst : vSpqrSt0_s2.1 = st0Cert_s2 := forceListBV8_eq _ _
private theorem vSpqrSt0_s2_send_state :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState vSpqrSt0_s2.1 vCoins5.1 =
      st1Cert_s2 :=
  (congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState s rng79Fast)
    vSpqrSt0_s2_fst).trans send5_s2_real_state
private theorem vSpqrSt0_s2_send_msg :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg vSpqrSt0_s2.1 vCoins5.1 =
      pqMsg1Cert_s2 :=
  (congrArg (fun s => Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg s rng79Fast)
    vSpqrSt0_s2_fst).trans send5_s2_real_msg
private theorem vMk5_ck_len : vMk5.1.1.length = 32 :=
  (congrArg List.length vMk5_ck_fst).trans (by decide)
private theorem vMk5_iv_len : 16 ≤ vMk5.2.2.1.length := by
  rw [vMk5_iv_fst]; decide

structure S1Covers (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat) (wire1Bs : HwBytes) : Prop where
  secrets4 : List.Forall₂ (ValCovers i S g pts shapeFn) vSecrets4 setupSecrets4
  serIkA : ValCovers i S g pts shapeFn vSerIkA (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)))
  serIkB : ValCovers i S g pts shapeFn vSerIkB (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)))
  spkBPk : ValCovers i S g pts shapeFn vSpkBPk (DY.DiffieHellman.dhPk (randTerm 10 32))
  pqpk : ValCovers i S g pts shapeFn vPqpk (DY.PQKem.kemPk (randTerm 16 64))
  zeroKey : ValCovers i S g pts shapeFn vZeroKey DY.Spqr.zeroKey
  ek1Pk : ValCovers i S g pts shapeFn vEk1Pk (rawOut tr₁).ek
  ct1 : ValCovers i S g pts shapeFn vCt1 (rawOut tr₁).ct
  rk1 : ValCovers i S g pts shapeFn vRk1 (rawOut tr₁).keys.rk
  ck1 : ValCovers i S g pts shapeFn vCk1 (rawOut tr₁).keys.ck
  pqr1 : ValCovers i S g pts shapeFn vPqr1 (rawOut tr₁).keys.pqr
  dhs1 : ValCovers i S g pts shapeFn vDhs1 (rawSt0 tr₁).dhs
  dhs1Pk : ValCovers i S g pts shapeFn vDhs1Pk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
  dhS1 : ValCovers i S g pts shapeFn vDhS1
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)
  stA1Rk : ValCovers i S g pts shapeFn vStA1Rk (rawSt0 tr₁).rk
  stA1Cks : ValCovers i S g pts shapeFn vStA1Cks (rawSt0 tr₁).cks
  sid1 : ValCovers i S g pts shapeFn vSid1 (rawSt0 tr₁).sid
  stA1'Cks : ValCovers i S g pts shapeFn vStA1'Cks (kdfCk (rawSt0 tr₁).cks).1
  seed1 : ValCovers i S g pts shapeFn vSeed1 (kdfCk (rawSt0 tr₁).cks).2
  stA1''Cks : ValCovers i S g pts shapeFn vStA1''Cks (kdfCk (kdfCk (rawSt0 tr₁).cks).1).1
  seed2 : ValCovers i S g pts shapeFn vSeed2 (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2
  spqrSt0 : ValCovers i S g pts shapeFn vSpqrSt0_s1 (rawSt0 tr₁).spqr
  salt1 : ValCovers i S g pts shapeFn vSalt1_s1
    (DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
  pt1 : ValCovers i S g pts shapeFn vPt1 (randTerm tr₂.length 32)
  spqrSt1 : ValCovers i S g pts shapeFn vSpqrSt1_s1 (encSt tr₂ (rawSt0 tr₁) cl₁).spqr
  wire1 : ValCovers i S g pts shapeFn (vWire1 wire1Bs) (rawEncWire tr₂ (rawSt0 tr₁) cl₁)
  encOut1 : ValCovers i S g pts shapeFn (vEncOut1 wire1Bs) (rawEncOut tr₂ (rawSt0 tr₁) cl₁)
  pt2 : ValCovers i S g pts shapeFn vPt2 (randTerm tr₃.length 32)
  spqrSt2 : ValCovers i S g pts shapeFn vSpqrSt2_s1
    (encSt tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂).spqr
  salt2 : ValCovers i S g pts shapeFn vSalt2_s1
    (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
  pqMsg2 : ValCovers i S g pts shapeFn vPqMsg2_s1
    (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.2
  mk2_ck : ValCovers i S g pts shapeFn vMk2.1
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).cipherKey
  mk2_mk : ValCovers i S g pts shapeFn vMk2.2.1
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).macKey
  mk2_iv : ValCovers i S g pts shapeFn vMk2.2.2
    (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1
      (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).iv
  wire2 : ValCovers i S g pts shapeFn vWire2 (rawEncWire tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)
  mac2 : ValCovers i S g pts shapeFn vMac2 (rawEncMac tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)
  encOut2 : ValCovers i S g pts shapeFn vEncOut2 (rawEncOut tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂)

theorem build_s1Covers {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat} {wire1Bs : HwBytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hek₁ : gamma i S g (randTerm tr₁.length 32) = rng1Fast)
    (hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1)
    (hdhs₁ : gamma i S g (randTerm (tr₁.length + 2) 32) = rng34Fast)
    (hpt₁ : gamma i S g (randTerm tr₂.length 32) = pt35Fast)
    (hpt₁_mem : randTerm tr₂.length 32 ∈ pts)
    (hcoins₁ : cl₁ = 0 ∨ (cl₁ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ rng36Fast.length ∧
      gamma i S g (randTerm (tr₂.length + 1) cl₁) = rng36Fast.take n))
    (hpq₁_ne : gamma i S g (DY.Spqr.spqrSend (rawSt0 tr₁).spqr (randTerm (tr₂.length + 1) cl₁)).2.2 ≠ [])
    (hwire₁ : gamma i S g (rawEncWire tr₂ (rawSt0 tr₁) cl₁) = wire1Bs)
    (hw1_cert : wire1Bs = innerWire37Cert)
    (hpt₂ : gamma i S g (randTerm tr₃.length 32) = pt38Fast)
    (hpt₂_mem : randTerm tr₃.length 32 ∈ pts)
    (hcoins₂ : cl₂ = 0 ∨ (cl₂ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ WsIdx1CensusDefs.cliCoins2Fast.length ∧
      gamma i S g (randTerm (tr₃.length + 1) cl₂) = WsIdx1CensusDefs.cliCoins2Fast.take n))
    (hwire₂ : gamma i S g (rawEncWire tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂) = innerWire40Fast) :
    S1Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ cl₁ cl₂ wire1Bs := by
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
  have hECli : ExternContractsHoldCli i := hfit.1.2.1
  have hReal : RealPrimsMatch i := hfit.1.2.2
  obtain ⟨_, _, _, hNe, hγ0, hγ5, hγ10, hγ16, hγpk6⟩ := setup_secret_gamma_pins hfit hc
  rw [CompMemoInjGt.setupPublic_6 hNe] at hγpk6
  have hikA : ValCovers i S g pts shapeFn vIkA (randTerm 0 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 1) (isPt := false)
      (by decide) hγ0 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikB : ValCovers i S g pts shapeFn vIkB (randTerm 5 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 2) (isPt := false)
      (by decide) hγ5 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspkB : ValCovers i S g pts shapeFn vSpkB (randTerm 10 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 3) (isPt := false)
      (by decide) hγ10 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hpqsk : ValCovers i S g pts shapeFn vPqsk (randTerm 16 64) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 4) (isPt := false)
      (by decide) hγ16 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikAPk : ValCovers i S g pts shapeFn vIkAPk (DY.DiffieHellman.dhPk (randTerm 0 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 5) hReal (fun _ => rfl) hikA aliceIdFast_len ikAPkCert_eq)
  have hikBPk : ValCovers i S g pts shapeFn vIkBPk (DY.DiffieHellman.dhPk (randTerm 5 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 6) hReal (fun _ => rfl) hikB bobIdFast_len ikBPkCert_eq)
  have hspkBPk : ValCovers i S g pts shapeFn vSpkBPk (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 7) hReal (fun _ => rfl) hspkB spkFast_len spkBPkCert_eq)
  have hpqpk : ValCovers i S g pts shapeFn vPqpk (DY.PQKem.kemPk (randTerm 16 64)) :=
    valCovers_dedup (covers_vKemPk hγpk6 hpqsk)
  have hserIkA : ValCovers i S g pts shapeFn vSerIkA
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32))) :=
    valCovers_dedup (covers_vSerializedIk hikAPk)
  have hserIkB : ValCovers i S g pts shapeFn vSerIkB
      (serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32))) :=
    valCovers_dedup (covers_vSerializedIk hikBPk)
  have hzeroKey : ValCovers i S g pts shapeFn vZeroKey DY.Spqr.zeroKey :=
    covers_vLitBytes ofByteArray_zero32
  have hsec4 : List.Forall₂ (ValCovers i S g pts shapeFn) vSecrets4 setupSecrets4 :=
    .cons (covers_vSerializePqxdh true rfl .identity hikA)
      (.cons (covers_vSerializePqxdh false rfl .identity hikB)
        (.cons (covers_vSerializePqxdh false rfl .signedPrekey hspkB)
          (.cons (covers_vSerializePqxdh false rfl .pqPrekey hpqsk) .nil)))
  have hek1Sk : ValCovers i S g pts shapeFn vEk1Sk (randTerm tr₁.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 10) (isPt := false)
      (by decide) hek₁ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hek1Pk : ValCovers i S g pts shapeFn vEk1Pk (rawOut tr₁).ek :=
    valCovers_dedup (covers_vDhPkKnown (tag := 11) hReal (fun _ => rfl) hek1Sk rng1Fast_len ek1PkCert_eq)
  have hent1 : ValCovers i S g pts shapeFn vEnt1 (randTerm (tr₁.length + 1) 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 12) (isPt := false)
      (by decide) hent₁ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hct1 : ValCovers i S g pts shapeFn vCt1 (rawOut tr₁).ct :=
    valCovers_dedup (covers_vKemEncapFstKnown (tag := 13) hReal (fun _ => rfl) hpqpk hent1
      vPqpk_len compKyberE1_length compKyberCt1_length vPqpk_enc1)
  have hkeys1 :
      ValCovers i S g pts shapeFn vRk1 (rawOut tr₁).keys.rk ∧
      ValCovers i S g pts shapeFn vCk1 (rawOut tr₁).keys.ck ∧
      ValCovers i S g pts shapeFn vPqr1 (rawOut tr₁).keys.pqr :=
    covers_vHandshakeKeysKnown (baseTag := 14)
      (ikAPkTag := 5) (ikBPkTag := 6) (spkBPkTag := 7) (ekPkTag := 11) (dh1Tag := 8)
      hECli hReal hikA hikB hspkB hpqpk hek1Sk hent1
      aliceIdFast_len bobIdFast_len spkFast_len rng1Fast_len
      vPqpk_len compKyberE1_length compKyberCt1_length
      ikAPkCert_eq ikBPkCert_eq spkBPkCert_eq ek1PkCert_eq
      dh1Cert_eq dh2_s1Cert_eq dh3_s1Cert_eq vPqpk_enc1 hk1Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hrk1, hck1, hpqr1⟩ := hkeys1
  have hdhs1 : ValCovers i S g pts shapeFn vDhs1 (rawSt0 tr₁).dhs :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 21) (isPt := false)
      (by decide) hdhs₁ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhs1Pk : ValCovers i S g pts shapeFn vDhs1Pk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 22) hReal (fun _ => rfl) hdhs1 rng34Fast_len dhs1PkCert_eq)
  have hdhS1 : ValCovers i S g pts shapeFn vDhS1
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs) :=
    valCovers_dedup (covers_vAgreeDhPkKnown (tag := 23) (pkTag1 := 22) (pkTag2 := 7)
      hECli hReal (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hdhs1 hspkB rng34Fast_len spkFast_len dhs1PkCert_eq spkBPkCert_eq dhS1Cert_eq)
  have hchain1 :
      ValCovers i S g pts shapeFn vStA1Rk (rawSt0 tr₁).rk ∧
      ValCovers i S g pts shapeFn vStA1Cks (rawSt0 tr₁).cks :=
    covers_vKdfRk (baseTag := 24) hReal hrk1 hdhS1 vRk1_fst vDhS1_fst chain1Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA1Rk, hstA1Cks⟩ := hchain1
  have hsid1 : ValCovers i S g pts shapeFn vSid1 (rawSt0 tr₁).sid :=
    valCovers_dedup (covers_vConcat hdhs1Pk hrk1)
  have hstep1 :
      ValCovers i S g pts shapeFn vStA1'Cks (kdfCk (rawSt0 tr₁).cks).1 ∧
      ValCovers i S g pts shapeFn vSeed1 (kdfCk (rawSt0 tr₁).cks).2 :=
    covers_vKdfCk (ckTag := 27) (seedTag := 28) hReal hstA1Cks vStA1Cks_fst step1Cert_ok
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA1'Cks, hseed1⟩ := hstep1
  have hstep2 :
      ValCovers i S g pts shapeFn vStA1''Cks (kdfCk (kdfCk (rawSt0 tr₁).cks).1).1 ∧
      ValCovers i S g pts shapeFn vSeed2 (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2 :=
    covers_vKdfCk (ckTag := 29) (seedTag := 30) hReal hstA1'Cks vStA1'Cks_fst step2Cert_ok
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA1''Cks, hseed2⟩ := hstep2
  have hspqrA2B : ValCovers i S g pts shapeFn vSpqrA2B spqrA2B := covers_vLitBytes ofByteArray_b0
  have hspqrIdx1 : ValCovers i S g pts shapeFn vSpqrIdx1 (DY.Spqr.encodeSpqrIndexTerm 1) :=
    covers_vLitBytes ofByteArray_idx1
  have hspqrSt0 : ValCovers i S g pts shapeFn vSpqrSt0_s1 (rawSt0 tr₁).spqr :=
    valCovers_dedup (covers_vSpqrInitKnown hSpqr hpqr1 hspqrA2B vPqr1_init_a2b)
  have hsalt1 : ValCovers i S g pts shapeFn vSalt1_s1
      (DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    valCovers_dedup (covers_vSpqrChainKeyKnown hSpqr hpqr1 hspqrA2B hspqrIdx1 vPqr1_ck1_a2b)
  obtain ⟨hcl1_nz, hγc1⟩ := pin_coins_of_pqMsg_ne_nil hSpqr
    (hspqrSt0.1.trans vSpqrSt0_s1_fst) rng36Fast_len
    st0Cert_s1_isKeysUnsampled hcoins₁ hpq₁_ne
  have hpt1 : ValCovers i S g pts shapeFn vPt1 (randTerm tr₂.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 31) (isPt := true)
      (by decide) hpt₁ (fun _ => rfl) (fun _ => hpt₁_mem)
  have hcoins1 : ValCovers i S g pts shapeFn vCoins1 (randTerm (tr₂.length + 1) cl₁) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 32) (isPt := false)
      hcl1_nz hγc1 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspqrSt1 : ValCovers i S g pts shapeFn vSpqrSt1_s1 (encSt tr₂ (rawSt0 tr₁) cl₁).spqr :=
    valCovers_dedup (covers_vSpqrSendStateReal hSpqr hspqrSt0 hcoins1 vSpqrSt0_s1_send_state)
  have hpqMsg1 : ValCovers i S g pts shapeFn vPqMsg1_s1
      (DY.Spqr.spqrSend (rawSt0 tr₁).spqr (randTerm (tr₂.length + 1) cl₁)).2.2 :=
    valCovers_dedup (covers_vSpqrSendMsgReal hSpqr hspqrSt0 hcoins1 vSpqrSt0_s1_send_msg)
  have hmk1 :
      let ts1 := DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
      let mk := trMsgKeys ts1 (kdfCk (rawSt0 tr₁).cks).2
      ValCovers i S g pts shapeFn vMk1.1 mk.cipherKey ∧
      ValCovers i S g pts shapeFn vMk1.2.1 mk.macKey ∧
      ValCovers i S g pts shapeFn vMk1.2.2 mk.iv :=
    covers_vTrMsgKeys (baseTag := 33) hReal hsalt1 hseed1 vSalt1_s1_fst vSeed1_fst mk1Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := hmk1
  have hsym1 : ValCovers i S g pts shapeFn vSym1
      (DY.SymEnc.symEnc
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr₁).cks).2).cipherKey
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut tr₁).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr₁).cks).2).iv
        (randTerm tr₂.length 32)) :=
    valCovers_dedup (covers_vSymEncKnown (tag := 37) hReal (fun _ => rfl) hmk1_ck hmk1_iv hpt1
      vMk1_ck_len vMk1_iv_len (by rw [vMk1_ck_fst, vMk1_iv_fst]; exact sym1Cert_eq))
  have hwire1 : ValCovers i S g pts shapeFn (vWire1 wire1Bs) (rawEncWire tr₂ (rawSt0 tr₁) cl₁) := by
    have hw1 := hwire₁
    rw [rawEncWire_rawSt0_eq] at hw1 ⊢
    exact valCovers_dedup (covers_vTrWireKnown hw1 hdhs1Pk hsym1 hpqMsg1)
  have hmac1 : ValCovers i S g pts shapeFn (vMac1 wire1Bs) (rawEncMac tr₂ (rawSt0 tr₁) cl₁) := by
    rw [rawEncMac_rawSt0_eq]
    exact covers_vComputeMac (hmacTag := 38) (macTag := 39) hReal
      hmk1_mk hserIkA hserIkB hwire1
      vMk1_mk_fst vSerIkA_fst vSerIkB_fst ((forceListBV8_eq _ _).trans hw1_cert) mac1HmacCert_eq
      (fun _ => rfl) (fun _ => rfl)
  have hencOut1 : ValCovers i S g pts shapeFn (vEncOut1 wire1Bs) (rawEncOut tr₂ (rawSt0 tr₁) cl₁) :=
    valCovers_dedup (covers_vConcat hwire1 hmac1)
  have hpt2 : ValCovers i S g pts shapeFn vPt2 (randTerm tr₃.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 40) (isPt := true)
      (by decide) hpt₂ (fun _ => rfl) (fun _ => hpt₂_mem)
  obtain ⟨hspqrSt2_raw, hsalt2_raw, hpqMsg2_raw⟩ :=
    call2_spqr_pins (tag := 41) hSpqr hspqrSt1 vSpqrSt1_s1_fst (fun _ => rfl) hcoins₂
  have hspqrSt2 : ValCovers i S g pts shapeFn vSpqrSt2_s1
      (encSt tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂).spqr :=
    valCovers_dedup hspqrSt2_raw
  have hsalt2 : ValCovers i S g pts shapeFn vSalt2_s1
      (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.1 := by
    change ValCovers i S g pts shapeFn vSalt2_s1
      (DY.Spqr.spqrSend (DY.Spqr.spqrSend (rawSt0 tr₁).spqr (randTerm (tr₂.length + 1) cl₁)).1
        (randTerm (tr₃.length + 1) cl₂)).2.1
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_after_send_key_eq]
    exact valCovers_dedup hsalt2_raw
  have hpqMsg2 : ValCovers i S g pts shapeFn vPqMsg2_s1
      (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.2 :=
    valCovers_dedup hpqMsg2_raw
  have hmk2 :
      let ts2 := (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr
        (randTerm (tr₃.length + 1) cl₂)).2.1
      let mk := trMsgKeys ts2 (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2
      ValCovers i S g pts shapeFn vMk2.1 mk.cipherKey ∧
      ValCovers i S g pts shapeFn vMk2.2.1 mk.macKey ∧
      ValCovers i S g pts shapeFn vMk2.2.2 mk.iv :=
    covers_vTrMsgKeys (baseTag := 42) hReal hsalt2 hseed2 vSalt2_s1_fst vSeed2_fst mk2Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := hmk2
  have hsym2 : ValCovers i S g pts shapeFn vSym2
      (DY.SymEnc.symEnc
        (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr
          (randTerm (tr₃.length + 1) cl₂)).2.1
          (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).cipherKey
        (trMsgKeys (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr
          (randTerm (tr₃.length + 1) cl₂)).2.1
          (kdfCk (kdfCk (rawSt0 tr₁).cks).1).2).iv
        (randTerm tr₃.length 32)) :=
    valCovers_dedup (covers_vSymEncKnown (tag := 46) hReal (fun _ => rfl) hmk2_ck hmk2_iv hpt2
      vMk2_ck_len vMk2_iv_len (by rw [vMk2_ck_fst, vMk2_iv_fst]; exact sym2Cert_eq))
  have hwire2 : ValCovers i S g pts shapeFn vWire2 (rawEncWire tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂) :=
    valCovers_dedup (covers_vTrWireKnown hwire₂ hdhs1Pk hsym2 hpqMsg2)
  have hmac2 : ValCovers i S g pts shapeFn vMac2 (rawEncMac tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂) :=
    covers_vComputeMac (hmacTag := 47) (macTag := 48) hReal
      hmk2_mk hserIkA hserIkB hwire2
      vMk2_mk_fst vSerIkA_fst vSerIkB_fst vWire2_fst mac2HmacCert_eq
      (fun _ => rfl) (fun _ => rfl)
  have hencOut2 : ValCovers i S g pts shapeFn vEncOut2 (rawEncOut tr₃ (encSt tr₂ (rawSt0 tr₁) cl₁) cl₂) :=
    valCovers_dedup (covers_vConcat hwire2 hmac2)
  exact
    { secrets4 := hsec4, serIkA := hserIkA, serIkB := hserIkB, spkBPk := hspkBPk, pqpk := hpqpk,
      zeroKey := hzeroKey, ek1Pk := hek1Pk, ct1 := hct1, rk1 := hrk1, ck1 := hck1, pqr1 := hpqr1,
      dhs1 := hdhs1, dhs1Pk := hdhs1Pk, dhS1 := hdhS1, stA1Rk := hstA1Rk, stA1Cks := hstA1Cks,
      sid1 := hsid1, stA1'Cks := hstA1'Cks, seed1 := hseed1, stA1''Cks := hstA1''Cks,
      seed2 := hseed2, spqrSt0 := hspqrSt0, salt1 := hsalt1, pt1 := hpt1, spqrSt1 := hspqrSt1,
      wire1 := hwire1, encOut1 := hencOut1, pt2 := hpt2, spqrSt2 := hspqrSt2, salt2 := hsalt2,
      pqMsg2 := hpqMsg2, mk2_ck := hmk2_ck, mk2_mk := hmk2_mk, mk2_iv := hmk2_iv,
      wire2 := hwire2, mac2 := hmac2, encOut2 := hencOut2 }

/-! ## 5. Session-2 & Bob-81 `ValCovers` Bundle -/

structure S2Covers (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace) (cl₁ cl₂ cl₅ : Nat) (spqr₂' : DY.Bytes) : Prop where
  dhsBob : ValCovers i S g pts shapeFn vDhsBob (randTerm tr_bob.length 32)
  bobRk2 : ValCovers i S g pts shapeFn vBobRk2
    (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
      (randTerm tr_bob.length 32)).1
  bobCks : ValCovers i S g pts shapeFn vBobCks
    (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
      (randTerm tr_bob.length 32)).2
  spqrBob1 : ValCovers i S g pts shapeFn vSpqrBob1_s1 spqr₂'
  ek2Pk : ValCovers i S g pts shapeFn vEk2Pk (rawOut tr₄).ek
  ct2 : ValCovers i S g pts shapeFn vCt2 (rawOut tr₄).ct
  rk2 : ValCovers i S g pts shapeFn vRk2 (rawOut tr₄).keys.rk
  ck2 : ValCovers i S g pts shapeFn vCk2 (rawOut tr₄).keys.ck
  pqr2 : ValCovers i S g pts shapeFn vPqr2 (rawOut tr₄).keys.pqr
  dhs2 : ValCovers i S g pts shapeFn vDhs2 (rawSt0 tr₄).dhs
  stA2Rk : ValCovers i S g pts shapeFn vStA2Rk (rawSt0 tr₄).rk
  stA2Cks : ValCovers i S g pts shapeFn vStA2Cks (rawSt0 tr₄).cks
  sid2 : ValCovers i S g pts shapeFn vSid2 (rawSt0 tr₄).sid
  stA2'Cks : ValCovers i S g pts shapeFn vStA2'Cks (kdfCk (rawSt0 tr₄).cks).1
  spqrSt0_s2 : ValCovers i S g pts shapeFn vSpqrSt0_s2 (rawSt0 tr₄).spqr
  salt5_s2 : ValCovers i S g pts shapeFn vSalt5_s2
    (DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
  pt5 : ValCovers i S g pts shapeFn vPt5 (randTerm tr₅.length 32)
  spqrSt1_s2 : ValCovers i S g pts shapeFn vSpqrSt1_s2 (encSt tr₅ (rawSt0 tr₄) cl₅).spqr
  encOut5 : ValCovers i S g pts shapeFn vEncOut5 (rawEncOut tr₅ (rawSt0 tr₄) cl₅)
  c81Ck : ValCovers i S g pts shapeFn vC81Ck
    (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2
  c81'Ck : ValCovers i S g pts shapeFn vC81'Ck
    (kdfCk (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).1
  seed81 : ValCovers i S g pts shapeFn vSeed81
    (kdfCk (kdfRk (rawOut tr₄).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).2

theorem build_s2Covers {i : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace} {cl₁ cl₂ cl₅ : Nat}
    {spqrMsgIdx₂ : UInt32} {spqr₂' : DY.Bytes}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hc : Compat i r S g)
    (hs1 : S1Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ cl₁ cl₂ innerWire81Fast)
    (hbob_rng : gamma i S g (randTerm tr_bob.length 32) = rng41Fast)
    (hbob_spqr : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit (rawOut tr₁).keys.pqr spqrB2A)
      (DY.Spqr.spqrSend (encSt tr₂ (rawSt0 tr₁) cl₁).spqr (randTerm (tr₃.length + 1) cl₂)).2.2
      spqrMsgIdx₂).map Prod.fst = some spqr₂')
    (hek₂ : gamma i S g (randTerm tr₄.length 32) = rng44Fast)
    (hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2)
    (hdhs₂ : gamma i S g (randTerm (tr₄.length + 2) 32) = rng77Fast)
    (hpt₅ : gamma i S g (randTerm tr₅.length 32) = pt78Fast)
    (hpt₅_mem : randTerm tr₅.length 32 ∈ pts)
    (hcoins₅ : cl₅ = 0 ∨ (cl₅ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ rng79Fast.length ∧
      gamma i S g (randTerm (tr₅.length + 1) cl₅) = rng79Fast.take n))
    (hpq₅_ne : gamma i S g (DY.Spqr.spqrSend (rawSt0 tr₄).spqr (randTerm (tr₅.length + 1) cl₅)).2.2 ≠ [])
    (hwire₅ : gamma i S g (rawEncWire tr₅ (rawSt0 tr₄) cl₅) = innerWire80Fast) :
    S2Covers i S g pts (bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅)
      tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ spqr₂' := by
  let shapeFn := bscShapeFn i S g tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅
  have hECli : ExternContractsHoldCli i := hfit.1.2.1
  have hReal : RealPrimsMatch i := hfit.1.2.2
  obtain ⟨_, _, _, _, hγ0, hγ5, hγ10, _, _⟩ := setup_secret_gamma_pins hfit hc
  have hikA : ValCovers i S g pts shapeFn vIkA (randTerm 0 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 1) (isPt := false)
      (by decide) hγ0 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hikB : ValCovers i S g pts shapeFn vIkB (randTerm 5 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 2) (isPt := false)
      (by decide) hγ5 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspkB : ValCovers i S g pts shapeFn vSpkB (randTerm 10 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 3) (isPt := false)
      (by decide) hγ10 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhsBob : ValCovers i S g pts shapeFn vDhsBob (randTerm tr_bob.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 62) (isPt := false)
      (by decide) hbob_rng (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhBob : ValCovers i S g pts shapeFn vDhBob
      (agree (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs) (randTerm tr_bob.length 32)) :=
    valCovers_dedup (covers_vAgreeDhPkKnown (tag := 64) (pkTag1 := 63) (pkTag2 := 22)
      hECli hReal (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hdhsBob hs1.dhs1 rng41Fast_len rng34Fast_len dhsBobPkCert_eq dhs1PkCert_eq dhBobCert_eq)
  have hchainBob :
      ValCovers i S g pts shapeFn vBobRk2
        (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
          (randTerm tr_bob.length 32)).1 ∧
      ValCovers i S g pts shapeFn vBobCks
        (createChain (rawSt0 tr₁).rk (DY.DiffieHellman.dhPk (rawSt0 tr₁).dhs)
          (randTerm tr_bob.length 32)).2 :=
    covers_vKdfRk (baseTag := 65) hReal hs1.stA1Rk hdhBob vStA1Rk_fst vDhBob_fst chainBobCert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hbobRk2, hbobCks⟩ := hchainBob
  have hspqrB2A : ValCovers i S g pts shapeFn vSpqrB2A spqrB2A :=
    covers_vLitBytes ofByteArray_b1
  have hspqrBob0 : ValCovers i S g pts shapeFn vSpqrBob0_s1
      (DY.Spqr.spqrInit (rawOut tr₁).keys.pqr spqrB2A) :=
    valCovers_dedup (covers_vSpqrInitKnown hSpqr hs1.pqr1 hspqrB2A vPqr1_init_b2a)
  have hspqrBob1 : ValCovers i S g pts shapeFn vSpqrBob1_s1 spqr₂' := by
    rw [spqrRecv_fst_eq hbob_spqr]
    exact valCovers_dedup (covers_vSpqrRecvStateKnown hSpqr hspqrBob0 hs1.pqMsg2
      vSpqrBob0_recv_fuel vSpqrBob0_recv_state)
  have hek2Sk : ValCovers i S g pts shapeFn vEk2Sk (randTerm tr₄.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 68) (isPt := false)
      (by decide) hek₂ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hek2Pk : ValCovers i S g pts shapeFn vEk2Pk (rawOut tr₄).ek :=
    valCovers_dedup (covers_vDhPkKnown (tag := 69) hReal (fun _ => rfl) hek2Sk rng44Fast_len ek2PkCert_eq)
  have hent2 : ValCovers i S g pts shapeFn vEnt2 (randTerm (tr₄.length + 1) 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 70) (isPt := false)
      (by decide) hent₂ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hct2 : ValCovers i S g pts shapeFn vCt2 (rawOut tr₄).ct :=
    valCovers_dedup (covers_vKemEncapFstKnown (tag := 71) hReal (fun _ => rfl) hs1.pqpk hent2
      vPqpk_len compKyberE2_length compKyberCt2_length vPqpk_enc2)
  have hkeys2 :
      ValCovers i S g pts shapeFn vRk2 (rawOut tr₄).keys.rk ∧
      ValCovers i S g pts shapeFn vCk2 (rawOut tr₄).keys.ck ∧
      ValCovers i S g pts shapeFn vPqr2 (rawOut tr₄).keys.pqr :=
    covers_vHandshakeKeysKnown (baseTag := 72)
      (ikAPkTag := 5) (ikBPkTag := 6) (spkBPkTag := 7) (ekPkTag := 69) (dh1Tag := 8)
      hECli hReal hikA hikB hspkB hs1.pqpk hek2Sk hent2
      aliceIdFast_len bobIdFast_len spkFast_len rng44Fast_len
      vPqpk_len compKyberE2_length compKyberCt2_length
      ikAPkCert_eq ikBPkCert_eq spkBPkCert_eq ek2PkCert_eq
      dh1Cert_eq dh2_s2Cert_eq dh3_s2Cert_eq vPqpk_enc2 hk2Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hrk2, hck2, hpqr2⟩ := hkeys2
  have hdhs2 : ValCovers i S g pts shapeFn vDhs2 (rawSt0 tr₄).dhs :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 79) (isPt := false)
      (by decide) hdhs₂ (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hdhs2Pk : ValCovers i S g pts shapeFn vDhs2Pk (DY.DiffieHellman.dhPk (rawSt0 tr₄).dhs) :=
    valCovers_dedup (covers_vDhPkKnown (tag := 80) hReal (fun _ => rfl) hdhs2 rng77Fast_len dhs2PkCert_eq)
  have hdhS2 : ValCovers i S g pts shapeFn vDhS2
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₄).dhs) :=
    valCovers_dedup (covers_vAgreeDhPkKnown (tag := 81) (pkTag1 := 80) (pkTag2 := 7)
      hECli hReal (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hdhs2 hspkB rng77Fast_len spkFast_len dhs2PkCert_eq spkBPkCert_eq dhS2Cert_eq)
  have hchain2 :
      ValCovers i S g pts shapeFn vStA2Rk (rawSt0 tr₄).rk ∧
      ValCovers i S g pts shapeFn vStA2Cks (rawSt0 tr₄).cks :=
    covers_vKdfRk (baseTag := 82) hReal hrk2 hdhS2 vRk2_fst vDhS2_fst chain2Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA2Rk, hstA2Cks⟩ := hchain2
  have hsid2 : ValCovers i S g pts shapeFn vSid2 (rawSt0 tr₄).sid :=
    valCovers_dedup (covers_vConcat hdhs2Pk hrk2)
  have hstep5 :
      ValCovers i S g pts shapeFn vStA2'Cks (kdfCk (rawSt0 tr₄).cks).1 ∧
      ValCovers i S g pts shapeFn vSeed5 (kdfCk (rawSt0 tr₄).cks).2 :=
    covers_vKdfCk (ckTag := 85) (seedTag := 86) hReal hstA2Cks vStA2Cks_fst step5Cert_ok
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hstA2'Cks, hseed5⟩ := hstep5
  have hspqrA2B : ValCovers i S g pts shapeFn vSpqrA2B spqrA2B := covers_vLitBytes ofByteArray_b0
  have hspqrIdx1 : ValCovers i S g pts shapeFn vSpqrIdx1 (DY.Spqr.encodeSpqrIndexTerm 1) :=
    covers_vLitBytes ofByteArray_idx1
  have hspqrSt0_s2 : ValCovers i S g pts shapeFn vSpqrSt0_s2 (rawSt0 tr₄).spqr :=
    valCovers_dedup (covers_vSpqrInitKnown hSpqr hpqr2 hspqrA2B vPqr2_init_a2b)
  have hsalt5_s2 : ValCovers i S g pts shapeFn vSalt5_s2
      (DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)) :=
    valCovers_dedup (covers_vSpqrChainKeyKnown hSpqr hpqr2 hspqrA2B hspqrIdx1 vPqr2_ck1_a2b)
  obtain ⟨hcl5_nz, hγc5⟩ := pin_coins_of_pqMsg_ne_nil hSpqr
    (hspqrSt0_s2.1.trans vSpqrSt0_s2_fst) rng79Fast_len
    st0Cert_s2_isKeysUnsampled hcoins₅ hpq₅_ne
  have hpt5 : ValCovers i S g pts shapeFn vPt5 (randTerm tr₅.length 32) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 87) (isPt := true)
      (by decide) hpt₅ (fun _ => rfl) (fun _ => hpt₅_mem)
  have hcoins5 : ValCovers i S g pts shapeFn vCoins5 (randTerm (tr₅.length + 1) cl₅) :=
    covers_vRand (pts := pts) (shapeFn := shapeFn) (tag := 88) (isPt := false)
      hcl5_nz hγc5 (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hspqrSt1_s2 : ValCovers i S g pts shapeFn vSpqrSt1_s2 (encSt tr₅ (rawSt0 tr₄) cl₅).spqr :=
    valCovers_dedup (covers_vSpqrSendStateReal hSpqr hspqrSt0_s2 hcoins5 vSpqrSt0_s2_send_state)
  have hpqMsg1_s2 : ValCovers i S g pts shapeFn vPqMsg1_s2
      (DY.Spqr.spqrSend (rawSt0 tr₄).spqr (randTerm (tr₅.length + 1) cl₅)).2.2 :=
    valCovers_dedup (covers_vSpqrSendMsgReal hSpqr hspqrSt0_s2 hcoins5 vSpqrSt0_s2_send_msg)
  have hmk5 :
      let ts5 := DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
      let mk := trMsgKeys ts5 (kdfCk (rawSt0 tr₄).cks).2
      ValCovers i S g pts shapeFn vMk5.1 mk.cipherKey ∧
      ValCovers i S g pts shapeFn vMk5.2.1 mk.macKey ∧
      ValCovers i S g pts shapeFn vMk5.2.2 mk.iv :=
    covers_vTrMsgKeys (baseTag := 89) hReal hsalt5_s2 hseed5 vSalt5_s2_fst vSeed5_fst mk5Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hmk5_ck, hmk5_mk, hmk5_iv⟩ := hmk5
  have hsym5 : ValCovers i S g pts shapeFn vSym5
      (DY.SymEnc.symEnc
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr₄).cks).2).cipherKey
        (trMsgKeys (DY.Spqr.spqrChainKey (rawOut tr₄).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
          (kdfCk (rawSt0 tr₄).cks).2).iv
        (randTerm tr₅.length 32)) :=
    valCovers_dedup (covers_vSymEncKnown (tag := 93) hReal (fun _ => rfl) hmk5_ck hmk5_iv hpt5
      vMk5_ck_len vMk5_iv_len (by rw [vMk5_ck_fst, vMk5_iv_fst]; exact sym5Cert_eq))
  have hwire5 : ValCovers i S g pts shapeFn vWire5 (rawEncWire tr₅ (rawSt0 tr₄) cl₅) := by
    have hw5 := hwire₅
    rw [rawEncWire_rawSt0_eq] at hw5 ⊢
    exact valCovers_dedup (covers_vTrWireKnown hw5 hdhs2Pk hsym5 hpqMsg1_s2)
  have hmac5 : ValCovers i S g pts shapeFn vMac5 (rawEncMac tr₅ (rawSt0 tr₄) cl₅) := by
    rw [rawEncMac_rawSt0_eq]
    exact covers_vComputeMac (hmacTag := 94) (macTag := 95) hReal
      hmk5_mk hs1.serIkA hs1.serIkB hwire5
      vMk5_mk_fst vSerIkA_fst vSerIkB_fst vWire5_fst mac5HmacCert_eq
      (fun _ => rfl) (fun _ => rfl)
  have hencOut5 : ValCovers i S g pts shapeFn vEncOut5 (rawEncOut tr₅ (rawSt0 tr₄) cl₅) :=
    valCovers_dedup (covers_vConcat hwire5 hmac5)
  have hchain81 :
      ValCovers i S g pts shapeFn vChain81.1
        (kdfRk (rawOut tr₄).keys.rk
          (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).1 ∧
      ValCovers i S g pts shapeFn vC81Ck
        (kdfRk (rawOut tr₄).keys.rk
          (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2 :=
    covers_vKdfRk (baseTag := 96) hReal hrk2 hs1.dhS1 vRk2_fst vDhS1_fst chain81Cert_ok
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, hc81Ck⟩ := hchain81
  have hstep81 :
      ValCovers i S g pts shapeFn vC81'Ck
        (kdfCk (kdfRk (rawOut tr₄).keys.rk
          (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).1 ∧
      ValCovers i S g pts shapeFn vSeed81
        (kdfCk (kdfRk (rawOut tr₄).keys.rk
          (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (rawSt0 tr₁).dhs)).2).2 :=
    covers_vKdfCk (ckTag := 99) (seedTag := 100) hReal hc81Ck vC81Ck_fst step81Cert_ok
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hc81'Ck, hseed81⟩ := hstep81
  exact
    { dhsBob := hdhsBob, bobRk2 := hbobRk2, bobCks := hbobCks, spqrBob1 := hspqrBob1,
      ek2Pk := hek2Pk, ct2 := hct2, rk2 := hrk2, ck2 := hck2, pqr2 := hpqr2, dhs2 := hdhs2,
      stA2Rk := hstA2Rk, stA2Cks := hstA2Cks, sid2 := hsid2, stA2'Cks := hstA2'Cks,
      spqrSt0_s2 := hspqrSt0_s2, salt5_s2 := hsalt5_s2, pt5 := hpt5, spqrSt1_s2 := hspqrSt1_s2,
      encOut5 := hencOut5, c81Ck := hc81Ck, c81'Ck := hc81'Ck, seed81 := hseed81 }

theorem spqrRecv_init_b2a_snd {authKey msg : DY.Bytes} {idx : UInt32} {st' own : DY.Bytes}
    (hidx : idx ≠ 0)
    (h : DY.Spqr.spqrRecv (DY.Spqr.spqrInit authKey spqrB2A) msg idx = some (st', own)) :
    own = DY.Spqr.spqrChainKey authKey spqrA2B (DY.Spqr.encodeSpqrIndexTerm idx) := by
  have hb :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrRecv_spqrInit_spqrB2A_eq_bridge h
  simpa [hidx] using hb

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
