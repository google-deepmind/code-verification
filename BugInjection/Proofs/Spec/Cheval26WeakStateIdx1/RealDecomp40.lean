/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyber
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp40
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp81Core
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp81Aux
public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix40Enum
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridgePt

/-!
# Real-Primitive Prefix-40 Decomposition and Kyber Row 1/2 Certificates for `Cheval26WeakStateIdx1`

Generalizes `WsIdx1Decomp40` from `compI0` to any `(i, W)` satisfying `CliSetupMatchesRealPinned`,
eliminating `compI0` via `RoleFaithful` on `Witnesses.Cheval26WeakStateIdx1.who`, pre-certified
Kyber rows `1` and `2` (`CompHooks0RealKyber.kyber_rows_unpacked`), and real X25519 public keys.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40

open ByteSpecs
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement (paddedVarint encodeField PbValue encodeWith canonicalVariation FieldItem knownValue?)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned pubBytes_of_realPrimsMatch)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_dhPk_real x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (StepReadsBobStartMismatch not_kyberMismatchOn_of_kemEncap_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt1 compKyberCt1_length compKyberCt2 compKyberCt2_length
   compKyberE0 compKyberE1 compKyberE2 compKyberPk compKyberPk_length compKyberSk compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.WsIdx1PreKeyRep (InnerWireCanonicalAt innerWirePrefixAt trWireBytes_canonical gamma_encMac_length)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40
  (encodeField_bytes_inj rs0 rs0_length rs0_kind rs0_eq_cons rs0_coinHeads_eq
   sendAt ptAt rngAt wireAt0_byte4 sendAt37_head? sendAt37_len sendAt39_len sendAt39_eq_wireAt40
   sendAt37_parses sendAt37_baseKey sendAt37_kyberCiphertext wireAt40_canon
   wireAt40_baseKey_full wireAt40_kyberCiphertext checkOuter_wire40Fast
   at?_trSt_encNextTr' runMoves_cons_fst₀ aliceStartState_ns_zero aliceStartState_pn_zero
   explains_swap2 decryptNoop_split40 links40Own_of movesFrom_census aliceOut_ek_eq
   x40_eq prk_x40_eq prk_wire3_eq census_wire3_eq c_out_eq c_st_eq c_tr_eq a_out_eq a_tr_eq
   census_encSt_eq census_encNextTr_eq)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Core
  (rs4 rs4_eq_cons rs4_coinHeads_eq sendAt37_canon)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Aux (checkOuter_wire81Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Zero-NTT Kyber-1024 Row 1 & Row 2 Certificates and Scoped `KyberMismatchOn` -/

theorem compKyberE1_length : compKyberE1.length = 32 := by decide +kernel
theorem compKyberE2_length : compKyberE2.length = 32 := by decide +kernel
theorem compKyberSk_length : compKyberSk.length = 3168 := by decide +kernel

theorem compKyberRow1_encaps_decaps :
    CryptoGames.MLKEM.kyber1024Encaps compKyberPk compKyberE1 = (compKyberCt1, compKyberSs1) ∧
    CryptoGames.MLKEM.kyber1024Decaps compKyberSk compKyberCt1 = compKyberSs1 := by
  have he := (congrFun (congrFun Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid_eq
    ⟨compKyberPk, compKyberPk_length⟩) ⟨compKyberE1, compKyberE1_length⟩).symm
  have hd := (congrFun (congrFun Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid_eq
    ⟨compKyberSk, compKyberSk_length⟩) ⟨compKyberCt1, compKyberCt1_length⟩).symm
  have hc1 : (compKyberPk == compKyberPk) = true := by decide +kernel
  have hc2 : (compKyberE1 == compKyberE0) = false := by decide +kernel
  have hc3 : (compKyberE1 == compKyberE1) = true := by decide +kernel
  have hc4 : (compKyberSk == compKyberSk) = true := by decide +kernel
  have hc5 : (compKyberCt1 == compKyberCt0) = false := by decide +kernel
  have hc6 : (compKyberCt1 == compKyberCt1) = true := by decide +kernel
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid at he
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid at hd
  dsimp only [List.Vector.toList] at he hd
  simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte] at he
  simp only [hc4, hc5, hc6, Bool.false_eq_true, ↓reduceIte] at hd
  exact ⟨Prod.ext (congrArg (fun p => p.1.toList) he) (congrArg (fun p => p.2.toList) he),
    congrArg List.Vector.toList hd⟩

theorem compKyberRow2_encaps_decaps :
    CryptoGames.MLKEM.kyber1024Encaps compKyberPk compKyberE2 = (compKyberCt2, compKyberSs2) ∧
    CryptoGames.MLKEM.kyber1024Decaps compKyberSk compKyberCt2 = compKyberSs2 := by
  have he := (congrFun (congrFun Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid_eq
    ⟨compKyberPk, compKyberPk_length⟩) ⟨compKyberE2, compKyberE2_length⟩).symm
  have hd := (congrFun (congrFun Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid_eq
    ⟨compKyberSk, compKyberSk_length⟩) ⟨compKyberCt2, compKyberCt2_length⟩).symm
  have hc1 : (compKyberPk == compKyberPk) = true := by decide +kernel
  have hc2 : (compKyberE2 == compKyberE0) = false := by decide +kernel
  have hc3 : (compKyberE2 == compKyberE1) = false := by decide +kernel
  have hc4 : (compKyberE2 == compKyberE2) = true := by decide +kernel
  have hc5 : (compKyberSk == compKyberSk) = true := by decide +kernel
  have hc6 : (compKyberCt2 == compKyberCt0) = false := by decide +kernel
  have hc7 : (compKyberCt2 == compKyberCt1) = false := by decide +kernel
  have hc8 : (compKyberCt2 == compKyberCt2) = true := by decide +kernel
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid at he
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid at hd
  dsimp only [List.Vector.toList] at he hd
  simp only [hc1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte] at he
  simp only [hc5, hc6, hc7, hc8, Bool.false_eq_true, ↓reduceIte] at hd
  exact ⟨Prod.ext (congrArg (fun p => p.1.toList) he) (congrArg (fun p => p.2.toList) he),
    congrArg List.Vector.toList hd⟩

theorem not_kyberMismatchOn_compKyberRow1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE1) :
    ¬ KyberMismatchOn interp r S g p x := by
  obtain ⟨hEnc1, hDec1⟩ := compKyberRow1_encaps_decaps
  exact not_kyberMismatchOn_of_kemEncap_eq hReal hxct
    (hpk.symm ▸ compKyberPk_length) (hsk.symm ▸ compKyberSk_length)
    (he.symm ▸ compKyberE1_length) compKyberCt1_length
    (congrArg₂ CryptoGames.MLKEM.kyber1024Encaps hpk.symm he.symm ▸ hEnc1)
    (congrArg (fun sk => CryptoGames.MLKEM.kyber1024Decaps sk compKyberCt1) hsk.symm ▸ hDec1)

theorem not_kyberMismatchOn_compKyberRow2 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE2) :
    ¬ KyberMismatchOn interp r S g p x := by
  obtain ⟨hEnc2, hDec2⟩ := compKyberRow2_encaps_decaps
  exact not_kyberMismatchOn_of_kemEncap_eq hReal hxct
    (hpk.symm ▸ compKyberPk_length) (hsk.symm ▸ compKyberSk_length)
    (he.symm ▸ compKyberE2_length) compKyberCt2_length
    (congrArg₂ CryptoGames.MLKEM.kyber1024Encaps hpk.symm he.symm ▸ hEnc2)
    (congrArg (fun sk => CryptoGames.MLKEM.kyber1024Decaps sk compKyberCt2) hsk.symm ▸ hDec2)

theorem not_stepReadsCollisionOn_bobStart_compKyberRow1
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {input : HwBytes}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hct_pin : ∀ ct : DY.Bytes, tr.getMessageSentAt mh.ct = some ct →
      (∃ eTerm, ct = (DY.PQKem.kemEncap r.pqpkPubTerm eTerm).1) →
      ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE1) :
    ¬ StepReadsBobStartMismatch interp r S g tr input mh := by
  rintro ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
  rcases hkm with ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩
  have hct_e0 := hct_pin ct hget_ct ⟨eTerm, hct_eq⟩
  exact not_kyberMismatchOn_compKyberRow1 hReal hct_e0 hpk hsk he
    ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩

theorem gamma_iniAliceOut_ct_row1 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {tr : ExecTrace} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hReal : RealPrimsMatch i)
    (hpk : gamma i S g pqpk = compKyberPk)
    (he : gamma i S g (randTerm (tr.length + 1) 32) = compKyberE1) :
    gamma i S g (iniAliceOut tr ikA ikB spk pqpk opk).ct = compKyberCt1 := by
  rw [CompRX0Gamma.gamma_iniAliceOut_ct ikA ikB spk pqpk opk (he ▸ compKyberE1_length), hpk, he]
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE1, compKyberE1_length⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change i kyberEncapsSymbol [compKyberPk, compKyberE1] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hf : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt1 :=
    congrArg Prod.fst compKyberRow1_encaps_decaps.1
  have hs : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs1 :=
    congrArg Prod.snd compKyberRow1_encaps_decaps.1
  rw [hf, hs] at henc
  rw [henc, Option.getD_some, List.take_left' compKyberCt1_length]

theorem gamma_iniAliceOut_ct_row2 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {tr : ExecTrace} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hReal : RealPrimsMatch i)
    (hpk : gamma i S g pqpk = compKyberPk)
    (he : gamma i S g (randTerm (tr.length + 1) 32) = compKyberE2) :
    gamma i S g (iniAliceOut tr ikA ikB spk pqpk opk).ct = compKyberCt2 := by
  rw [CompRX0Gamma.gamma_iniAliceOut_ct ikA ikB spk pqpk opk (he ▸ compKyberE2_length), hpk, he]
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE2, compKyberE2_length⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change i kyberEncapsSymbol [compKyberPk, compKyberE2] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hf : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt2 :=
    congrArg Prod.fst compKyberRow2_encaps_decaps.1
  have hs : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs2 :=
    congrArg Prod.snd compKyberRow2_encaps_decaps.1
  rw [hf, hs] at henc
  rw [henc, Option.getD_some, List.take_left' compKyberCt2_length]

/-! ## 2. `{i}`-Polymorphic Stale-Counter Inner-Wire Refutations -/

theorem not_gamma_encOut_ns_at_gen (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat)
    (ns : UInt32) (c : Nat) (p : PreKeyFields)
    (hns : stA.ns = ns) (hpn : stA.pn = 0)
    (hγ : gamma i S g (encOut tr₂ stA cl pq) = p.message)
    (hcan : InnerWireCanonicalAt c p)
    (hneq : ∀ r1 r2 : HwBytes,
      (encodeField 2 0 0 (PbValue.varint (ns.toNat + 2 ^ 32 * 0)) ++ r1).take 2 ≠
      (encodeField 2 0 0 (PbValue.varint (c + 2 ^ 32 * 0)) ++ r2).take 2) : False := by
  obtain ⟨_, _, hwire_p⟩ := hcan
  let m := randTerm tr₂.length 32
  let coins := randTerm (tr₂.length + 1) cl
  let pqMsg := (DY.Spqr.spqrSend stA.spqr coins).2.2
  let keys := DY.Libsignal.TripleRatchet.trMsgKeys (encSalt tr₂ stA cl pq) (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
  let ct := DY.SymEnc.symEnc keys.cipherKey keys.iv m
  let w := encWire tr₂ stA cl pq
  let mac := encMac tr₂ stA cl pq
  have hγ_split : gamma i S g w ++ gamma i S g mac = p.message :=
    hγ ▸ (CompFreshDistinct.gamma_concat_eq i S g w mac).symm
  have hmac_len : (gamma i S g mac).length = 8 := gamma_encMac_length i S g tr₂ stA cl pq
  have hlen_msg : p.message.length - 8 = (gamma i S g w).length := by
    rw [← hγ_split, List.length_append, hmac_len]; omega
  have hwire_eq : gamma i S g w = p.message.take (p.message.length - 8) := by
    rw [hlen_msg, ← hγ_split, List.take_left]
  have htr : trWireBytes (g.addr w) canonicalVariation
      ⟨4, gamma i S g (DY.DiffieHellman.dhPk stA.dhs), ns.toNat, 0, gamma i S g ct⟩
      (gamma i S g pqMsg) =
      innerWirePrefixAt c p ++ (p.message.take (p.message.length - 8)).drop (innerWirePrefixAt c p).length := by
    have hw_unfold : w = DY.TrWire.trWireMsg 4 (DY.DiffieHellman.dhPk stA.dhs) ns 0 ct pqMsg canonicalVariation := by
      dsimp only [w, encWire, DY.Libsignal.TripleRatchet.trHonestWireMsg]; rw [hns, hpn]; rfl
    have hγw := CompFreshDistinct.gamma_trWire_eq i S g 4 (DY.DiffieHellman.dhPk stA.dhs) ns 0 ct pqMsg canonicalVariation
    rw [← hw_unfold] at hγw
    exact hγw.symm.trans (hwire_eq.trans hwire_p)
  rw [trWireBytes_canonical, innerWirePrefixAt,
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.canonicalVariation_eq] at htr
  simp only [encodeWith, List.flatMap_cons, List.flatMap_nil, FieldItem.encode, knownValue?,
    Option.map_some, Option.getD_some, List.cons_append, List.append_nil, List.append_assoc,
    List.cons.injEq, true_and] at htr
  obtain ⟨_, h2⟩ := encodeField_bytes_inj htr
  exact hneq _ _ (congrArg (fun l => l.take 2) h2)

theorem not_gamma_encOut_ns0_at1_gen (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) (p : PreKeyFields)
    (hns : stA.ns = 0) (hpn : stA.pn = 0)
    (hγ : gamma i S g (encOut tr₂ stA cl pq) = p.message)
    (hcan : InnerWireCanonicalAt 1 p) : False := by
  refine not_gamma_encOut_ns_at_gen i S g tr₂ stA cl pq 0 1 p hns hpn hγ hcan (fun r1 r2 => ?_)
  have h1 : (encodeField 2 0 0 (PbValue.varint (0 + 2 ^ 32 * 0)) ++ r1).take 2 = [0x10#8, 0x00#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (0 + 2 ^ 32 * 0) 0]; rfl
  have h2 : (encodeField 2 0 0 (PbValue.varint (1 + 2 ^ 32 * 0)) ++ r2).take 2 = [0x10#8, 0x01#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (1 + 2 ^ 32 * 0) 0]; rfl
  change (encodeField 2 0 0 (PbValue.varint (0 + 2 ^ 32 * 0)) ++ r1).take 2 ≠ _
  rw [h1, h2]; decide

theorem not_gamma_encOut_ns1_at0_gen (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) (p : PreKeyFields)
    (hns : stA.ns = 1) (hpn : stA.pn = 0)
    (hγ : gamma i S g (encOut tr₂ stA cl pq) = p.message)
    (hcan : InnerWireCanonicalAt 0 p) : False := by
  refine not_gamma_encOut_ns_at_gen i S g tr₂ stA cl pq 1 0 p hns hpn hγ hcan (fun r1 r2 => ?_)
  have h1 : (encodeField 2 0 0 (PbValue.varint (1 + 2 ^ 32 * 0)) ++ r1).take 2 = [0x10#8, 0x01#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (1 + 2 ^ 32 * 0) 0]; rfl
  have h2 : (encodeField 2 0 0 (PbValue.varint (0 + 2 ^ 32 * 0)) ++ r2).take 2 = [0x10#8, 0x00#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (0 + 2 ^ 32 * 0) 0]; rfl
  change (encodeField 2 0 0 (PbValue.varint (1 + 2 ^ 32 * 0)) ++ r1).take 2 ≠ _
  rw [h1, h2]; decide

theorem not_gamma_encOut_ns2_at0_gen (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) (p : PreKeyFields)
    (hns : stA.ns = 2) (hpn : stA.pn = 0)
    (hγ : gamma i S g (encOut tr₂ stA cl pq) = p.message)
    (hcan : InnerWireCanonicalAt 0 p) : False := by
  refine not_gamma_encOut_ns_at_gen i S g tr₂ stA cl pq 2 0 p hns hpn hγ hcan (fun r1 r2 => ?_)
  have h1 : (encodeField 2 0 0 (PbValue.varint (2 + 2 ^ 32 * 0)) ++ r1).take 2 = [0x10#8, 0x02#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (2 + 2 ^ 32 * 0) 0]; rfl
  have h2 : (encodeField 2 0 0 (PbValue.varint (0 + 2 ^ 32 * 0)) ++ r2).take 2 = [0x10#8, 0x00#8] := by
    rw [encodeField, paddedVarint.eq_def (2 * 8 + 0) 0, paddedVarint.eq_def (0 + 2 ^ 32 * 0) 0]; rfl
  change (encodeField 2 0 0 (PbValue.varint (2 + 2 ^ 32 * 0)) ++ r1).take 2 ≠ _
  rw [h1, h2]; decide

/-! ## 3. Setup Pins, Real X25519 Outer Wire Matching, and `RoleFaithful` Alice Pins -/

abbrev wsCliSetup0 : PQXDHSpqrSetup :=
  { Witnesses.Cheval26WeakStateIdx1Cli.setup with kyberCts := [] }

theorem pubBytes_aliceId_real {i : ExternInterpretation} (hReal : RealPrimsMatch i) :
    pubBytes i wsCliSetup0.aliceId =
      pubBytes SpecTop.compI0 Witnesses.Cheval26WeakStateIdx1.setup.aliceId := by
  rw [pubBytes_of_realPrimsMatch hReal (by decide : wsCliSetup0.aliceId.length = 32)]
  decide +kernel

theorem checkPreKeyOuter_real_eq {i : ExternInterpretation} (hReal : RealPrimsMatch i) (b : HwBytes) :
    CompFitsNames.checkPreKeyOuter wsCliSetup0 i b =
      CompFitsNames.checkPreKeyOuter Witnesses.Cheval26WeakStateIdx1.setup SpecTop.compI0 b := by
  unfold CompFitsNames.checkPreKeyOuter
  cases parsePreKeyWire b with
  | none => rfl
  | some q =>
    rw [pubBytes_aliceId_real hReal]
    rfl

theorem wireAt40_outer_real {i : ExternInterpretation} {W : CliHooks} {r : Records} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hp : parsePreKeyWire (wireAt 40) = some p) :
    CompRPreKeyWire.PreKeyOuterMatches i r (wireAt 40) p := by
  rw [wireAt40_eq_fast] at hp ⊢
  refine CompFitsNames.preKeyOuterMatches_of_check hfit.1.1 hp ?_
  rw [checkPreKeyOuter_real_eq hfit.1.2.2]
  exact checkOuter_wire40Fast

theorem wireAt81_outer_real {i : ExternInterpretation} {W : CliHooks} {r : Records} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hp : parsePreKeyWire (wireAt 81) = some p) :
    CompRPreKeyWire.PreKeyOuterMatches i r (wireAt 81) p := by
  rw [wireAt81_eq_fast] at hp ⊢
  refine CompFitsNames.preKeyOuterMatches_of_check hfit.1.1 hp ?_
  rw [checkPreKeyOuter_real_eq hfit.1.2.2]
  exact checkOuter_wire81Fast

theorem setup_pqpk_sk_pins {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hc : Compat i r S g) :
    r.opaqueBytes r.pqpkPubTerm = compKyberPk ∧
    gamma i S g (setupPublic r 6) = compKyberPk ∧
    r.kyberSecB.drop 1 = compKyberSk := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ho6, _, hsec, _⟩ := hfit.1.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk := ho6
  have hγ6 : gamma i S g (setupPublic r 6) = compKyberPk := by
    have hmem : r.pqpkPubTerm ∈ [r.spkSigTerm, r.pqpkPubTerm, r.pqpkSigTerm] := by simp
    exact (hc.2.1 r.pqpkPubTerm hmem).trans hpk
  have hsk : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hsec]; rfl
  exact ⟨hpk, hγ6, hsk⟩

theorem x25519PubBytesFast_rng1 : x25519PubBytesFast (rngAt 1) = WsIdx1CensusDefs.ek1PubKey := by
  decide +kernel

theorem x25519PubBytesFast_rng44 : x25519PubBytesFast (rngAt 44) = WsIdx1CensusDefs.ek2PubKey := by
  decide +kernel

theorem x25519PubBytesFast_rng41 :
    x25519PubBytesFast (rngAt 41) =
      Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compLookupPub (clamp (rngAt 41)) := by
  decide +kernel

theorem rngAt1_len : (rngAt 1).length = 32 := by decide +kernel
theorem rngAt44_len : (rngAt 44).length = 32 := by decide +kernel

theorem aliceVis_pins_s1 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr₁ : ExecTrace} {hb : DY.Libsignal.PQXDH.BundleHandles}
    (hReal : RealPrimsMatch i)
    (hpk : gamma i S g (setupPublic r 6) = compKyberPk)
    (hvis : List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 0) :: rs0)
      (aliceVis tr₁ (iniAliceStartTr tr₁ r.alice r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb)) :
    let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    gamma i S g (randTerm tr₁.length 32) = rngAt 1 ∧
    gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1 ∧
    gamma i S g (randTerm (tr₁.length + 2) 32) = rngAt 34 ∧
    gamma i S g (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) = WsIdx1CensusDefs.ek1PubKey ∧
    gamma i S g o₁.ct = compKyberCt1 := by
  dsimp only
  have hvis1 := hvis
  rw [rs0_eq_cons] at hvis1
  obtain ⟨hγek0, hγe⟩ := CompRX0Gamma.aliceVis_rng_coins hvis1
  have hγek : gamma i S g (randTerm tr₁.length 32) = rngAt 1 := (List.cons.inj hγek0).1
  rw [rs0_coinHeads_eq] at hγe
  have hdrop := List.forall₂_drop 34 hvis
  have hdrop_lhs : ((.recv (wireAt 0) :: rs0) : List MachineEvent).drop 34 = [.rng (rngAt 34)] := rfl
  rw [hdrop_lhs, aliceVis_iniAliceStartTr] at hdrop
  have hdrop_rhs :
      ((⟨.recv, received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList), .bundle, none⟩ : VisEntry) ::
        rngEntry (randTerm tr₁.length 32) ::
        (kyberCoinEntries (randTerm (tr₁.length + 1) 32) ++
          [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }])).drop 34 =
      [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }] := by
    simp [kyberCoinEntries]
  rw [hdrop_rhs] at hdrop
  rcases hdrop with _ | ⟨hd34, _⟩
  have hγdhs : gamma i S g (randTerm (tr₁.length + 2) 32) = rngAt 34 := (List.cons.inj hd34.2).1
  have hek : gamma i S g (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) = WsIdx1CensusDefs.ek1PubKey := by
    rw [gamma_dhPk_real S g hReal (hγek ▸ rngAt1_len), hγek, x25519PubBytesFast_rng1]
  exact ⟨hγek, hγe, hγdhs, hek, gamma_iniAliceOut_ct_row1 hReal hpk hγe⟩

theorem aliceVis_pins_s2 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr₄ : ExecTrace} {hb : DY.Libsignal.PQXDH.BundleHandles}
    (hReal : RealPrimsMatch i)
    (hpk : gamma i S g (setupPublic r 6) = compKyberPk)
    (hvis : List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 43) :: rs4)
      (aliceVis tr₄ (iniAliceStartTr tr₄ r.alice r.bob
        (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb)) :
    let o₂ := iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    gamma i S g (randTerm tr₄.length 32) = rngAt 44 ∧
    gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2 ∧
    gamma i S g (randTerm (tr₄.length + 2) 32) = rngAt 77 ∧
    gamma i S g (DY.DiffieHellman.dhPk (randTerm tr₄.length 32)) = WsIdx1CensusDefs.ek2PubKey ∧
    gamma i S g o₂.ct = compKyberCt2 := by
  dsimp only
  have hvis1 := hvis
  rw [rs4_eq_cons] at hvis1
  obtain ⟨hγek0, hγe⟩ := CompRX0Gamma.aliceVis_rng_coins hvis1
  have hγek : gamma i S g (randTerm tr₄.length 32) = rngAt 44 := (List.cons.inj hγek0).1
  rw [rs4_coinHeads_eq] at hγe
  have hdrop := List.forall₂_drop 34 hvis
  have hdrop_lhs : ((.recv (wireAt 43) :: rs4) : List MachineEvent).drop 34 = [.rng (rngAt 77)] := rfl
  rw [hdrop_lhs, aliceVis_iniAliceStartTr] at hdrop
  have hdrop_rhs :
      ((⟨.recv, received tr₄ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList), .bundle, none⟩ : VisEntry) ::
        rngEntry (randTerm tr₄.length 32) ::
        (kyberCoinEntries (randTerm (tr₄.length + 1) 32) ++
          [{ rngEntry (randTerm (tr₄.length + 2) 32) with anchor := some (tr₄.length + 5) }])).drop 34 =
      [{ rngEntry (randTerm (tr₄.length + 2) 32) with anchor := some (tr₄.length + 5) }] := by
    simp [kyberCoinEntries]
  rw [hdrop_rhs] at hdrop
  rcases hdrop with _ | ⟨hd77, _⟩
  have hγdhs : gamma i S g (randTerm (tr₄.length + 2) 32) = rngAt 77 := (List.cons.inj hd77.2).1
  have hek : gamma i S g (DY.DiffieHellman.dhPk (randTerm tr₄.length 32)) = WsIdx1CensusDefs.ek2PubKey := by
    rw [gamma_dhPk_real S g hReal (hγek ▸ rngAt44_len), hγek, x25519PubBytesFast_rng44]
  exact ⟨hγek, hγe, hγdhs, hek, gamma_iniAliceOut_ct_row2 hReal hpk hγe⟩

theorem encVis_coinSplit_pins {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState}
    {cl pq : Nat} {wr : Nat × Nat} {pt coins w : HwBytes} {b : List MachineEvent}
    (hc : CoinSplit [.pt pt, .rng coins, .send w] b)
    (hm : List.Forall₂ (EventMatchesEntry i r S g) b
      (encVis tr (encNextTr tr me sIdx stA cl pq) (some wr) true)) :
    gamma i S g (randTerm tr.length 32) = pt ∧
    (cl = 0 ∨ (cl ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ coins.length ∧
      gamma i S g (randTerm (tr.length + 1) cl) = coins.take n)) := by
  obtain ⟨bs, hne_nil, hpref, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc
  unfold encVis encSend at hm
  rw [CompPrefixInvFresh.newRandoms_encNextTr, CompPrefixInvEnc.lastSent_encNextTr] at hm
  by_cases hcl : cl = 0
  · subst hcl
    simp only [encDraws, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
      List.filter_nil, List.map_nil, List.cons_append, List.nil_append] at hm
    rcases bs with _ | ⟨c1, bs'⟩
    · rcases hm with _ | ⟨hpt_m, _⟩
      exact ⟨(List.cons.inj hpt_m.2).1, Or.inl rfl⟩
    · have hlen := hm.length_eq
      simp at hlen
  · have hne : (cl != 0) = true := bne_iff_ne.mpr hcl
    simp only [encDraws, List.filter_cons, hne, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at hm
    rcases bs with _ | ⟨c1, _ | ⟨c2, bs'⟩⟩
    · have hlen := hm.length_eq; simp at hlen
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hm
      rcases hm with _ | ⟨hpt_m, _ | ⟨hc_m, _⟩⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpref
      obtain ⟨rest, hcoins_eq⟩ := hpref
      have hc1_ne : c1 ≠ [] := hne_nil c1 (List.mem_cons_self ..)
      have hc1_pos : 1 ≤ c1.length := List.length_pos_iff.mpr hc1_ne
      have hc1_le : c1.length ≤ coins.length := by rw [← hcoins_eq, List.length_append]; omega
      have htake : coins.take c1.length = c1 := by rw [← hcoins_eq, List.take_left]
      exact ⟨(List.cons.inj hpt_m.2).1,
        Or.inr ⟨hcl, c1.length, hc1_pos, hc1_le, (List.cons.inj hc_m.2).1.trans htake.symm⟩⟩
    · have hlen := hm.length_eq; simp at hlen

theorem roleFaithful_aliceStart_eq {r : Records} {P Q : List Move}
    {a b : Participant} {idS regB : Nat} {hb : DY.Libsignal.PQXDH.BundleHandles} {sh : Nat}
    (halice : r.alice = "alice")
    (hrf : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who
      (P ++ Move.aliceStart a b idS regB hb sh :: Q))
    (hcc : callCount (runVis r P) = 0 ∨ callCount (runVis r P) = 4) :
    a = r.alice := by
  have hget : (P ++ Move.aliceStart a b idS regB hb sh :: Q)[P.length]? =
      some (Move.aliceStart a b idS regB hb sh) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have htake : (P ++ Move.aliceStart a b idS regB hb sh :: Q).take P.length = P :=
    List.take_left
  have hwho := hrf P.length _ a hget rfl
  rw [htake] at hwho
  rcases hcc with h0 | h4
  · rw [h0] at hwho
    have hw0 : Witnesses.Cheval26WeakStateIdx1.who[0]? = some "alice" := rfl
    rw [hw0] at hwho
    exact (Option.some.inj hwho).symm.trans halice.symm
  · rw [h4] at hwho
    have hw4 : Witnesses.Cheval26WeakStateIdx1.who[4]? = some "alice" := rfl
    rw [hw4] at hwho
    exact (Option.some.inj hwho).symm.trans halice.symm

/-! ## 4. `{i}`-Polymorphic Prefix-40 Decomposition (`decomp40_full_real` & `split40_real`) -/

theorem call2_pin_gen {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr₃ : ExecTrace} {m : Move} {b2 : List MachineEvent} {j₀ j₁ pq : Nat}
    {me₁ : Participant} {st₀ st₁ : DY.Libsignal.TripleRatchet.TRState}
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hat : ∀ j, (tr₃.at? j : Option TRStEntry) =
      if j = j₁ then some (TRStE me₁ st₁) else if j = j₀ then some (TRStE r.alice st₀) else none)
    (hns₀ : st₀.ns = 0) (hpn₀ : st₀.pn = 0)
    (hpq : ∀ me sIdx cl pq' wr, m = .encrypt me sIdx cl pq' wr → pq' = pq)
    (hpq' : pq = tr₃.length + 2)
    (hm : List.Forall₂ (EventMatchesEntry i r S g) b2 (m.vis tr₃))
    (hw : (wireAt 40).head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hlen : (wireAt 40).length < 2 ^ 63) {p : PreKeyFields} (hp : parsePreKeyWire (wireAt 40) = some p) :
    ∃ cl e c', m = .encrypt me₁ j₁ cl pq (some (e, c')) ∧
      m.next tr₃ = encNextTr tr₃ me₁ j₁ st₁ cl pq ∧
      st₁.ns ≠ DY.Libsignal.TripleRatchet.u32Max ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (wireAt 40)
        (received tr₃ [e, c'] ++ [encOut tr₃ st₁ cl pq]) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b2
        (encVis tr₃ (encNextTr tr₃ me₁ j₁ st₁ cl pq) (some (e, c')) true) := by
  obtain ⟨pieces₂, _, _, hb2⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc2
  have hmem_send : MachineEvent.send (wireAt 40) ∈ b2 := by
    have : WsIdx1CensusDefs.sendAt 39 = wireAt 40 := rfl
    simp [hb2, this]
  obtain ⟨me, sIdx, cl, pq₀, wrap, rfl, hls, hwrap_none, hvis⟩ :=
    CliCoinSplit.invert_send_move_split hmem_send hm
  cases wrap with
  | none => exact absurd (hwrap_none rfl) hw
  | some wr =>
    rcases wr with ⟨e, c'⟩
    have hpq₀ : pq₀ = pq := hpq _ _ _ _ _ rfl; subst hpq₀
    obtain ⟨st, hst, hns⟩ := CompPrefixInvEnc.encrypt_state_of_lastSent_ne_none hls
    have hst' := hst.symm.trans (hat sIdx)
    by_cases h1 : sIdx = j₁
    · subst h1; simp at hst'; obtain ⟨rfl, rfl⟩ := hst'
      have hnext : (Move.encrypt me sIdx cl pq₀ (some (e, c'))).next tr₃ =
          encNextTr tr₃ me sIdx st cl pq₀ :=
        encrypt_next_eq_encNextTr_of_ownSalt hst hns hpq'
      have hls' := encrypt_lastSent_eq_some_encOut (cl := cl) (wrap := some (e, c')) hst hns hpq'
      exact ⟨cl, e, c', rfl, hnext, hns,
        CliCoinSplit.sendMatches_of_encVis_split hc2 hls' hvis,
        hnext ▸ hvis⟩
    · by_cases h0 : sIdx = j₀
      · subst h0; simp [h1] at hst'; obtain ⟨rfl, rfl⟩ := hst'; exfalso
        have hls' := encrypt_lastSent_eq_some_encOut (cl := cl) (wrap := some (e, c')) hst hns hpq'
        have hsm := CliCoinSplit.sendMatches_of_encVis_split hc2 hls' hvis
        obtain ⟨_, _, -, -, -, hmsg⟩ := CompRX0Mem.sendMatches_append_inv hsm hlen hp
        exact not_gamma_encOut_ns0_at1_gen i S g tr₃ _ cl _ p hns₀ hpn₀ hmsg.symm (wireAt40_canon hp)
      · simp [h1, h0] at hst'

theorem decomp40_full_real {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost} {ms : List Move} {b1 b2 : List MachineEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hrf : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who ms)
    (hc1 : CoinSplit [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms (((.recv (wireAt 0) :: rs0) ++ b1) ++ b2)) :
    ∃ (pre mid mid₂ post₂ : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat)
      (cl₁ e₁ c₁ cl₂ e₂ c₂ : Nat) (tr₁ tr₂ tr₃ : ExecTrace)
      (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (stA : DY.Libsignal.TripleRatchet.TRState),
      tr₁ = (runMoves pre (setupTrace r)).1 ∧
      o = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none ∧
      stA = CompPrefixInvBundle.aliceStartState tr₁ r.bob o ∧
      tr₂ = (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁)).1 ∧
      tr₃ = (runMoves mid₂ ((Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))).next tr₂)).1 ∧
      ms = pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁)) :: mid₂ ++
        Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂)) :: post₂ ∧
      (Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁ =
        CompPrefixInvBundle.aliceStartTrOfOut tr₁ r.alice r.bob o ∧
      (Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))).next tr₂ =
        encNextTr tr₂ r.alice (tr₁.length + 8) stA cl₁ (tr₂.length + 2) ∧
      (Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))).next tr₃ =
        encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2) ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) mid ∧
      MovesFrom InvisibleNoEffect ((Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))).next tr₂) mid₂ ∧
      MovesFrom InvisibleNoEffect ((Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))).next tr₃) post₂ ∧
      NetMsgAt o.ek (tr₁.length + 3) tr₂ ∧ NetMsgAt o.ct (tr₁.length + 4) tr₂ ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 0) :: rs0)
        (aliceVis tr₁ ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) hb) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b1
        (encVis tr₂ (encNextTr tr₂ r.alice (tr₁.length + 8) stA cl₁ (tr₂.length + 2)) (some (e₁, c₁)) true) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b2
        (encVis tr₃ (encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2)) (some (e₂, c₂)) true) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 37)
        (received tr₂ [e₁, c₁] ++ [encOut tr₂ stA cl₁ (tr₂.length + 2)]) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (wireAt 40)
        (received tr₃ [e₂, c₂] ++ [encOut tr₃ (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2)]) := by
  obtain ⟨ks2, hks2_eq, hks2⟩ := WsIdx1Prefix40Enum.coinSplit_kinds hc2
  obtain ⟨ms₁, pre₂, post, m₂, hms, hmp₁, hpre₂, hm₂, hpost⟩ :=
    WsIdx1Prefix40Enum.matchedPrefix_split_seg hmp hks2_eq (.inr rfl) hks2
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hown : ownSaltsFrom (setupTrace r) ms = true := hmp.2.1.2.2.2.2.1
  have hnb₁ : CompSetupSecrecy.NoBrk r ms₁ :=
    CompRX0Top.noBrk_append_left (ms₂ := pre₂ ++ m₂ :: post)
      (by rw [← List.append_assoc, ← hms]; exact hnb)
  obtain ⟨pre, a, idS, hb, shown, mid, me, sIdx, cl, pq, wr, post₁, ikA, _, _, hms₁, hrest⟩ :=
    CliCoinSplit.matchedPrefix_ini_send_bundle_legacy_split hNe hnb₁ hc1 hmp₁
      rs0_length rs0_kind wireAt0_byte4 (by rw [sendAt37_head?]; decide)
  dsimp only at hrest
  obtain ⟨hpre, hmid, hpost₁, _, _, _, hdisj, _, _, _, _, _, hm₀, hls, hvis₀, hvis₁⟩ := hrest
  rcases wr with ⟨e, c'⟩
  have ha_alice : a = r.alice := by
    have hms_full : ms = pre ++ Move.aliceStart a r.bob idS 6 hb shown ::
        (mid ++ Move.encrypt me sIdx cl pq (some (e, c')) :: post₁ ++ pre₂ ++ m₂ :: post) := by
      rw [hms, hms₁]; simp only [List.append_assoc, List.cons_append]
    have hvis_pre : runVis r pre = [] := by
      change r.setupMove.vis Trace.nil ++ (runMoves pre (setupTrace r)).2 = []
      rw [CompRVariantFree38.setupMove_vis_nil hNe,
        PtPrefixInv38.runMoves_snd_of_movesFrom_invisibleNoEffect hpre]; rfl
    exact roleFaithful_aliceStart_eq hfit.2.2.1 (hms_full ▸ hrf) (Or.inl (by rw [hvis_pre]; rfl))
  rcases hdisj with ⟨rfl, _, hik_eq⟩ | ⟨_, ha_bob, _⟩
  swap
  · exact False.elim (hNe (ha_alice.symm.trans ha_bob))
  subst ha_alice
  have hown₁ : ownSaltsFrom (setupTrace r) ms₁ = true := hmp₁.2.1.2.2.2.2.1
  have hntr : NoTRState (runMoves pre (setupTrace r)).1 :=
    noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
  let tr₁ := (runMoves pre (setupTrace r)).1
  let o := aliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvBundle.aliceStartState tr₁ r.bob o
  have hek₁ : NetMsgAt o.ek (tr₁.length + 3) ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) := by
    rw [hm₀]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : NetMsgAt o.ct (tr₁.length + 4) ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁) := by
    rw [hm₀]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      (((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁).at? j : Option TRStEntry) =
      if j = tr₁.length + 8 then some (TRStE r.alice stA) else none := by
    rw [hm₀]; exact at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_, hme, hsIdx, hpq, _, hnext₁, hlastSent, hek₂, hct₂, _, _, _, _, _, _, _⟩ :=
    CompPrefixInvEnc.pia_enc_inv (stA := stA) hms₁ hpre hmid hpost₁ hown₁ hek₁ hct₁ hst₁ hls
  subst hme hsIdx hpq
  have hsm := CliCoinSplit.sendMatches_of_encVis_split hc1 hlastSent hvis₁
  have ho_eq : o = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none := by
    dsimp only [o]; rw [hik_eq]
  let tr₂ := (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next tr₁)).1
  have hrun₁ : runTraceMoves r ms₁ = (runMoves post₁ ((Move.encrypt r.alice (tr₁.length + 8) cl
      (tr₂.length + 2) (some (e, c'))).next tr₂)).1 := by
    rw [hms₁, xpl_runTrace_eq, List.append_assoc, List.cons_append, runMoves_append_fst,
      runMoves_cons_fst₀, runMoves_append_fst, runMoves_cons_fst₀]
  have hrun₃ : runTraceMoves r (ms₁ ++ pre₂) = (runMoves (post₁ ++ pre₂) ((Move.encrypt r.alice
      (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂)).1 := by
    rw [xpl_runTrace_eq, runMoves_append_fst ms₁ pre₂, ← xpl_runTrace_eq r ms₁, hrun₁,
      runMoves_append_fst post₁ pre₂]
  obtain ⟨tr₃, htr₃⟩ : ∃ tr₃, tr₃ = (runMoves (post₁ ++ pre₂) ((Move.encrypt r.alice
      (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂)).1 := ⟨_, rfl⟩
  rw [hrun₃, ← htr₃] at hm₂ hpost; rw [hrun₁] at hpre₂
  have hmid₂ : MovesFrom InvisibleNoEffect ((Move.encrypt r.alice (tr₁.length + 8) cl
      (tr₂.length + 2) (some (e, c'))).next tr₂) (post₁ ++ pre₂) :=
    (movesFrom_append _ _ _ _).2 ⟨hpost₁, hpre₂⟩
  have hat₂ : ∀ j, (tr₂.at? j : Option TRStEntry) =
      if j = tr₁.length + 8 then some (TRStE r.alice stA) else none := fun j => by
    rw [at?_trSt_of_movesFrom_invisibleNoEffect hmid, hm₀]
    exact at?_trSt_iniAliceStartTr_of_noTRState hntr r.alice r.bob o j
  have hE₁ : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂ =
      encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2) :=
    encrypt_next_eq_encNextTr_of_ownSalt (by rw [hat₂]; simp)
      (by dsimp [stA]; rw [aliceStartState_ns_zero]; decide) rfl
  have hat₃ : ∀ j, (tr₃.at? j : Option TRStEntry) =
      if j = tr₂.length + 5 then some (TRStE r.alice (encSt tr₂ stA cl))
      else if j = tr₁.length + 8 then some (TRStE r.alice stA) else none := fun j => by
    rw [htr₃, at?_trSt_of_movesFrom_invisibleNoEffect hmid₂, hE₁, at?_trSt_encNextTr', hat₂]
  have hpq₂ : ∀ me' sIdx' cl' pq' wr', m₂ = .encrypt me' sIdx' cl' pq' wr' → pq' = tr₃.length + 2 :=
    fun _ _ _ _ _ hm => by
      rw [htr₃, ← hrun₃, xpl_runTrace_eq]
      exact pq_eq_of_ownSaltsFrom_split (post := post) hown (by rw [hms, hm])
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  obtain ⟨cl₂, e₂, c₂, hm₂eq, hE₂, -, hsm₂, hvis₂⟩ := call2_pin_gen hc2 hat₃
    (aliceStartState_ns_zero _ _ _) (aliceStartState_pn_zero _ _ _)
    hpq₂ rfl hm₂ (by rw [wireAt40_head?]; decide) (by rw [← sendAt39_eq_wireAt40]; exact sendAt39_len) hp40
  subst hm₂eq
  have hstA_eq : stA = CompPrefixInvBundle.aliceStartState tr₁ r.bob
      (aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    dsimp only [stA]; rw [ho_eq]
  refine ⟨pre, mid, post₁ ++ pre₂, post, hb, shown, cl, e, c', cl₂, e₂, c₂, tr₁, tr₂, tr₃,
    aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none,
    CompPrefixInvBundle.aliceStartState tr₁ r.bob
      (aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none),
    rfl, rfl, rfl, rfl, htr₃, ?_, ho_eq ▸ hm₀, hstA_eq ▸ hE₁, hstA_eq ▸ hE₂,
    hpre, hmid, hmid₂, hpost, ho_eq ▸ hek₂, ho_eq ▸ hct₂,
    hvis₀, hstA_eq ▸ (hE₁ ▸ hvis₁), hstA_eq ▸ hvis₂, hstA_eq ▸ hsm, hstA_eq ▸ hsm₂⟩
  rw [hms, hms₁]; simp only [List.append_assoc, List.cons_append]; rfl

theorem send37Fast_pqRatchet_ne_nil :
    (parsePreKeyWire WsIdx1Decomp40.send37Fast).map (fun q => q.inner.pqRatchet != []) = some true := by
  decide +kernel

theorem sendAt37_pqRatchet_ne_nil {q : PreKeyFields} (hq : parsePreKeyWire (sendAt 37) = some q) :
    q.inner.pqRatchet ≠ [] := by
  have h := send37Fast_pqRatchet_ne_nil
  rw [WsIdx1Decomp40.sendAt37_eq_fast] at hq
  rw [hq, Option.map_some, Option.some.injEq, bne_iff_ne] at h
  exact h

theorem interp0_compKyberCt1_eq :
    Disproofs.Hyp.FrozenSSC.Interp0.compKyberCt1 = compKyberCt1 := by
  decide +kernel

theorem interp0_compKyberCt2_eq :
    Disproofs.Hyp.FrozenSSC.Interp0.compKyberCt2 = compKyberCt2 := by
  decide +kernel

theorem pt_mem_encVis (tr : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) (wr : Option (Nat × Nat)) :
    ({ kind := .pt, terms := [randTerm tr.length 32], layout := .single, anchor := none } : VisEntry) ∈
      encVis tr (encNextTr tr me sIdx stA cl pq) wr true := by
  unfold encVis
  rw [CompPrefixInvFresh.newRandoms_encNextTr]
  exact List.mem_append_left _ (List.mem_cons_self ..)

theorem mem_plaintextTerms_of_pt_vis {vis : List VisEntry} {u : DY.Bytes}
    (hv : ({ kind := .pt, terms := [u], layout := .single, anchor := none } : VisEntry) ∈ vis) :
    u ∈ plaintextTerms vis := by
  unfold plaintextTerms
  exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hv, rfl⟩, List.mem_singleton.mpr rfl⟩

/-- Packaged real-primitive witness at Split 40 (`x40Idx1`) after wrapper canonicalization. -/
structure Split40RealWitness (i : ExternInterpretation) (r : Records) (S : Sem) (g : Ghost)
    (ms' : List Move) (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat) (p : PreKeyFields) : Prop where
  dn : WsIdx1DecryptNoop.DecryptNoop r ms'
  links : WsIdx1PrefDefs.Links40Own r ms' tr₁ tr₂ tr₃ cl₁ cl₂
  rep : WsIdx1CensusDefs.x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂ ∈
    preKeyRepresentations i r S g ms' WsIdx1CensusDefs.wire3Idx1Bytes
  hek₁ : gamma i S g (randTerm tr₁.length 32) = rngAt 1
  hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1
  hdhs₁ : gamma i S g (randTerm (tr₁.length + 2) 32) = rngAt 34
  hpt₁ : gamma i S g (randTerm tr₂.length 32) = ptAt 35
  hcoins₁ : cl₁ = 0 ∨ (cl₁ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ (rngAt 36).length ∧
    gamma i S g (randTerm (tr₂.length + 1) cl₁) = (rngAt 36).take n)
  hpq₁_ne : gamma i S g ((DY.Spqr.spqrSend
    (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)).spqr
    (randTerm (tr₂.length + 1) cl₁)).2.2) ≠ []
  hpt₂ : gamma i S g (randTerm tr₃.length 32) = WsIdx1CensusDefs.ptAt 38
  hcoins₂ : cl₂ = 0 ∨ (cl₂ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ WsIdx1CensusDefs.cliCoins2Fast.length ∧
    gamma i S g (randTerm (tr₃.length + 1) cl₂) = WsIdx1CensusDefs.cliCoins2Fast.take n)
  hwire₁ : ∀ q₁, parsePreKeyWire (sendAt 37) = some q₁ →
    gamma i S g (encWire tr₂
      (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
      cl₁ (tr₂.length + 2)) = q₁.message.take (q₁.message.length - 8)
  hwire₂ : gamma i S g (encWire tr₃
    (encSt tr₂ (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁)
    cl₂ (tr₃.length + 2)) = p.message.take (p.message.length - 8)
  hmac₂ : gamma i S g (encMac tr₃
    (encSt tr₂ (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁)
    cl₂ (tr₃.length + 2)) = p.message.drop (p.message.length - 8)
  hsalts : ∀ s ∈ honestSalts r ms',
    s = DY.Spqr.zeroKey ∨
    s = DY.Spqr.spqrChainKey
          (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
          DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ∨
    s = (DY.Spqr.spqrSend
          (encSt tr₂ (iniAliceStartState tr₁ r.bob
            (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁).spqr
          (randTerm (tr₃.length + 1) cl₂)).2.1
  henum : WsIdx1Prefix40EnumDefs.Split40PrefixEnumOn r ms' tr₁ tr₂ tr₃ cl₁ cl₂
  hpqSt : ∀ j : Nat, ((runTraceMoves r ms').at? j : Option PQXDHStEntry) =
    ((setupTrace r).at? j : Option PQXDHStEntry)
  hpts_mem : ∀ u ∈ plaintextTerms (runVis r ms'),
    u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32
  hpts_sub : randTerm tr₂.length 32 ∈ plaintextTerms (runVis r ms') ∧
             randTerm tr₃.length 32 ∈ plaintextTerms (runVis r ms')

set_option maxHeartbeats 400000 in
theorem split40_real {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost} {ms : List Move} {p : PreKeyFields} {b1 b2 : List MachineEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hc1 : CoinSplit (WsIdx1CensusDefs.wsIdx1Trace.drop 35 |>.take 3) b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hex : DY.Libsignal.Composed.Refinement.ExplainsMoves i r S
      Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok g ms
      ((WsIdx1CensusDefs.wsIdx1Trace.take 35 ++ b1) ++ b2))
    (hp : parsePreKeyWire WsIdx1CensusDefs.wire3Idx1Bytes = some p) :
    ∃ (ms' : List Move) (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat),
      DY.Libsignal.Composed.Refinement.ExplainsMoves i r S
        Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok g ms'
        ((WsIdx1CensusDefs.wsIdx1Trace.take 35 ++ b1) ++ b2) ∧
      (∃ P₁ mid₂ post me s₁ pq₁ s₂ pq₂ w₁ w₂ w₁' w₂',
        ms = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: post ∧
        ms' = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂' :: post) ∧
      Split40RealWitness i r S g ms' tr₁ tr₂ tr₃ cl₁ cl₂ p := by
  have hReal : RealPrimsMatch i := hfit.1.2.2
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      (((.recv (wireAt 0) :: rs0) ++ b1) ++ b2) :=
    Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex.1
  obtain ⟨_, hpk6, _⟩ := setup_pqpk_sk_pins hfit hex.1.1
  obtain ⟨pre, mid, mid₂, post₂, hb, shown, cl₁, e₁, c₁, cl₂, e₂, c₂, tr₁, tr₂, tr₃, o, stA,
    htr₁, ho, hstA, htr₂, htr₃, hms, hA, hE₁, hE₂, hpre, hmid, hmid₂, hpost, hek, hct,
    hvis₀, hvis₁, hvis₂, hsm₁, hsm₂⟩ := decomp40_full_real hfit hnb hex.1.2.2.1 hc1 hc2 hmp
  have hvis₀' := hvis₀
  rw [hA, ← a_tr_eq, ho, ← a_out_eq] at hvis₀'
  obtain ⟨hek₁_rng, hent₁, hdhs₁, hek1, hctγ⟩ := aliceVis_pins_s1 hReal hpk6 hvis₀'
  rw [a_out_eq, ← ho] at hctγ
  have hekγ : gamma i S g o.ek = WsIdx1CensusDefs.ek1PubKey := by
    rw [ho, aliceOut_ek_eq]; exact hek1
  obtain ⟨hpt₁, hcoins₁⟩ := encVis_coinSplit_pins hc1 hvis₁
  obtain ⟨hpt₂, hcoins₂⟩ := encVis_coinSplit_pins hc2 hvis₂
  have hrt₁ : runTraceMoves r pre = tr₁ := by rw [xpl_runTrace_eq, htr₁]
  have hrt₂ : runTraceMoves r (pre ++ .aliceStart r.alice r.bob 4 6 hb shown :: mid) = tr₂ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₁, htr₂]
  have hrt₃ : runTraceMoves r (pre ++ .aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂) = tr₃ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₂,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁)), htr₃]
  have hrt₃o : runTraceMoves r (pre ++ .aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁)) :: mid₂) = tr₃ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₂, htr₃]
  obtain ⟨q₁, hq₁⟩ := sendAt37_parses
  have hγ₁ := CompRX0Mem.hγ_of_sendMatches (ek := o.ek) (ct := o.ct) hsm₁ sendAt37_len hq₁
    (by rw [sendAt37_baseKey hq₁, hekγ])
    (by rw [sendAt37_kyberCiphertext hq₁, interp0_compKyberCt1_eq, hctγ])
  have hp40 : parsePreKeyWire (wireAt 40) = some p := by rw [← census_wire3_eq]; exact hp
  have hlen₂ : (wireAt 40).length < 2 ^ 63 := by rw [← sendAt39_eq_wireAt40]; exact sendAt39_len
  have hγ₂ := CompRX0Mem.hγ_of_sendMatches (ek := o.ek) (ct := o.ct) hsm₂ hlen₂ hp40
    (by rw [wireAt40_baseKey_full hp40, hekγ])
    (by rw [wireAt40_kyberCiphertext hp40, interp0_compKyberCt1_eq, hctγ])
  have hekP : NetMsgAt o.ek (tr₁.length + 3)
      (runTraceMoves r (pre ++ .aliceStart r.alice r.bob 4 6 hb shown :: mid)) := by
    rw [hrt₂]; exact hek
  have hctP : NetMsgAt o.ct (tr₁.length + 4)
      (runTraceMoves r (pre ++ .aliceStart r.alice r.bob 4 6 hb shown :: mid)) := by
    rw [hrt₂]; exact hct
  subst hms
  obtain ⟨hex', hrteq, -⟩ := explains_swap2 hekP hctP (by rw [hrt₂]; exact hγ₁)
    (by rw [hrt₃o]; exact hγ₂) hex
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let m₁' := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  let m₂' := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  obtain ⟨MS', hMS'⟩ : ∃ MS', MS' = pre ++ m₀ :: mid ++ m₁' :: mid₂ ++ m₂' :: post₂ := ⟨_, rfl⟩
  obtain ⟨_, _, -, -, -, hmsg₁⟩ := CompRX0Mem.sendMatches_append_inv hsm₁ sendAt37_len hq₁
  obtain ⟨hfi₁, hwire₁_q₁, -, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic i S g tr₂ stA cl₁
    (tr₂.length + 2) q₁ (by rw [hstA]; rfl) (by rw [hstA]; rfl) hmsg₁.symm (sendAt37_canon hq₁)
  have hpq₁_ne : gamma i S g ((DY.Spqr.spqrSend
      (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)).spqr
      (randTerm (tr₂.length + 1) cl₁)).2.2) ≠ [] := by
    obtain ⟨pm₁, hparse₁, _, _, _, _, _, hpq₁_eq, _⟩ := hfi₁
    have hp₁ := WsIdx1PreKeyRep.parseTrSignalMsg_encOut tr₂ stA cl₁ (tr₂.length + 2)
    rw [hp₁] at hparse₁
    injection hparse₁ with hpm₁; subst hpm₁
    dsimp only [CompRFaithfulInner.encParsedMsg] at hpq₁_eq
    have hstA_ini : stA = iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
      rw [hstA, ho, ← a_out_eq]
    rw [← hstA_ini, hpq₁_eq]
    exact sendAt37_pqRatchet_ne_nil hq₁
  obtain ⟨_, _, -, -, -, hmsg₂⟩ := CompRX0Mem.sendMatches_append_inv hsm₂ hlen₂ hp40
  have hle₃ : m₂'.next tr₃ ≤ runTraceMoves r MS' := by
    rw [hMS', WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₃]
    exact CompPrefixInvEnc.runMoves_le _ _
  have hle₂ : tr₂ ≤ runTraceMoves r MS' := by
    have h1 : tr₂ ≤ (Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))).next tr₂ :=
      Move.le_next _ tr₂
    have h2 : (Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))).next tr₂ ≤ tr₃ := by
      rw [htr₃]; exact CompPrefixInvEnc.runMoves_le _ _
    have h3 : tr₃ ≤ m₂'.next tr₃ := Move.le_next _ tr₃
    exact Trace.le_trans _ _ _ h1 (Trace.le_trans _ _ _ h2 (Trace.le_trans _ _ _ h3 hle₃))
  have hnbMS : CompRX0Top.NoBrkTr (runTraceMoves r MS') := by
    rw [hMS', hrteq]; exact CompRX0Top.noBrkTr_of_noBrk hnb
  have hnb_tr₁ : CompRX0Top.NoBrkTr tr₁ :=
    CompRX0Top.noBrkTr_of_le (Trace.le_trans _ _ _ (Move.le_next _ _)
      (Trace.le_trans _ _ _ (by rw [htr₂]; exact CompPrefixInvEnc.runMoves_le _ _) hle₂)) hnbMS
  have hnb_tr₂ : CompRX0Top.NoBrkTr tr₂ := CompRX0Top.noBrkTr_of_le hle₂ hnbMS
  have hnb_tr₃ : CompRX0Top.NoBrkTr tr₃ :=
    CompRX0Top.noBrkTr_of_le (Trace.le_trans _ _ _ (Move.le_next _ _) hle₃) hnbMS
  have hnb_post : CompRX0Top.NoBrkTr
      (runMoves post₂ ((Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))).next tr₃)).1 := by
    have hnbMS' := hnbMS
    rw [hMS', WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₃,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))] at hnbMS'
    exact hnbMS'
  have hkmsgN := netMsgAt_encOut_encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2)
  rw [← hE₂, WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (tr₁.length + 3, tr₁.length + 4))] at hkmsgN
  have hkmsg := (NetMsgAt.mono hle₃ hkmsgN).attackerKnows
  have hkek := (NetMsgAt.mono hle₂ hek).attackerKnows
  have hkct := (NetMsgAt.mono hle₂ hct).attackerKnows
  have hlen33 : (ecKey WsIdx1CensusDefs.ek1PubKey).take 33 = ecKey WsIdx1CensusDefs.ek1PubKey := by
    apply List.take_of_length_le
    show WsIdx1CensusDefs.ek1PubKey.length + 1 ≤ 33
    have : WsIdx1CensusDefs.ek1PubKey.length = 32 := by decide +kernel
    omega
  have hstA_ini : stA = iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [hstA, ho, ← a_out_eq]
  obtain ⟨hfi₂, hwire₂, hmac₂, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_at1_generic i S g tr₃
    (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2) p (by rw [hstA_ini]; rfl) (by rw [hstA_ini]; rfl)
    hmsg₂.symm (wireAt40_canon hp40)
  have hmem : WsIdx1CensusDefs.x40Idx1 r tr₁ tr₂ tr₃ cl₁ cl₂ ∈
      preKeyRepresentations i r S g MS' WsIdx1CensusDefs.wire3Idx1Bytes := by
    rw [x40_eq]
    refine WsIdx1PreKeyRep.x0_mem_of_parts
      (by rw [← ho]; exact hkek)
      (by rw [← ho]; exact hkct)
      (by rw [← ho, ← hstA]; exact hkmsg)
      hp
      (by rw [← ho, hekγ, wireAt40_baseKey_full hp40, hlen33])
      (by rw [← ho, hctγ, wireAt40_kyberCiphertext hp40, interp0_compKyberCt1_eq])
      (by rw [← ho, ← hstA]; exact hmsg₂)
      (by rw [census_wire3_eq]; exact wireAt40_outer_real hfit hp40)
      (by rw [← ho, ← hstA]; exact hfi₂)
  have hE₁' : m₁'.next tr₂ = encNextTr tr₂ r.alice (tr₁.length + 8) stA cl₁ (tr₂.length + 2) := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact hE₁
  have hE₂' : m₂'.next tr₃ = encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA cl₁) cl₂ (tr₃.length + 2) := by
    dsimp only [m₂']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]; exact hE₂
  have htr₃' : tr₃ = (runMoves mid₂ (m₁'.next tr₂)).1 := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact htr₃
  have hmid₂' : MovesFrom InvisibleNoEffect (m₁'.next tr₂) mid₂ := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact hmid₂
  have hpost' : MovesFrom InvisibleNoEffect (m₂'.next tr₃) post₂ := by
    dsimp only [m₂']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]; exact hpost
  have hA' : m₀.next tr₁ =
      iniAliceStartTr tr₁ r.alice r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [a_tr_eq, a_out_eq, ← ho]; exact hA
  have henum : WsIdx1Prefix40EnumDefs.Split40PrefixEnumOn r MS' tr₁ tr₂ tr₃ cl₁ cl₂ := by
    rw [hMS']
    exact WsIdx1Prefix40Enum.split40PrefixEnumOn_of_shape hNe htr₁ htr₂ htr₃'
      hpre hmid hmid₂' hpost' hA' (hstA_ini ▸ hE₁') (hstA_ini ▸ hE₂')
  have hpqSt : ∀ j : Nat, ((runTraceMoves r MS').at? j : Option PQXDHStEntry) =
      ((setupTrace r).at? j : Option PQXDHStEntry) := by
    have hMS'_assoc : MS' = pre ++ (m₀ :: (mid ++ (m₁' :: (mid₂ ++ (m₂' :: post₂))))) := by
      rw [hMS']; simp only [List.append_assoc, List.cons_append]
    have hrun_MS' : ModelRun r MS' :=
      hMS'.symm ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'.1).2.1
    obtain ⟨hs_all, ha_all⟩ := WsIdx1Decomp81Core.prefix_hyps_of_modelRun
      (P := pre ++ (m₀ :: (mid ++ (m₁' :: (mid₂ ++ (m₂' :: post₂)))))) (Q := [])
      hrun_MS' (by rw [List.append_nil]; exact hMS'_assoc)
    obtain ⟨hpq₁, hs₁, ha₁⟩ := WsIdx1Decomp81Core.at?_pqSt_step hs_all ha_all hpre htr₁
    obtain ⟨hpq₂, hs₂, ha₂⟩ := WsIdx1Decomp81Core.at?_pqSt_step hs₁ ha₁ hmid htr₂
    obtain ⟨hpq₃, hs₃, ha₃⟩ := WsIdx1Decomp81Core.at?_pqSt_step hs₂ ha₂ hmid₂' htr₃'
    intro j
    rw [hMS', WsIdx1Prefix40Enum.runTrace_split40 htr₁ htr₂ htr₃',
      WsIdx1Decomp81Core.at?_pqSt_of_movesFrom_invisible hs₃ ha₃ hpost' j,
      hE₂', WsIdx1Decomp81Core.at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₃ j,
      hE₁', WsIdx1Decomp81Core.at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₂ j,
      hA, WsIdx1Decomp81Core.at?_pqSt_aliceStartTrOfOut _ _ _ _ j, hpq₁ j]
  have hvis_MS' : runVis r MS' = m₀.vis tr₁ ++ m₁'.vis tr₂ ++ m₂'.vis tr₃ := by
    rw [hMS']
    exact WsIdx1Prefix40Enum.runVis_split40 hNe htr₁ htr₂ htr₃' hpre hmid hmid₂' hpost'
  have hpts_mem : ∀ u ∈ plaintextTerms (runVis r MS'),
      u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32 := by
    intro u hu
    unfold plaintextTerms at hu
    obtain ⟨v, hv_f, hu_v⟩ := List.mem_flatMap.mp hu
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rw [hMS'] at hv_mem
    exact WsIdx1Prefix40Enum.pt_terms_split40_mem hNe htr₁ htr₂ htr₃' hpre hmid hmid₂' hpost'
      hA' (hstA_ini ▸ hE₁') (hstA_ini ▸ hE₂') hv_mem (beq_iff_eq.mp hv_k) hu_v
  have hpts_sub : randTerm tr₂.length 32 ∈ plaintextTerms (runVis r MS') ∧
      randTerm tr₃.length 32 ∈ plaintextTerms (runVis r MS') := by
    refine ⟨mem_plaintextTerms_of_pt_vis ?_, mem_plaintextTerms_of_pt_vis ?_⟩
    · rw [hvis_MS']
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [CompRVariantFree38.encrypt_vis_eq, hE₁']
      exact pt_mem_encVis _ _ _ _ _ _ _
    · rw [hvis_MS']
      refine List.mem_append_right _ ?_
      rw [CompRVariantFree38.encrypt_vis_eq, hE₂']
      exact pt_mem_encVis _ _ _ _ _ _ _
  subst hMS'
  refine ⟨_, tr₁, tr₂, tr₃, cl₁, cl₂, hex',
    ⟨pre ++ m₀ :: mid, mid₂, post₂, r.alice,
      tr₁.length + 8, tr₂.length + 2, tr₂.length + 5, tr₃.length + 2,
      some (e₁, c₁), some (e₂, c₂),
      some (tr₁.length + 3, tr₁.length + 4), some (tr₁.length + 3, tr₁.length + 4), rfl, rfl⟩,
    { dn := decryptNoop_split40 (by rfl) (by rfl) (by rfl) hpre
        (by rw [hrt₁]; exact hmid) (by rw [hrt₂]; exact hmid₂') (by rw [hrt₃]; exact hpost')
      links := links40Own_of ho hstA hrt₁ hrt₂ hrt₃ hA hE₁' hE₂'
      rep := hmem
      hek₁ := hek₁_rng
      hent₁ := hent₁
      hdhs₁ := hdhs₁
      hpt₁ := hpt₁
      hcoins₁ := hcoins₁
      hpq₁_ne := hpq₁_ne
      hpt₂ := hpt₂
      hcoins₂ := hcoins₂
      hwire₁ := fun q₁' hq₁' => by cases hq₁.symm.trans hq₁'; exact hstA_ini ▸ hwire₁_q₁
      hwire₂ := hstA_ini ▸ hwire₂
      hmac₂ := hstA_ini ▸ hmac₂
      hsalts := ?_
      henum := henum
      hpqSt := hpqSt
      hpts_mem := hpts_mem
      hpts_sub := hpts_sub }⟩
  intro s hs
  have h := CompRSchedBSalts.honestSalts_schedB40_mem (r := r) (s₀ := pre) (s₁ := mid)
    (s₂ := mid₂) (s₃ := post₂)
    (A₁ := m₀) (E₁ := m₁') (E₂ := m₂')
    (tr₁ := tr₁) (tr₂ := tr₂) (tr₃ := tr₃) (o₁ := o) (b := r.bob)
    ⟨_, rfl⟩ ⟨_, rfl⟩ (fun _ _ _ _ _ h => by dsimp only [m₀] at h; cases h) htr₁ htr₂ htr₃'
    (Or.inl (movesFrom_census (by rw [← htr₁]; exact hnb_tr₁) hpre))
    (Or.inl (movesFrom_census (by rw [← htr₂]; exact hnb_tr₂) hmid))
    (Or.inl (by rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]
                exact movesFrom_census (by rw [← htr₃]; exact hnb_tr₃) hmid₂))
    (Or.inl (by rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]
                exact movesFrom_census hnb_post hpost))
    (by rw [census_encNextTr_eq, c_st_eq, ← hstA]; exact hE₁')
    (by rw [census_encNextTr_eq, census_encSt_eq, c_st_eq, ← hstA]; exact hE₂')
    hs
  rw [census_encSt_eq, c_st_eq, ← hstA, hstA_ini] at h
  have ho_ini : o = iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none := by
    rw [ho, ← a_out_eq]
  rw [ho_ini] at h
  exact h

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
