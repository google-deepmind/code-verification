/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.Bytes.Basic

/-!
# `NoDhFlip`-Free `+Δ` Shift Memo & Collision Engine (`NodesShiftReady.lean`)

Provides structural `ShiftTermReady` combinators (combining `DhNormalized`, `NoOpaqueInDh`,
`StrictShiftSafe`, `NoRand11_17`, and `dhSkSubterms` membership without evaluating the opaque
`DY.instOrdBytes` in `NoDhFlip`) together with `NoDhFlip`-free `MemoCollisionOnKeygen`,
`BobSessionStartCollidesOrImplicitRejectsOnKeygen`, and `RecvCollisionOnKeygen` lifts built on
`ShiftLiftGamma.gamma'_memo_shiftTerm` (3-way M1/M2/M3 decomposition).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesShiftReady

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac
   kdfCk kdfRk lit litByte parseTrSignalMsg trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Ghost GhostAndSemMatchSetup MemoCollisionOn
   OpaqueSymbolSemantics PreKeyRep ProtocolSetup RecvCollisionOn TrialCtx VisEntry assumedInjective
   bobTrials gamma gamma' litOf node ofByteArray plaintextTerms prefixTerms principalTerms pubBytes
   randTerm setupTrace storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches KeygenSetup MemoCollisionOnKeygen PreKeyRepKg RealPrimsMatchKg
   RecvCollisionOnKeygen assumedInjectiveKg bobTrialsKeygen keygenLrKyberSeed plaintextTermsKg
   prefixTermsKeygen principalTermsKeygen realOpaqueSem setupTraceN storedStatesN trialTermsKg
   whisperTrialsKeygen)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_concat ms_pack_dhPk ms_pack_lit ms_pack_random)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_eq alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_append_eq
   concatPrefixes_cons concatPrefixes_nil recvChain_serialize_eq recvList_serialize_cons
   recvList_serialize_nil serialize_local_pqxdh_eq_bridge serialize_local_tr_eq_bridge
   slowBytes_serialize_eq slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq
   uint32_serialize_singleton)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta gamma'_patchInterpForKeygen
   patchInterpForKeygen patchInterpForKeygen_pubBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (assumedInjectiveKg_concat assumedInjectiveKg_lit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 Transparent dhNormalized_concat dhNormalized_dh
   dhNormalized_dhPk dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_kemSS
   dhNormalized_lit dhNormalized_randTerm dhNormalized_spqrChainKey dhNormalized_spqrInit
   dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt dhNormalized_spqrSendKey
   dhNormalized_spqrSendMsg dhNormalized_spqrSendSt dhNormalized_sym dhNormalized_trWire
   dhNormalized_trunc dhSkSubterms dhSkSubterms_concat dhSkSubterms_dhPk dhSkSubterms_dh_pack
   dhSkSubterms_kdf dhSkSubterms_kemEncap dhSkSubterms_kemPk dhSkSubterms_kemSS dhSkSubterms_lit
   dhSkSubterms_rand dhSkSubterms_spqrChainKey dhSkSubterms_spqrInit dhSkSubterms_spqrRecvKey
   dhSkSubterms_spqrRecvSt dhSkSubterms_spqrSendKey dhSkSubterms_spqrSendMsg
   dhSkSubterms_spqrSendSt dhSkSubterms_sym dhSkSubterms_trWire dhSkSubterms_trunc mapRandIdx mapRandIdx_dhPk
   noOpaqueInDh_concat noOpaqueInDh_dh noOpaqueInDh_dhPk noOpaqueInDh_kdf noOpaqueInDh_kemEncap
   noOpaqueInDh_kemPk noOpaqueInDh_kemSS noOpaqueInDh_lit noOpaqueInDh_randTerm
   noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit noOpaqueInDh_spqrRecvKey
   noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg
   noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire noOpaqueInDh_trunc
   noRand11_17_concat noRand11_17_dh noRand11_17_dhPk noRand11_17_kdf noRand11_17_kemEncap
   noRand11_17_kemPk noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym
   noRand11_17_trWire noRand11_17_trunc shiftGhost shiftIdx shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_trWire shiftTRSignalMsg shiftTerm transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (gamma'_memo_shiftTerm gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_parseTrSignalMsg shiftLocalTR shiftTerm_attackerKnows
   shiftTraceRel_storedStates shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe TraceShiftSafe assumedInjectiveKg_shiftTerm
   shiftTerm_parseTrSignalMsg_of_macLenOk strictShiftSafe_concat strictShiftSafe_dh
   strictShiftSafe_dhPk strictShiftSafe_kdf strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
   strictShiftSafe_kemSS strictShiftSafe_lit strictShiftSafe_parseTrSignalMsg
   strictShiftSafe_randTerm strictShiftSafe_sym strictShiftSafe_to_shiftSafe
   strictShiftSafe_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint gamma'_memo_shiftTerm_noFlip pqxdhSerNameBytes_eq_shift shiftExtraLeavesKg
   shiftPqxdhSerNameBytes stateAnchorPair_shiftLocalTR storedSecretsKg_decomp
   trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (TrialCtxOk bobTrialsKeygen_eq_map_shift not_kyberMismatchOnKeygen_of_shift
   not_macTagForgeryOrCollisionKg_of_shift shiftPreKeyRep shiftTrialCtx trialTermsKg_eq_map_shift
   whisperTrialsKeygen_eq_map_shift)

/-! ## 1. Structural `ShiftTermReady` Combinators (Zero `NoDhFlip`) -/

@[expose] def ShiftBaseOk (t : Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ StrictShiftSafe t ∧ NoRand11_17 t

@[expose] def ShiftTermReady (P : Bytes → Prop) (t : Bytes) : Prop :=
  ShiftBaseOk t ∧ ∀ b ∈ dhSkSubterms t, P b

theorem shiftTermReady_mono {P Q : Bytes → Prop} {t : Bytes}
    (hPQ : ∀ b, P b → Q b) (ht : ShiftTermReady P t) : ShiftTermReady Q t :=
  ⟨ht.1, fun b hb => hPQ b (ht.2 b hb)⟩

theorem shiftTermReady_rand {P : Bytes → Prop} {ts sz : Nat}
    (hs : sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64))
    (hn11 : ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64)) :
    ShiftTermReady P (randTerm ts sz) :=
  ⟨⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz,
    strictShiftSafe_randTerm hs, (noRand11_17_randTerm ts sz).mpr hn11⟩,
   fun _ hb => by
     rw [show randTerm ts sz = ({ timestamp := ts, size := sz } : DY.Random.Random Bytes).pack from rfl,
       dhSkSubterms_rand] at hb
     cases hb⟩

theorem shiftTermReady_rand_32 {P : Bytes → Prop} (ts : Nat) :
    ShiftTermReady P (randTerm ts 32) :=
  shiftTermReady_rand (Or.inr (by omega)) (by omega)

theorem shiftTermReady_lit {P : Bytes → Prop} (ba : ByteArray) :
    ShiftTermReady P (DY.Literal.literalToBytes ba) :=
  ⟨⟨dhNormalized_lit ba, noOpaqueInDh_lit ba, strictShiftSafe_lit ba, noRand11_17_lit ba⟩,
   fun _ hb => by
     rw [show DY.Literal.literalToBytes ba = ({ lit := ba } : DY.Literal.Literal.SubF Bytes).pack from rfl,
       dhSkSubterms_lit] at hb
     cases hb⟩

theorem shiftTermReady_concat {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b) :
    ShiftTermReady P (DY.Concat.concat a b) :=
  ⟨⟨dhNormalized_concat.mpr ⟨ha.1.1, hb.1.1⟩,
    noOpaqueInDh_concat.mpr ⟨ha.1.2.1, hb.1.2.1⟩,
    strictShiftSafe_concat.mpr ⟨ha.1.2.2.1, hb.1.2.2.1⟩,
    noRand11_17_concat.mpr ⟨ha.1.2.2.2, hb.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_concat, List.mem_append] at hu
     rcases hu with h1 | h2
     · exact ha.2 u h1
     · exact hb.2 u h2⟩

theorem shiftTermReady_dhPk {P : Bytes → Prop} {s : Bytes} (hs : ShiftTermReady P s) :
    ShiftTermReady P (dhPk s) :=
  ⟨⟨dhNormalized_dhPk.mpr hs.1.1,
    noOpaqueInDh_dhPk.mpr hs.1.2.1,
    strictShiftSafe_dhPk.mpr hs.1.2.2.1,
    noRand11_17_dhPk.mpr hs.1.2.2.2⟩,
   fun u hu => by rw [dhSkSubterms_dhPk] at hu; exact hs.2 u hu⟩

theorem shiftTermReady_dh_dhPk {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b)
    (hta : Transparent a) (htb : Transparent b)
    (hPa : P a) (hPb : P b) :
    ShiftTermReady P (DY.DiffieHellman.dh (dhPk a) b) := by
  refine ⟨⟨dhNormalized_dh (dhNormalized_dhPk.mpr ha.1.1) hb.1.1,
    noOpaqueInDh_dh (noOpaqueInDh_dhPk.mpr ha.1.2.1) hb.1.2.1 (fun s hs => ?_),
    strictShiftSafe_dh (strictShiftSafe_dhPk.mpr ha.1.2.2.1) hb.1.2.2.1,
    noRand11_17_dh (noRand11_17_dhPk.mpr ha.1.2.2.2) hb.1.2.2.2⟩, ?_⟩
  · have hseq : s = a := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
    exact ⟨hseq ▸ hta, htb⟩
  · intro u hu
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
      DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack] at hu
    split at hu
    · rw [dhSkSubterms_dh_pack] at hu; dsimp only at hu
      rw [DY.BytesView.view_pack] at hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | h1 | h2
      · exact hPb
      · change u ∈ dhSkSubterms (dhPk a) at h1
        rw [dhSkSubterms_dhPk] at h1; exact ha.2 u h1
      · exact hb.2 u h2
    · rw [dhSkSubterms_dh_pack] at hu; dsimp only at hu
      rw [DY.BytesView.view_pack] at hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | h1 | h2
      · exact hPa
      · change u ∈ dhSkSubterms (dhPk b) at h1
        rw [dhSkSubterms_dhPk] at h1; exact hb.2 u h1
      · exact ha.2 u h2

theorem shiftTermReady_agree_dhPk {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b)
    (hta : Transparent a) (htb : Transparent b)
    (hPa : P a) (hPb : P b) :
    ShiftTermReady P (agree (dhPk a) b) := by
  have hnorm : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
    dsimp only [DY.X25519.normalizeX25519Key, dhPk, DY.DiffieHellman.CanDH.dhPk]
    rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := a } : DY.DiffieHellman.DhPk.SubF Bytes)]
  unfold agree
  rw [hnorm]
  exact shiftTermReady_dh_dhPk ha hb hta htb hPa hPb

theorem shiftTermReady_kdf {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftTermReady P a) (hb : ShiftTermReady P b) :
    ShiftTermReady P (DY.KdfExtract.kdfExtract a b) :=
  ⟨⟨dhNormalized_kdf.mpr ⟨ha.1.1, hb.1.1⟩,
    noOpaqueInDh_kdf.mpr ⟨ha.1.2.1, hb.1.2.1⟩,
    strictShiftSafe_kdf.mpr ⟨ha.1.2.2.1, hb.1.2.2.1⟩,
    noRand11_17_kdf.mpr ⟨ha.1.2.2.2, hb.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_kdf, List.mem_append] at hu
     rcases hu with h1 | h2
     · exact ha.2 u h1
     · exact hb.2 u h2⟩

theorem shiftTermReady_sym {P : Bytes → Prop} {k iv m : Bytes}
    (hk : ShiftTermReady P k) (hiv : ShiftTermReady P iv) (hm : ShiftTermReady P m) :
    ShiftTermReady P (DY.SymEnc.symEnc k iv m) :=
  ⟨⟨dhNormalized_sym.mpr ⟨hk.1.1, hiv.1.1, hm.1.1⟩,
    noOpaqueInDh_sym.mpr ⟨hk.1.2.1, hiv.1.2.1, hm.1.2.1⟩,
    strictShiftSafe_sym.mpr ⟨hk.1.2.2.1, hiv.1.2.2.1, hm.1.2.2.1⟩,
    noRand11_17_sym.mpr ⟨hk.1.2.2.2, hiv.1.2.2.2, hm.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_sym, List.mem_append, List.mem_append] at hu
     rcases hu with (h1 | h2) | h3
     · exact hk.2 u h1
     · exact hiv.2 u h2
     · exact hm.2 u h3⟩

theorem shiftTermReady_trunc {P : Bytes → Prop} {a : Bytes} (ha : ShiftTermReady P a) :
    ShiftTermReady P (DY.Trunc.trunc8 a) :=
  ⟨⟨dhNormalized_trunc.mpr ha.1.1,
    noOpaqueInDh_trunc.mpr ha.1.2.1,
    strictShiftSafe_trunc.mpr ha.1.2.2.1,
    noRand11_17_trunc.mpr ha.1.2.2.2⟩,
   fun u hu => by rw [dhSkSubterms_trunc] at hu; exact ha.2 u hu⟩

theorem shiftTermReady_kemPk_16 {P : Bytes → Prop} :
    ShiftTermReady P (kemPk (randTerm 16 64)) :=
  ⟨⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64),
    noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm 16 64),
    strictShiftSafe_kemPk_16,
    noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by omega))⟩,
   fun _ hu => by
     rw [dhSkSubterms_kemPk,
       show randTerm 16 64 = ({ timestamp := 16, size := 64 } : DY.Random.Random Bytes).pack from rfl,
       dhSkSubterms_rand] at hu
     cases hu⟩

theorem shiftTermReady_kemEncap {P : Bytes → Prop} {pk e : Bytes}
    (hpk : ShiftTermReady P pk) (he : ShiftTermReady P e) :
    ShiftTermReady P (kemEncap pk e).1 ∧ ShiftTermReady P (kemEncap pk e).2 :=
  ⟨⟨⟨(dhNormalized_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.1, he.1.1⟩,
     (noOpaqueInDh_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.2.1, he.1.2.1⟩,
     strictShiftSafe_kemEncap hpk.1.2.2.1 he.1.2.2.1,
     (noRand11_17_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1.2.2.2, he.1.2.2.2⟩⟩,
    fun u hu => by
      have h := dhSkSubterms_kemEncap { pk, entropy := e }
      change dhSkSubterms (kemEncap pk e).1 = _ at h
      rw [h, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpk.2 u h1
      · exact he.2 u h2⟩,
   ⟨⟨(dhNormalized_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.1, he.1.1⟩,
     (noOpaqueInDh_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.2.1, he.1.2.1⟩,
     strictShiftSafe_kemSS hpk.1.2.2.1 he.1.2.2.1,
     (noRand11_17_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1.2.2.2, he.1.2.2.2⟩⟩,
    fun u hu => by
      have h := dhSkSubterms_kemSS { pk, entropy := e }
      change dhSkSubterms (kemEncap pk e).2 = _ at h
      rw [h, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact hpk.2 u h1
      · exact he.2 u h2⟩⟩

theorem shiftTermReady_trWire {P : Bytes → Prop} {v : UInt8} {rk : Bytes} {c pc : UInt32}
    {ct pq : Bytes} {ev : DY.TrWire.EncodingVariation}
    (hrk : ShiftTermReady P rk) (hct : ShiftTermReady P ct) (hpq : ShiftTermReady P pq) :
    ShiftTermReady P (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  let x : DY.TrWire.TrWireMsg.SubF Bytes :=
    { version := v, senderRatchetKey := rk, counter := c,
      previousCounter := pc, ciphertext := ct, pqRatchet := pq, encodingVariation := ev }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_trWire.mpr ⟨hrk.1.1, hct.1.1, hpq.1.1⟩,
    noOpaqueInDh_trWire.mpr ⟨hrk.1.2.1, hct.1.2.1, hpq.1.2.1⟩,
    fun i ks g => (shiftSafe_trWire i ks g).mpr
      ⟨hrk.1.2.2.1 i ks g, hct.1.2.2.1 i ks g, hpq.1.2.2.1 i ks g⟩,
    noRand11_17_trWire.mpr ⟨hrk.1.2.2.2, hct.1.2.2.2, hpq.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_trWire x, List.mem_append, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · exact hrk.2 u h1
  · exact hct.2 u h2
  · exact hpq.2 u h3

theorem shiftTermReady_spqrInit {P : Bytes → Prop} {ak params : Bytes}
    (hak : ShiftTermReady P ak) (hp : ShiftTermReady P params) :
    ShiftTermReady P (spqrInit ak params) := by
  let x : DY.Spqr.InitState.SubF Bytes := { authKey := ak, params }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_spqrInit.mpr ⟨hak.1.1, hp.1.1⟩,
    noOpaqueInDh_spqrInit.mpr ⟨hak.1.2.1, hp.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrInit i ks g).mpr ⟨hak.1.2.2.1 i ks g, hp.1.2.2.1 i ks g⟩,
    noRand11_17_spqrInit.mpr ⟨hak.1.2.2.2, hp.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_spqrInit x, List.mem_append] at hu
  rcases hu with h1 | h2
  · exact hak.2 u h1
  · exact hp.2 u h2

theorem shiftTermReady_spqrChainKey {P : Bytes → Prop} {ak params idx : Bytes}
    (hak : ShiftTermReady P ak) (hp : ShiftTermReady P params) (hi : ShiftTermReady P idx) :
    ShiftTermReady P (DY.Spqr.spqrChainKey ak params idx) := by
  let x : DY.Spqr.ChainKey.SubF Bytes := { authKey := ak, params, idx }
  change ShiftTermReady P x.pack
  refine ⟨⟨dhNormalized_spqrChainKey.mpr ⟨hak.1.1, hp.1.1, hi.1.1⟩,
    noOpaqueInDh_spqrChainKey.mpr ⟨hak.1.2.1, hp.1.2.1, hi.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrChainKey i ks g).mpr
      ⟨hak.1.2.2.1 i ks g, hp.1.2.2.1 i ks g, hi.1.2.2.1 i ks g⟩,
    noRand11_17_spqrChainKey.mpr ⟨hak.1.2.2.2, hp.1.2.2.2, hi.1.2.2.2⟩⟩,
   fun u hu => ?_⟩
  rw [dhSkSubterms_spqrChainKey x, List.mem_append, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · exact hak.2 u h1
  · exact hp.2 u h2
  · exact hi.2 u h3

theorem shiftTermReady_spqrSend {P : Bytes → Prop} {st coins : Bytes}
    (hst : ShiftTermReady P st) (hc : ShiftTermReady P coins) :
    ShiftTermReady P (spqrSend st coins).1 ∧
    ShiftTermReady P (spqrSend st coins).2.1 ∧
    ShiftTermReady P (spqrSend st coins).2.2 := by
  unfold DY.Spqr.spqrSend; dsimp only
  have h1 : ShiftTermReady P ({ st, coins } : DY.Spqr.SendState.SubF Bytes).pack :=
    ⟨⟨dhNormalized_spqrSendSt.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendSt.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendSt i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendSt.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendSt, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩
  have h3 : ShiftTermReady P ({ st, coins } : DY.Spqr.SendMsg.SubF Bytes).pack :=
    ⟨⟨dhNormalized_spqrSendMsg.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendMsg.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendMsg i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendMsg.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendMsg, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩
  split
  · next authKey params hview =>
    refine ⟨h1, ?_, h3⟩
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hview] at hp
    rw [← hp] at hst
    have hak : ShiftTermReady P authKey :=
      ⟨⟨(dhNormalized_spqrInit.mp hst.1.1).1,
        (noOpaqueInDh_spqrInit.mp hst.1.2.1).1,
        fun i ks g => ((shiftSafe_spqrInit i ks g).mp (hst.1.2.2.1 i ks g)).1,
        (noRand11_17_spqrInit.mp hst.1.2.2.2).1⟩,
       fun u hu => hst.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_left _ hu)⟩
    have hpar : ShiftTermReady P params :=
      ⟨⟨(dhNormalized_spqrInit.mp hst.1.1).2,
        (noOpaqueInDh_spqrInit.mp hst.1.2.1).2,
        fun i ks g => ((shiftSafe_spqrInit i ks g).mp (hst.1.2.2.1 i ks g)).2,
        (noRand11_17_spqrInit.mp hst.1.2.2.2).2⟩,
       fun u hu => hst.2 u (by rw [dhSkSubterms_spqrInit]; exact List.mem_append_right _ hu)⟩
    refine shiftTermReady_spqrChainKey hak hpar ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact shiftTermReady_lit _
    | some d => cases d <;> exact shiftTermReady_lit _
  · refine ⟨h1, ?_, h3⟩
    exact ⟨⟨dhNormalized_spqrSendKey.mpr ⟨hst.1.1, hc.1.1⟩,
      noOpaqueInDh_spqrSendKey.mpr ⟨hst.1.2.1, hc.1.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendKey i ks g).mpr ⟨hst.1.2.2.1 i ks g, hc.1.2.2.1 i ks g⟩,
      noRand11_17_spqrSendKey.mpr ⟨hst.1.2.2.2, hc.1.2.2.2⟩⟩,
     fun u hu => by
       rw [dhSkSubterms_spqrSendKey, List.mem_append] at hu
       rcases hu with h | h
       · exact hst.2 u h
       · exact hc.2 u h⟩

theorem shiftTermReady_spqrRecvSt {P : Bytes → Prop} {st msg : Bytes}
    (hst : ShiftTermReady P st) (hmsg : ShiftTermReady P msg) :
    ShiftTermReady P ({ st, msg } : DY.Spqr.RecvState.SubF Bytes).pack :=
  ⟨⟨dhNormalized_spqrRecvSt.mpr ⟨hst.1.1, hmsg.1.1⟩,
    noOpaqueInDh_spqrRecvSt.mpr ⟨hst.1.2.1, hmsg.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrRecvSt i ks g).mpr ⟨hst.1.2.2.1 i ks g, hmsg.1.2.2.1 i ks g⟩,
    noRand11_17_spqrRecvSt.mpr ⟨hst.1.2.2.2, hmsg.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_spqrRecvSt, List.mem_append] at hu
     rcases hu with h | h
     · exact hst.2 u h
     · exact hmsg.2 u h⟩

theorem shiftTermReady_spqrRecvKey {P : Bytes → Prop} {st msg : Bytes}
    (hst : ShiftTermReady P st) (hmsg : ShiftTermReady P msg) :
    ShiftTermReady P ({ st, msg } : DY.Spqr.RecvKey.SubF Bytes).pack :=
  ⟨⟨dhNormalized_spqrRecvKey.mpr ⟨hst.1.1, hmsg.1.1⟩,
    noOpaqueInDh_spqrRecvKey.mpr ⟨hst.1.2.1, hmsg.1.2.1⟩,
    fun i ks g => (shiftSafe_spqrRecvKey i ks g).mpr ⟨hst.1.2.2.1 i ks g, hmsg.1.2.2.1 i ks g⟩,
    noRand11_17_spqrRecvKey.mpr ⟨hst.1.2.2.2, hmsg.1.2.2.2⟩⟩,
   fun u hu => by
     rw [dhSkSubterms_spqrRecvKey, List.mem_append] at hu
     rcases hu with h | h
     · exact hst.2 u h
     · exact hmsg.2 u h⟩

theorem shiftTermReady_hmac {P : Bytes → Prop} {k m : Bytes}
    (hk : ShiftTermReady P k) (hm : ShiftTermReady P m) :
    ShiftTermReady P (hmac k m) :=
  shiftTermReady_kdf hk hm

theorem shiftTermReady_hkdfBlock1 {P : Bytes → Prop} {prk info : Bytes}
    (h1 : ShiftTermReady P prk) (h2 : ShiftTermReady P info) :
    ShiftTermReady P (hkdfBlock1 prk info) :=
  shiftTermReady_hmac h1 (shiftTermReady_concat h2 (shiftTermReady_lit _))

theorem shiftTermReady_hkdfBlock2 {P : Bytes → Prop} {prk info : Bytes}
    (h1 : ShiftTermReady P prk) (h2 : ShiftTermReady P info) :
    ShiftTermReady P (hkdfBlock2 prk info) :=
  shiftTermReady_hmac h1
    (shiftTermReady_concat (shiftTermReady_hkdfBlock1 h1 h2)
      (shiftTermReady_concat h2 (shiftTermReady_lit _)))

theorem shiftTermReady_hkdfBlock3 {P : Bytes → Prop} {prk info : Bytes}
    (h1 : ShiftTermReady P prk) (h2 : ShiftTermReady P info) :
    ShiftTermReady P (hkdfBlock3 prk info) :=
  shiftTermReady_hmac h1
    (shiftTermReady_concat (shiftTermReady_hkdfBlock2 h1 h2)
      (shiftTermReady_concat h2 (shiftTermReady_lit _)))

theorem shiftTermReady_kdfCk {P : Bytes → Prop} {ck : Bytes} (h : ShiftTermReady P ck) :
    ShiftTermReady P (kdfCk ck).1 ∧ ShiftTermReady P (kdfCk ck).2 :=
  ⟨shiftTermReady_hmac h (shiftTermReady_lit _), shiftTermReady_hmac h (shiftTermReady_lit _)⟩

theorem shiftTermReady_kdfRk {P : Bytes → Prop} {rk dhOut : Bytes}
    (h1 : ShiftTermReady P rk) (h2 : ShiftTermReady P dhOut) :
    ShiftTermReady P (kdfRk rk dhOut).1 ∧ ShiftTermReady P (kdfRk rk dhOut).2 := by
  unfold kdfRk; dsimp only
  have hprk := shiftTermReady_hmac h1 h2
  have hinfo : ShiftTermReady P (lit "WhisperRatchet") := shiftTermReady_lit _
  exact ⟨shiftTermReady_hkdfBlock1 hprk hinfo, shiftTermReady_hkdfBlock2 hprk hinfo⟩

theorem shiftTermReady_createChain_dhPk {P : Bytes → Prop} {rk a b : Bytes}
    (hrk : ShiftTermReady P rk) (ha : ShiftTermReady P a) (hb : ShiftTermReady P b)
    (hta : Transparent a) (htb : Transparent b) (hPa : P a) (hPb : P b) :
    ShiftTermReady P (createChain rk (dhPk a) b).1 ∧
    ShiftTermReady P (createChain rk (dhPk a) b).2 :=
  shiftTermReady_kdfRk hrk (shiftTermReady_agree_dhPk ha hb hta htb hPa hPb)

theorem shiftTermReady_trMsgKeys {P : Bytes → Prop} {spqrKey seed : Bytes}
    (h1 : ShiftTermReady P spqrKey) (h2 : ShiftTermReady P seed) :
    ShiftTermReady P (trMsgKeys spqrKey seed).cipherKey ∧
    ShiftTermReady P (trMsgKeys spqrKey seed).macKey ∧
    ShiftTermReady P (trMsgKeys spqrKey seed).iv := by
  unfold trMsgKeys; dsimp only
  have hprk := shiftTermReady_hmac h1 h2
  have hinfo : ShiftTermReady P (lit "WhisperMessageKeys") := shiftTermReady_lit _
  exact ⟨shiftTermReady_hkdfBlock1 hprk hinfo,
         shiftTermReady_hkdfBlock2 hprk hinfo,
         shiftTermReady_hkdfBlock3 hprk hinfo⟩

theorem shiftTermReady_computeMac {P : Bytes → Prop} {mk ik1 ik2 w : Bytes}
    (h1 : ShiftTermReady P mk) (h2 : ShiftTermReady P ik1)
    (h3 : ShiftTermReady P ik2) (h4 : ShiftTermReady P w) :
    ShiftTermReady P (computeMac mk ik1 ik2 w) :=
  shiftTermReady_trunc (shiftTermReady_hmac h1 (shiftTermReady_concat h2 (shiftTermReady_concat h3 h4)))

theorem shiftTermReady_pqxdhKdf {P : Bytes → Prop} {ikm : Bytes} (h : ShiftTermReady P ikm) :
    ShiftTermReady P (pqxdhKdf ikm).rk ∧
    ShiftTermReady P (pqxdhKdf ikm).ck ∧
    ShiftTermReady P (pqxdhKdf ikm).pqr := by
  unfold pqxdhKdf; dsimp only
  have hzs : ShiftTermReady P DY.Libsignal.TripleRatchet.zeroSalt := shiftTermReady_lit _
  have hprk := shiftTermReady_hmac hzs h
  have hinfo : ShiftTermReady P DY.Libsignal.PQXDH.pqxdhLabel := shiftTermReady_lit _
  exact ⟨shiftTermReady_hkdfBlock1 hprk hinfo,
         shiftTermReady_hkdfBlock2 hprk hinfo,
         shiftTermReady_hkdfBlock3 hprk hinfo⟩

theorem shiftTermReady_serializedIk {P : Bytes → Prop} {pk : Bytes} (h : ShiftTermReady P pk) :
    ShiftTermReady P (serializedIk pk) :=
  shiftTermReady_concat (shiftTermReady_lit _) h

private theorem shiftTermReady_bool_mem {P : Bytes → Prop} (b : Bool) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b) :
    ShiftTermReady P p := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftTermReady_lit ba

private theorem shiftTermReady_slowNat_mem {P : Bytes → Prop} :
    ∀ (n : Nat) {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      ShiftTermReady P p
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact shiftTermReady_bool_mem false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact shiftTermReady_bool_mem true hb
    · exact shiftTermReady_slowNat_mem n hp'

private theorem shiftTermReady_uint32_mem {P : Bytes → Prop} (x : UInt32) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x) :
    ShiftTermReady P p := by
  obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftTermReady_lit ba

private theorem shiftTermReady_slowString_mem {P : Bytes → Prop} (s : String) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s) :
    ShiftTermReady P p := by
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact shiftTermReady_slowNat_mem _ hnat
  · exact shiftTermReady_lit _

private theorem shiftTermReady_concatPrefixes {P : Bytes → Prop} :
    ∀ {ps : List Bytes} {tail : Bytes},
      (∀ p ∈ ps, ShiftTermReady P p) → ShiftTermReady P tail →
      ShiftTermReady P (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by rw [concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [concatPrefixes_cons]
    exact shiftTermReady_concat (hps p List.mem_cons_self)
      (shiftTermReady_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

theorem shiftTermReady_trStateProxyRoots_oneRecv {P : Bytes → Prop}
    (me : DY.Participant) (st : TRState) (c : RecvChain) (hrecv : st.recv = [c])
    (hfields : ∀ t ∈ [st.myIk, st.peerIk, st.rk, st.dhs, st.cks, st.sid, st.spqr,
        c.ratchetKey, c.chainKey], ShiftTermReady P t) :
    ∀ r ∈ trStateProxyRoots ⟨me, st⟩, ShiftTermReady P r := by
  intro r hr
  dsimp only [trStateProxyRoots, stateAnchorPair] at hr
  rw [hrecv] at hr
  simp only [List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have htail : ShiftTermReady P (recvTailTerm c) := by
    unfold recvTailTerm
    refine shiftTermReady_concatPrefixes (fun p hp => ?_) (shiftTermReady_lit .empty)
    rcases List.mem_append.mp hp with h1 | h2
    · exact shiftTermReady_uint32_mem _ h1
    · exact shiftTermReady_slowNat_mem _ h2
  rcases hr with (((((((((hb1 | hb2) | hs1) | hs2) | h5) | hu1) | hu2) | rfl) | hsn) | h4) | hrc
  · exact shiftTermReady_bool_mem true hb1
  · exact shiftTermReady_bool_mem false hb2
  · exact shiftTermReady_slowString_mem _ hs1
  · exact shiftTermReady_slowString_mem _ hs2
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact hfields _ (by simp)
  · exact shiftTermReady_uint32_mem _ hu1
  · exact shiftTermReady_uint32_mem _ hu2
  · exact hfields _ (by simp)
  · exact shiftTermReady_slowNat_mem _ hsn
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact hfields _ (by simp)
    · exact shiftTermReady_lit .empty
    · exact hfields _ (by simp)
    · exact htail
  · rcases hrc with ((rfl | rfl) | hu) | hsn'
    · exact hfields _ (by simp)
    · exact hfields _ (by simp)
    · exact shiftTermReady_uint32_mem _ hu
    · exact shiftTermReady_slowNat_mem _ hsn'

/-! ## 2. Serialization & Memo Decomposition Helpers -/

private theorem gamma'_concat_local (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (l r : Bytes) :
    gamma' interp S g (DY.Concat.concat l r) =
      node ((gamma' interp S g l).bytes ++ (gamma' interp S g r).bytes)
        (DY.Concat.concat l r)
        (DY.Concat.concat (gamma' interp S g l).shape (gamma' interp S g r).shape)
        [gamma' interp S g l, gamma' interp S g r] := by
  exact ms_pack_concat interp S g { lhs := l, rhs := r }

private theorem gamma'_lit_local (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes v) =
      node (ofByteArray v) (DY.Literal.literalToBytes v) (DY.Literal.literalToBytes v) [] := by
  exact ms_pack_lit interp S g { lit := v }

private theorem gamma'_rand_local (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {ts sz : Nat} (hsz : sz ≠ 0) :
    gamma' interp S g (randTerm ts sz) =
      node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
  have h := ms_pack_random interp S g ⟨ts, sz⟩
  change gamma' interp S g (randTerm ts sz) = _ at h
  rw [h]
  unfold DY.Libsignal.Composed.Refinement.gRandom DY.Libsignal.Composed.Refinement.concretizeRandom
  simp [hsz, randTerm]

private theorem gamma_dhPk_eq_pubBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : Bytes) :
    gamma interp S g (dhPk b) = pubBytes interp (gamma interp S g b) := by
  unfold gamma
  have h := ms_pack_dhPk interp S g { sk := b }
  change gamma' interp S g (dhPk b) = _ at h
  rw [h]; rfl

private theorem concatPrefixes_memo_all_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List Bytes) (tail : Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (assumedInjective x.1 = false ∧
          List.IsSuffix (gamma interp S g tail) x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (assumedInjective x.1 = false ∧ ∃ p ∈ ps, x.2.2 = gamma interp S g p)
  | [], tail, _, x, hx => by rw [concatPrefixes_nil] at hx; exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [concatPrefixes_cons, gamma'_concat_local] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos⟩ := hps p List.mem_cons_self
    have hps_tail : ∀ q ∈ ps, ∃ v : ByteArray, q = DY.Literal.literalToBytes v ∧ 0 < v.size :=
      fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hconcat_len_suf : ∀ (qs : List Bytes),
        List.IsSuffix (gamma interp S g tail)
          (gamma interp S g (_root_.Comparse.concatPrefixes qs tail)) := by
      intro qs
      induction qs with
      | nil => rw [concatPrefixes_nil]
      | cons q qs' ihq =>
        rw [concatPrefixes_cons]; unfold gamma; rw [gamma'_concat_local]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨assumedInjectiveKg_concat _ _,
        (hconcat_len_suf ps).trans (List.suffix_append _ _), ?_⟩)
      have hp_len : 0 < (gamma' interp S g p).bytes.length := by
        rw [hp_eq, gamma'_lit_local]
        simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hv_pos
      have hsuf_le := (hconcat_len_suf ps).length_le
      rw [List.length_append]
      change (gamma interp S g tail).length <
        (gamma' interp S g p).bytes.length +
          (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
      omega
    · rw [hp_eq, gamma'_lit_local] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp; subst hxp
      refine Or.inr (Or.inr ⟨assumedInjectiveKg_lit { lit := v }, p, List.mem_cons_self, ?_⟩)
      rw [hp_eq]; unfold gamma; rw [gamma'_lit_local]; rfl
    · rcases concatPrefixes_memo_all_local interp S g ps tail hps_tail x hxt with
          h1 | h2 | ⟨ha, q, hq, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨ha, q, List.mem_cons_of_mem _ hq, hb⟩)

private theorem bool_lit_len1_local (b : Bool) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b) :
    (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
    (∀ interp S g, (gamma interp S g p).length = 1) := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  refine ⟨⟨ba, rfl, by omega⟩, fun interp S g => ?_⟩
  unfold gamma; rw [gamma'_lit_local]
  simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hsz

private theorem slowNat_lit_pos_local :
    ∀ (n : Nat) {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      (∀ interp S g, (gamma interp S g p).length = 1)
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact bool_lit_len1_local false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact bool_lit_len1_local true hb
    · exact slowNat_lit_pos_local n hp'

private theorem serialize_pqxdh_memo_all_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : Bytes × Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' interp S g ls.state.sk).memo ∨
    (assumedInjective x.1 = false ∧
      List.IsSuffix (gamma interp S g ls.state.sk) x.2.2 ∧
      (gamma interp S g ls.state.sk).length < x.2.2.length) ∨
    (assumedInjective x.1 = false ∧
      (x.2.2.length = 1 ∨ x.2.2 ∈ shiftPqxdhSerNameBytes)) := by
  rw [serialize_local_pqxdh_eq_bridge] at hx
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      ((gamma interp S g p).length = 1 ∨ gamma interp S g p ∈ shiftPqxdhSerNameBytes) := by
    intro p hp
    rw [slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hnat | rfl) | (hb1 | hb2)
    · obtain ⟨hl, hval⟩ := slowNat_lit_pos_local _ hnat; exact ⟨hl, Or.inl (hval interp S g)⟩
    · refine ⟨⟨ls.participant.toUTF8, rfl, ?_⟩, Or.inr ?_⟩
      · rcases hpart with h | h <;> rw [h]
        · have := alice_utf8_sizes.2; omega
        · have := bob_utf8_sizes.2; omega
      · unfold gamma; rw [gamma'_lit_local]
        rcases hpart with h | h <;>
          simp [h, node, ← pqxdhSerNameBytes_eq_shift,
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes]
    · obtain ⟨hl, hval⟩ := bool_lit_len1_local _ hb1; exact ⟨hl, Or.inl (hval interp S g)⟩
    · obtain ⟨hl, hval⟩ := bool_lit_len1_local _ hb2; exact ⟨hl, Or.inl (hval interp S g)⟩
  rcases concatPrefixes_memo_all_local interp S g _ ls.state.sk (fun p hp => (hps p hp).1) x hx with
      h1 | h2 | ⟨ha, p, hp, hxb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨ha, hxb ▸ (hps p hp).2⟩)

private theorem memo_concatPrefixes_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List Bytes) (tail : Bytes) (y : Bytes × Bytes × HwBytes),
      ((∃ p ∈ ps, y ∈ (gamma' interp S g p).memo) ∨ y ∈ (gamma' interp S g tail).memo) →
      y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo
  | [], tail, y, h => by
    rw [concatPrefixes_nil]
    rcases h with ⟨_, hmem, _⟩ | hy
    · cases hmem
    · exact hy
  | p :: ps, tail, y, h => by
    rw [concatPrefixes_cons, gamma'_concat_local]
    simp only [node, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    right
    rcases h with ⟨q, hq, hy⟩ | hy
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hy
      · exact Or.inr (memo_concatPrefixes_sub_local interp S g ps tail y (Or.inl ⟨q, hq', hy⟩))
    · exact Or.inr (memo_concatPrefixes_sub_local interp S g ps tail y (Or.inr hy))

private theorem memo_recvList_empty_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) (y : Bytes × Bytes × HwBytes),
      y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : Bytes)).memo →
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hy => by rw [recvList_serialize_nil]; exact hy
  | c :: cs, y, hy => by
    rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub_local interp S g _ _ y
      (Or.inr (memo_recvList_empty_sub_local interp S g cs y hy))

private theorem memo_recvList_mem_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {c : RecvChain}, c ∈ cs →
      ∀ {r : Bytes},
        r ∈ [c.ratchetKey, c.chainKey] ++
            (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
            (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx →
        ∀ y ∈ (gamma' interp S g r).memo,
        y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
          (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hc, _, _, _, _ => by cases hc
  | d :: cs, c, hc, r, hr, y, hy => by
    rw [recvList_serialize_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine memo_concatPrefixes_sub_local interp S g _ _ y (Or.inl ⟨r, ?_, hy⟩)
      rw [recvChain_serialize_eq, slowBytes_serialize_eq, slowBytes_serialize_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    · exact memo_concatPrefixes_sub_local interp S g _ _ y
        (Or.inr (memo_recvList_mem_sub_local interp S g cs hc' hr y hy))

private theorem memo_recvList_getLast_tail_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {cLast : RecvChain}, cs.getLast? = some cLast →
      ∀ y ∈ (gamma' interp S g (recvTailTerm cLast)).memo,
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, h, _, _ => by cases h
  | [c], cLast, h, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    rw [recvList_serialize_cons, recvList_serialize_nil, recvChain_serialize_eq]
    have hsplit : _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.ratchetKey ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.chainKey ++
            ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
              (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx)))
        (DY.Literal.literalToBytes .empty) =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.ratchetKey ++
         (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.chainKey)
        (recvTailTerm c) := by
      rw [← List.append_assoc, ← concatPrefixes_append_eq]; rfl
    rw [hsplit]
    exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inr hy)
  | c :: d :: ds, cLast, h, y, hy => by
    rw [List.getLast?_cons_cons] at h
    rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub_local interp S g _ _ y
      (Or.inr (memo_recvList_getLast_tail_sub_local interp S g (d :: ds) h y hy))

private theorem trStateProxyRoots_memo_sub_serialize_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState) {r : Bytes}
    (hr : r ∈ trStateProxyRoots ls) {y : Bytes × Bytes × HwBytes}
    (hy : y ∈ (gamma' interp S g r).memo) :
    y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo ∨
      (assumedInjective y.1 = false ∧ y.2.2.length = 1) := by
  have hbool : ∀ (b : Bool),
      r ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b →
      assumedInjective y.1 = false ∧ y.2.2.length = 1 := by
    intro b hb
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hb; subst hb
    rw [gamma'_lit_local] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    refine ⟨ai_lit_eq ba, ?_⟩
    simp only [ofByteArray, List.length_map, Array.length_toList]; exact hsz
  have hser := serialize_local_tr_eq_bridge ls
  have hsub_head : ∀ {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize ls.participant ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize ls.state.peer ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.myIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.peerIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.rk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.dhs ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.cks ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize ls.state.ns ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize ls.state.pn ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.sid ++
          ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize ls.state.initiator ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize ls.state.rIdx ++
          (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.spqr))))))))))) →
      y ∈ (gamma' interp S g p).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := by
    intro p hp hyp; rw [hser]; exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inl ⟨p, hp, hyp⟩)
  have hsub_tail : y ∈ (gamma' interp S g
      ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv)).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := by
    intro hyp; rw [hser]; exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inr hyp)
  have hsb : ∀ b : Bytes, b ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize b := by
    intro b; rw [slowBytes_serialize_eq]; simp
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) |
      (rfl | rfl | rfl | rfl | rfl)) | hns) | hpn) | rfl) | hridx) |
      (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact Or.inr (hbool true hbt)
  · exact Or.inr (hbool false hbf)
  · exact Or.inl (hsub_head (by simp [hp1]) hy)
  · exact Or.inl (hsub_head (by simp [hp2]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hns]) hy)
  · exact Or.inl (hsub_head (by simp [hpn]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_head (by simp [hridx]) hy)
  · exact Or.inl (hsub_head (by simp [hsb]) hy)
  · exact Or.inl (hsub_tail (memo_recvList_empty_sub_local interp S g ls.state.recv y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_head (by simp [hsb]) hy)
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_mem_sub_local interp S g ls.state.recv
        (List.mem_of_getLast? hlast) (by simp) y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_tail (memo_recvList_empty_sub_local interp S g ls.state.recv y hy))
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_getLast_tail_sub_local interp S g ls.state.recv hlast y hy))
  · exact Or.inl (hsub_tail (memo_recvList_mem_sub_local interp S g ls.state.recv hc (by simp; tauto) y hy))

private theorem filter_vis_flatMap_shift_local (L₀ Δ : Nat)
    (k : DY.Libsignal.Composed.Refinement.VisEventKind) (vis0 : List VisEntry) :
    ((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == k)).flatMap (·.terms) =
      ((vis0.filter (·.kind == k)).flatMap (·.terms)).map (shiftTerm L₀ Δ) := by
  induction vis0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, shiftVisEntry]
    by_cases hv : (v.kind == k) = true <;> simp [hv, ih]

/-! ## 3. `NoDhFlip`-Free `MemoCollisionOnKeygen`, `BobStart`, and `RecvCollision` Lifts -/

/-- `NoDhFlip`-free `MemoCollisionOnKeygen` refutation via `ShiftLiftGamma.gamma'_memo_shiftTerm`
(3-way M1/M2/M3 decomposition). Every M3 flipped `dhPk (shiftTerm b)` (`P b`) is handled directly
via `hM3_eq_shape`, `hM3_ne_extra`, `hM3_no_bad`, and `hM3_inj`. -/
theorem not_memoCollisionOnKeygen_of_shift_ready
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 : List Bytes} {P : Bytes → Prop}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hOkNew : ∀ t ∈ newTerms0, ShiftTermReady P t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermReady P t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermReady P r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, ShiftTermReady P t)
    (hM3_eq_shape : ∀ b, P b →
      ∀ y ∈ ((prefixTerms (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
              tr0 vis0).flatMap (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)) ++
            (newTerms0.flatMap (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)),
        y.2.2 = gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (dhPk b) →
        y.2.1 = dhPk b)
    (hM3_ne_extra : ∀ b, P b → ∀ e ∈ shiftExtraLeavesKg ks w.withOpk,
      e.2.2 ≠ gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b))
    (hM3_no_bad : ∀ b, P b →
      let bs := gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg ks w.withOpk, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
        ¬ List.IsSuffix
          (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
           gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb))
    (hM3_inj : ∀ b₁ b₂, P b₁ → P b₂ →
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₁) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₂) →
      b₁ = b₂)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 [])
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk)) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) [] := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  let S0 := bridgeSem interp ks
  let SN := realOpaqueSem interp
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0
  let extraLeaves := shiftExtraLeavesKg ks w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hNeR : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
  have hr0_rnd := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 hNeR
  have h11 : g0.σ 11 64 = fillFresh 11 64 := by
    have := hgs0.1 (11, 64) (by rw [hr0_rnd]; simp [r0, compRecordsReal])
    simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using this
  have h16 : g0.σ 16 64 = fillFresh 16 64 := by
    have := hgs0.1 (16, 64) (by rw [hr0_rnd]; simp [r0, compRecordsReal])
    simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using this
  have h17 : g0.σ 17 64 = fillFresh 17 64 := by
    have := hgs0.1 (17, 64) (by rw [hr0_rnd]; simp [r0, compRecordsReal])
    simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using this
  have h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves := by
    dsimp only [extraLeaves, shiftExtraLeavesKg]
    cases w.withOpk <;> simp
  have hmemo_patch : ∀ u, (gamma' interp S0 g0 u).memo = (gamma' interp' S0 g0 u).memo := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.memo
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  have hgamma_patch : ∀ u, gamma interp S0 g0 u = gamma interp' S0 g0 u := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  have hpub_eq : ∀ b, pubBytes interp (gamma interp S0 g0 b) = gamma interp' S0 g0 (dhPk b) := fun b => by
    rw [gamma_dhPk_eq_pubBytes, ← hgamma_patch b, patchInterpForKeygen_pubBytes]
  have hshift_memo : ∀ t0, ShiftTermReady P t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ t0)).memo,
        (∃ y ∈ (gamma' interp' S0 g0 t0).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2)) ∨
        (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ z = (randTerm ts sz, randTerm ts sz, bs)) ∨
        (∃ b, P b ∧ z = (shiftTerm L₀ Δ (dhPk b), shiftTerm L₀ Δ (dhPk b),
          gamma interp' S0 g0 (dhPk b))) := by
    intro t0 hrdy z hz
    rcases gamma'_memo_shiftTerm hc.1 hL0 h11 h16 h17 hrdy.1.1 hrdy.1.2.1
        (strictShiftSafe_to_shiftSafe hrdy.1.2.2.1 interp ks g0) hrdy.1.2.2.2 z hz with
      ⟨y, hy, hzy, _, _⟩ | hz16 | ⟨b, hb_sub, hzb, _, _, _⟩
    · exact Or.inl ⟨y, hmemo_patch t0 ▸ hy, hzy⟩
    · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩)
    · refine Or.inr (Or.inr ⟨b, hrdy.2 b hb_sub, ?_⟩)
      rw [hzb, hpub_eq b]
      change (dhPk (shiftTerm L₀ Δ b), dhPk (shiftTerm L₀ Δ b), _) =
        (mapRandIdx (shiftIdx L₀ Δ) (dhPk b), mapRandIdx (shiftIdx L₀ Δ) (dhPk b), _)
      rw [mapRandIdx_dhPk]; rfl
  have hshift_gamma : ∀ t0, ShiftBaseOk t0 →
      gamma interp SN gN (shiftTerm L₀ Δ t0) = gamma interp' S0 g0 t0 := by
    intro t0 hok
    rw [← hgamma_patch t0]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hok.1
      (strictShiftSafe_to_shiftSafe hok.2.2.1 interp ks g0)
  have hsendsN : (((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == .send)).flatMap (·.terms)) =
      ((vis0.filter (·.kind == .send)).flatMap (·.terms)).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift_local L₀ Δ .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry L₀ Δ)) =
      (plaintextTerms vis0).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift_local L₀ Δ .pt vis0
  have hstsN : storedStatesN ks trN = (storedStates r0 tr0).map (shiftLocalTR L₀ Δ) :=
    shiftTraceRel_storedStates ks r0 hA hB hNeR hnA hnB hr
  obtain ⟨hExNeAll, hExAnc, hExPair, hExLit, hNewInjEx⟩ := hExDisj
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hptsN, List.append_nil] at hpt₁ hpt₂
  -- Classify `x₁ ∈ newN`
  have hx₁_cls :
      (∃ y₁ ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
        x₁ = (shiftTerm L₀ Δ y₁.1, shiftTerm L₀ Δ y₁.2.1, y₁.2.2)) ∨
      (∃ ts₁ sz₁ bs₁, (ts₁, sz₁, bs₁) ∈ extraLeaves ∧ x₁ = (randTerm ts₁ sz₁, randTerm ts₁ sz₁, bs₁)) ∨
      (∃ b₁, P b₁ ∧ x₁ = (shiftTerm L₀ Δ (dhPk b₁), shiftTerm L₀ Δ (dhPk b₁),
        gamma interp' S0 g0 (dhPk b₁))) := by
    obtain ⟨t₁N, ht₁N, hmx₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁N
    rcases hshift_memo t₁ (hOkNew t₁ ht₁) x₁ hmx₁ with ⟨y₁, hy₁, heq₁⟩ | hex₁ | hm3₁
    · exact Or.inl ⟨y₁, List.mem_flatMap.mpr ⟨t₁, ht₁, hy₁⟩, heq₁⟩
    · exact Or.inr (Or.inl hex₁)
    · exact Or.inr (Or.inr hm3₁)
  -- Classify `x₂ ∈ prefixN ++ newN`
  have hx₂_cls :
      (∃ y₂ ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 g0 t).memo)) ++
              (newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo)),
        x₂ = (shiftTerm L₀ Δ y₂.1, shiftTerm L₀ Δ y₂.2.1, y₂.2.2)) ∨
      (∃ ts₂ sz₂ bs₂, (ts₂, sz₂, bs₂) ∈ extraLeaves ∧ x₂ = (randTerm ts₂ sz₂, randTerm ts₂ sz₂, bs₂)) ∨
      (assumedInjective x₂.1 = false ∧
        ((∃ e ∈ extraLeaves, List.IsSuffix e.2.2 x₂.2.2 ∧ e.2.2.length < x₂.2.2.length) ∨
         (∃ ls ∈ storedStates r0 tr0,
            List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
              gamma interp' S0 g0 (stateAnchorPair ls).2) x₂.2.2) ∨
         (x₂.2.2.length = 1 ∨ x₂.2.2 ∈ shiftPqxdhSerNameBytes))) ∨
      (∃ b₂, P b₂ ∧ x₂ = (shiftTerm L₀ Δ (dhPk b₂), shiftTerm L₀ Δ (dhPk b₂),
        gamma interp' S0 g0 (dhPk b₂))) := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂N
      rw [hsendsN, hstsN, hptsN] at ht₂N
      simp only [List.mem_append, List.mem_map] at ht₂N
      rcases ht₂N with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
      · rcases hshift_memo t₂ (hOkSends t₂ hsend) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂ | hm3₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, principalTerms, hsend]
        · exact Or.inr (Or.inl hex₂)
        · exact Or.inr (Or.inr (Or.inr hm3₂))
      · rcases serialize_localTR_memo interp SN gN (shiftLocalTR L₀ Δ ls) hmx₂ with
            ⟨rN, hrN, hmrN⟩ | ⟨hinj₂, hsuf₂⟩
        · rw [trStateProxyRoots_shiftLocalTR] at hrN
          obtain ⟨r0p, hr0p, rfl⟩ := List.mem_map.mp hrN
          rcases hshift_memo r0p (hOkSts ls hls r0p hr0p) x₂ hmrN with ⟨y₂, hy₂, heq₂⟩ | hex₂ | hm3₂
          · rcases trStateProxyRoots_memo_sub_serialize_local interp' S0 g0 ls hr0p hy₂ with hsub | ⟨hai, hlen1⟩
            · refine Or.inl ⟨y₂, List.mem_append_left _
                (List.mem_flatMap.mpr ⟨DY.Comparse.serialize ls, ?_, hsub⟩), heq₂⟩
              simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩))
            · refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inr (Or.inr (Or.inl ?_))⟩))
              · rw [heq₂]; change assumedInjectiveKg (shiftTerm L₀ Δ y₂.1) = false
                rw [assumedInjectiveKg_shiftTerm]; exact hai
              · rw [heq₂]; exact hlen1
          · exact Or.inr (Or.inl hex₂)
          · exact Or.inr (Or.inr (Or.inr hm3₂))
        · rw [stateAnchorPair_shiftLocalTR] at hsuf₂
          have ha1_mem : (stateAnchorPair ls).1 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          have ha2_mem : (stateAnchorPair ls).2 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          rw [hshift_gamma _ (hOkSts ls hls _ ha1_mem).1,
              hshift_gamma _ (hOkSts ls hls _ ha2_mem).1] at hsuf₂
          exact Or.inr (Or.inr (Or.inl ⟨hinj₂, Or.inr (Or.inl ⟨ls, hls, hsuf₂⟩)⟩))
      · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
            ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
        · rcases gamma'_memo_shiftTerm_noFlip hc.1 hL0 h11 h16 h17 hok_t0.1 hok_t0.2.1 hok_t0.2.2.1
              (strictShiftSafe_to_shiftSafe hok_t0.2.2.2.1 interp ks g0) hok_t0.2.2.2.2 x₂ hmx₂ with
              ⟨y₂, hy₂, heq₂, _, _⟩ | hz16
          · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t0, ?_, hmemo_patch t0 ▸ hy₂⟩), heq₂⟩
            simp [prefixTerms, principalTerms, ht0_sec]
          · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩)
        · rcases serialize_pqxdh_memo_all_local interp SN gN ls hpart hmx₂ with
              hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
          · rw [hsk_eq, gamma'_rand_local interp SN gN hsz] at hmxsk
            simp only [node, List.flatMap_nil, List.mem_singleton] at hmxsk
            exact Or.inr (Or.inl ⟨ts, sz, gN.σ ts sz, hmem_ex, hmxsk⟩)
          · have hγsk : gamma interp SN gN ls.state.sk = gN.σ ts sz := by
              rw [hsk_eq]; unfold gamma; rw [gamma'_rand_local interp SN gN hsz]; rfl
            rw [hγsk] at hsuf hlt
            exact Or.inr (Or.inr (Or.inl ⟨hinj₂, Or.inl ⟨(ts, sz, gN.σ ts sz), hmem_ex, hsuf, hlt⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hinj₂, Or.inr (Or.inr hlit)⟩))
      · rcases hshift_memo t₂ (hOkPts t₂ hpt) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂ | hm3₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, hpt]
        · exact Or.inr (Or.inl hex₂)
        · exact Or.inr (Or.inr (Or.inr hm3₂))
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂N
      rcases hshift_memo t₂ (hOkNew t₂ ht₂) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂ | hm3₂
      · exact Or.inl ⟨y₂, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₂, ht₂, hy₂⟩), heq₂⟩
      · exact Or.inr (Or.inl hex₂)
      · exact Or.inr (Or.inr (Or.inr hm3₂))
  -- Combine all 3 × 4 = 12 cases:
  rcases hx₁_cls with ⟨y₁, hy₁, rfl⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩ | ⟨b₁, hPb₁, rfl⟩
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hinj₂, hbad₂⟩ | ⟨b₂, hPb₂, rfl⟩
    · -- (M1, M1)
      refine hNoMemo0 ⟨y₁, hy₁, y₂, hy₂, ?_, ?_, ?_, ?_, hbytes⟩
      · intro heq; exact hne_sh (congrArg (shiftTerm L₀ Δ) heq)
      · rcases hinj with h1 | h2
        · left; rwa [assumedInjectiveKg_shiftTerm] at h1
        · right; rwa [assumedInjectiveKg_shiftTerm] at h2
      · intro hp1
        rw [List.append_nil] at hp1
        obtain ⟨hnot2, hinj2, hnk2⟩ := hpt₁ (List.mem_map_of_mem hp1)
        refine ⟨fun hp2 => hnot2 (List.mem_map_of_mem (by simpa using hp2)), ?_,
          fun hk2 => hnk2 (shiftTerm_attackerKnows hr hk2)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj2
      · intro hp2
        rw [List.append_nil] at hp2
        obtain ⟨hnot1, hinj1, hnk1⟩ := hpt₂ (List.mem_map_of_mem hp2)
        refine ⟨fun hp1 => hnot1 (List.mem_map_of_mem (by simpa using hp1)), ?_,
          fun hk1 => hnk1 (shiftTerm_attackerKnows hr hk1)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj1
    · -- (M1, ExtraLeaf)
      exact hExNeAll (ts₂, sz₂, bs₂) he₂ y₁ (List.mem_append_right _ hy₁) hbytes.symm
    · -- (M1, NonAI_Bad)
      have hinj₁ : assumedInjective y₁.1 = true := by
        rcases hinj with h1 | h2
        · rwa [assumedInjectiveKg_shiftTerm] at h1
        · change assumedInjective x₂.1 = true at h2; rw [hinj₂] at h2; cases h2
      obtain ⟨hno_suf, hno_anc, hne1, hne_name⟩ := hNewInjEx y₁ hy₁ hinj₁
      rcases hbad₂ with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · exact hno_suf e he (hbytes ▸ hsuf)
      · exact hno_anc ls hls (hbytes ▸ hsuf)
      · exact hne1 (by rw [hbytes]; exact hlen1)
      · exact hne_name x₂.2.2 hname hbytes
    · -- (M1, M3)
      have hsh_eq := hM3_eq_shape b₂ hPb₂ y₁ (List.mem_append_right _ hy₁) hbytes
      exact hne_sh (congrArg (shiftTerm L₀ Δ) hsh_eq)
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, hbad₂⟩ | ⟨b₂, hPb₂, rfl⟩
    · -- (ExtraLeaf, M1)
      exact hExNeAll (ts₁, sz₁, bs₁) he₁ y₂ hy₂ hbytes
    · -- (ExtraLeaf, ExtraLeaf)
      obtain ⟨rfl, rfl, _⟩ := hExPair (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · -- (ExtraLeaf, NonAI_Bad)
      rcases hbad₂ with ⟨e, he, hsuf, hlt⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · rw [← hbytes] at hsuf hlt
        obtain ⟨_, _, heq_bs⟩ := hExPair (ts₁, sz₁, bs₁) he₁ e he hsuf
        rw [heq_bs] at hlt; omega
      · exact hExAnc (ts₁, sz₁, bs₁) he₁ ls hls (hbytes ▸ hsuf)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).1 (by rw [hbytes]; exact hlen1)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes
    · -- (ExtraLeaf, M3)
      exact hM3_ne_extra b₂ hPb₂ (ts₁, sz₁, bs₁) he₁ hbytes
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, hbad₂⟩ | ⟨b₂, hPb₂, rfl⟩
    · -- (M3, M1)
      have hsh_eq := hM3_eq_shape b₁ hPb₁ y₂ hy₂ hbytes.symm
      exact hne_sh (congrArg (shiftTerm L₀ Δ) hsh_eq.symm)
    · -- (M3, ExtraLeaf)
      exact hM3_ne_extra b₁ hPb₁ (ts₂, sz₂, bs₂) he₂ hbytes.symm
    · -- (M3, NonAI_Bad)
      dsimp only at hbytes
      obtain ⟨hno_suf, hno_anc, hne1, hne_name⟩ := hM3_no_bad b₁ hPb₁
      rcases hbad₂ with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · exact hno_suf e he (hbytes ▸ hsuf)
      · exact hno_anc ls hls (hbytes ▸ hsuf)
      · exact hne1 (by rw [hbytes]; exact hlen1)
      · exact hne_name x₂.2.2 hname hbytes
    · -- (M3, M3)
      have hb_eq := hM3_inj b₁ b₂ hPb₁ hPb₂ hbytes
      subst hb_eq
      exact hne_sh rfl

/-- `NoDhFlip`-free `BobSessionStartCollidesOrImplicitRejectsOnKeygen` lift. -/
theorem not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List Bytes} {pKg p0 : PreKeyFields}
    {x0 : PreKeyRep} {msg0 : TRSignalMsg} {P : Bytes → Prop}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : (pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
      (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))
    (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hct_dh : DhNormalized x0.ct) (hct_s : StrictShiftSafe x0.ct)
    (hmsg_dh : DhNormalized x0.msg) (hmsg_s : StrictShiftSafe x0.msg)
    (hp0 : parseTrSignalMsg x0.msg = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hctxs_ok : ∀ ctx ∈ bobTrials
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      tr0 p0 x0 msg0, TrialCtxOk ctx)
    (hOkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermReady P u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermReady P u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermReady P r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermReady P u)
    (hM3_eq_shape : ∀ b, P b →
      ∀ y ∈ ((prefixTerms (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
              tr0 vis0).flatMap (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)) ++
            (([x0.ek, x0.ct, x0.msg] ++
              (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
                tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)).flatMap
              (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)),
        y.2.2 = gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (dhPk b) →
        y.2.1 = dhPk b)
    (hM3_ne_extra : ∀ b, P b → ∀ e ∈ shiftExtraLeavesKg ks w.withOpk,
      e.2.2 ≠ gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b))
    (hM3_no_bad : ∀ b, P b →
      let bs := gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg ks w.withOpk, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
        ¬ List.IsSuffix
          (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
           gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb))
    (hM3_inj : ∀ b₁ b₂, P b₁ → P b₂ →
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₁) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₂) →
      b₁ = b₂)
    (hNoBob0 : ¬ BobSessionStartCollidesOrImplicitRejectsOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 p0 x0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hm_dh := dhNormalized_parseTrSignalMsg hmsg_dh hp0
  have hm_s := strictShiftSafe_parseTrSignalMsg hp0 hmsg_s
  have hbt := bobTrialsKeygen_eq_map_shift
    (interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
    (msg0 := msg0) hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
    hr hkpk hopk hbk hinner hct_dh
  have hnew_eq :
      [(shiftPreKeyRep L₀ Δ x0).ek, (shiftPreKeyRep L₀ Δ x0).ct, (shiftPreKeyRep L₀ Δ x0).msg] ++
        (bobTrialsKeygen ks trN pKg (shiftPreKeyRep L₀ Δ x0) (shiftTRSignalMsg L₀ Δ msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0)) =
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)).map (shiftTerm L₀ Δ) := by
    rw [hbt, List.map_append, List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro ctx0 hctx0
    exact trialTermsKg_eq_map_shift L₀ Δ (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hm_dh.2.2.2.1
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen
  dsimp only [shiftPreKeyRep]
  rw [hpN]
  unfold BobSessionStartCollidesOrImplicitRejectsOn at hNoBob0
  rw [hp0] at hNoBob0
  rintro (hKyberKg | hMemoKg | hMacKg)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hgs0 hkpk hct_eq hct_dh hct_s
      (fun h => hNoBob0 (Or.inl h)) hKyberKg
  · change MemoCollisionOnKeygen interp ks (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (fun u => u.AttackerKnows trN) trN (vis0.map (shiftVisEntry L₀ Δ))
        ([(shiftPreKeyRep L₀ Δ x0).ek, (shiftPreKeyRep L₀ Δ x0).ct, (shiftPreKeyRep L₀ Δ x0).msg] ++
          (bobTrialsKeygen ks trN pKg (shiftPreKeyRep L₀ Δ x0) (shiftTRSignalMsg L₀ Δ msg0)).flatMap
            (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0))) [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    exact not_memoCollisionOnKeygen_of_shift_ready hc hcompat hgs0 hpref0 hprefN hr hNoPost
      hOkNew hOkSends hOkSts hOkPts hM3_eq_shape hM3_ne_extra hM3_no_bad hM3_inj
      (fun h => hNoBob0 (Or.inr (Or.inl h))) hExDisj hMemoKg
  · rw [show bobTrialsKeygen ks trN pKg ⟨shiftTerm L₀ Δ x0.ek, shiftTerm L₀ Δ x0.ct, shiftTerm L₀ Δ x0.msg⟩ _ = _ from hbt] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hm_dh.1 hm_s.1 hm_dh.2.1 hm_s.2.1
      hsalts_ok hctxs_ok (fun h => hNoBob0 (Or.inr (Or.inr h))) hMacKg

/-- `NoDhFlip`-free `RecvCollisionOnKeygen` lift. -/
theorem not_recvCollisionOnKeygen_of_shift_ready
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 : List Bytes} {t0 : Bytes} {msg0 : TRSignalMsg}
    {P : Bytes → Prop}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (ht0_dh : DhNormalized t0) (ht0_s : StrictShiftSafe t0)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hctxs_ok : ∀ ctx ∈ whisperTrials
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 msg0, TrialCtxOk ctx)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermReady P u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermReady P u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermReady P r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermReady P u)
    (hM3_eq_shape : ∀ b, P b →
      ∀ y ∈ ((prefixTerms (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
              tr0 vis0).flatMap (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)) ++
            ((t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
              (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
              (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0)).flatMap
              (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
                (bridgeSem interp ks) g0 t).memo)),
        y.2.2 = gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (dhPk b) →
        y.2.1 = dhPk b)
    (hM3_ne_extra : ∀ b, P b → ∀ e ∈ shiftExtraLeavesKg ks w.withOpk,
      e.2.2 ≠ gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b))
    (hM3_no_bad : ∀ b, P b →
      let bs := gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b)
      (∀ e ∈ shiftExtraLeavesKg ks w.withOpk, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
        ¬ List.IsSuffix
          (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
           gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
            (bridgeSem interp ks) g0 (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb))
    (hM3_inj : ∀ b₁ b₂, P b₁ → P b₂ →
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₁) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (dhPk b₂) →
      b₁ = b₂)
    (hNoRecv0 : ¬ RecvCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 t0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk)) :
    ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hmsg_dh := dhNormalized_parseTrSignalMsg ht0_dh hp0
  have hmsg_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_s
  have htr := whisperTrialsKeygen_eq_map_shift hc hcompat hgs0 hr hts hmsg_dh.2.2.1 hmsg_s.2.2.1
  have hnew_eq :
      shiftTerm L₀ Δ t0 ::
        (whisperTrialsKeygen interp ks (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) trN
          (shiftTRSignalMsg L₀ Δ msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0)) =
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0)).map (shiftTerm L₀ Δ) := by
    rw [htr, List.flatMap_map, List.map_cons, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro ctx0 hctx0
    exact trialTermsKg_eq_map_shift L₀ Δ (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hmsg_dh.2.2.2.1
  unfold RecvCollisionOnKeygen
  rw [hpN]
  unfold RecvCollisionOn at hNoRecv0
  rw [hp0] at hNoRecv0
  rintro (hMemoKg | hMacKg)
  · rw [hnew_eq] at hMemoKg
    exact not_memoCollisionOnKeygen_of_shift_ready hc hcompat hgs0 hpref0 hprefN hr hNoPost
      hOkNew hOkSends hOkSts hOkPts hM3_eq_shape hM3_ne_extra hM3_no_bad hM3_inj
      (fun h => hNoRecv0 (Or.inl h)) hExDisj hMemoKg
  · rw [htr] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hmsg_dh.1 hmsg_s.1 hmsg_dh.2.1
      hmsg_s.2.1 hsalts_ok hctxs_ok (fun h => hNoRecv0 (Or.inr h)) hMacKg

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesShiftReady
