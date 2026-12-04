/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive Collision, Scoped `KyberMismatch`, and `MacTagForgery` Refutation Combinators

Provides reusable real-primitive `(S)` disproof combinators across 3-call PreKey witnesses and
multi-call Triple Ratchet + SPQR session witnesses:
1. `cliCompShapeRealSpqr`: `RefinementShape` carrying `RealSpqrSemantics S` (`RealSpqrMatch S`) in
   `ghostOk`.
2. `KyberMismatchOn` refutation lemmas (`not_kyberMismatchOn_of_kemEncap_bounded`,
   `not_kyberMismatchOn_of_view_none`, `not_kyberMismatchOn_compKyberRow0`) for trace-scoped Kyber
   correctness inside `BobSessionStartCollidesOrImplicitRejectsOn`.
3. `MacTagForgeryOrCollision` refutation lemmas (`not_macTagForgeryOrCollision_nil`,
   `not_macTagForgeryOrCollision_of_ne`, `computeTrMacFast`, `gamma_computeMac_trMsgKeys_real`).
4. Generalized real-primitive `MemoInjGt` lemmas (`< 32`-byte, `< 16`-byte, and `< 8`-byte `.send`
   plaintext collision refutation across X25519, Kyber, AES-256-CBC, `trunc8`, `trWireMsg`, and
   all 7 `DY.Spqr.*` constructors).
5. Symbolic-timestamp-safe `CandEntry` / `TermTmpl` computable evaluator (`evalTmpl`) and trie-backed
   `noTmplCollisionHsBool` / `noCandCollisionHsBool` checkers refuting `MemoCollisionOn` in `< 1s`
   via `decide +kernel`, handling `agree (dhPk b) a` order-insensitively and `Comparse.serialize`
   local states via `SessionDag.serialize_localTR_memo`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.NoCollision

open DY (ExecTrace)
open DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol)
open DY.Libsignal.TripleRatchet
  (MessageKeys RecvChain TRSignalMsg TRState computeMac createChain hkdfBlock1 hkdfBlock2
   hkdfBlock3 hmac kdfCk kdfRk lit litByte trMsgKeys zeroSalt)
open DY.Libsignal.PQXDH (HandshakeKeys agree pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost MemoCollisionOn MacTagForgeryOrCollision OpaqueSymbolSemantics PreKeyFields
   PreKeyRep ProtocolSetup TrialCtx TruncatedMacSeedCollision UnknownSeedMacGuess VisEntry
   assumedInjective concretizeAll concretizeSym gamma gamma' kyberDecapsBytes kyberEncapsBytes
   kyberKey litOf node ofByteArray opaqueNode plaintextTerms prefixTerms principalTerms randTerm
   spqrKeyBytes spqrKeyNode storedSecrets storedStates trWireBytes variantBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection (RefinementShape cliCompShape)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt (MemoInjGt bytes_rec_gAll)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (compKyberRow0_encaps_decaps defaultKyberFuel kyber1024DecapsBounded kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_kemRejKey gamma'_litOf
   gamma'_literalToBytes gamma'_randTerm_nz gamma'_randTerm_zero gamma'_sign gamma'_symEnc_real
   gamma'_trWireMsg gamma'_trunc8 gamma'_variant_pack gamma'_vk gamma_agree_dhPk_real gamma_concat
   gamma_dhPk_real gamma_hmac_real gamma_litOf_eq gamma_randTerm_nz gamma_symEnc_real gamma_trunc8
   hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast interp_kyberEncaps_real_of_bounded
   kyberDecapsBytes_real_of_bounded kyberEncapsBytes_real_of_bounded x25519DhBytesFast
   x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvKey_real
   gamma'_spqrRecvState_real gamma'_spqrSendKey_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrRecvFast spqrRecvFuelOk
   spqrRecvKeyFast spqrRecvStateFast spqrSendFast spqrSendFuelOk spqrSendKeyFast spqrSendMsgFast
   spqrSendStateFast)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq trieBucket trieInsert
   withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)

/-! ## 1. Real-SPQR `RefinementShape` -/

/-- `cliCompShape` specialized with `ghostOk := RealSpqrSemantics` (matching `RealSpqrMatch` in
`SignalSessionSecureForLegacy` / `CompRefinesCliForLegacy`). -/
@[expose] def cliCompShapeRealSpqr : RefinementShape :=
  { cliCompShape with ghostOk := fun _ _ S => RealSpqrSemantics S }

/-- Alias matching `Symbolic.BugInjection.cliCompShapeRealSpec` across parallel worktrees. -/
abbrev cliCompShapeRealSpec : RefinementShape := cliCompShapeRealSpqr

theorem specHalf_realSpqr_of_specHalf
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop}
    {τ : List DY.Libsignal.HwEvents.CliEvent}
    (hs : cliCompShape.SpecHalf fits τ) :
    cliCompShapeRealSpqr.SpecHalf fits τ := by
  intro iw r hfit
  obtain ⟨hwf, hne⟩ := hs iw r hfit
  exact ⟨hwf, fun S _ => hne S trivial⟩

abbrev specHalf_realSpec_of_specHalf := @specHalf_realSpqr_of_specHalf

/-- Refutes `SignalSessionSecureForLegacy (elfRel elf)` from
`cliCompShapeRealSpqr.SpecHalf`, `(cliCompShapeReal addrs).ImplHalf`, and `CoinsFresh`. -/
theorem not_signalSessionSecureForRealSpqr_of_witness
    {fits : cliCompShape.Interp → cliCompShape.Rec → Prop}
    {τ : List DY.Libsignal.HwEvents.CliEvent}
    {bytes : List (BitVec 8)}
    (hs : cliCompShapeRealSpqr.SpecHalf fits τ)
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (Symbolic.BugInjection.cliCompShapeReal addrs).ImplHalf fits elf τ)
    (hcf : ∀ iw r, fits iw r → DY.Libsignal.Composed.Refinement.Cli.CoinsFresh r τ) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy
          (DY.Libsignal.Composed.Refinement.Cli.elfRel elf) := by
  intro elf addrs hparse hres hsec
  obtain ⟨⟨interp, W⟩, r, hfit, ⟨hc, hReal⟩, htr, hg⟩ := hi elf addrs hparse hres
  obtain ⟨hwf, hne⟩ := hs (interp, W) r hfit
  obtain ⟨T, hall⟩ := hsec interp hc hReal r hwf
  refine hne (DY.Libsignal.Composed.Refinement.Cli.withRealSpqr interp T)
    (DY.Libsignal.Composed.Refinement.Cli.realSpqrMatch_withRealSpqr interp T) ?_
  rcases hall τ htr hg (hcf (interp, W) r hfit) with
    ⟨hex, _⟩ | ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hE, hN⟩, _⟩
  · exact Or.inl hex
  · exact Or.inr ⟨evs₁, ev, evs₂, g, ss, vis, heq, hE, hN⟩

abbrev not_signalSessionSecureForReal_of_realSpec_witness :=
  @not_signalSessionSecureForRealSpqr_of_witness

/-! ## 2. Trace-Scoped `KyberMismatchOn` Refutation Lemmas -/

/-- Representation-scoped Kyber-1024 correctness failure on `x.ct` (matching
`DY.Libsignal.Composed.Refinement.KyberMismatchOn` in `csutton/spec-kyber-mismatch-scoped`):
`x.ct` is an encapsulation term `(kemEncap r.pqpkPubTerm eTerm).1` whose 32-byte concretized
entropy encapsulates to `(ct, ss)` matching `p.kyberCiphertext` while decapsulation under
`r.kyberSecB` does not return `ss`. -/
@[expose] def KyberMismatchOn (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (p : PreKeyFields) (x : PreKeyRep) : Prop :=
  ∃ (eTerm : DY.Bytes) (ct ss : HwBytes),
    x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm eTerm).1 ∧
    (gamma interp S g eTerm).length = 32 ∧
    p.kyberCiphertext = some (kyberKey ct) ∧
    kyberEncapsBytes interp r (gamma interp S g eTerm) = some (ct, ss) ∧
    kyberDecapsBytes interp r ct ≠ some ss

theorem kemEncap_fst_inj {pk₁ e₁ pk₂ e₂ : DY.Bytes}
    (h : (DY.PQKem.kemEncap pk₁ e₁).1 = (DY.PQKem.kemEncap pk₂ e₂).1) :
    pk₁ = pk₂ ∧ e₁ = e₂ := by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) h
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub
  cases hsub
  exact ⟨rfl, rfl⟩

/-- Refutes `KyberMismatchOn` whenever `x.ct` is not headed by `DY.PQKem.Encap.SubF` (for example,
when `x.ct` is an attacker-chosen `litOf` term). -/
theorem not_kyberMismatchOn_of_view_none {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep}
    (hnone : x.ct.view? DY.PQKem.Encap.SubF = none) :
    ¬ KyberMismatchOn interp r S g p x := by
  rintro ⟨eTerm, _, _, hct_eq, _, _, _, _⟩
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) hct_eq
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [hnone, DY.BytesView.view_pack] at hv
  cases hv

/-- Refutes `KyberMismatchOn` under `RealPrimsMatch interp` directly from equations on
`CryptoGames.MLKEM.kyber1024Encaps` and `CryptoGames.MLKEM.kyber1024Decaps`. -/
theorem not_kyberMismatchOn_of_kemEncap_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    {ct ss : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : (r.opaqueBytes r.pqpkPubTerm).length = 1568)
    (hsk : (r.kyberSecB.drop 1).length = 3168)
    (he : (gamma interp S g e₀).length = 32)
    (hct_len : ct.length = 1568)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps (r.opaqueBytes r.pqpkPubTerm)
      (gamma interp S g e₀) = (ct, ss))
    (hDec : CryptoGames.MLKEM.kyber1024Decaps (r.kyberSecB.drop 1) ct = ss) :
    ¬ KyberMismatchOn interp r S g p x := by
  rintro ⟨eTerm, ct', ss', hct_eq, _, _, henc', hndec'⟩
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hxct.symm.trans hct_eq)
  let pkV : List.Vector (BitVec 8) 1568 := ⟨r.opaqueBytes r.pqpkPubTerm, hpk⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨gamma interp S g e₀, he⟩
  have henc_i := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [r.opaqueBytes r.pqpkPubTerm, gamma interp S g e₀] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc_i
  have henc_fst : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = ct := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hEnc
  have henc_snd : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = ss := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hEnc
  rw [henc_fst, henc_snd] at henc_i
  have henc_b : kyberEncapsBytes interp r (gamma interp S g e₀) = some (ct, ss) := by
    unfold kyberEncapsBytes
    rw [henc_i]
    simp [List.take_left' hct_len, List.drop_left' hct_len]
  let skV : List.Vector (BitVec 8) 3168 := ⟨r.kyberSecB.drop 1, hsk⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨ct, hct_len⟩
  have hdec_i := hReal.2.2.2.2.2.2 skV ctV
  change interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol [r.kyberSecB.drop 1, ct] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec_i
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList = ss := by
    unfold CryptoGames.MLKEM.kyber1024DecapsVec; exact hDec
  have hdec_b : kyberDecapsBytes interp r ct = some ss := by
    unfold kyberDecapsBytes; rw [hdec_i, hdec_vec]
  rw [henc_b] at henc'
  injection henc' with hpair
  injection hpair with hct_eq' hss_eq'
  subst hct_eq' hss_eq'
  exact hndec' hdec_b

/-- Refutes `KyberMismatchOn` under `RealPrimsMatch interp` when `x.ct` is
`(DY.PQKem.kemEncap r.pqpkPubTerm e₀).1` and bounded-fuel real Kyber-1024 encapsulation and
decapsulation succeed with matching shared secret `ss`. -/
theorem not_kyberMismatchOn_of_kemEncap_bounded {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    {maxExtra : Nat} {ct ss : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : (r.opaqueBytes r.pqpkPubTerm).length = 1568)
    (hsk : (r.kyberSecB.drop 1).length = 3168)
    (he : (gamma interp S g e₀).length = 32)
    (hbEnc : kyber1024EncapsBounded maxExtra (r.opaqueBytes r.pqpkPubTerm)
      (gamma interp S g e₀) = some (ct, ss))
    (hbDec : kyber1024DecapsBounded maxExtra (r.kyberSecB.drop 1) ct = some ss) :
    ¬ KyberMismatchOn interp r S g p x := by
  rintro ⟨eTerm, ct', ss', hct_eq, _, _, henc', hndec'⟩
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hxct.symm.trans hct_eq)
  have henc := kyberEncapsBytes_real_of_bounded hReal hpk he hbEnc
  obtain ⟨_, hct_len, _⟩ := interp_kyberEncaps_real_of_bounded hReal hpk he hbEnc
  have hdec := kyberDecapsBytes_real_of_bounded hReal hsk hct_len hbDec
  rw [henc] at henc'
  injection henc' with hpair
  injection hpair with hct_eq' hss_eq'
  subst hct_eq' hss_eq'
  exact hndec' hdec

private theorem compKyberSk_length : compKyberSk.length = 3168 := by
  unfold compKyberSk
  rw [List.length_drop, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length]

private theorem compKyberE0_length : compKyberE0.length = 32 :=
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _

/-- Pre-instantiated `¬ KyberMismatchOn` on the standard witness Kyber row `0` (`compKyberPk`,
`compKyberSk`, `compKyberE0`). -/
theorem not_kyberMismatchOn_compKyberRow0 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hxct : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE0) :
    ¬ KyberMismatchOn interp r S g p x := by
  obtain ⟨hEnc0, hDec0⟩ := compKyberRow0_encaps_decaps
  exact not_kyberMismatchOn_of_kemEncap_eq hReal hxct
    (hpk.symm ▸ compKyberPk_length)
    (hsk.symm ▸ compKyberSk_length)
    (he.symm ▸ compKyberE0_length)
    compKyberCt0_length
    (congrArg₂ CryptoGames.MLKEM.kyber1024Encaps hpk.symm he.symm ▸ hEnc0)
    (congrArg (fun sk => CryptoGames.MLKEM.kyber1024Decaps sk compKyberCt0) hsk.symm ▸ hDec0)

/-- Body of `StepReadsCollisionOn` on `Step.bobStart` in `csutton/spec-kyber-mismatch-scoped`. -/
@[expose] def StepReadsBobStartMismatch (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (input : HwBytes)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) : Prop :=
  ∃ (p : PreKeyFields) (ek ct msg : DY.Bytes),
    DY.Libsignal.Composed.Refinement.parsePreKeyWire input = some p ∧
    tr.getMessageSentAt mh.ek = some ek ∧
    tr.getMessageSentAt mh.ct = some ct ∧
    tr.getMessageSentAt mh.msg = some msg ∧
    KyberMismatchOn interp r S g p ⟨ek, ct, msg⟩

/-- Reusable refutation of `StepReadsCollisionOn` on `Step.bobStart` under `RealPrimsMatch interp`
when any `kemEncap r.pqpkPubTerm` ciphertext read at `mh.ct` is pinned to
`(DY.PQKem.kemEncap r.pqpkPubTerm e₀).1` for an entropy `e₀` passing bounded-fuel Kyber-1024
roundtrip. -/
theorem not_stepReadsCollisionOn_bobStart_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {input : HwBytes}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {e₀ : DY.Bytes}
    {maxExtra : Nat} {ctBytes ssBytes : HwBytes}
    (hReal : RealPrimsMatch interp)
    (hct_pin : ∀ ct : DY.Bytes, tr.getMessageSentAt mh.ct = some ct →
      (∃ eTerm, ct = (DY.PQKem.kemEncap r.pqpkPubTerm eTerm).1) →
      ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : (r.opaqueBytes r.pqpkPubTerm).length = 1568)
    (hsk : (r.kyberSecB.drop 1).length = 3168)
    (he : (gamma interp S g e₀).length = 32)
    (hbEnc : kyber1024EncapsBounded maxExtra (r.opaqueBytes r.pqpkPubTerm)
      (gamma interp S g e₀) = some (ctBytes, ssBytes))
    (hbDec : kyber1024DecapsBounded maxExtra (r.kyberSecB.drop 1) ctBytes = some ssBytes) :
    ¬ StepReadsBobStartMismatch interp r S g tr input mh := by
  rintro ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
  rcases hkm with ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩
  have hct_e0 := hct_pin ct hget_ct ⟨eTerm, hct_eq⟩
  exact not_kyberMismatchOn_of_kemEncap_bounded hReal hct_e0 hpk hsk he hbEnc hbDec
    ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩

/-- Pre-instantiated `not_stepReadsCollisionOn_bobStart_real` for witness Kyber row `0`
(`compKyberPk`, `compKyberSk`, `compKyberE0`). -/
theorem not_stepReadsCollisionOn_bobStart_compKyberRow0
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {input : HwBytes}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {e₀ : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hct_pin : ∀ ct : DY.Bytes, tr.getMessageSentAt mh.ct = some ct →
      (∃ eTerm, ct = (DY.PQKem.kemEncap r.pqpkPubTerm eTerm).1) →
      ct = (DY.PQKem.kemEncap r.pqpkPubTerm e₀).1)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE0) :
    ¬ StepReadsBobStartMismatch interp r S g tr input mh := by
  rintro ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
  rcases hkm with ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩
  have hct_e0 := hct_pin ct hget_ct ⟨eTerm, hct_eq⟩
  exact not_kyberMismatchOn_compKyberRow0 hReal hct_e0 hpk hsk he
    ⟨eTerm, c', s', hct_eq, heTerm, hpct, henc', hndec'⟩

/-! ## 3. Real-Primitive `MacTagForgeryOrCollision` Refutation Combinators -/

/-- UTF-8 bytes of `"WhisperMessageKeys"`. -/
@[expose] def whisperMessageKeysBytes : HwBytes :=
  ofByteArray "WhisperMessageKeys".toUTF8

/-- Fast computable evaluator for `computeMac (trMsgKeys salt seed).macKey senderIk receiverIk wire`
under real SHA-256 / HMAC / HKDF. -/
@[expose] def computeTrMacFast (salt seed senderIk receiverIk wire : HwBytes) : HwBytes :=
  let prk := hmacSha256Fast salt seed
  let macKey := hkdfBlock2Fast prk whisperMessageKeysBytes
  forceListBV8 (hmacSha256Fast macKey (senderIk ++ (receiverIk ++ wire))) fun tag =>
  tag.take 8

theorem gamma_literalToBytes_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes b) = ofByteArray b := by
  unfold gamma; rw [gamma'_literalToBytes]; rfl

theorem gamma_litByte_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : UInt8) :
    gamma interp S g (litByte b) = [b.toBitVec] := by
  unfold litByte
  rw [gamma_literalToBytes_eq]
  rfl

theorem gamma_hkdfBlock1_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock1 prk info) =
      hkdfBlock1Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock1 hkdfBlock1Fast
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_litByte_eq]
  rfl

theorem gamma_hkdfBlock2_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock2 prk info) =
      hkdfBlock2Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock2 hkdfBlock2Fast
  simp only [forceListBV8_eq]
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_hkdfBlock1_real S g hReal,
    gamma_concat, gamma_litByte_eq]
  rfl

theorem gamma_hkdfBlock3_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp) (prk info : DY.Bytes) :
    gamma interp S g (hkdfBlock3 prk info) =
      hkdfBlock3Fast (gamma interp S g prk) (gamma interp S g info) := by
  unfold hkdfBlock3 hkdfBlock3Fast
  simp only [forceListBV8_eq]
  rw [gamma_hmac_real S g hReal, gamma_concat, gamma_hkdfBlock2_real S g hReal,
    gamma_concat, gamma_litByte_eq]
  rfl

theorem gamma_computeMac_trMsgKeys_real {interp : ExternInterpretation} (S : OpaqueSymbolSemantics)
    (g : Ghost) (hReal : RealPrimsMatch interp)
    (salt seed senderIk receiverIk wire : DY.Bytes) :
    gamma interp S g (computeMac (trMsgKeys salt seed).macKey senderIk receiverIk wire) =
      computeTrMacFast (gamma interp S g salt) (gamma interp S g seed)
        (gamma interp S g senderIk) (gamma interp S g receiverIk) (gamma interp S g wire) := by
  unfold computeMac trMsgKeys computeTrMacFast
  dsimp only
  rw [forceListBV8_eq, gamma_trunc8, gamma_hmac_real S g hReal, gamma_hkdfBlock2_real S g hReal,
    gamma_hmac_real S g hReal, gamma_concat, gamma_concat]
  have hlit : gamma interp S g (lit "WhisperMessageKeys") = whisperMessageKeysBytes := by
    unfold lit whisperMessageKeysBytes
    exact gamma_literalToBytes_eq interp S g _
  rw [hlit]

theorem not_macTagForgeryOrCollision_nil {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {honest : List DY.Bytes} {msg : TRSignalMsg} :
    ¬ MacTagForgeryOrCollision interp S g known honest msg [] := by
  rintro (⟨ctx, hmem, _⟩ | ⟨ctx, hmem, _⟩) <;> cases hmem

/-- Refutes `MacTagForgeryOrCollision` whenever every active trial context's own-salt MAC disagrees
with `gamma interp S g msg.mac`. -/
theorem not_macTagForgeryOrCollision_of_ne {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {honest : List DY.Bytes} {msg : TRSignalMsg} {ctxs : List TrialCtx}
    (hne : ∀ ctx ∈ ctxs, ∀ seed, ctx.seed? = some seed → ∀ k ∈ ctx.ownSalts,
      gamma interp S g (computeMac (trMsgKeys k seed).macKey ctx.peerIk ctx.myIk msg.wire) ≠
        gamma interp S g msg.mac) :
    ¬ MacTagForgeryOrCollision interp S g known honest msg ctxs := by
  rintro (⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩ | ⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩)
  · exact hne ctx hctx seed hseed k hk heq
  · exact hne ctx hctx seed hseed k hk heq

/-! ## 4. Generalized `MemoInjGt` Lemmas for Short `.send` Plaintexts -/

theorem assumedInjective_lit (b : ByteArray) :
    assumedInjective (DY.Literal.literalToBytes b) = false :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_lit_eq b

theorem assumedInjective_litOf (bs : HwBytes) :
    assumedInjective (litOf bs) = false := by
  unfold litOf
  exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_lit_eq _

theorem assumedInjective_concat (a b : DY.Bytes) :
    assumedInjective (DY.Concat.concat a b) = false :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_concat_eq a b

theorem assumedInjective_variant (k : DY.Bytes) (v : Fin 4) (t : Fin 8) :
    assumedInjective (({ key := k, variation := v, torsion := t } :
      DY.X25519.Variant.SubF DY.Bytes).pack) = false := by
  unfold assumedInjective
  simp (disch := decide) only [
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

theorem assumedInjective_trWireMsg (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
    (ev : DY.TrWire.EncodingVariation) :
    assumedInjective (DY.TrWire.trWireMsg v rk c pc ct pq ev) = false := by
  unfold assumedInjective
  dsimp only [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg,
    DY.TrWire.instCanTrWireMsgBytes]
  simp (disch := decide) only [
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

theorem assumedInjective_kemRejKey (sk ct : DY.Bytes) :
    assumedInjective (DY.PQKem.kemRejKey sk ct) = false := by
  unfold assumedInjective
  dsimp only [DY.PQKem.kemRejKey]
  simp (disch := decide) only [
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

theorem aesCbcEncryptFast_length_ge_16 (k iv pt : HwBytes) :
    16 ≤ (aesCbcEncryptFast k iv pt).length := by
  unfold aesCbcEncryptFast CryptoGames.LibsignalSession.aesCbcEncrypt
  simp only [forceListBV8_eq, id_eq]
  rcases h : ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoGames.AES256.aes256Enc pt.length).enc
      (CryptoGames.HKDF.bytesToKey32 k, CryptoGames.CBC.bytesToBlock (iv.take 16)) ⟨pt, rfl⟩).toList
    with _ | ⟨b0, rest⟩
  · have hlen := List.Vector.toList_length
      ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoGames.AES256.aes256Enc pt.length).enc
        (CryptoGames.HKDF.bytesToKey32 k, CryptoGames.CBC.bytesToBlock (iv.take 16)) ⟨pt, rfl⟩)
    rw [h] at hlen; simp only [List.length_nil, CryptoGames.CBC.nBlocks] at hlen; omega
  · simp only [List.flatMap_cons, List.length_append]
    have hb0 : (CryptoGames.CBC.blockToBytesLE b0).length = 16 := rfl
    omega

theorem memoInjGt_symEnc_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {key iv msg : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hk : k < 16)
    (hkey_len : (gamma interp S g key).length = 32)
    (hiv_len : 16 ≤ (gamma interp S g iv).length)
    (hkey : MemoInjGt interp S g k key)
    (hiv : MemoInjGt interp S g k iv)
    (hmsg : MemoInjGt interp S g k msg) :
    MemoInjGt interp S g k (DY.SymEnc.symEnc key iv msg) := by
  intro x hx hinj
  rw [gamma'_symEnc_real S g hReal hkey_len hiv_len] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxk | hxi | hxm
  · have hge := aesCbcEncryptFast_length_ge_16
      (gamma interp S g key) (gamma interp S g iv) (gamma interp S g msg)
    change k < (aesCbcEncryptFast (gamma interp S g key)
      (gamma interp S g iv) (gamma interp S g msg)).length
    omega
  · exact hkey x hxk hinj
  · exact hiv x hxi hinj
  · exact hmsg x hxm hinj

theorem memoInjGt_trunc8_of_lt8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {a : DY.Bytes}
    (hk : k < 8) (ha_len : 8 ≤ (gamma interp S g a).length)
    (ha : MemoInjGt interp S g k a) :
    MemoInjGt interp S g k (DY.Trunc.trunc8 a) := by
  intro x hx hinj
  rw [gamma'_trunc8] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx
  rcases hx with rfl | hxa
  · change k < ((gamma interp S g a).take 8).length
    rw [List.length_take]
    omega
  · exact ha x hxa hinj

theorem memoInjGt_trWireMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {v : UInt8} {rk : DY.Bytes} {c pc : UInt32} {ct pq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation}
    (hrk : MemoInjGt interp S g k rk)
    (hct : MemoInjGt interp S g k ct)
    (hpq : MemoInjGt interp S g k pq) :
    MemoInjGt interp S g k (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  intro x hx hinj
  rw [gamma'_trWireMsg] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.mem_append] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · rw [assumedInjective_trWireMsg] at hinj; cases hinj
  · exact hrk x hxrk hinj
  · exact hct x hxct hinj
  · exact hpq x hxpq hinj

theorem memoInjGt_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {st coins : DY.Bytes}
    (hst : MemoInjGt interp S g k st) (hc : MemoInjGt interp S g k coins) :
    MemoInjGt interp S g k (({ st := st, coins := coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2
  · exact hst x h1 hinj
  · exact hc x h2 hinj

theorem memoInjGt_spqrSendKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {st coins : DY.Bytes}
    (hst : MemoInjGt interp S g k st) (hc : MemoInjGt interp S g k coins) :
    MemoInjGt interp S g k (({ st := st, coins := coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2
  · exact hst x h1 hinj
  · exact hc x h2 hinj

theorem memoInjGt_spqrSendMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {st coins : DY.Bytes}
    (hst : MemoInjGt interp S g k st) (hc : MemoInjGt interp S g k coins) :
    MemoInjGt interp S g k (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2
  · exact hst x h1 hinj
  · exact hc x h2 hinj

theorem memoInjGt_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {st msg : DY.Bytes}
    (hst : MemoInjGt interp S g k st) (hm : MemoInjGt interp S g k msg) :
    MemoInjGt interp S g k (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2
  · exact hst x h1 hinj
  · exact hm x h2 hinj

theorem memoInjGt_spqrRecvKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {st msg : DY.Bytes}
    (hst : MemoInjGt interp S g k st) (hm : MemoInjGt interp S g k msg) :
    MemoInjGt interp S g k (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2
  · exact hst x h1 hinj
  · exact hm x h2 hinj

theorem memoInjGt_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {k : Nat} {a p i : DY.Bytes}
    (ha : MemoInjGt interp S g k a)
    (hp : MemoInjGt interp S g k p)
    (hi : MemoInjGt interp S g k i) :
    MemoInjGt interp S g k (DY.Spqr.spqrChainKey a p i) := by
  intro x hx hinj
  unfold gamma' DY.Spqr.spqrChainKey at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)
    (concretizeAll interp S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey, spqrKeyNode, opaqueNode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with h1 | h2 | h3
  · exact ha x h1 hinj
  · exact hp x h2 hinj
  · exact hi x h3 hinj

/-! ## 5. Symbolic-Timestamp-Safe `CandEntry` & `TermTmpl` `MemoCollisionOn` Checker -/

/-- Candidate memo entry abstracting `(subterm, shape, bytes)` across symbolic trace timestamps:
`shapeTag ≠ 0` identifies entries guaranteed to share the same `.shape`, `ai` upper-bounds
`assumedInjective`, `isPt` witnesses membership in `pts`, and `bytes` is the exact `HwBytes`. -/
structure CandEntry where
  shapeTag : Nat
  ai : Bool
  isPt : Bool
  bytes : HwBytes
  deriving DecidableEq, Repr

/-- Soundness invariant relating a concrete memo entry `x = (t, sh, v)` to a `CandEntry` `c`. -/
@[expose] def EntryCovered (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (c : CandEntry)
    (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  c.bytes = x.2.2 ∧
  (assumedInjective x.1 = true → c.ai = true) ∧
  (c.shapeTag ≠ 0 → x.2.1 = shapeFn c.shapeTag) ∧
  (c.isPt = true → x.1 ∈ pts)

/-- Over-approximating memo coverage: every concrete memo entry in `xs` is covered by some
candidate in `cs`. -/
@[expose] def ListCovers (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (cs : List CandEntry)
    (xs : List (DY.Bytes × DY.Bytes × HwBytes)) : Prop :=
  ∀ x ∈ xs, ∃ c ∈ cs, EntryCovered pts shapeFn c x

theorem listCovers_nil (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (cs : List CandEntry) :
    ListCovers pts shapeFn cs [] :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem listCovers_mono {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs₁ cs₂ : List CandEntry} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hsub : cs₁ ⊆ cs₂) (hc : ListCovers pts shapeFn cs₁ xs) :
    ListCovers pts shapeFn cs₂ xs :=
  fun x hx => let ⟨c, hcm, hcov⟩ := hc x hx; ⟨c, hsub hcm, hcov⟩

theorem listCovers_append {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {cs₁ cs₂ : List CandEntry} {xs₁ xs₂ : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h₁ : ListCovers pts shapeFn cs₁ xs₁) (h₂ : ListCovers pts shapeFn cs₂ xs₂) :
    ListCovers pts shapeFn (cs₁ ++ cs₂) (xs₁ ++ xs₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · obtain ⟨c, hc, hcov⟩ := h₁ x hx₁
    exact ⟨c, List.mem_append_left _ hc, hcov⟩
  · obtain ⟨c, hc, hcov⟩ := h₂ x hx₂
    exact ⟨c, List.mem_append_right _ hc, hcov⟩

theorem listCovers_cons {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {c : CandEntry} {cs : List CandEntry}
    {x : DY.Bytes × DY.Bytes × HwBytes} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hx : EntryCovered pts shapeFn c x) (hxs : ListCovers pts shapeFn cs xs) :
    ListCovers pts shapeFn (c :: cs) (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ⟨c, List.mem_cons_self, hx⟩
  · obtain ⟨c', hc', hcov⟩ := hxs y hy'
    exact ⟨c', List.mem_cons_of_mem c hc', hcov⟩

/-- Decidable pairwise non-collision check on two `CandEntry` records. -/
@[expose] def candPairSafe (c₁ c₂ : CandEntry) : Bool :=
  !(c₁.bytes == c₂.bytes) ||
  (decide (c₁.shapeTag ≠ 0) && Nat.beq c₁.shapeTag c₂.shapeTag) ||
  (!c₁.ai && !c₂.ai) ||
  (c₁.isPt && (c₂.isPt || !c₂.ai)) ||
  (c₂.isPt && (c₁.isPt || !c₁.ai))

theorem candPairSafe_sound {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {known : DY.Bytes → Prop} {c₁ c₂ : CandEntry}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes}
    (hc₁ : EntryCovered pts shapeFn c₁ x₁)
    (hc₂ : EntryCovered pts shapeFn c₂ x₂)
    (hsafe : candPairSafe c₁ c₂ = true) :
    ¬ (x₁.2.1 ≠ x₂.2.1 ∧
       (assumedInjective x₁.1 = true ∨ assumedInjective x₂.1 = true) ∧
       (x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧ ¬ known x₂.1) ∧
       (x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧ ¬ known x₁.1) ∧
       x₁.2.2 = x₂.2.2) := by
  rintro ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  unfold candPairSafe at hsafe
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, Nat.beq_eq, decide_eq_true_eq] at hsafe
  rcases hsafe with (((hb_ne | ⟨hnz, htag_eq⟩) | ⟨hai₁, hai₂⟩) | ⟨hpt_c₁, hpt_c₂ | hai₂⟩) |
      ⟨hpt_c₂, hpt_c₁ | hai₁⟩
  · exact hb_ne (hc₁.1.trans (hbytes.trans hc₂.1.symm))
  · have hsh₁ := hc₁.2.2.1 hnz
    have hsh₂ := hc₂.2.2.1 (htag_eq ▸ hnz)
    exact hne_sh (hsh₁.trans (htag_eq ▸ hsh₂.symm))
  · rcases hinj with h1 | h2
    · rw [hc₁.2.1 h1] at hai₁; cases hai₁
    · rw [hc₂.2.1 h2] at hai₂; cases hai₂
  · exact (hpt₁ (hc₁.2.2.2 hpt_c₁)).1 (hc₂.2.2.2 hpt_c₂)
  · have h2 := (hpt₁ (hc₁.2.2.2 hpt_c₁)).2.1
    rw [hc₂.2.1 h2] at hai₂; cases hai₂
  · exact (hpt₂ (hc₂.2.2.2 hpt_c₂)).1 (hc₁.2.2.2 hpt_c₁)
  · have h1 := (hpt₂ (hc₂.2.2.2 hpt_c₂)).2.1
    rw [hc₁.2.1 h1] at hai₁; cases hai₁

/-- Trie-indexed `O(N)` decidable checker refuting `MemoCollisionOn` from candidate covers `newCs`
(covering `newTerms`), `proxyCs` (covering `sends ++ sts.flatMap trStateProxyRoots ++ secrets ++
visPts`), and `anchorSfxs` (the `stateAnchorPair` byte suffixes of `sts`). -/
@[expose] def noCandCollisionHsBool (newCs proxyCs : List CandEntry)
    (anchorSfxs : List HwBytes) : Bool :=
  withForcedList newCs [] fun newMemos =>
  withForcedList (proxyCs ++ newMemos) [] fun allMemos =>
  forceTrieOnce (allMemos.foldl
    (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c) (emptyTrie 8)) fun memoTrie =>
  (newMemos.all fun c₁ =>
    !c₁.ai || anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ c₁.bytes.length) &&
        (c₁.bytes.drop (c₁.bytes.length - sfx.length) == sfx))) &&
  (newMemos.all fun c₁ =>
    (trieBucket memoTrie (firstTwoBytesKey c₁.bytes)).all fun c₂ =>
      candPairSafe c₁ c₂)

theorem not_memoCollisionOn_of_candHsBool {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    (hsts : storedStates r tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr = secrets)
    (hpts : plaintextTerms vis = visPts)
    (hNew : ListCovers (visPts ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp S g t).memo))
    (hProxy : ListCovers (visPts ++ newPts) shapeFn proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp S g t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := hb
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts] at hpt₁ hpt₂
  obtain ⟨c₁, hc₁_mem, hc₁_cov⟩ := hNew x₁ hx₁
  have hcheckPair : ∀ {c₂ : CandEntry}, c₂ ∈ proxyCs ++ newCs →
      EntryCovered (visPts ++ newPts) shapeFn c₂ x₂ → False := by
    intro c₂ hc₂_mem hc₂_cov
    by_cases hb_eq : c₁.bytes = c₂.bytes
    · have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
      have hbuck : c₂ ∈ trieBucket
          ((proxyCs ++ newCs).foldl
            (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
          (firstTwoBytesKey c₁.bytes) := by
        rw [hkey]
        exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
          (Or.inl hc₂_mem)
      have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck
      exact candPairSafe_sound hc₁_cov hc₂_cov hsafe ⟨hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
    · exact hb_eq (hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm))
  rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
    dsimp only [prefixTerms, principalTerms] at ht₂
    rw [hsts, hsends, hsec, hpts] at ht₂
    simp only [List.mem_append, List.mem_map] at ht₂
    rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, by simp [hsend], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · rcases serialize_localTR_memo interp S g ls hmx₂ with ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
      · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨p, by
          simp only [List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hmxp⟩)
        exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
      · have hinj₁ : assumedInjective x₁.1 = true := by
          rcases hinj with h1 | h2
          · exact h1
          · rw [hinj₂] at h2; cases h2
        have hc₁_ai := hc₁_cov.2.1 hinj₁
        have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_ai, Bool.not_true, Bool.false_or] at hanc₁
        have hsfx_mem := hAnchors ls hls
        have hno_sfx := List.all_eq_true.mp hanc₁ _ hsfx_mem
        rw [← hbytes, ← hc₁_cov.1] at hsfx₂
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsfx₂
        rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true',
            beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, by simp [hsec'], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
    · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxy x₂
        (List.mem_flatMap.mpr ⟨t₂, by simp [hpt], hmx₂⟩)
      exact hcheckPair (List.mem_append_left _ hc₂_mem) hc₂_cov
  · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hNew x₂ hx₂_new
    exact hcheckPair (List.mem_append_right _ hc₂_mem) hc₂_cov

/-! ### Compositional Computable Term Template (`TermTmpl`) -/

/-- Symbolic-timestamp-independent term template evaluated purely in `HwBytes` and `CandEntry` by
`evalTmpl`. -/
inductive TermTmpl where
  | rand (tag : Nat) (isPt : Bool) (bytes : HwBytes)
  | lit (bytes : HwBytes)
  | concat (a b : TermTmpl)
  | dhPk (tag : Nat) (sk : TermTmpl)
  | agreeDhPk (tag pkTag1 pkTag2 : Nat) (sk1 sk2 : TermTmpl)
  | kdf (tag : Nat) (salt ikm : TermTmpl)
  | symEnc (tag : Nat) (k iv m : TermTmpl)
  | trunc8 (tag : Nat) (a : TermTmpl)
  | variant0 (k : TermTmpl) (v : Fin 4)
  | trWireKnown (rk ct pq : TermTmpl) (wireBytes : HwBytes)
  | kemPk (sk : TermTmpl) (pkBytes : HwBytes)
  | kemEncapFst (tag : Nat) (pk e : TermTmpl)
  | kemEncapSnd (tag : Nat) (pk e : TermTmpl)
  | kemRejKey (sk ct : TermTmpl) (rejBytes : HwBytes)
  | spqrInit (a p : TermTmpl)
  | spqrChainKey (a p i : TermTmpl)
  | spqrSendState (st c : TermTmpl)
  | spqrSendKey (st c : TermTmpl)
  | spqrSendMsg (st c : TermTmpl)
  | spqrRecvState (st m : TermTmpl)
  | spqrRecvKey (st m : TermTmpl)

/-- Computable evaluator returning `(bytes, candidateMemoEntries)` when all key lengths and bounded
`SampleNTT` fuel checks succeed. -/
@[expose] def evalTmpl : TermTmpl → Option (HwBytes × List CandEntry)
  | .rand tag isPt bs =>
    some (bs, [{ shapeTag := tag, ai := true, isPt := isPt, bytes := bs }])
  | .lit bs =>
    some (bs, [{ shapeTag := 0, ai := false, isPt := false, bytes := bs }])
  | .concat a b => do
    let (bsA, csA) ← evalTmpl a
    let (bsB, csB) ← evalTmpl b
    let bs := bsA ++ bsB
    some (bs, { shapeTag := 0, ai := false, isPt := false, bytes := bs } :: (csA ++ csB))
  | .dhPk tag sk => do
    let (bsSk, csSk) ← evalTmpl sk
    if bsSk.length == 32 then
      let bs := x25519PubBytesFast bsSk
      some (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: csSk)
    else none
  | .agreeDhPk tag pkTag1 pkTag2 sk1 sk2 => do
    let (bs1, cs1) ← evalTmpl sk1
    let (bs2, cs2) ← evalTmpl sk2
    if bs1.length == 32 && bs2.length == 32 then
      let pk1 := x25519PubBytesFast bs1
      let pk2 := x25519PubBytesFast bs2
      let bs := x25519DhBytesFast bs1 pk2
      some (bs,
        { shapeTag := tag, ai := true, isPt := false, bytes := bs } ::
        { shapeTag := pkTag1, ai := true, isPt := false, bytes := pk1 } ::
        { shapeTag := pkTag2, ai := true, isPt := false, bytes := pk2 } ::
        (cs1 ++ cs2))
    else none
  | .kdf tag salt ikm => do
    let (bsS, csS) ← evalTmpl salt
    let (bsI, csI) ← evalTmpl ikm
    let bs := hmacSha256Fast bsS bsI
    some (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: (csS ++ csI))
  | .symEnc tag k iv m => do
    let (bsK, csK) ← evalTmpl k
    let (bsIv, csIv) ← evalTmpl iv
    let (bsM, csM) ← evalTmpl m
    if bsK.length == 32 && decide (16 ≤ bsIv.length) then
      let bs := aesCbcEncryptFast bsK bsIv bsM
      some (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } ::
        (csK ++ csIv ++ csM))
    else none
  | .trunc8 tag a => do
    let (bsA, csA) ← evalTmpl a
    let bs := bsA.take 8
    some (bs, { shapeTag := tag, ai := true, isPt := false, bytes := bs } :: csA)
  | .variant0 k v => do
    let (bsK, csK) ← evalTmpl k
    let bs := variantBytes bsK v
    some (bs, { shapeTag := 0, ai := false, isPt := false, bytes := bs } :: csK)
  | .trWireKnown rk ct pq wireBytes => do
    let (_, csRk) ← evalTmpl rk
    let (_, csCt) ← evalTmpl ct
    let (_, csPq) ← evalTmpl pq
    some (wireBytes,
      { shapeTag := 0, ai := false, isPt := false, bytes := wireBytes } ::
      (csRk ++ csCt ++ csPq))
  | .kemPk sk pkBytes => do
    let (_, csSk) ← evalTmpl sk
    some (pkBytes, csSk)
  | .kemEncapFst tag pk e => do
    let (bsPk, csPk) ← evalTmpl pk
    let (bsE, csE) ← evalTmpl e
    if bsPk.length == 1568 && bsE.length == 32 then
      match kyber1024EncapsBounded defaultKyberFuel bsPk bsE with
      | some (ct, _) =>
        some (ct, { shapeTag := tag, ai := true, isPt := false, bytes := ct } :: (csPk ++ csE))
      | none => none
    else none
  | .kemEncapSnd tag pk e => do
    let (bsPk, csPk) ← evalTmpl pk
    let (bsE, csE) ← evalTmpl e
    if bsPk.length == 1568 && bsE.length == 32 then
      match kyber1024EncapsBounded defaultKyberFuel bsPk bsE with
      | some (_, ss) =>
        some (ss, { shapeTag := tag, ai := true, isPt := false, bytes := ss } :: (csPk ++ csE))
      | none => none
    else none
  | .kemRejKey sk ct rejBytes => do
    let (_, csSk) ← evalTmpl sk
    let (_, csCt) ← evalTmpl ct
    some (rejBytes,
      { shapeTag := 0, ai := false, isPt := false, bytes := rejBytes } :: (csSk ++ csCt))
  | .spqrInit a p => do
    let (bsA, csA) ← evalTmpl a
    let (bsP, csP) ← evalTmpl p
    some (spqrInitFast bsA bsP, csA ++ csP)
  | .spqrChainKey a p i => do
    let (bsA, csA) ← evalTmpl a
    let (bsP, csP) ← evalTmpl p
    let (bsI, csI) ← evalTmpl i
    some (spqrKeyBytes (spqrChainKeyFast bsA bsP bsI), csA ++ csP ++ csI)
  | .spqrSendState st c => do
    let (bsSt, csSt) ← evalTmpl st
    let (bsC, csC) ← evalTmpl c
    if spqrSendFuelOk defaultKyberFuel bsSt bsC then
      some (spqrSendStateFast defaultKyberFuel bsSt bsC, csSt ++ csC)
    else none
  | .spqrSendKey st c => do
    let (bsSt, csSt) ← evalTmpl st
    let (bsC, csC) ← evalTmpl c
    if spqrSendFuelOk defaultKyberFuel bsSt bsC then
      some (spqrKeyBytes (spqrSendKeyFast defaultKyberFuel bsSt bsC), csSt ++ csC)
    else none
  | .spqrSendMsg st c => do
    let (bsSt, csSt) ← evalTmpl st
    let (bsC, csC) ← evalTmpl c
    if spqrSendFuelOk defaultKyberFuel bsSt bsC then
      some (spqrSendMsgFast defaultKyberFuel bsSt bsC, csSt ++ csC)
    else none
  | .spqrRecvState st m => do
    let (bsSt, csSt) ← evalTmpl st
    let (bsM, csM) ← evalTmpl m
    if spqrRecvFuelOk defaultKyberFuel bsSt bsM then
      some (spqrRecvStateFast defaultKyberFuel bsSt bsM, csSt ++ csM)
    else none
  | .spqrRecvKey st m => do
    let (bsSt, csSt) ← evalTmpl st
    let (bsM, csM) ← evalTmpl m
    if spqrRecvFuelOk defaultKyberFuel bsSt bsM then
      some (spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bsSt bsM), csSt ++ csM)
    else none

/-- Structural relation asserting that `tmpl` denotes symbolic `DY.Bytes` term `t` under
`(interp, S, g, pts, shapeFn)`. -/
inductive TmplDenotes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) : TermTmpl → DY.Bytes → Prop where
  | rand {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes} :
    sz ≠ 0 →
    gamma interp S g (randTerm ts sz) = bs →
    (tag ≠ 0 → randTerm ts sz = shapeFn tag) →
    (isPt = true → randTerm ts sz ∈ pts) →
    TmplDenotes interp S g pts shapeFn (.rand tag isPt bs) (randTerm ts sz)
  | randZero {ts : Nat} :
    TmplDenotes interp S g pts shapeFn (.lit []) (randTerm ts 0)
  | litBytes {b : ByteArray} {bs : HwBytes} :
    ofByteArray b = bs →
    TmplDenotes interp S g pts shapeFn (.lit bs) (DY.Literal.literalToBytes b)
  | litOfBytes {bs : HwBytes} :
    TmplDenotes interp S g pts shapeFn (.lit bs) (litOf bs)
  | concat {a b : TermTmpl} {ta tb : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn a ta →
    TmplDenotes interp S g pts shapeFn b tb →
    TmplDenotes interp S g pts shapeFn (.concat a b) (DY.Concat.concat ta tb)
  | dhPk {tag : Nat} {sk : TermTmpl} {tsk : DY.Bytes} :
    (tag ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn sk tsk →
    TmplDenotes interp S g pts shapeFn (.dhPk tag sk) (DY.DiffieHellman.dhPk tsk)
  | agreeDhPk {tag pkTag1 pkTag2 : Nat} {sk1 sk2 : TermTmpl} {tsk1 tsk2 : DY.Bytes} :
    (tag ≠ 0 →
      (gamma' interp S g (agree (DY.DiffieHellman.dhPk tsk2) tsk1)).shape = shapeFn tag) →
    (pkTag1 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk1)).shape = shapeFn pkTag1) →
    (pkTag2 ≠ 0 → (gamma' interp S g (DY.DiffieHellman.dhPk tsk2)).shape = shapeFn pkTag2) →
    TmplDenotes interp S g pts shapeFn sk1 tsk1 →
    TmplDenotes interp S g pts shapeFn sk2 tsk2 →
    TmplDenotes interp S g pts shapeFn (.agreeDhPk tag pkTag1 pkTag2 sk1 sk2)
      (agree (DY.DiffieHellman.dhPk tsk2) tsk1)
  | kdf {tag : Nat} {salt ikm : TermTmpl} {tsalt tikm : DY.Bytes} :
    (tag ≠ 0 →
      (gamma' interp S g (DY.KdfExtract.kdfExtract tsalt tikm)).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn salt tsalt →
    TmplDenotes interp S g pts shapeFn ikm tikm →
    TmplDenotes interp S g pts shapeFn (.kdf tag salt ikm) (DY.KdfExtract.kdfExtract tsalt tikm)
  | symEnc {tag : Nat} {k iv m : TermTmpl} {tk tiv tm : DY.Bytes} :
    (tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc tk tiv tm)).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn k tk →
    TmplDenotes interp S g pts shapeFn iv tiv →
    TmplDenotes interp S g pts shapeFn m tm →
    TmplDenotes interp S g pts shapeFn (.symEnc tag k iv m) (DY.SymEnc.symEnc tk tiv tm)
  | trunc8 {tag : Nat} {a : TermTmpl} {ta : DY.Bytes} :
    (tag ≠ 0 → (gamma' interp S g (DY.Trunc.trunc8 ta)).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn a ta →
    TmplDenotes interp S g pts shapeFn (.trunc8 tag a) (DY.Trunc.trunc8 ta)
  | variant0 {k : TermTmpl} {tk : DY.Bytes} {v : Fin 4} :
    TmplDenotes interp S g pts shapeFn k tk →
    TmplDenotes interp S g pts shapeFn (.variant0 k v)
      (({ key := tk, variation := v, torsion := 0 } : DY.X25519.Variant.SubF DY.Bytes).pack)
  | trWireKnown {rk ct pq : TermTmpl} {ver : UInt8} {trk : DY.Bytes} {c pc : UInt32}
      {tct tpq : DY.Bytes} {ev : DY.TrWire.EncodingVariation} {wireBytes : HwBytes} :
    gamma interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) = wireBytes →
    TmplDenotes interp S g pts shapeFn rk trk →
    TmplDenotes interp S g pts shapeFn ct tct →
    TmplDenotes interp S g pts shapeFn pq tpq →
    TmplDenotes interp S g pts shapeFn (.trWireKnown rk ct pq wireBytes)
      (DY.TrWire.trWireMsg ver trk c pc tct tpq ev)
  | kemPk {sk : TermTmpl} {tsk : DY.Bytes} {pkBytes : HwBytes} :
    gamma interp S g (DY.PQKem.kemPk tsk) = pkBytes →
    TmplDenotes interp S g pts shapeFn sk tsk →
    TmplDenotes interp S g pts shapeFn (.kemPk sk pkBytes) (DY.PQKem.kemPk tsk)
  | kemEncapFst {tag : Nat} {pk e : TermTmpl} {tpk te : DY.Bytes} :
    (tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap tpk te).1).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn pk tpk →
    TmplDenotes interp S g pts shapeFn e te →
    TmplDenotes interp S g pts shapeFn (.kemEncapFst tag pk e) (DY.PQKem.kemEncap tpk te).1
  | kemEncapSnd {tag : Nat} {pk e : TermTmpl} {tpk te : DY.Bytes} :
    (tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap tpk te).2).shape = shapeFn tag) →
    TmplDenotes interp S g pts shapeFn pk tpk →
    TmplDenotes interp S g pts shapeFn e te →
    TmplDenotes interp S g pts shapeFn (.kemEncapSnd tag pk e) (DY.PQKem.kemEncap tpk te).2
  | kemRejKey {sk ct : TermTmpl} {tsk tct : DY.Bytes} {rejBytes : HwBytes} :
    gamma interp S g (DY.PQKem.kemRejKey tsk tct) = rejBytes →
    TmplDenotes interp S g pts shapeFn sk tsk →
    TmplDenotes interp S g pts shapeFn ct tct →
    TmplDenotes interp S g pts shapeFn (.kemRejKey sk ct rejBytes) (DY.PQKem.kemRejKey tsk tct)
  | spqrInit {a p : TermTmpl} {ta tp : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn a ta →
    TmplDenotes interp S g pts shapeFn p tp →
    TmplDenotes interp S g pts shapeFn (.spqrInit a p) (DY.Spqr.spqrInit ta tp)
  | spqrChainKey {a p i : TermTmpl} {ta tp ti : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn a ta →
    TmplDenotes interp S g pts shapeFn p tp →
    TmplDenotes interp S g pts shapeFn i ti →
    TmplDenotes interp S g pts shapeFn (.spqrChainKey a p i) (DY.Spqr.spqrChainKey ta tp ti)
  | spqrSendState {st c : TermTmpl} {tst tc : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn st tst →
    TmplDenotes interp S g pts shapeFn c tc →
    TmplDenotes interp S g pts shapeFn (.spqrSendState st c)
      (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack)
  | spqrSendKey {st c : TermTmpl} {tst tc : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn st tst →
    TmplDenotes interp S g pts shapeFn c tc →
    TmplDenotes interp S g pts shapeFn (.spqrSendKey st c)
      (({ st := tst, coins := tc } : DY.Spqr.SendKey.SubF DY.Bytes).pack)
  | spqrSendMsg {st c : TermTmpl} {tst tc : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn st tst →
    TmplDenotes interp S g pts shapeFn c tc →
    TmplDenotes interp S g pts shapeFn (.spqrSendMsg st c)
      (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
  | spqrRecvState {st m : TermTmpl} {tst tm : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn st tst →
    TmplDenotes interp S g pts shapeFn m tm →
    TmplDenotes interp S g pts shapeFn (.spqrRecvState st m)
      (({ st := tst, msg := tm } : DY.Spqr.RecvState.SubF DY.Bytes).pack)
  | spqrRecvKey {st m : TermTmpl} {tst tm : DY.Bytes} :
    TmplDenotes interp S g pts shapeFn st tst →
    TmplDenotes interp S g pts shapeFn m tm →
    TmplDenotes interp S g pts shapeFn (.spqrRecvKey st m)
      (({ st := tst, msg := tm } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)

theorem evalTmpl_sound {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {tmpl : TermTmpl} {t : DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hden : TmplDenotes interp S g pts shapeFn tmpl t) :
    ∀ {bs : HwBytes} {cs : List CandEntry},
      evalTmpl tmpl = some (bs, cs) →
      gamma interp S g t = bs ∧ ListCovers pts shapeFn cs (gamma' interp S g t).memo := by
  induction hden with
  | @rand tag ts sz isPt bs₀ hsz hγ hsh hpt =>
    intro bs cs hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    refine ⟨hγ, ?_⟩
    rw [gamma'_randTerm_nz interp S g hsz]
    simp only [node, List.flatMap_nil]
    have hγ' : g.σ ts sz = bs₀ := by rw [← gamma_randTerm_nz interp S g hsz, hγ]
    exact listCovers_cons ⟨hγ'.symm, fun _ => rfl, hsh, hpt⟩ (listCovers_nil _ _ _)
  | @randZero ts =>
    intro bs cs hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    have hγ0 : gamma interp S g (randTerm ts 0) = [] := by
      unfold gamma; rw [gamma'_randTerm_zero]
    rw [gamma'_randTerm_zero]
    exact ⟨hγ0, listCovers_nil _ _ _⟩
  | @litBytes b bs₀ hob =>
    intro bs cs hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, ?_⟩
    rw [gamma'_literalToBytes]
    simp only [node, List.flatMap_nil]
    refine listCovers_cons ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_nil _ _ _)
    rw [assumedInjective_lit]; intro h; cases h
  | @litOfBytes bs₀ =>
    intro bs cs hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    refine ⟨gamma_litOf_eq interp S g bs₀, ?_⟩
    rw [gamma'_litOf]
    simp only [node, List.flatMap_nil]
    refine listCovers_cons ⟨rfl, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_nil _ _ _)
    rw [assumedInjective_litOf]; intro h; cases h
  | @concat a b ta tb _ _ iha ihb =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsA, csA⟩, ha, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsB, csB⟩, hb, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγa, hca⟩ := iha ha
    obtain ⟨hγb, hcb⟩ := ihb hb
    refine ⟨by rw [gamma_concat, hγa, hγb], ?_⟩
    rw [gamma'_concat]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_cons ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_append hca hcb)
    · change bsA ++ bsB = gamma interp S g ta ++ gamma interp S g tb; rw [hγa, hγb]
    · rw [assumedInjective_concat]; intro h; cases h
  | @dhPk tag sk tsk hsh _ ih =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSk, csSk⟩, hs, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hlen
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγsk, hcsk⟩ := ih hs
    have hsk32 : (gamma interp S g tsk).length = 32 := by rw [hγsk]; exact beq_iff_eq.mp hlen
    have hpk := gamma'_dhPk_real S g hReal hsk32
    refine ⟨by rw [gamma_dhPk_real S g hReal hsk32, hγsk], ?_⟩
    rw [hpk]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hsh' : tag ≠ 0 →
        DY.DiffieHellman.dhPk (gamma' interp S g tsk).shape = shapeFn tag := by
      intro hnz; have := hsh hnz; rw [hpk] at this; exact this
    exact listCovers_cons
      ⟨by change x25519PubBytesFast bsSk = x25519PubBytesFast (gamma interp S g tsk); rw [hγsk],
       fun _ => rfl, hsh', fun h => Bool.noConfusion h⟩ hcsk
  | @agreeDhPk tag pkTag1 pkTag2 sk1 sk2 tsk1 tsk2 hsh hpk1_sh hpk2_sh _ _ ih1 ih2 =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bs1, cs1⟩, hs1, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bs2, cs2⟩, hs2, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hlen
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    simp only [Bool.and_eq_true, beq_iff_eq] at hlen
    obtain ⟨hγ1, hc1⟩ := ih1 hs1
    obtain ⟨hγ2, hc2⟩ := ih2 hs2
    have hsk1 : (gamma interp S g tsk1).length = 32 := by rw [hγ1]; exact hlen.1
    have hsk2 : (gamma interp S g tsk2).length = 32 := by rw [hγ2]; exact hlen.2
    have hγ_ag := gamma_agree_dhPk_real S g hc hReal hsk1 hsk2
    rw [hγ1, hγ2] at hγ_ag
    refine ⟨hγ_ag, ?_⟩
    -- Analyze the two `Ord` branches of `agree (dhPk tsk2) tsk1`!
    set u := agree (DY.DiffieHellman.dhPk tsk2) tsk1
    have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk tsk2) =
        DY.DiffieHellman.dhPk tsk2 :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq tsk2
    have hu_eq : u =
        if tsk1 ≤ tsk2 then
          ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
            DY.DiffieHellman.Dh.SubF DY.Bytes).pack
        else
          ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
            DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      dsimp only [u]
      unfold DY.X25519.agree
      rw [hnorm]
      dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
      have hview : (DY.DiffieHellman.dhPk tsk2).view? DY.DiffieHellman.DhPk.SubF =
          some ⟨tsk2⟩ := DY.BytesView.view_pack _
      rw [hview]
      rfl
    have hpk1_g := gamma'_dhPk_real S g hReal hsk1
    have hpk2_g := gamma'_dhPk_real S g hReal hsk2
    have hpk1_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk1)).length = 32 := by
      rw [gamma_dhPk_real S g hReal hsk1, x25519PubBytesFast_length]
    have hpk2_len : (gamma interp S g (DY.DiffieHellman.dhPk tsk2)).length = 32 := by
      rw [gamma_dhPk_real S g hReal hsk2, x25519PubBytesFast_length]
    let cRoot : CandEntry :=
      { shapeTag := tag, ai := true, isPt := false,
        bytes := x25519DhBytesFast bs1 (x25519PubBytesFast bs2) }
    let cPk1 : CandEntry :=
      { shapeTag := pkTag1, ai := true, isPt := false, bytes := x25519PubBytesFast bs1 }
    let cPk2 : CandEntry :=
      { shapeTag := pkTag2, ai := true, isPt := false, bytes := x25519PubBytesFast bs2 }
    intro x hx
    by_cases hord : tsk1 ≤ tsk2
    · have hu1 : u = ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
      have hdh := gamma'_dh_pack_real S g hReal hpk2_len hsk1
      rw [← hu1] at hdh
      have hbytes_u : (gamma' interp S g u).bytes = cRoot.bytes := hγ_ag
      rw [hdh] at hx hbytes_u
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx_pk2 | hx_sk1
      · refine ⟨cRoot, List.mem_cons_self, ⟨hbytes_u.symm, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
        intro hnz; have := hsh hnz; rw [hdh] at this; exact this
      · rw [hpk2_g] at hx_pk2
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx_pk2
        rcases hx_pk2 with rfl | hx_sk2
        · refine ⟨cPk2, by simp [cPk2], ⟨?_, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
          · change x25519PubBytesFast bs2 = x25519PubBytesFast (gamma interp S g tsk2); rw [hγ2]
          · intro hnz; have := hpk2_sh hnz; rw [hpk2_g] at this; exact this
        · obtain ⟨c, hc_mem, hcov⟩ := hc2 x hx_sk2
          exact ⟨c, by simp [hc_mem], hcov⟩
      · obtain ⟨c, hc_mem, hcov⟩ := hc1 x hx_sk1
        exact ⟨c, by simp [hc_mem], hcov⟩
    · have hu2 : u = ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
      have hdh := gamma'_dh_pack_real S g hReal hpk1_len hsk2
      rw [← hu2] at hdh
      have hbytes_u : (gamma' interp S g u).bytes = cRoot.bytes := hγ_ag
      rw [hdh] at hx hbytes_u
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx_pk1 | hx_sk2
      · refine ⟨cRoot, List.mem_cons_self, ⟨hbytes_u.symm, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
        intro hnz; have := hsh hnz; rw [hdh] at this; exact this
      · rw [hpk1_g] at hx_pk1
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx_pk1
        rcases hx_pk1 with rfl | hx_sk1
        · refine ⟨cPk1, by simp [cPk1], ⟨?_, fun _ => rfl, ?_, fun h => Bool.noConfusion h⟩⟩
          · change x25519PubBytesFast bs1 = x25519PubBytesFast (gamma interp S g tsk1); rw [hγ1]
          · intro hnz; have := hpk1_sh hnz; rw [hpk1_g] at this; exact this
        · obtain ⟨c, hc_mem, hcov⟩ := hc1 x hx_sk1
          exact ⟨c, by simp [hc_mem], hcov⟩
      · obtain ⟨c, hc_mem, hcov⟩ := hc2 x hx_sk2
        exact ⟨c, by simp [hc_mem], hcov⟩
  | @kdf tag salt ikm tsalt tikm hsh _ _ ihs ihi =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsS, csS⟩, hs, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsI, csI⟩, hi, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγs, hcs⟩ := ihs hs
    obtain ⟨hγi, hci⟩ := ihi hi
    have hk := gamma'_kdfExtract_real S g hReal tsalt tikm
    refine ⟨by unfold gamma; rw [hk]; dsimp only [node]; rw [← gamma, ← gamma, hγs, hγi], ?_⟩
    rw [hk]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_cons
      ⟨by change hmacSha256Fast bsS bsI =
            hmacSha256Fast (gamma interp S g tsalt) (gamma interp S g tikm); rw [hγs, hγi],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
       fun h => Bool.noConfusion h⟩ (listCovers_append hcs hci)
  | @symEnc tag k iv m tk tiv tm hsh _ _ _ ihk ihiv ihm =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsK, csK⟩, hk0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsIv, csIv⟩, hiv0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsM, csM⟩, hm0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hlen
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen
    obtain ⟨hγk, hck⟩ := ihk hk0
    obtain ⟨hγiv, hciv⟩ := ihiv hiv0
    obtain ⟨hγm, hcm⟩ := ihm hm0
    have hk32 : (gamma interp S g tk).length = 32 := by rw [hγk]; exact hlen.1
    have hiv16 : 16 ≤ (gamma interp S g tiv).length := by rw [hγiv]; exact hlen.2
    have hse := gamma'_symEnc_real (m := tm) S g hReal hk32 hiv16
    refine ⟨by rw [gamma_symEnc_real (m := tm) S g hReal hk32 hiv16, hγk, hγiv, hγm], ?_⟩
    rw [hse]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hcov3 : ListCovers pts shapeFn (csK ++ csIv ++ csM)
        ((gamma' interp S g tk).memo ++ ((gamma' interp S g tiv).memo ++ (gamma' interp S g tm).memo)) := by
      rw [List.append_assoc]
      exact listCovers_append hck (listCovers_append hciv hcm)
    exact listCovers_cons
      ⟨by change aesCbcEncryptFast bsK bsIv bsM =
            aesCbcEncryptFast (gamma interp S g tk) (gamma interp S g tiv) (gamma interp S g tm)
          rw [hγk, hγiv, hγm],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
       fun h => Bool.noConfusion h⟩ hcov3
  | @trunc8 tag a ta hsh _ iha =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsA, csA⟩, ha, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγa, hca⟩ := iha ha
    have ht8 := gamma'_trunc8 interp S g ta
    refine ⟨by rw [gamma_trunc8, hγa], ?_⟩
    rw [ht8]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_cons
      ⟨by change bsA.take 8 = (gamma interp S g ta).take 8; rw [hγa],
       fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
       fun h => Bool.noConfusion h⟩ hca
  | @variant0 k tk v _ ihk =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsK, csK⟩, hk0, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγk, hck⟩ := ihk hk0
    have hv0 := gamma'_variant_pack interp S g tk v 0
    have ht0 : DY.Libsignal.Refinement.torsionShift interp (gamma' interp S g tk).bytes 0 =
        gamma interp S g tk := rfl
    refine ⟨by unfold gamma; rw [hv0]; dsimp only [node]; rw [ht0, hγk], ?_⟩
    rw [hv0]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_cons ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩ hck
    · rw [ht0, hγk]
    · rw [assumedInjective_variant]; intro h; cases h
  | @trWireKnown rk ct pq ver trk c pc tct tpq ev wireBytes hγw _ _ _ ihrk ihct ihpq =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨_, csRk⟩, hrk, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨_, csCt⟩, hct, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨_, csPq⟩, hpq, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨_, hcrk⟩ := ihrk hrk
    obtain ⟨_, hcct⟩ := ihct hct
    obtain ⟨_, hcpq⟩ := ihpq hpq
    have htw := gamma'_trWireMsg interp S g ver trk c pc tct tpq ev
    have hbytes_w : (gamma' interp S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev)).bytes =
        wireBytes := hγw
    rw [htw] at hbytes_w
    refine ⟨hγw, ?_⟩
    rw [htw]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hcov3 : ListCovers pts shapeFn (csRk ++ csCt ++ csPq)
        ((gamma' interp S g trk).memo ++
         ((gamma' interp S g tct).memo ++ (gamma' interp S g tpq).memo)) := by
      rw [List.append_assoc]
      exact listCovers_append hcrk (listCovers_append hcct hcpq)
    refine listCovers_cons ⟨hbytes_w.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩ hcov3
    rw [assumedInjective_trWireMsg]; intro h; cases h
  | @kemPk sk tsk pkBytes hγpk _ ihsk =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨_, csSk⟩, hs, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨_, hcsk⟩ := ihsk hs
    refine ⟨hγpk, ?_⟩
    rw [gamma'_kemPk]
    simpa [opaqueNode] using hcsk
  | @kemEncapFst tag pk e tpk te hsh _ _ ihpk ihe =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsPk, csPk⟩, hpk0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsE, csE⟩, he0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hlen
    rcases hb : kyber1024EncapsBounded defaultKyberFuel bsPk bsE with _ | ⟨ct, ss⟩ <;>
      rw [hb] at hev
    · cases hev
    · injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      obtain ⟨hγpk, hcpk⟩ := ihpk hpk0
      obtain ⟨hγe, hce⟩ := ihe he0
      have hpk1568 : (gamma interp S g tpk).length = 1568 := by rw [hγpk]; exact hlen.1
      have he32 : (gamma interp S g te).length = 32 := by rw [hγe]; exact hlen.2
      have hb' : kyber1024EncapsBounded defaultKyberFuel (gamma interp S g tpk)
          (gamma interp S g te) = some (ct, ss) := by rwa [hγpk, hγe]
      have hk1 := gamma'_kemEncap_fst_real S g hReal hpk1568 he32 hb'
      refine ⟨by unfold gamma; rw [hk1]; rfl, ?_⟩
      rw [hk1]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact listCovers_cons
        ⟨rfl, fun _ => rfl, fun hnz => by have := hsh hnz; rw [hk1] at this; exact this,
         fun h => Bool.noConfusion h⟩ (listCovers_append hcpk hce)
  | @kemEncapSnd tag pk e tpk te hsh _ _ ihpk ihe =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsPk, csPk⟩, hpk0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsE, csE⟩, he0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hlen
    rcases hb : kyber1024EncapsBounded defaultKyberFuel bsPk bsE with _ | ⟨ct, ss⟩ <;>
      rw [hb] at hev
    · cases hev
    · injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      obtain ⟨hγpk, hcpk⟩ := ihpk hpk0
      obtain ⟨hγe, hce⟩ := ihe he0
      have hpk1568 : (gamma interp S g tpk).length = 1568 := by rw [hγpk]; exact hlen.1
      have he32 : (gamma interp S g te).length = 32 := by rw [hγe]; exact hlen.2
      have hb' : kyber1024EncapsBounded defaultKyberFuel (gamma interp S g tpk)
          (gamma interp S g te) = some (ct, ss) := by rwa [hγpk, hγe]
      have hk2 := gamma'_kemEncap_snd_real S g hReal hpk1568 he32 hb'
      refine ⟨by unfold gamma; rw [hk2]; rfl, ?_⟩
      rw [hk2]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact listCovers_cons
        ⟨rfl, fun _ => rfl, fun hnz => by have := hsh hnz; rw [hk2] at this; exact this,
         fun h => Bool.noConfusion h⟩ (listCovers_append hcpk hce)
  | @kemRejKey sk ct tsk tct rejBytes hγrej _ _ ihsk ihct =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨_, csSk⟩, hsk0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨_, csCt⟩, hct0, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨_, hcsk⟩ := ihsk hsk0
    obtain ⟨_, hcct⟩ := ihct hct0
    have hkr := gamma'_kemRejKey interp S g tsk tct
    have hbytes_r : (gamma' interp S g (DY.PQKem.kemRejKey tsk tct)).bytes = rejBytes := hγrej
    rw [hkr] at hbytes_r
    refine ⟨hγrej, ?_⟩
    rw [hkr]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine listCovers_cons ⟨hbytes_r.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_append hcsk hcct)
    rw [assumedInjective_kemRejKey]; intro h; cases h
  | @spqrInit a p ta tp _ _ iha ihp =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsA, csA⟩, ha, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsP, csP⟩, hp, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγa, hca⟩ := iha ha
    obtain ⟨hγp, hcp⟩ := ihp hp
    have hsi := gamma'_spqrInit_real interp g hSpqr ta tp
    refine ⟨by unfold gamma; rw [hsi]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hγa, hγp], ?_⟩
    rw [hsi]
    simpa [opaqueNode] using listCovers_append hca hcp
  | @spqrChainKey a p i ta tp ti _ _ _ iha ihp ihi =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsA, csA⟩, ha, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsP, csP⟩, hp, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsI, csI⟩, hi, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγa, hca⟩ := iha ha
    obtain ⟨hγp, hcp⟩ := ihp hp
    obtain ⟨hγi, hci⟩ := ihi hi
    have hsc := gamma'_spqrChainKey_real interp g hSpqr ta tp ti
    refine ⟨by unfold gamma; rw [hsc]; dsimp only [spqrKeyNode, opaqueNode]
               rw [← gamma, ← gamma, ← gamma, hγa, hγp, hγi], ?_⟩
    rw [hsc]
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc]
    exact listCovers_append hca (listCovers_append hcp hci)
  | @spqrSendState st c tst tc _ _ ihst ihc =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSt, csSt⟩, hst0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsC, csC⟩, hc0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hok
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγst, hcst⟩ := ihst hst0
    obtain ⟨hγc, hcc⟩ := ihc hc0
    have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g tst)
        (gamma interp S g tc) = true := by rwa [hγst, hγc]
    have hss := gamma'_spqrSendState_real interp g hSpqr hok'
    refine ⟨by unfold gamma; rw [hss]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hγst, hγc], ?_⟩
    rw [hss]
    simpa [opaqueNode] using listCovers_append hcst hcc
  | @spqrSendKey st c tst tc _ _ ihst ihc =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSt, csSt⟩, hst0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsC, csC⟩, hc0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hok
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγst, hcst⟩ := ihst hst0
    obtain ⟨hγc, hcc⟩ := ihc hc0
    have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g tst)
        (gamma interp S g tc) = true := by rwa [hγst, hγc]
    have hsk := gamma'_spqrSendKey_real interp g hSpqr hok'
    refine ⟨by unfold gamma; rw [hsk]; dsimp only [spqrKeyNode, opaqueNode]
               rw [← gamma, ← gamma, hγst, hγc], ?_⟩
    rw [hsk]
    simpa [spqrKeyNode, opaqueNode] using listCovers_append hcst hcc
  | @spqrSendMsg st c tst tc _ _ ihst ihc =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSt, csSt⟩, hst0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsC, csC⟩, hc0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hok
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγst, hcst⟩ := ihst hst0
    obtain ⟨hγc, hcc⟩ := ihc hc0
    have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g tst)
        (gamma interp S g tc) = true := by rwa [hγst, hγc]
    have hsm := gamma'_spqrSendMsg_real interp g hSpqr hok'
    refine ⟨by unfold gamma; rw [hsm]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hγst, hγc], ?_⟩
    rw [hsm]
    simpa [opaqueNode] using listCovers_append hcst hcc
  | @spqrRecvState st m tst tm _ _ ihst ihm =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSt, csSt⟩, hst0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsM, csM⟩, hm0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hok
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγst, hcst⟩ := ihst hst0
    obtain ⟨hγm, hcm⟩ := ihm hm0
    have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S g tst)
        (gamma interp S g tm) = true := by rwa [hγst, hγm]
    have hrs := gamma'_spqrRecvState_real interp g hSpqr hok'
    refine ⟨by unfold gamma; rw [hrs]; dsimp only [opaqueNode]; rw [← gamma, ← gamma, hγst, hγm], ?_⟩
    rw [hrs]
    simpa [opaqueNode] using listCovers_append hcst hcm
  | @spqrRecvKey st m tst tm _ _ ihst ihm =>
    intro bs cs hev
    dsimp only [evalTmpl, Bind.bind] at hev
    obtain ⟨⟨bsSt, csSt⟩, hst0, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨⟨bsM, csM⟩, hm0, hev⟩ := Option.bind_eq_some_iff.mp hev
    split_ifs at hev with hok
    injection hev with hpair; injection hpair with hbs hcs; subst hbs hcs
    obtain ⟨hγst, hcst⟩ := ihst hst0
    obtain ⟨hγm, hcm⟩ := ihm hm0
    have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S g tst)
        (gamma interp S g tm) = true := by rwa [hγst, hγm]
    have hrk := gamma'_spqrRecvKey_real interp g hSpqr hok'
    refine ⟨by unfold gamma; rw [hrk]; dsimp only [spqrKeyNode, opaqueNode]
               rw [← gamma, ← gamma, hγst, hγm], ?_⟩
    rw [hrk]
    simpa [spqrKeyNode, opaqueNode] using listCovers_append hcst hcm

/-- Evaluates a list of `TermTmpl`s and collects all `CandEntry` records. -/
@[expose] def evalTmplList : List TermTmpl → Option (List CandEntry)
  | [] => some []
  | t :: ts => do
    let (_, cs) ← evalTmpl t
    let rest ← evalTmplList ts
    some (cs ++ rest)

theorem evalTmplList_sound {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) :
    ∀ {tmpls : List TermTmpl} {terms : List DY.Bytes} {cs : List CandEntry},
      List.Forall₂ (TmplDenotes interp S g pts shapeFn) tmpls terms →
      evalTmplList tmpls = some cs →
      ListCovers pts shapeFn cs (terms.flatMap fun t => (gamma' interp S g t).memo)
  | _, _, cs, .nil, hev => by
    injection hev with hcs; subst hcs; exact listCovers_nil _ _ _
  | tmpl :: tmpls, t :: terms, cs, .cons hden hrest, hev => by
    dsimp only [evalTmplList, Bind.bind] at hev
    obtain ⟨⟨_, cs₁⟩, ht, hev⟩ := Option.bind_eq_some_iff.mp hev
    obtain ⟨cs₂, hts, hev⟩ := Option.bind_eq_some_iff.mp hev
    injection hev with hcs; subst hcs
    exact listCovers_append
      ((evalTmpl_sound hc hReal hSpqr hden ht).2)
      (evalTmplList_sound hc hReal hSpqr hrest hts)

/-- Evaluates `(anchor1, anchor2)` template pairs into concrete suffix byte strings. -/
@[expose] def evalAnchorPairs : List (TermTmpl × TermTmpl) → Option (List HwBytes)
  | [] => some []
  | (a, s) :: rest => do
    let (bsA, _) ← evalTmpl a
    let (bsS, _) ← evalTmpl s
    let sfxs ← evalAnchorPairs rest
    some ((bsA ++ bsS) :: sfxs)

/-- End-to-end decidable template-based checker refuting `MemoCollisionOn`. -/
@[expose] def noTmplCollisionHsBool (newTmpls proxyTmpls : List TermTmpl)
    (anchorPairs : List (TermTmpl × TermTmpl)) : Bool :=
  match evalTmplList newTmpls, evalTmplList proxyTmpls, evalAnchorPairs anchorPairs with
  | some newCs, some proxyCs, some sfxs => noCandCollisionHsBool newCs proxyCs sfxs
  | _, _, _ => false

theorem not_memoCollisionOn_of_tmplHsBool {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes}
    {newTmpls proxyTmpls : List TermTmpl} {anchorPairs : List (TermTmpl × TermTmpl)}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hsts : storedStates r tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr = secrets)
    (hpts : plaintextTerms vis = visPts)
    (hNew : List.Forall₂ (TmplDenotes interp S g (visPts ++ newPts) shapeFn) newTmpls newTerms)
    (hProxy : List.Forall₂ (TmplDenotes interp S g (visPts ++ newPts) shapeFn) proxyTmpls
      (sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts))
    (hAnchors : List.Forall₂ (fun (p : TermTmpl × TermTmpl) ls =>
        TmplDenotes interp S g (visPts ++ newPts) shapeFn p.1 (stateAnchorPair ls).1 ∧
        TmplDenotes interp S g (visPts ++ newPts) shapeFn p.2 (stateAnchorPair ls).2)
      anchorPairs sts)
    (hb : noTmplCollisionHsBool newTmpls proxyTmpls anchorPairs = true) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold noTmplCollisionHsBool at hb
  rcases hn : evalTmplList newTmpls with _ | newCs <;> rw [hn] at hb <;> try cases hb
  rcases hp : evalTmplList proxyTmpls with _ | proxyCs <;> rw [hp] at hb <;> try cases hb
  rcases ha : evalAnchorPairs anchorPairs with _ | sfxs <;> rw [ha] at hb <;> try cases hb
  have hAnchMem : ∀ ls ∈ sts,
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) ∈
        sfxs := by
    clear hb hsts hProxy
    induction hAnchors generalizing sfxs with
    | nil => intro _ h; cases h
    | @cons pair ls0 pairs rest hp0 hrest ih =>
      rcases pair with ⟨aT, sT⟩
      dsimp only [evalAnchorPairs, Bind.bind] at ha
      obtain ⟨⟨bsA, _⟩, haT, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨bsS, _⟩, hsT, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨sfxsRest, hrestE, ha⟩ := Option.bind_eq_some_iff.mp ha
      injection ha with hsfxs; subst hsfxs
      intro ls hls
      rcases List.mem_cons.mp hls with rfl | hls'
      · rw [(evalTmpl_sound hc hReal hSpqr hp0.1 haT).1,
            (evalTmpl_sound hc hReal hSpqr hp0.2 hsT).1]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih sfxsRest hrestE ls hls')
  exact not_memoCollisionOn_of_candHsBool hsts hsends hsec hpts
    (evalTmplList_sound hc hReal hSpqr hNew hn)
    (evalTmplList_sound hc hReal hSpqr hProxy hp)
    hAnchMem hb

end Symbolic.BugInjection.Proofs.RealPrims.NoCollision
