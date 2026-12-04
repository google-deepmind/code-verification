/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import DyLeanLemmas.DY.Bytes.Basic

/-!
# `Ord`-Free `+Δ` Shift `MemoCollisionOnKeygen` & Receive-Path Refutations (`ShiftLiftNoOrd`)

Eliminates `NoDhFlip` (which depends on the opaque `Ord DY.Bytes` instance) and
`shiftMemoTermOkBool` (which depends on the opaque `DY.Bytes.rec`) from `+Δ` shift proofs:

1. `ShiftTermOk t`: `Ord`-free structural precondition (`DhNormalized ∧ NoOpaqueInDh ∧
   StrictShiftSafe ∧ NoRand11_17`) with complete constructors for all 23 `DY.Bytes` constructors
   and Signal/TripleRatchet/PQXDH combinators;
2. `DhFlipKeysOk P t`: tracks the secret keys `sk` inside `Dh.SubF { pk := dhPk _, sk }` subterms
   structurally (exact equivalence with `∀ b ∈ dhSkSubterms t, P b`), with all 23 unfolding
   equations and zero-`Ord` constructor `dhFlipKeysOk_dh` / `dhFlipKeysOk_agree`;
3. `gamma'_memo_shiftTerm_dhKeys`: 3-way memo decomposition (`M1` legacy image, `M2` timestamp-16
   Kyber seed, `M3` flipped `dhPk s` for `s ∈ dhKeys`) built directly on
   `ShiftLiftGamma.gamma'_memo_shiftTerm`;
4. `DhKeysDisjoint` plus turnkey builders `dhKeysDisjoint_of_listCovers`,
   `dhKeysDisjoint_of_safeEntry`, `dhKeysDisjoint_of_safeEntry_proxy`, and
   `dhKeysDisjoint_of_bytesBool`;
5. Drop-in `*_noOrd` wrappers for `ShiftLiftMemo` and `ShiftLiftNoCol`:
   `not_memoCollisionOnKeygen_of_shift_noOrd`, `not_recvCollisionOnKeygen_of_shift_noOrd`,
   `not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd`, and
   `not_stepReadsCollision_{bobStart,decrypt,decryptSkipped}_of_shift_noOrd`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd

open scoped DY.Libsignal.Composed

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.PQXDH
  (PQXDHState agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain findRecvChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte parseTrSignalMsg recvHalfStep
   skippedSeeds trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Ghost GhostAndSemMatchSetup KyberMismatchOn
   MemoCollisionOn OpaqueSymbolSemantics PreKeyRep ProtocolSetup RecvCollisionOn Step TrialCtx
   VisEntry assumedInjective availableStates bobTrials concretizeConcat concretizeDhPk
   concretizeLit concretizeRandom gamma gamma' litOf node ofByteArray ownKeys plaintextTerms
   prefixTerms principalTerms pubBytes randTerm setupTrace storedSecrets storedStates trialTerms
   whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches KeygenSetup MemoCollisionOnKeygen RealPrimsMatchKg RecvCollisionOnKeygen
   StepReadsCollisionOnKeygen assumedInjectiveKg bobTrialsKeygen keygenLrKyberSeed plaintextTermsKg
   prefixTermsKeygen principalTermsKeygen realOpaqueSem setupTraceN storedStatesN trialTermsKg
   whisperTrialsKeygen)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers candPairSafe noCandCollisionHsBool)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq
   trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open Symbolic.Swarm.CREF.TR (setupPublic_eq setupSecret_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind rec_eq_concretizeAll)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta gamma'_patchInterpForKeygen patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe Transparent dhNormalized_concat dhNormalized_dh
   dhNormalized_dhPk dhNormalized_dh_pack dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk
   dhNormalized_kemRej dhNormalized_kemSS dhNormalized_lit dhNormalized_randTerm dhNormalized_sign
   dhNormalized_spqrChainKey dhNormalized_spqrInit dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt
   dhNormalized_spqrSendKey dhNormalized_spqrSendMsg dhNormalized_spqrSendSt dhNormalized_sym
   dhNormalized_trWire dhNormalized_trunc dhNormalized_var dhNormalized_vk dhSkSubterms
   dhSkSubterms_concat dhSkSubterms_dhPk dhSkSubterms_dh_pack dhSkSubterms_kdf
   dhSkSubterms_kemEncap dhSkSubterms_kemPk dhSkSubterms_kemRej dhSkSubterms_kemSS
   dhSkSubterms_lit dhSkSubterms_rand dhSkSubterms_sign dhSkSubterms_spqrChainKey
   dhSkSubterms_spqrInit dhSkSubterms_spqrRecvKey dhSkSubterms_spqrRecvSt dhSkSubterms_spqrSendKey
   dhSkSubterms_spqrSendMsg dhSkSubterms_spqrSendSt dhSkSubterms_sym dhSkSubterms_trWire
   dhSkSubterms_trunc dhSkSubterms_var dhSkSubterms_vk gamma'_shape_of_transparent mapRandIdx_dhPk
   noOpaqueInDh_concat noOpaqueInDh_dh noOpaqueInDh_dhPk noOpaqueInDh_dh_pack noOpaqueInDh_kdf
   noOpaqueInDh_kemEncap noOpaqueInDh_kemPk noOpaqueInDh_kemRej noOpaqueInDh_kemSS noOpaqueInDh_lit
   noOpaqueInDh_randTerm noOpaqueInDh_sign noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit
   noOpaqueInDh_spqrRecvKey noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey
   noOpaqueInDh_spqrSendMsg noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire
   noOpaqueInDh_trunc noOpaqueInDh_var noOpaqueInDh_vk noRand11_17_concat noRand11_17_dh
   noRand11_17_dhPk noRand11_17_dh_pack noRand11_17_kdf noRand11_17_kemEncap noRand11_17_kemPk
   noRand11_17_kemRej noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm noRand11_17_sign
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym
   noRand11_17_trWire noRand11_17_trunc noRand11_17_var noRand11_17_vk shiftGhost shiftIdx
   shiftTRSignalMsg shiftTerm shiftSafe_dhPk shiftSafe_dh_pack shiftSafe_sign
   shiftSafe_spqrChainKey shiftSafe_spqrInit shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt
   shiftSafe_spqrSendKey shiftSafe_spqrSendMsg shiftSafe_spqrSendSt shiftSafe_trWire
   shiftSafe_var transparent_dhPk transparent_var)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (gamma'_memo_shiftTerm gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_agree dhNormalized_chainKeyAt dhNormalized_createChain
   dhNormalized_kdfCk dhNormalized_normalizeX25519Key dhNormalized_parseTrSignalMsg
   dhNormalized_pqxdhIkm dhNormalized_pqxdhKdf dhNormalized_serializedIk dhNormalized_spqrRecv
   dhNormalized_spqrSend shiftLocalTR shiftStep shiftTerm_attackerKnows shiftTraceRel_storedStates
   shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe TraceShiftSafe assumedInjectiveKg_shiftTerm
   shiftTerm_parseTrSignalMsg_of_macLenOk strictShiftSafe_agree strictShiftSafe_chainKeyAt
   strictShiftSafe_concat strictShiftSafe_createChain strictShiftSafe_dh strictShiftSafe_dhPk
   strictShiftSafe_kdf strictShiftSafe_kdfCk strictShiftSafe_kemDecap strictShiftSafe_kemEncap
   strictShiftSafe_kemPk_16 strictShiftSafe_kemRej_16 strictShiftSafe_kemSS strictShiftSafe_lit
   strictShiftSafe_normalizeX25519Key strictShiftSafe_parseTrSignalMsg strictShiftSafe_pqxdhIkm
   strictShiftSafe_pqxdhKdf strictShiftSafe_randTerm strictShiftSafe_serializedIk
   strictShiftSafe_spqrInit strictShiftSafe_spqrRecv strictShiftSafe_spqrSend strictShiftSafe_sym
   strictShiftSafe_symDec strictShiftSafe_to_shiftSafe strictShiftSafe_trunc strictShiftSafe_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint ShiftMemoTermOk gamma'_memo_shiftTerm_noFlip pqxdhSerNameBytes_eq_shift
   shiftExtraLeavesBytesDisjointBool shiftExtraLeavesDisjointBool shiftExtraLeavesKg
   shiftPqxdhSerNameBytes stateAnchorPair_shiftLocalTR storedSecretsKg_decomp
   trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (TrialCtxOk bobTrialsKeygen_eq_map_shift not_kyberMismatchOnKeygen_of_shift
   not_macTagForgeryOrCollisionKg_of_shift not_stepReadsCollision_bobStart_of_shift
   not_stepReadsCollision_decryptSkipped_of_shift not_stepReadsCollision_decrypt_of_shift
   shiftPreKeyRep trialTermsKg_eq_map_shift whisperTrialsKeygen_eq_map_shift)

/-! ## 1. `Ord`-Free Structural Precondition `ShiftTermOk` -/

/-- `Ord`-free structural precondition for `gamma'_memo_shiftTerm_dhKeys` (no `NoDhFlip`, no
`L₀`/`Δ` parameters). -/
@[expose] def ShiftTermOk (t : DY.Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ StrictShiftSafe t ∧ NoRand11_17 t

theorem shiftTermOk_of_shiftMemoTermOk {L₀ Δ : Nat} {t : DY.Bytes}
    (h : ShiftMemoTermOk L₀ Δ t) : ShiftTermOk t :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem shiftTermOk_randTerm_of_ok {ts sz : Nat}
    (h : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    ShiftTermOk (randTerm ts sz) := by
  refine ⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz,
    strictShiftSafe_randTerm (Or.inr h), ?_⟩
  exact (noRand11_17_randTerm ts sz).mpr fun ⟨h1, h2⟩ =>
    h ⟨by rcases h1 with rfl | rfl <;> omega, h2⟩

theorem shiftTermOk_randTerm_of_ge18 {ts sz : Nat} (hge : 18 ≤ ts) :
    ShiftTermOk (randTerm ts sz) :=
  shiftTermOk_randTerm_of_ok (by omega)

theorem shiftTermOk_randTerm_zero (ts : Nat) : ShiftTermOk (randTerm ts 0) :=
  shiftTermOk_randTerm_of_ok (by omega)

theorem shiftTermOk_lit (b : ByteArray) : ShiftTermOk (DY.Literal.literalToBytes b) :=
  ⟨dhNormalized_lit b, noOpaqueInDh_lit b, strictShiftSafe_lit b, noRand11_17_lit b⟩

theorem shiftTermOk_litOf (v : HwBytes) : ShiftTermOk (litOf v) :=
  shiftTermOk_lit _

theorem shiftTermOk_lit_str (s : String) : ShiftTermOk (lit s) :=
  shiftTermOk_lit _

theorem shiftTermOk_litByte (b : UInt8) : ShiftTermOk (litByte b) :=
  shiftTermOk_lit _

theorem shiftTermOk_concat_iff {l r : DY.Bytes} :
    ShiftTermOk (DY.Concat.concat l r) ↔ ShiftTermOk l ∧ ShiftTermOk r := by
  unfold ShiftTermOk
  rw [dhNormalized_concat, noOpaqueInDh_concat, strictShiftSafe_concat, noRand11_17_concat]
  tauto

theorem shiftTermOk_concat {l r : DY.Bytes} (hl : ShiftTermOk l) (hr : ShiftTermOk r) :
    ShiftTermOk (DY.Concat.concat l r) :=
  shiftTermOk_concat_iff.mpr ⟨hl, hr⟩

theorem shiftTermOk_dhPk_iff {s : DY.Bytes} :
    ShiftTermOk (DY.DiffieHellman.dhPk s) ↔ ShiftTermOk s := by
  unfold ShiftTermOk
  rw [dhNormalized_dhPk, noOpaqueInDh_dhPk, strictShiftSafe_dhPk, noRand11_17_dhPk]

theorem shiftTermOk_dhPk {s : DY.Bytes} (hs : ShiftTermOk s) :
    ShiftTermOk (DY.DiffieHellman.dhPk s) :=
  shiftTermOk_dhPk_iff.mpr hs

theorem shiftTermOk_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes}
    (hord : ∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s)
    (htr : ∀ a, x.pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent x.sk)
    (hpk : ShiftTermOk x.pk) (hsk : ShiftTermOk x.sk) :
    ShiftTermOk x.pack :=
  ⟨dhNormalized_dh_pack.mpr ⟨hord, hpk.1, hsk.1⟩,
   noOpaqueInDh_dh_pack.mpr ⟨htr, hpk.2.1, hsk.2.1⟩,
   fun i ks g => (shiftSafe_dh_pack i ks g).mpr ⟨hpk.2.2.1 i ks g, hsk.2.2.1 i ks g⟩,
   noRand11_17_dh_pack.mpr ⟨hpk.2.2.2, hsk.2.2.2⟩⟩

/-- Zero-`Ord` `ShiftTermOk` constructor for `DY.DiffieHellman.dh pk sk`. -/
theorem shiftTermOk_dh {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htr : ∀ a, pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent sk) :
    ShiftTermOk (DY.DiffieHellman.dh pk sk) :=
  ⟨dhNormalized_dh hpk.1 hsk.1,
   noOpaqueInDh_dh hpk.2.1 hsk.2.1 htr,
   strictShiftSafe_dh hpk.2.2.1 hsk.2.2.1,
   noRand11_17_dh hpk.2.2.2 hsk.2.2.2⟩

theorem shiftTermOk_dh_of_transparent {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htpk : Transparent pk) (htsk : Transparent sk) :
    ShiftTermOk (DY.DiffieHellman.dh pk sk) :=
  shiftTermOk_dh hpk hsk fun _ ha => ⟨transparent_dhPk.mp (ha ▸ htpk), htsk⟩

private theorem transparent_normalizeX25519Key {t : DY.Bytes} (ht : Transparent t) :
    Transparent (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, transparent_var] at ht; exact ht

private theorem noOpaqueInDh_normalizeX25519Key {t : DY.Bytes} (ht : NoOpaqueInDh t) :
    NoOpaqueInDh (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, noOpaqueInDh_var] at ht; exact ht

private theorem noRand11_17_normalizeX25519Key {t : DY.Bytes} (ht : NoRand11_17 t) :
    NoRand11_17 (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, noRand11_17_var] at ht; exact ht

theorem shiftTermOk_normalizeX25519Key {t : DY.Bytes} (ht : ShiftTermOk t) :
    ShiftTermOk (DY.X25519.normalizeX25519Key t) :=
  ⟨dhNormalized_normalizeX25519Key ht.1,
   noOpaqueInDh_normalizeX25519Key ht.2.1,
   strictShiftSafe_normalizeX25519Key ht.2.2.1,
   noRand11_17_normalizeX25519Key ht.2.2.2⟩

/-- Zero-`Ord` `ShiftTermOk` constructor for `DY.X25519.agree pk sk`. -/
theorem shiftTermOk_agree {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htr : ∀ a, DY.X25519.normalizeX25519Key pk = DY.DiffieHellman.dhPk a →
      Transparent a ∧ Transparent sk) :
    ShiftTermOk (agree pk sk) :=
  shiftTermOk_dh (shiftTermOk_normalizeX25519Key hpk) hsk htr

theorem shiftTermOk_agree_of_transparent {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htpk : Transparent pk) (htsk : Transparent sk) :
    ShiftTermOk (agree pk sk) :=
  shiftTermOk_dh_of_transparent (shiftTermOk_normalizeX25519Key hpk) hsk
    (transparent_normalizeX25519Key htpk) htsk

theorem shiftTermOk_kdf {a b : DY.Bytes} (ha : ShiftTermOk a) (hb : ShiftTermOk b) :
    ShiftTermOk (DY.KdfExtract.kdfExtract a b) :=
  ⟨dhNormalized_kdf.mpr ⟨ha.1, hb.1⟩,
   noOpaqueInDh_kdf.mpr ⟨ha.2.1, hb.2.1⟩,
   strictShiftSafe_kdf.mpr ⟨ha.2.2.1, hb.2.2.1⟩,
   noRand11_17_kdf.mpr ⟨ha.2.2.2, hb.2.2.2⟩⟩

theorem shiftTermOk_sym {k iv m : DY.Bytes}
    (hk : ShiftTermOk k) (hiv : ShiftTermOk iv) (hm : ShiftTermOk m) :
    ShiftTermOk (DY.SymEnc.symEnc k iv m) :=
  ⟨dhNormalized_sym.mpr ⟨hk.1, hiv.1, hm.1⟩,
   noOpaqueInDh_sym.mpr ⟨hk.2.1, hiv.2.1, hm.2.1⟩,
   strictShiftSafe_sym.mpr ⟨hk.2.2.1, hiv.2.2.1, hm.2.2.1⟩,
   noRand11_17_sym.mpr ⟨hk.2.2.2, hiv.2.2.2, hm.2.2.2⟩⟩

theorem shiftTermOk_symDec {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : ShiftTermOk ct) : ShiftTermOk pt := by
  have heq : ct = DY.SymEnc.symEnc k iv pt := DY.SymEnc.symDec_eq_some k iv ct pt hdec
  rw [heq] at hct
  exact ⟨(dhNormalized_sym.mp hct.1).2.2,
         (noOpaqueInDh_sym.mp hct.2.1).2.2,
         strictShiftSafe_symDec hdec (heq ▸ hct.2.2.1),
         (noRand11_17_sym.mp hct.2.2.2).2.2⟩

theorem shiftTermOk_trunc {a : DY.Bytes} (ha : ShiftTermOk a) :
    ShiftTermOk (DY.Trunc.trunc8 a) :=
  ⟨dhNormalized_trunc.mpr ha.1,
   noOpaqueInDh_trunc.mpr ha.2.1,
   strictShiftSafe_trunc.mpr ha.2.2.1,
   noRand11_17_trunc.mpr ha.2.2.2⟩

theorem shiftTermOk_var {x : DY.X25519.Variant.SubF DY.Bytes} (hk : ShiftTermOk x.key) :
    ShiftTermOk x.pack :=
  ⟨dhNormalized_var.mpr hk.1,
   noOpaqueInDh_var.mpr hk.2.1,
   fun i ks g => (shiftSafe_var i ks g).mpr (hk.2.2.1 i ks g),
   noRand11_17_var.mpr hk.2.2.2⟩

theorem shiftTermOk_kemPk_16 : ShiftTermOk (DY.PQKem.kemPk (randTerm 16 64)) :=
  ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64),
   noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm 16 64),
   strictShiftSafe_kemPk_16,
   noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by omega))⟩

theorem shiftTermOk_kemEncap {pk e : DY.Bytes} (hpk : ShiftTermOk pk) (he : ShiftTermOk e) :
    ShiftTermOk (DY.PQKem.kemEncap pk e).1 :=
  ⟨(dhNormalized_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1, he.1⟩,
   (noOpaqueInDh_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.2.1, he.2.1⟩,
   strictShiftSafe_kemEncap hpk.2.2.1 he.2.2.1,
   (noRand11_17_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.2.2.2, he.2.2.2⟩⟩

theorem shiftTermOk_kemSS {pk e : DY.Bytes} (hpk : ShiftTermOk pk) (he : ShiftTermOk e) :
    ShiftTermOk (DY.PQKem.kemEncap pk e).2 :=
  ⟨(dhNormalized_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1, he.1⟩,
   (noOpaqueInDh_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.2.1, he.2.1⟩,
   strictShiftSafe_kemSS hpk.2.2.1 he.2.2.1,
   (noRand11_17_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.2.2.2, he.2.2.2⟩⟩

theorem shiftTermOk_kemRej_16 {ct : DY.Bytes} (hct : ShiftTermOk ct) :
    ShiftTermOk (DY.PQKem.kemRejKey (randTerm 16 64) ct) :=
  ⟨(dhNormalized_kemRej (x := { sk := randTerm 16 64, cipher := ct })).mpr
     ⟨dhNormalized_randTerm 16 64, hct.1⟩,
   (noOpaqueInDh_kemRej (x := { sk := randTerm 16 64, cipher := ct })).mpr
     ⟨noOpaqueInDh_randTerm 16 64, hct.2.1⟩,
   strictShiftSafe_kemRej_16 hct.2.2.1,
   (noRand11_17_kemRej (x := { sk := randTerm 16 64, cipher := ct })).mpr
     ⟨(noRand11_17_randTerm 16 64).mpr (by omega), hct.2.2.2⟩⟩

theorem shiftTermOk_kemDecap {sk ct ss : DY.Bytes}
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : ShiftTermOk ct) :
    ShiftTermOk ss := by
  have hss_s : StrictShiftSafe ss := strictShiftSafe_kemDecap hdec hct.2.2.1
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hdec
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec; dsimp only at hdec
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at hdec; cases hdec
    | some p =>
      rw [hv2] at hdec; dsimp only at hdec
      split at hdec
      · injection hdec with hss; subst hss
        have hct' := hct
        rw [← hp] at hct'
        exact ⟨(dhNormalized_kemSS (x := { pk := x.pk, entropy := x.entropy })).mpr
                 (dhNormalized_kemEncap.mp hct'.1),
               (noOpaqueInDh_kemSS (x := { pk := x.pk, entropy := x.entropy })).mpr
                 (noOpaqueInDh_kemEncap.mp hct'.2.1),
               hss_s,
               (noRand11_17_kemSS (x := { pk := x.pk, entropy := x.entropy })).mpr
                 (noRand11_17_kemEncap.mp hct'.2.2.2)⟩
      · cases hdec

theorem shiftTermOk_vk {s : DY.Bytes} (hs : ShiftTermOk s) :
    ShiftTermOk (DY.Signature.vk s) :=
  ⟨dhNormalized_vk.mpr hs.1,
   noOpaqueInDh_vk.mpr hs.2.1,
   strictShiftSafe_vk hs.2.2.1,
   noRand11_17_vk.mpr hs.2.2.2⟩

theorem shiftTermOk_sign {sk nonce msg : DY.Bytes}
    (hsk : ShiftTermOk sk) (hn : ShiftTermOk nonce) (hm : ShiftTermOk msg)
    (hne : ∀ i ks g,
      gamma i (bridgeSem i ks) g nonce ≠ fillFresh 11 64 ∧
      gamma i (bridgeSem i ks) g nonce ≠ fillFresh 17 64) :
    ShiftTermOk (DY.Signature.sign sk nonce msg) :=
  ⟨(dhNormalized_sign (x := { sk, nonce, msg })).mpr ⟨hsk.1, hn.1, hm.1⟩,
   (noOpaqueInDh_sign (x := { sk, nonce, msg })).mpr ⟨hsk.2.1, hn.2.1, hm.2.1⟩,
   fun i ks g => (shiftSafe_sign i ks g (x := { sk, nonce, msg })).mpr
     ⟨hsk.2.2.1 i ks g, Or.inr (Or.inr ⟨hn.2.2.1 i ks g, (hne i ks g).1, (hne i ks g).2⟩),
      hm.2.2.1 i ks g⟩,
   (noRand11_17_sign (x := { sk, nonce, msg })).mpr ⟨hsk.2.2.2, hn.2.2.2, hm.2.2.2⟩⟩

theorem shiftTermOk_spqrInit {a p : DY.Bytes} (ha : ShiftTermOk a) (hp : ShiftTermOk p) :
    ShiftTermOk (DY.Spqr.spqrInit a p) :=
  ⟨(dhNormalized_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.1, hp.1⟩,
   (noOpaqueInDh_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.2.1, hp.2.1⟩,
   strictShiftSafe_spqrInit ha.2.2.1 hp.2.2.1,
   (noRand11_17_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.2.2.2, hp.2.2.2⟩⟩

theorem shiftTermOk_spqrSendSt {st coins : DY.Bytes}
    (hst : ShiftTermOk st) (hc : ShiftTermOk coins) :
    ShiftTermOk (({ st, coins } : DY.Spqr.SendState.SubF DY.Bytes).pack) :=
  ⟨dhNormalized_spqrSendSt.mpr ⟨hst.1, hc.1⟩,
   noOpaqueInDh_spqrSendSt.mpr ⟨hst.2.1, hc.2.1⟩,
   fun i ks g => (shiftSafe_spqrSendSt i ks g).mpr ⟨hst.2.2.1 i ks g, hc.2.2.1 i ks g⟩,
   noRand11_17_spqrSendSt.mpr ⟨hst.2.2.2, hc.2.2.2⟩⟩

theorem shiftTermOk_spqrSendKey {st coins : DY.Bytes}
    (hst : ShiftTermOk st) (hc : ShiftTermOk coins) :
    ShiftTermOk (({ st, coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack) :=
  ⟨dhNormalized_spqrSendKey.mpr ⟨hst.1, hc.1⟩,
   noOpaqueInDh_spqrSendKey.mpr ⟨hst.2.1, hc.2.1⟩,
   fun i ks g => (shiftSafe_spqrSendKey i ks g).mpr ⟨hst.2.2.1 i ks g, hc.2.2.1 i ks g⟩,
   noRand11_17_spqrSendKey.mpr ⟨hst.2.2.2, hc.2.2.2⟩⟩

theorem shiftTermOk_spqrSendMsg {st coins : DY.Bytes}
    (hst : ShiftTermOk st) (hc : ShiftTermOk coins) :
    ShiftTermOk (({ st, coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) :=
  ⟨dhNormalized_spqrSendMsg.mpr ⟨hst.1, hc.1⟩,
   noOpaqueInDh_spqrSendMsg.mpr ⟨hst.2.1, hc.2.1⟩,
   fun i ks g => (shiftSafe_spqrSendMsg i ks g).mpr ⟨hst.2.2.1 i ks g, hc.2.2.1 i ks g⟩,
   noRand11_17_spqrSendMsg.mpr ⟨hst.2.2.2, hc.2.2.2⟩⟩

theorem shiftTermOk_spqrRecvSt {st msg : DY.Bytes}
    (hst : ShiftTermOk st) (hm : ShiftTermOk msg) :
    ShiftTermOk (({ st, msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) :=
  ⟨dhNormalized_spqrRecvSt.mpr ⟨hst.1, hm.1⟩,
   noOpaqueInDh_spqrRecvSt.mpr ⟨hst.2.1, hm.2.1⟩,
   fun i ks g => (shiftSafe_spqrRecvSt i ks g).mpr ⟨hst.2.2.1 i ks g, hm.2.2.1 i ks g⟩,
   noRand11_17_spqrRecvSt.mpr ⟨hst.2.2.2, hm.2.2.2⟩⟩

theorem shiftTermOk_spqrRecvKey {st msg : DY.Bytes}
    (hst : ShiftTermOk st) (hm : ShiftTermOk msg) :
    ShiftTermOk (({ st, msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) :=
  ⟨dhNormalized_spqrRecvKey.mpr ⟨hst.1, hm.1⟩,
   noOpaqueInDh_spqrRecvKey.mpr ⟨hst.2.1, hm.2.1⟩,
   fun i ks g => (shiftSafe_spqrRecvKey i ks g).mpr ⟨hst.2.2.1 i ks g, hm.2.2.1 i ks g⟩,
   noRand11_17_spqrRecvKey.mpr ⟨hst.2.2.2, hm.2.2.2⟩⟩

theorem shiftTermOk_spqrChainKey {a p i : DY.Bytes}
    (ha : ShiftTermOk a) (hp : ShiftTermOk p) (hi : ShiftTermOk i) :
    ShiftTermOk (DY.Spqr.spqrChainKey a p i) :=
  ⟨(dhNormalized_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr
     ⟨ha.1, hp.1, hi.1⟩,
   (noOpaqueInDh_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr
     ⟨ha.2.1, hp.2.1, hi.2.1⟩,
   fun interp ks g =>
     (shiftSafe_spqrChainKey interp ks g (x := { authKey := a, params := p, idx := i })).mpr
       ⟨ha.2.2.1 interp ks g, hp.2.2.1 interp ks g, hi.2.2.1 interp ks g⟩,
   (noRand11_17_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr
     ⟨ha.2.2.2, hp.2.2.2, hi.2.2.2⟩⟩

theorem shiftTermOk_spqrSend {st coins : DY.Bytes}
    (h1 : ShiftTermOk st) (h2 : ShiftTermOk coins) :
    ShiftTermOk (DY.Spqr.spqrSend st coins).1 ∧
    ShiftTermOk (DY.Spqr.spqrSend st coins).2.1 ∧
    ShiftTermOk (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨shiftTermOk_spqrSendSt h1 h2, ?_, shiftTermOk_spqrSendMsg h1 h2⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact shiftTermOk_spqrSendKey h1 h2
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at h1
    have h1a : ShiftTermOk x.authKey :=
      ⟨(dhNormalized_spqrInit.mp h1.1).1, (noOpaqueInDh_spqrInit.mp h1.2.1).1,
       fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h1.2.2.1 i ks g)).1,
       (noRand11_17_spqrInit.mp h1.2.2.2).1⟩
    have h1p : ShiftTermOk x.params :=
      ⟨(dhNormalized_spqrInit.mp h1.1).2, (noOpaqueInDh_spqrInit.mp h1.2.1).2,
       fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h1.2.2.1 i ks g)).2,
       (noRand11_17_spqrInit.mp h1.2.2.2).2⟩
    exact shiftTermOk_spqrChainKey h1a h1p (shiftTermOk_lit _)

theorem shiftTermOk_spqrRecv {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (h1 : ShiftTermOk st) (h2 : ShiftTermOk msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    ShiftTermOk r.1 ∧ ShiftTermOk r.2 := by
  unfold DY.Spqr.spqrRecv at hr
  split at hr
  · cases hr
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hr; injection hr with hr; subst hr
      exact ⟨shiftTermOk_spqrRecvSt h1 h2, shiftTermOk_spqrRecvKey h1 h2⟩
    | some x =>
      rw [hv] at hr; dsimp only at hr
      have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
      rw [hv] at hp
      have h1x : ShiftTermOk x.authKey := by
        have h1' := h1; rw [← hp] at h1'
        exact ⟨(dhNormalized_spqrInit.mp h1'.1).1, (noOpaqueInDh_spqrInit.mp h1'.2.1).1,
          fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h1'.2.2.1 i ks g)).1,
          (noRand11_17_spqrInit.mp h1'.2.2.2).1⟩
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at hr; cases hr
      | some dir =>
        rw [hd] at hr; dsimp only at hr; split at hr
        · injection hr with hr; subst hr
          exact ⟨shiftTermOk_spqrRecvSt h1 h2, shiftTermOk_lit _⟩
        · injection hr with hr; subst hr
          exact ⟨shiftTermOk_spqrRecvSt h1 h2,
                 shiftTermOk_spqrChainKey h1x (shiftTermOk_lit _) (shiftTermOk_lit _)⟩

theorem shiftTermOk_trWire {x : DY.TrWire.TrWireMsg.SubF DY.Bytes}
    (hrk : ShiftTermOk x.senderRatchetKey)
    (hct : ShiftTermOk x.ciphertext)
    (hpq : ShiftTermOk x.pqRatchet) :
    ShiftTermOk x.pack :=
  ⟨dhNormalized_trWire.mpr ⟨hrk.1, hct.1, hpq.1⟩,
   noOpaqueInDh_trWire.mpr ⟨hrk.2.1, hct.2.1, hpq.2.1⟩,
   fun i ks g => (shiftSafe_trWire i ks g).mpr
     ⟨hrk.2.2.1 i ks g, hct.2.2.1 i ks g, hpq.2.2.1 i ks g⟩,
   noRand11_17_trWire.mpr ⟨hrk.2.2.2, hct.2.2.2, hpq.2.2.2⟩⟩

theorem shiftTermOk_trWireMsg (v : UInt8) {rk : DY.Bytes} (c pc : UInt32) {ct pq : DY.Bytes}
    (ev : DY.TrWire.EncodingVariation)
    (hrk : ShiftTermOk rk) (hct : ShiftTermOk ct) (hpq : ShiftTermOk pq) :
    ShiftTermOk (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  shiftTermOk_trWire
    (x := { version := v, senderRatchetKey := rk, counter := c, previousCounter := pc,
            ciphertext := ct, pqRatchet := pq, encodingVariation := ev }) hrk hct hpq

/-! ### Signal / TripleRatchet / PQXDH Combinators for `ShiftTermOk` -/

theorem shiftTermOk_encodeEC {k : DY.Bytes} (hk : ShiftTermOk k) : ShiftTermOk (encodeEC k) :=
  shiftTermOk_concat (shiftTermOk_litByte _) hk

theorem shiftTermOk_encodeKEM {k : DY.Bytes} (hk : ShiftTermOk k) : ShiftTermOk (encodeKEM k) :=
  shiftTermOk_concat (shiftTermOk_litByte _) hk

theorem shiftTermOk_serializedIk {k : DY.Bytes} (hk : ShiftTermOk k) :
    ShiftTermOk (serializedIk k) :=
  shiftTermOk_encodeEC hk

theorem shiftTermOk_hmac {k d : DY.Bytes} (hk : ShiftTermOk k) (hd : ShiftTermOk d) :
    ShiftTermOk (hmac k d) :=
  shiftTermOk_kdf hk hd

theorem shiftTermOk_hkdfBlock1 {prk info : DY.Bytes}
    (hp : ShiftTermOk prk) (hi : ShiftTermOk info) :
    ShiftTermOk (hkdfBlock1 prk info) :=
  shiftTermOk_hmac hp (shiftTermOk_concat hi (shiftTermOk_litByte _))

theorem shiftTermOk_hkdfBlock2 {prk info : DY.Bytes}
    (hp : ShiftTermOk prk) (hi : ShiftTermOk info) :
    ShiftTermOk (hkdfBlock2 prk info) :=
  shiftTermOk_hmac hp
    (shiftTermOk_concat (shiftTermOk_hkdfBlock1 hp hi)
      (shiftTermOk_concat hi (shiftTermOk_litByte _)))

theorem shiftTermOk_hkdfBlock3 {prk info : DY.Bytes}
    (hp : ShiftTermOk prk) (hi : ShiftTermOk info) :
    ShiftTermOk (hkdfBlock3 prk info) :=
  shiftTermOk_hmac hp
    (shiftTermOk_concat (shiftTermOk_hkdfBlock2 hp hi)
      (shiftTermOk_concat hi (shiftTermOk_litByte _)))

theorem shiftTermOk_pqxdhIkm {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : ShiftTermOk d1) (h2 : ShiftTermOk d2) (h3 : ShiftTermOk d3)
    (h4 : ∀ x, d4 = some x → ShiftTermOk x) (hss : ShiftTermOk ss) :
    ShiftTermOk (pqxdhIkm d1 d2 d3 d4 ss) := by
  unfold pqxdhIkm
  cases d4 with
  | none =>
    exact shiftTermOk_concat (shiftTermOk_lit _)
      (shiftTermOk_concat h1 (shiftTermOk_concat h2 (shiftTermOk_concat h3 hss)))
  | some x =>
    exact shiftTermOk_concat (shiftTermOk_lit _)
      (shiftTermOk_concat h1 (shiftTermOk_concat h2
        (shiftTermOk_concat h3 (shiftTermOk_concat (h4 x rfl) hss))))

theorem shiftTermOk_pqxdhKdf {ikm : DY.Bytes} (h : ShiftTermOk ikm) :
    ShiftTermOk (pqxdhKdf ikm).rk ∧
    ShiftTermOk (pqxdhKdf ikm).ck ∧
    ShiftTermOk (pqxdhKdf ikm).pqr := by
  have hprk : ShiftTermOk (hmac DY.Libsignal.PQXDH.zeroSalt ikm) :=
    shiftTermOk_hmac (shiftTermOk_lit _) h
  exact ⟨shiftTermOk_hkdfBlock1 hprk (shiftTermOk_lit _),
         shiftTermOk_hkdfBlock2 hprk (shiftTermOk_lit _),
         shiftTermOk_hkdfBlock3 hprk (shiftTermOk_lit _)⟩

theorem shiftTermOk_kdfCk {ck : DY.Bytes} (h : ShiftTermOk ck) :
    ShiftTermOk (kdfCk ck).1 ∧ ShiftTermOk (kdfCk ck).2 :=
  ⟨shiftTermOk_hmac h (shiftTermOk_litByte _), shiftTermOk_hmac h (shiftTermOk_litByte _)⟩

theorem shiftTermOk_chainKeyAt {ck : DY.Bytes} (h : ShiftTermOk ck) :
    ∀ n, ShiftTermOk (chainKeyAt ck n)
  | 0 => h
  | n + 1 => shiftTermOk_chainKeyAt (shiftTermOk_kdfCk h).1 n

theorem shiftTermOk_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c counter = some (seed, c'))
    (hck : ShiftTermOk c.chainKey) :
    ShiftTermOk seed ∧ ShiftTermOk c'.chainKey := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hp
  have hsd := (congrArg Prod.fst hp).symm
  have hc' := (congrArg (fun p : DY.Bytes × RecvChain => p.2.chainKey) hp).symm
  dsimp only at hsd hc'
  rw [hsd, hc']
  have hkd := shiftTermOk_kdfCk (shiftTermOk_chainKeyAt hck (counter.toNat - c.index.toNat))
  exact ⟨hkd.2, hkd.1⟩

theorem shiftTermOk_skippedSeeds {c : RecvChain} (counter : UInt32)
    (hck : ShiftTermOk c.chainKey) :
    ∀ s ∈ skippedSeeds c counter, ShiftTermOk s := by
  intro s hs
  unfold skippedSeeds at hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact (shiftTermOk_kdfCk (shiftTermOk_chainKeyAt hck j)).2

theorem shiftTermOk_createChain {rk theirPk ourSk : DY.Bytes}
    (hrk : ShiftTermOk rk) (hpk : ShiftTermOk theirPk) (hsk : ShiftTermOk ourSk)
    (htr : ∀ a, DY.X25519.normalizeX25519Key theirPk = DY.DiffieHellman.dhPk a →
      Transparent a ∧ Transparent ourSk) :
    ShiftTermOk (createChain rk theirPk ourSk).1 ∧
    ShiftTermOk (createChain rk theirPk ourSk).2 := by
  have hprk := shiftTermOk_hmac hrk (shiftTermOk_agree hpk hsk htr)
  exact ⟨shiftTermOk_hkdfBlock1 hprk (shiftTermOk_lit _),
         shiftTermOk_hkdfBlock2 hprk (shiftTermOk_lit _)⟩

theorem shiftTermOk_createChain_of_transparent {rk theirPk ourSk : DY.Bytes}
    (hrk : ShiftTermOk rk) (hpk : ShiftTermOk theirPk) (hsk : ShiftTermOk ourSk)
    (htpk : Transparent theirPk) (htsk : Transparent ourSk) :
    ShiftTermOk (createChain rk theirPk ourSk).1 ∧
    ShiftTermOk (createChain rk theirPk ourSk).2 :=
  shiftTermOk_createChain hrk hpk hsk fun _ ha =>
    ⟨transparent_dhPk.mp (ha ▸ transparent_normalizeX25519Key htpk), htsk⟩

theorem shiftTermOk_trMsgKeys {pqSalt seed : DY.Bytes}
    (h1 : ShiftTermOk pqSalt) (h2 : ShiftTermOk seed) :
    ShiftTermOk (trMsgKeys pqSalt seed).cipherKey ∧
    ShiftTermOk (trMsgKeys pqSalt seed).macKey ∧
    ShiftTermOk (trMsgKeys pqSalt seed).iv := by
  have hprk := shiftTermOk_hmac h1 h2
  exact ⟨shiftTermOk_hkdfBlock1 hprk (shiftTermOk_lit _),
         shiftTermOk_hkdfBlock2 hprk (shiftTermOk_lit _),
         shiftTermOk_hkdfBlock3 hprk (shiftTermOk_lit _)⟩

theorem shiftTermOk_computeMac {mk sIk rIk w : DY.Bytes}
    (h1 : ShiftTermOk mk) (h2 : ShiftTermOk sIk)
    (h3 : ShiftTermOk rIk) (h4 : ShiftTermOk w) :
    ShiftTermOk (computeMac mk sIk rIk w) :=
  shiftTermOk_trunc (shiftTermOk_hmac h1 (shiftTermOk_concat h2 (shiftTermOk_concat h3 h4)))

theorem shiftTermOk_trHonestWireMsg {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : ShiftTermOk rk) (h2 : ShiftTermOk ct) (h3 : ShiftTermOk pq) :
    ShiftTermOk (trHonestWireMsg rk c pc ct pq) :=
  shiftTermOk_trWireMsg _ c pc _ h1 h2 h3

theorem shiftTermOk_trialTerms {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, ShiftTermOk s)
    (hwire : ShiftTermOk msg.wire) (hct : ShiftTermOk msg.ciphertext)
    (hpeer : ShiftTermOk ctx.peerIk) (hmy : ShiftTermOk ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, ShiftTermOk e)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftTermOk sd) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftTermOk t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with he | hrest
  · exact hextra t he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hrest; cases hrest
    | some seed =>
      rw [hsd] at hrest
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hrest
      have hmk := shiftTermOk_trMsgKeys (hsalts salt hsalt) (hseed seed hsd)
      rcases List.mem_append.mp ht_s with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact shiftTermOk_computeMac hmk.2.1 hpeer hmy hwire
      · exact shiftTermOk_symDec (Option.mem_toList.mp h2) hct

theorem shiftTermOk_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : ShiftTermOk t) (hp : parseTrSignalMsg t = some msg) :
    ShiftTermOk msg.wire ∧ ShiftTermOk msg.mac ∧ ShiftTermOk msg.ratchetKey ∧
    ShiftTermOk msg.ciphertext ∧ ShiftTermOk msg.pqRatchet := by
  obtain ⟨hteq, x, hwire, hrk, hct, hpq⟩ := StepSim.parseTrSignalMsg_subterms hp
  rw [hteq] at ht
  obtain ⟨hw, hm⟩ := shiftTermOk_concat_iff.mp ht
  have hwx := hw
  rw [hwire] at hwx
  refine ⟨hw, hm, ?_, ?_, ?_⟩
  · rw [← hrk]
    exact ⟨(dhNormalized_trWire.mp hwx.1).1, (noOpaqueInDh_trWire.mp hwx.2.1).1,
           fun i ks g => ((shiftSafe_trWire i ks g).mp (hwx.2.2.1 i ks g)).1,
           (noRand11_17_trWire.mp hwx.2.2.2).1⟩
  · rw [← hct]
    exact ⟨(dhNormalized_trWire.mp hwx.1).2.1, (noOpaqueInDh_trWire.mp hwx.2.1).2.1,
           fun i ks g => ((shiftSafe_trWire i ks g).mp (hwx.2.2.1 i ks g)).2.1,
           (noRand11_17_trWire.mp hwx.2.2.2).2.1⟩
  · rw [← hpq]
    exact ⟨(dhNormalized_trWire.mp hwx.1).2.2, (noOpaqueInDh_trWire.mp hwx.2.1).2.2,
           fun i ks g => ((shiftSafe_trWire i ks g).mp (hwx.2.2.1 i ks g)).2.2,
           (noRand11_17_trWire.mp hwx.2.2.2).2.2⟩

private theorem shiftTermOk_bool_mem (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    ShiftTermOk p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftTermOk_lit ba

private theorem shiftTermOk_slowNat_mem :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      ShiftTermOk p
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact shiftTermOk_bool_mem false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact shiftTermOk_bool_mem true hb
    · exact shiftTermOk_slowNat_mem n hp'

private theorem shiftTermOk_uint32_mem (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    ShiftTermOk p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftTermOk_lit ba

private theorem shiftTermOk_slowString_mem (s : String) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    ShiftTermOk p := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact shiftTermOk_slowNat_mem _ hnat
  · exact shiftTermOk_lit _

private theorem shiftTermOk_concatPrefixes :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, ShiftTermOk p) → ShiftTermOk tail →
      ShiftTermOk (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    exact shiftTermOk_concat (hps p List.mem_cons_self)
      (shiftTermOk_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem shiftTermOk_recvTailTerm (c : RecvChain) : ShiftTermOk (recvTailTerm c) := by
  unfold recvTailTerm
  refine shiftTermOk_concatPrefixes (fun p hp => ?_) (shiftTermOk_lit .empty)
  rcases List.mem_append.mp hp with hi | hr
  · exact shiftTermOk_uint32_mem _ hi
  · exact shiftTermOk_slowNat_mem _ hr

/-- Discharges `∀ r ∈ trStateProxyRoots ls, ShiftTermOk r` directly from `ShiftTermOk` on the
fields of `ls.state`. -/
theorem shiftTermOk_trStateProxyRoots (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : ShiftTermOk ls.state.myIk) (hpeerIk : ShiftTermOk ls.state.peerIk)
    (hrk : ShiftTermOk ls.state.rk) (hdhs : ShiftTermOk ls.state.dhs)
    (hcks : ShiftTermOk ls.state.cks) (hsid : ShiftTermOk ls.state.sid)
    (hspqr : ShiftTermOk ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, ShiftTermOk c.ratchetKey ∧ ShiftTermOk c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r := by
  intro r hr
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) |
      (rfl | rfl | rfl | rfl | rfl)) | hns) | hpn) | rfl) | hridx) |
      (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact shiftTermOk_bool_mem true hbt
  · exact shiftTermOk_bool_mem false hbf
  · exact shiftTermOk_slowString_mem _ hp1
  · exact shiftTermOk_slowString_mem _ hp2
  · exact hmyIk
  · exact hpeerIk
  · exact hrk
  · exact hdhs
  · exact hcks
  · exact shiftTermOk_uint32_mem _ hns
  · exact shiftTermOk_uint32_mem _ hpn
  · exact hsid
  · exact shiftTermOk_slowNat_mem _ hridx
  · exact hspqr
  · exact shiftTermOk_lit .empty
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact hspqr
    | some cLast => exact (hrecv cLast (List.mem_of_getLast? hlast)).2
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact shiftTermOk_lit .empty
    | some cLast => exact shiftTermOk_recvTailTerm cLast
  · rcases hrc with ((rfl | rfl) | hi) | hrn
    · exact (hrecv c hc).1
    · exact (hrecv c hc).2
    · exact shiftTermOk_uint32_mem _ hi
    · exact shiftTermOk_slowNat_mem _ hrn

/-! ## 2. `DhFlipKeysOk`: Zero-`Ord` Tracking of `Dh.SubF` Secret Keys -/

private def dfkRand : DY.Bytes.PartialFunction DY.Random.Random Prop := fun _ _ => True
private def dfkLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Prop := fun _ _ => True
private def dfkConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x r => r x.lhs ∧ r x.rhs
private def dfkDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Prop :=
  fun x r => r x.sk
private def dfkDh (P : DY.Bytes → Prop) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Prop :=
  fun x r => (∀ a, x.pk = DY.DiffieHellman.dhPk a → P x.sk) ∧ r x.pk ∧ r x.sk
private def dfkKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Prop :=
  fun x r => r x.salt ∧ r x.ikm
private def dfkSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x r => r x.key ∧ r x.iv ∧ r x.msg
private def dfkTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Prop :=
  fun x r => r x.input
private def dfkVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x r => r x.key
private def dfkKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Prop :=
  fun x r => r x.sk
private def dfkKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x r => r x.pk ∧ r x.entropy
private def dfkKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Prop :=
  fun x r => r x.pk ∧ r x.entropy
private def dfkKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Prop :=
  fun x r => r x.sk ∧ r x.cipher
private def dfkVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Prop :=
  fun x r => r x.sk
private def dfkSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Prop :=
  fun x r => r x.sk ∧ r x.nonce ∧ r x.msg
private def dfkSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x r => r x.authKey ∧ r x.params
private def dfkSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def dfkSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def dfkSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def dfkSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x r => r x.st ∧ r x.msg
private def dfkSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Prop :=
  fun x r => r x.st ∧ r x.msg
private def dfkSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Prop :=
  fun x r => r x.authKey ∧ r x.params ∧ r x.idx
private def dfkTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x r => r x.senderRatchetKey ∧ r x.ciphertext ∧ r x.pqRatchet

private abbrev dfkLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop
  | 0 => dfkLit
private abbrev dfkConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop
  | 0 => dfkConcat
private abbrev dfkDhFuns (P : DY.Bytes → Prop) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop
  | 0 => dfkDhPk
  | 1 => dfkDh P
private abbrev dfkKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop
  | 0 => dfkKdf
private abbrev dfkSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop
  | 0 => dfkSym
private abbrev dfkTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop
  | 0 => dfkTrunc
private abbrev dfkVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop
  | 0 => dfkVar
private abbrev dfkKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => dfkKemPk
  | 1 => dfkKemEncap
  | 2 => dfkKemSS
  | 3 => dfkKemRej
private abbrev dfkSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop
  | 0 => dfkVk
  | 1 => dfkSign
private abbrev dfkSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => dfkSpqrInit
  | 1 => dfkSpqrSendSt
  | 2 => dfkSpqrSendKey
  | 3 => dfkSpqrSendMsg
  | 4 => dfkSpqrRecvSt
  | 5 => dfkSpqrRecvKey
  | 6 => dfkSpqrChainKey
private abbrev dfkTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop
  | 0 => dfkTrWire

private abbrev dfkAllFuns (P : DY.Bytes → Prop) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => dfkRand
  | 1 => DY.Bytes.PartialFunction.combine dfkLitFuns
  | 2 => DY.Bytes.PartialFunction.combine dfkConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (dfkDhFuns P)
  | 4 => DY.Bytes.PartialFunction.combine dfkKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine dfkSymFuns
  | 6 => DY.Bytes.PartialFunction.combine dfkTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine dfkVarFuns
  | 8 => DY.Bytes.PartialFunction.combine dfkKemFuns
  | 9 => DY.Bytes.PartialFunction.combine dfkSigFuns
  | 10 => DY.Bytes.PartialFunction.combine dfkSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine dfkTrWireFuns

private abbrev dhFlipKeysOkFn (P : DY.Bytes → Prop) : DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (dfkAllFuns P)

/-- Every `Dh.SubF { pk := dhPk a, sk := b }` subterm of `t` satisfies `P b`.
Equivalent to `∀ b ∈ dhSkSubterms t, P b`, with zero `Ord` unfolding needed on `DY.DiffieHellman.dh`. -/
def DhFlipKeysOk (P : DY.Bytes → Prop) (t : DY.Bytes) : Prop :=
  t.rec (dhFlipKeysOkFn P)

section DhFlipKeysOkUnfold
unseal DY.Bytes

private theorem rec_eq_dhFlipKeysOk (P : DY.Bytes → Prop)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (dhFlipKeysOkFn P) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [dhFlipKeysOkFn, dfkAllFuns, dfkLitFuns, dfkConcatFuns, dfkDhFuns,
        dfkKdfFuns, dfkSymFuns, dfkTruncFuns, dfkVarFuns, dfkKemFuns, dfkSigFuns, dfkSpqrFuns,
        dfkTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    DhFlipKeysOk P (DY.BytesView.pack x) ↔ pf x (fun y _ => DhFlipKeysOk P y) := by
  unfold DhFlipKeysOk; rw [@DY.Bytes.rec_eq _ F _ _ Prop pf (dhFlipKeysOkFn P) hsub x]

theorem dhFlipKeysOk_randTerm (P : DY.Bytes → Prop) (ts sz : Nat) :
    DhFlipKeysOk P (randTerm ts sz) :=
  (rec_eq_dhFlipKeysOk P dfkRand ⟨ts, sz⟩).mpr trivial

theorem dhFlipKeysOk_lit (P : DY.Bytes → Prop) (b : ByteArray) :
    DhFlipKeysOk P (DY.Literal.literalToBytes b) :=
  (rec_eq_dhFlipKeysOk P dfkLit { lit := b }).mpr trivial

theorem dhFlipKeysOk_litOf (P : DY.Bytes → Prop) (v : HwBytes) :
    DhFlipKeysOk P (litOf v) :=
  dhFlipKeysOk_lit P _

theorem dhFlipKeysOk_lit_str (P : DY.Bytes → Prop) (s : String) :
    DhFlipKeysOk P (lit s) :=
  dhFlipKeysOk_lit P _

theorem dhFlipKeysOk_litByte (P : DY.Bytes → Prop) (b : UInt8) :
    DhFlipKeysOk P (litByte b) :=
  dhFlipKeysOk_lit P _

theorem dhFlipKeysOk_concat {P : DY.Bytes → Prop} {l r : DY.Bytes} :
    DhFlipKeysOk P (DY.Concat.concat l r) ↔ DhFlipKeysOk P l ∧ DhFlipKeysOk P r :=
  rec_eq_dhFlipKeysOk P dfkConcat { lhs := l, rhs := r }

theorem dhFlipKeysOk_dhPk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.DiffieHellman.dhPk s) ↔ DhFlipKeysOk P s :=
  rec_eq_dhFlipKeysOk P dfkDhPk { sk := s }

theorem dhFlipKeysOk_dh_pack {P : DY.Bytes → Prop} {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔
      (∀ a, x.pk = DY.DiffieHellman.dhPk a → P x.sk) ∧ DhFlipKeysOk P x.pk ∧ DhFlipKeysOk P x.sk :=
  rec_eq_dhFlipKeysOk P (dfkDh P) x

theorem dhFlipKeysOk_kdf {P : DY.Bytes → Prop} {a b : DY.Bytes} :
    DhFlipKeysOk P (DY.KdfExtract.kdfExtract a b) ↔ DhFlipKeysOk P a ∧ DhFlipKeysOk P b :=
  rec_eq_dhFlipKeysOk P dfkKdf { salt := a, ikm := b }

theorem dhFlipKeysOk_sym {P : DY.Bytes → Prop} {k i m : DY.Bytes} :
    DhFlipKeysOk P (DY.SymEnc.symEnc k i m) ↔
      DhFlipKeysOk P k ∧ DhFlipKeysOk P i ∧ DhFlipKeysOk P m :=
  rec_eq_dhFlipKeysOk P dfkSym { key := k, iv := i, msg := m }

theorem dhFlipKeysOk_trunc {P : DY.Bytes → Prop} {m : DY.Bytes} :
    DhFlipKeysOk P (DY.Trunc.trunc8 m) ↔ DhFlipKeysOk P m :=
  rec_eq_dhFlipKeysOk P dfkTrunc { input := m }

theorem dhFlipKeysOk_var {P : DY.Bytes → Prop} {x : DY.X25519.Variant.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.key :=
  rec_eq_dhFlipKeysOk P dfkVar x

theorem dhFlipKeysOk_kemPk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.PQKem.kemPk s) ↔ DhFlipKeysOk P s :=
  rec_eq_dhFlipKeysOk P dfkKemPk { sk := s }

theorem dhFlipKeysOk_kemEncap {P : DY.Bytes → Prop} {x : DY.PQKem.Encap.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.pk ∧ DhFlipKeysOk P x.entropy :=
  rec_eq_dhFlipKeysOk P dfkKemEncap x

theorem dhFlipKeysOk_kemSS {P : DY.Bytes → Prop} {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.pk ∧ DhFlipKeysOk P x.entropy :=
  rec_eq_dhFlipKeysOk P dfkKemSS x

theorem dhFlipKeysOk_kemRej {P : DY.Bytes → Prop} {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.sk ∧ DhFlipKeysOk P x.cipher :=
  rec_eq_dhFlipKeysOk P dfkKemRej x

theorem dhFlipKeysOk_vk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.Signature.vk s) ↔ DhFlipKeysOk P s :=
  rec_eq_dhFlipKeysOk P dfkVk { sk := s }

theorem dhFlipKeysOk_sign {P : DY.Bytes → Prop} {x : DY.Signature.Sign.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.sk ∧ DhFlipKeysOk P x.nonce ∧ DhFlipKeysOk P x.msg :=
  rec_eq_dhFlipKeysOk P dfkSign x

theorem dhFlipKeysOk_spqrInit {P : DY.Bytes → Prop} {x : DY.Spqr.InitState.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.authKey ∧ DhFlipKeysOk P x.params :=
  rec_eq_dhFlipKeysOk P dfkSpqrInit x

theorem dhFlipKeysOk_spqrSendSt {P : DY.Bytes → Prop} {x : DY.Spqr.SendState.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.st ∧ DhFlipKeysOk P x.coins :=
  rec_eq_dhFlipKeysOk P dfkSpqrSendSt x

theorem dhFlipKeysOk_spqrSendKey {P : DY.Bytes → Prop} {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.st ∧ DhFlipKeysOk P x.coins :=
  rec_eq_dhFlipKeysOk P dfkSpqrSendKey x

theorem dhFlipKeysOk_spqrSendMsg {P : DY.Bytes → Prop} {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.st ∧ DhFlipKeysOk P x.coins :=
  rec_eq_dhFlipKeysOk P dfkSpqrSendMsg x

theorem dhFlipKeysOk_spqrRecvSt {P : DY.Bytes → Prop} {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.st ∧ DhFlipKeysOk P x.msg :=
  rec_eq_dhFlipKeysOk P dfkSpqrRecvSt x

theorem dhFlipKeysOk_spqrRecvKey {P : DY.Bytes → Prop} {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.st ∧ DhFlipKeysOk P x.msg :=
  rec_eq_dhFlipKeysOk P dfkSpqrRecvKey x

theorem dhFlipKeysOk_spqrChainKey {P : DY.Bytes → Prop} {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔
      DhFlipKeysOk P x.authKey ∧ DhFlipKeysOk P x.params ∧ DhFlipKeysOk P x.idx :=
  rec_eq_dhFlipKeysOk P dfkSpqrChainKey x

theorem dhFlipKeysOk_trWire {P : DY.Bytes → Prop} {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔
      DhFlipKeysOk P x.senderRatchetKey ∧ DhFlipKeysOk P x.ciphertext ∧ DhFlipKeysOk P x.pqRatchet :=
  rec_eq_dhFlipKeysOk P dfkTrWire x

end DhFlipKeysOkUnfold

/-- Exact equivalence between `DhFlipKeysOk P t` and `∀ b ∈ dhSkSubterms t, P b`. -/
theorem dhFlipKeysOk_iff_forall_dhSkSubterms {P : DY.Bytes → Prop} (t : DY.Bytes) :
    DhFlipKeysOk P t ↔ ∀ b ∈ dhSkSubterms t, P b := by
  refine composedBytes_ind (P := fun u => DhFlipKeysOk P u ↔ ∀ b ∈ dhSkSubterms u, P b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x
    rw [dhSkSubterms_rand]
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ => dhFlipKeysOk_randTerm P x.timestamp x.size⟩
  · intro x
    rw [dhSkSubterms_lit]
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ => dhFlipKeysOk_lit P x.lit⟩
  · intro x ih1 ih2
    change DhFlipKeysOk P (DY.Concat.concat x.lhs x.rhs) ↔ ∀ b ∈ dhSkSubterms (DY.Concat.concat x.lhs x.rhs), P b
    rw [dhFlipKeysOk_concat, dhSkSubterms_concat, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih
    change DhFlipKeysOk P (DY.DiffieHellman.dhPk x.sk) ↔ ∀ b ∈ dhSkSubterms (DY.DiffieHellman.dhPk x.sk), P b
    rw [dhFlipKeysOk_dhPk, dhSkSubterms_dhPk, ih]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_dh_pack, dhSkSubterms_dh_pack, ih1, ih2]
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      simp only [List.nil_append, List.mem_append, or_imp, forall_and]
      constructor
      · intro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨fun a ha => ?_, h1, h2⟩
        rw [ha] at hv
        change ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
          DY.DiffieHellman.DhPk.SubF = none at hv
        rw [DY.BytesView.view_pack] at hv; cases hv
    | some p =>
      have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk
        rw [hv] at hp; exact hp.symm
      simp only [List.singleton_append, List.mem_append, List.mem_cons, or_imp, forall_and,
        forall_eq]
      constructor
      · intro ⟨hsk, h1, h2⟩; exact ⟨⟨hsk p.sk hpk_eq, h1⟩, h2⟩
      · intro ⟨⟨hsk, h1⟩, h2⟩; exact ⟨fun _ _ => hsk, h1, h2⟩
  · intro x ih1 ih2
    change DhFlipKeysOk P (DY.KdfExtract.kdfExtract x.salt x.ikm) ↔
      ∀ b ∈ dhSkSubterms (DY.KdfExtract.kdfExtract x.salt x.ikm), P b
    rw [dhFlipKeysOk_kdf, dhSkSubterms_kdf, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2 ih3
    change DhFlipKeysOk P (DY.SymEnc.symEnc x.key x.iv x.msg) ↔
      ∀ b ∈ dhSkSubterms (DY.SymEnc.symEnc x.key x.iv x.msg), P b
    rw [dhFlipKeysOk_sym, dhSkSubterms_sym, ih1, ih2, ih3]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih
    change DhFlipKeysOk P (DY.Trunc.trunc8 x.input) ↔ ∀ b ∈ dhSkSubterms (DY.Trunc.trunc8 x.input), P b
    rw [dhFlipKeysOk_trunc, dhSkSubterms_trunc, ih]
  · intro x ih
    rw [dhFlipKeysOk_var, dhSkSubterms_var, ih]
  · intro x ih
    change DhFlipKeysOk P (DY.PQKem.kemPk x.sk) ↔ ∀ b ∈ dhSkSubterms (DY.PQKem.kemPk x.sk), P b
    rw [dhFlipKeysOk_kemPk, dhSkSubterms_kemPk, ih]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_kemEncap, dhSkSubterms_kemEncap, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_kemSS, dhSkSubterms_kemSS, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_kemRej, dhSkSubterms_kemRej, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih
    change DhFlipKeysOk P (DY.Signature.vk x.sk) ↔ ∀ b ∈ dhSkSubterms (DY.Signature.vk x.sk), P b
    rw [dhFlipKeysOk_vk, dhSkSubterms_vk, ih]
  · intro x ih1 ih2 ih3
    rw [dhFlipKeysOk_sign, dhSkSubterms_sign, ih1, ih2, ih3]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrInit, dhSkSubterms_spqrInit, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrSendSt, dhSkSubterms_spqrSendSt, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrSendKey, dhSkSubterms_spqrSendKey, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrSendMsg, dhSkSubterms_spqrSendMsg, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrRecvSt, dhSkSubterms_spqrRecvSt, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2
    rw [dhFlipKeysOk_spqrRecvKey, dhSkSubterms_spqrRecvKey, ih1, ih2]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2 ih3
    rw [dhFlipKeysOk_spqrChainKey, dhSkSubterms_spqrChainKey, ih1, ih2, ih3]
    simp [List.mem_append, or_imp, forall_and]
  · intro x ih1 ih2 ih3
    rw [dhFlipKeysOk_trWire, dhSkSubterms_trWire, ih1, ih2, ih3]
    simp [List.mem_append, or_imp, forall_and]

theorem dhFlipKeysOk_mono {P Q : DY.Bytes → Prop} (himp : ∀ x, P x → Q x) {t : DY.Bytes}
    (ht : DhFlipKeysOk P t) : DhFlipKeysOk Q t :=
  (dhFlipKeysOk_iff_forall_dhSkSubterms t).mpr fun b hb =>
    himp b ((dhFlipKeysOk_iff_forall_dhSkSubterms t).mp ht b hb)

/-- Key zero-`Ord` constructor for `DY.DiffieHellman.dh pk sk`: splits on `pk.view? DhPk.SubF`
and `sk ≤ p.sk` without ever unfolding `Ord DY.Bytes`. -/
theorem dhFlipKeysOk_dh {P : DY.Bytes → Prop} {pk sk : DY.Bytes}
    (hpk : DhFlipKeysOk P pk) (hsk : DhFlipKeysOk P sk)
    (hsk_in : P sk) (hpk_in : ∀ a, pk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (DY.DiffieHellman.dh pk sk) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    exact dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hsk_in, hpk, hsk⟩
  | some p =>
    have hpk_eq : pk = DY.DiffieHellman.dhPk p.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · refine dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hsk_in, ?_, hsk⟩
      change DhFlipKeysOk P (DY.DiffieHellman.dhPk p.sk)
      rw [← hpk_eq]; exact hpk
    · refine dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hpk_in p.sk hpk_eq, ?_, ?_⟩
      · change DhFlipKeysOk P (DY.DiffieHellman.dhPk sk)
        exact dhFlipKeysOk_dhPk.mpr hsk
      · rw [hpk_eq, dhFlipKeysOk_dhPk] at hpk; exact hpk

/-- Variant of `dhFlipKeysOk_dh` only requiring `P sk` when `pk` is a `dhPk _`. -/
theorem dhFlipKeysOk_dh_of_imp {P : DY.Bytes → Prop} {pk sk : DY.Bytes}
    (hpk : DhFlipKeysOk P pk) (hsk : DhFlipKeysOk P sk)
    (hsk_in : (∃ a, pk = DY.DiffieHellman.dhPk a) → P sk)
    (hpk_in : ∀ a, pk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (DY.DiffieHellman.dh pk sk) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    refine dhFlipKeysOk_dh_pack.mpr ⟨fun a ha => ?_, hpk, hsk⟩
    exact hsk_in ⟨a, ha⟩
  | some p =>
    have hpk_eq : pk = DY.DiffieHellman.dhPk p.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · refine dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hsk_in ⟨p.sk, hpk_eq⟩, ?_, hsk⟩
      change DhFlipKeysOk P (DY.DiffieHellman.dhPk p.sk)
      rw [← hpk_eq]; exact hpk
    · refine dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hpk_in p.sk hpk_eq, ?_, ?_⟩
      · change DhFlipKeysOk P (DY.DiffieHellman.dhPk sk)
        exact dhFlipKeysOk_dhPk.mpr hsk
      · rw [hpk_eq, dhFlipKeysOk_dhPk] at hpk; exact hpk

theorem dhFlipKeysOk_normalizeX25519Key {P : DY.Bytes → Prop} {t : DY.Bytes}
    (ht : DhFlipKeysOk P t) : DhFlipKeysOk P (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, dhFlipKeysOk_var] at ht; exact ht

theorem dhFlipKeysOk_agree {P : DY.Bytes → Prop} {pk sk : DY.Bytes}
    (hpk : DhFlipKeysOk P pk) (hsk : DhFlipKeysOk P sk)
    (hsk_in : P sk)
    (hpk_in : ∀ a, DY.X25519.normalizeX25519Key pk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (agree pk sk) :=
  dhFlipKeysOk_dh (dhFlipKeysOk_normalizeX25519Key hpk) hsk hsk_in hpk_in

theorem dhFlipKeysOk_agree_dhPk {P : DY.Bytes → Prop} {a b : DY.Bytes}
    (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b) (ha_in : P a) (hb_in : P b) :
    DhFlipKeysOk P (agree (DY.DiffieHellman.dhPk a) b) := by
  refine dhFlipKeysOk_agree (dhFlipKeysOk_dhPk.mpr ha) hb hb_in fun s hs => ?_
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq] at hs
  have heq : a = s := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)
  exact heq ▸ ha_in

theorem dhFlipKeysOk_symDec {P : DY.Bytes → Prop} {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : DhFlipKeysOk P ct) : DhFlipKeysOk P pt := by
  have heq := DY.SymEnc.symDec_eq_some k iv ct pt hdec
  rw [heq, dhFlipKeysOk_sym] at hct
  exact hct.2.2

theorem dhFlipKeysOk_kemDecap {P : DY.Bytes → Prop} {sk ct ss : DY.Bytes}
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : DhFlipKeysOk P ct) :
    DhFlipKeysOk P ss := by
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hdec
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec; dsimp only at hdec
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp, dhFlipKeysOk_kemEncap] at hct
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at hdec; cases hdec
    | some p =>
      rw [hv2] at hdec; dsimp only at hdec
      split at hdec
      · injection hdec with hss; subst hss
        exact (dhFlipKeysOk_kemSS (x := { pk := x.pk, entropy := x.entropy })).mpr hct
      · cases hdec

theorem dhFlipKeysOk_spqrSend {P : DY.Bytes → Prop} {st coins : DY.Bytes}
    (h1 : DhFlipKeysOk P st) (h2 : DhFlipKeysOk P coins) :
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).1 ∧
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).2.1 ∧
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨dhFlipKeysOk_spqrSendSt.mpr ⟨h1, h2⟩, ?_, dhFlipKeysOk_spqrSendMsg.mpr ⟨h1, h2⟩⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact dhFlipKeysOk_spqrSendKey.mpr ⟨h1, h2⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp, dhFlipKeysOk_spqrInit] at h1
    exact dhFlipKeysOk_spqrChainKey.mpr ⟨h1.1, h1.2, dhFlipKeysOk_lit P _⟩

theorem dhFlipKeysOk_spqrRecv {P : DY.Bytes → Prop} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (h1 : DhFlipKeysOk P st) (h2 : DhFlipKeysOk P msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    DhFlipKeysOk P r.1 ∧ DhFlipKeysOk P r.2 := by
  unfold DY.Spqr.spqrRecv at hr
  split at hr
  · cases hr
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hr; injection hr with hr; subst hr
      exact ⟨dhFlipKeysOk_spqrRecvSt.mpr ⟨h1, h2⟩, dhFlipKeysOk_spqrRecvKey.mpr ⟨h1, h2⟩⟩
    | some x =>
      rw [hv] at hr; dsimp only at hr
      have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
      rw [hv] at hp
      have h1x : DhFlipKeysOk P x.authKey := by
        have h1' := h1; rw [← hp, dhFlipKeysOk_spqrInit] at h1'; exact h1'.1
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at hr; cases hr
      | some dir =>
        rw [hd] at hr; dsimp only at hr; split at hr
        · injection hr with hr; subst hr
          exact ⟨dhFlipKeysOk_spqrRecvSt.mpr ⟨h1, h2⟩, dhFlipKeysOk_lit P _⟩
        · injection hr with hr; subst hr
          exact ⟨dhFlipKeysOk_spqrRecvSt.mpr ⟨h1, h2⟩,
                 dhFlipKeysOk_spqrChainKey.mpr ⟨h1x, dhFlipKeysOk_lit P _, dhFlipKeysOk_lit P _⟩⟩

/-! ### Signal / TripleRatchet / PQXDH Combinators for `DhFlipKeysOk` -/

theorem dhFlipKeysOk_encodeEC {P : DY.Bytes → Prop} {k : DY.Bytes} (hk : DhFlipKeysOk P k) :
    DhFlipKeysOk P (encodeEC k) :=
  dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_litByte P _, hk⟩

theorem dhFlipKeysOk_encodeKEM {P : DY.Bytes → Prop} {k : DY.Bytes} (hk : DhFlipKeysOk P k) :
    DhFlipKeysOk P (encodeKEM k) :=
  dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_litByte P _, hk⟩

theorem dhFlipKeysOk_serializedIk {P : DY.Bytes → Prop} {k : DY.Bytes} (hk : DhFlipKeysOk P k) :
    DhFlipKeysOk P (serializedIk k) :=
  dhFlipKeysOk_encodeEC hk

theorem dhFlipKeysOk_hmac {P : DY.Bytes → Prop} {k d : DY.Bytes}
    (hk : DhFlipKeysOk P k) (hd : DhFlipKeysOk P d) :
    DhFlipKeysOk P (hmac k d) :=
  dhFlipKeysOk_kdf.mpr ⟨hk, hd⟩

theorem dhFlipKeysOk_hkdfBlock1 {P : DY.Bytes → Prop} {prk info : DY.Bytes}
    (hp : DhFlipKeysOk P prk) (hi : DhFlipKeysOk P info) :
    DhFlipKeysOk P (hkdfBlock1 prk info) :=
  dhFlipKeysOk_hmac hp (dhFlipKeysOk_concat.mpr ⟨hi, dhFlipKeysOk_litByte P _⟩)

theorem dhFlipKeysOk_hkdfBlock2 {P : DY.Bytes → Prop} {prk info : DY.Bytes}
    (hp : DhFlipKeysOk P prk) (hi : DhFlipKeysOk P info) :
    DhFlipKeysOk P (hkdfBlock2 prk info) :=
  dhFlipKeysOk_hmac hp
    (dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_hkdfBlock1 hp hi,
      dhFlipKeysOk_concat.mpr ⟨hi, dhFlipKeysOk_litByte P _⟩⟩)

theorem dhFlipKeysOk_hkdfBlock3 {P : DY.Bytes → Prop} {prk info : DY.Bytes}
    (hp : DhFlipKeysOk P prk) (hi : DhFlipKeysOk P info) :
    DhFlipKeysOk P (hkdfBlock3 prk info) :=
  dhFlipKeysOk_hmac hp
    (dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_hkdfBlock2 hp hi,
      dhFlipKeysOk_concat.mpr ⟨hi, dhFlipKeysOk_litByte P _⟩⟩)

theorem dhFlipKeysOk_pqxdhIkm {P : DY.Bytes → Prop} {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes}
    {ss : DY.Bytes}
    (h1 : DhFlipKeysOk P d1) (h2 : DhFlipKeysOk P d2) (h3 : DhFlipKeysOk P d3)
    (h4 : ∀ x, d4 = some x → DhFlipKeysOk P x) (hss : DhFlipKeysOk P ss) :
    DhFlipKeysOk P (pqxdhIkm d1 d2 d3 d4 ss) := by
  unfold pqxdhIkm
  cases d4 with
  | none =>
    simp only [dhFlipKeysOk_concat]
    exact ⟨dhFlipKeysOk_lit P _, h1, h2, h3, hss⟩
  | some x =>
    simp only [dhFlipKeysOk_concat]
    exact ⟨dhFlipKeysOk_lit P _, h1, h2, h3, h4 x rfl, hss⟩

theorem dhFlipKeysOk_pqxdhKdf {P : DY.Bytes → Prop} {ikm : DY.Bytes} (h : DhFlipKeysOk P ikm) :
    DhFlipKeysOk P (pqxdhKdf ikm).rk ∧
    DhFlipKeysOk P (pqxdhKdf ikm).ck ∧
    DhFlipKeysOk P (pqxdhKdf ikm).pqr := by
  have hprk : DhFlipKeysOk P (hmac DY.Libsignal.PQXDH.zeroSalt ikm) :=
    dhFlipKeysOk_hmac (dhFlipKeysOk_lit P _) h
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock3 hprk (dhFlipKeysOk_lit P _)⟩

theorem dhFlipKeysOk_kdfCk {P : DY.Bytes → Prop} {ck : DY.Bytes} (h : DhFlipKeysOk P ck) :
    DhFlipKeysOk P (kdfCk ck).1 ∧ DhFlipKeysOk P (kdfCk ck).2 :=
  ⟨dhFlipKeysOk_hmac h (dhFlipKeysOk_litByte P _),
   dhFlipKeysOk_hmac h (dhFlipKeysOk_litByte P _)⟩

theorem dhFlipKeysOk_chainKeyAt {P : DY.Bytes → Prop} {ck : DY.Bytes} (h : DhFlipKeysOk P ck) :
    ∀ n, DhFlipKeysOk P (chainKeyAt ck n)
  | 0 => h
  | n + 1 => dhFlipKeysOk_chainKeyAt (dhFlipKeysOk_kdfCk h).1 n

theorem dhFlipKeysOk_consumeMessageKey {P : DY.Bytes → Prop} {c c' : RecvChain}
    {counter : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c counter = some (seed, c'))
    (hck : DhFlipKeysOk P c.chainKey) :
    DhFlipKeysOk P seed ∧ DhFlipKeysOk P c'.chainKey := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hp
  have hsd := (congrArg Prod.fst hp).symm
  have hc' := (congrArg (fun p : DY.Bytes × RecvChain => p.2.chainKey) hp).symm
  dsimp only at hsd hc'
  rw [hsd, hc']
  have hkd := dhFlipKeysOk_kdfCk (dhFlipKeysOk_chainKeyAt hck (counter.toNat - c.index.toNat))
  exact ⟨hkd.2, hkd.1⟩

theorem dhFlipKeysOk_skippedSeeds {P : DY.Bytes → Prop} {c : RecvChain} (counter : UInt32)
    (hck : DhFlipKeysOk P c.chainKey) :
    ∀ s ∈ skippedSeeds c counter, DhFlipKeysOk P s := by
  intro s hs
  unfold skippedSeeds at hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact (dhFlipKeysOk_kdfCk (dhFlipKeysOk_chainKeyAt hck j)).2

theorem dhFlipKeysOk_createChain {P : DY.Bytes → Prop} {rk theirPk ourSk : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (hpk : DhFlipKeysOk P theirPk) (hsk : DhFlipKeysOk P ourSk)
    (hsk_in : P ourSk)
    (hpk_in : ∀ a, DY.X25519.normalizeX25519Key theirPk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (createChain rk theirPk ourSk).1 ∧
    DhFlipKeysOk P (createChain rk theirPk ourSk).2 := by
  have hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree hpk hsk hsk_in hpk_in)
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

theorem dhFlipKeysOk_trMsgKeys {P : DY.Bytes → Prop} {pqSalt seed : DY.Bytes}
    (h1 : DhFlipKeysOk P pqSalt) (h2 : DhFlipKeysOk P seed) :
    DhFlipKeysOk P (trMsgKeys pqSalt seed).cipherKey ∧
    DhFlipKeysOk P (trMsgKeys pqSalt seed).macKey ∧
    DhFlipKeysOk P (trMsgKeys pqSalt seed).iv := by
  have hprk := dhFlipKeysOk_hmac h1 h2
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock3 hprk (dhFlipKeysOk_lit P _)⟩

theorem dhFlipKeysOk_computeMac {P : DY.Bytes → Prop} {mk sIk rIk w : DY.Bytes}
    (h1 : DhFlipKeysOk P mk) (h2 : DhFlipKeysOk P sIk)
    (h3 : DhFlipKeysOk P rIk) (h4 : DhFlipKeysOk P w) :
    DhFlipKeysOk P (computeMac mk sIk rIk w) :=
  dhFlipKeysOk_trunc.mpr
    (dhFlipKeysOk_hmac h1 (dhFlipKeysOk_concat.mpr ⟨h2, dhFlipKeysOk_concat.mpr ⟨h3, h4⟩⟩))

theorem dhFlipKeysOk_trHonestWireMsg {P : DY.Bytes → Prop} {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : DhFlipKeysOk P rk) (h2 : DhFlipKeysOk P ct) (h3 : DhFlipKeysOk P pq) :
    DhFlipKeysOk P (trHonestWireMsg rk c pc ct pq) :=
  (dhFlipKeysOk_trWire
    (x := { version := _, senderRatchetKey := rk, counter := c, previousCounter := pc,
            ciphertext := ct, pqRatchet := pq, encodingVariation := _ })).mpr ⟨h1, h2, h3⟩

theorem dhFlipKeysOk_trialTerms {P : DY.Bytes → Prop} {salts : List DY.Bytes}
    {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, DhFlipKeysOk P s)
    (hwire : DhFlipKeysOk P msg.wire) (hct : DhFlipKeysOk P msg.ciphertext)
    (hpeer : DhFlipKeysOk P ctx.peerIk) (hmy : DhFlipKeysOk P ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, DhFlipKeysOk P e)
    (hseed : ∀ sd, ctx.seed? = some sd → DhFlipKeysOk P sd) :
    ∀ t ∈ trialTerms salts msg ctx, DhFlipKeysOk P t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with he | hrest
  · exact hextra t he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hrest; cases hrest
    | some seed =>
      rw [hsd] at hrest
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hrest
      have hmk := dhFlipKeysOk_trMsgKeys (hsalts salt hsalt) (hseed seed hsd)
      rcases List.mem_append.mp ht_s with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact dhFlipKeysOk_computeMac hmk.2.1 hpeer hmy hwire
      · exact dhFlipKeysOk_symDec (Option.mem_toList.mp h2) hct

theorem dhFlipKeysOk_parseTrSignalMsg {P : DY.Bytes → Prop} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : DhFlipKeysOk P t) (hp : parseTrSignalMsg t = some msg) :
    DhFlipKeysOk P msg.wire ∧ DhFlipKeysOk P msg.mac ∧ DhFlipKeysOk P msg.ratchetKey ∧
    DhFlipKeysOk P msg.ciphertext ∧ DhFlipKeysOk P msg.pqRatchet := by
  obtain ⟨hteq, x, hwire, hrk, hct, hpq⟩ := StepSim.parseTrSignalMsg_subterms hp
  rw [hteq] at ht
  obtain ⟨hw, hm⟩ := dhFlipKeysOk_concat.mp ht
  have hwx := hw
  rw [hwire, dhFlipKeysOk_trWire] at hwx
  exact ⟨hw, hm, hrk ▸ hwx.1, hct ▸ hwx.2.1, hpq ▸ hwx.2.2⟩

private theorem dhFlipKeysOk_bool_mem (P : DY.Bytes → Prop) (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    DhFlipKeysOk P p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  exact dhFlipKeysOk_lit P ba

private theorem dhFlipKeysOk_slowNat_mem (P : DY.Bytes → Prop) :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      DhFlipKeysOk P p
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact dhFlipKeysOk_bool_mem P false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact dhFlipKeysOk_bool_mem P true hb
    · exact dhFlipKeysOk_slowNat_mem P n hp'

private theorem dhFlipKeysOk_uint32_mem (P : DY.Bytes → Prop) (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    DhFlipKeysOk P p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  exact dhFlipKeysOk_lit P ba

private theorem dhFlipKeysOk_slowString_mem (P : DY.Bytes → Prop) (s : String) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    DhFlipKeysOk P p := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact dhFlipKeysOk_slowNat_mem P _ hnat
  · exact dhFlipKeysOk_lit P _

private theorem dhFlipKeysOk_concatPrefixes {P : DY.Bytes → Prop} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, DhFlipKeysOk P p) → DhFlipKeysOk P tail →
      DhFlipKeysOk P (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    exact dhFlipKeysOk_concat.mpr ⟨hps p List.mem_cons_self,
      dhFlipKeysOk_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht⟩

private theorem dhFlipKeysOk_recvTailTerm (P : DY.Bytes → Prop) (c : RecvChain) :
    DhFlipKeysOk P (recvTailTerm c) := by
  unfold recvTailTerm
  refine dhFlipKeysOk_concatPrefixes (fun p hp => ?_) (dhFlipKeysOk_lit P .empty)
  rcases List.mem_append.mp hp with hi | hr
  · exact dhFlipKeysOk_uint32_mem P _ hi
  · exact dhFlipKeysOk_slowNat_mem P _ hr

/-- Discharges `∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk P r` directly from `DhFlipKeysOk P` on
the fields of `ls.state`. -/
theorem dhFlipKeysOk_trStateProxyRoots {P : DY.Bytes → Prop}
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : DhFlipKeysOk P ls.state.myIk) (hpeerIk : DhFlipKeysOk P ls.state.peerIk)
    (hrk : DhFlipKeysOk P ls.state.rk) (hdhs : DhFlipKeysOk P ls.state.dhs)
    (hcks : DhFlipKeysOk P ls.state.cks) (hsid : DhFlipKeysOk P ls.state.sid)
    (hspqr : DhFlipKeysOk P ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, DhFlipKeysOk P c.ratchetKey ∧ DhFlipKeysOk P c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk P r := by
  intro r hr
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) |
      (rfl | rfl | rfl | rfl | rfl)) | hns) | hpn) | rfl) | hridx) |
      (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact dhFlipKeysOk_bool_mem P true hbt
  · exact dhFlipKeysOk_bool_mem P false hbf
  · exact dhFlipKeysOk_slowString_mem P _ hp1
  · exact dhFlipKeysOk_slowString_mem P _ hp2
  · exact hmyIk
  · exact hpeerIk
  · exact hrk
  · exact hdhs
  · exact hcks
  · exact dhFlipKeysOk_uint32_mem P _ hns
  · exact dhFlipKeysOk_uint32_mem P _ hpn
  · exact hsid
  · exact dhFlipKeysOk_slowNat_mem P _ hridx
  · exact hspqr
  · exact dhFlipKeysOk_lit P .empty
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact hspqr
    | some cLast => exact (hrecv cLast (List.mem_of_getLast? hlast)).2
  · unfold stateAnchorPair
    cases hlast : ls.state.recv.getLast? with
    | none => exact dhFlipKeysOk_lit P .empty
    | some cLast => exact dhFlipKeysOk_recvTailTerm P cLast
  · rcases hrc with ((rfl | rfl) | hi) | hrn
    · exact (hrecv c hc).1
    · exact (hrecv c hc).2
    · exact dhFlipKeysOk_uint32_mem P _ hi
    · exact dhFlipKeysOk_slowNat_mem P _ hrn

/-! ## 3. `gamma'_memo_shiftTerm_dhKeys` (`NoDhFlip`-Free 3-Way Memo Decomposition) -/

section GammaHelpers
unseal DY.Bytes

private theorem gamma'_randTerm_noOrd (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
  unfold gamma' randTerm
  rw [rec_eq_concretizeAll (concretizeRandom g) ⟨ts, sz⟩]; rfl

private theorem gamma'_literalToBytes_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (v : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes v) =
      node (ofByteArray v) (DY.Literal.literalToBytes v) (DY.Literal.literalToBytes v) [] := by
  change gamma' interp S g ({ lit := v } : DY.Literal.Literal.SubF DY.Bytes).pack = _
  unfold gamma'
  rw [rec_eq_concretizeAll concretizeLit ({ lit := v } : DY.Literal.Literal.SubF DY.Bytes)]; rfl

private theorem gamma'_concat_noOrd (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Concat.Concat.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let l := gamma' interp S g x.lhs
      let r := gamma' interp S g x.rhs
      node (l.bytes ++ r.bytes) x.pack ({ x with lhs := l.shape, rhs := r.shape }).pack [l, r] := by
  unfold gamma'; rw [rec_eq_concretizeAll concretizeConcat x]; rfl

private theorem gamma'_dhPk_bytes_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (s : DY.Bytes) :
    (gamma' interp S g (DY.DiffieHellman.dhPk s)).bytes =
      pubBytes interp (gamma interp S g s) := by
  change (gamma' interp S g ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).bytes = _
  unfold gamma'
  rw [rec_eq_concretizeAll (concretizeDhPk interp) ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes)]
  rfl

end GammaHelpers

/-- Exact 3-way `memo` decomposition under `shiftTerm L₀ Δ` without `NoDhFlip`: every memo entry
is either `(M1)` a shifted legacy memo entry, `(M2)` the Bob last-resort Kyber seed leaf
`(16, 64)`, or `(M3)` a flipped `dhPk s` entry for some `s ∈ dhKeys`. -/
theorem gamma'_memo_shiftTerm_dhKeys
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {dhKeys : List DY.Bytes} {t : DY.Bytes}
    (ht : ShiftTermOk t)
    (hdk : DhFlipKeysOk (· ∈ dhKeys) t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
      z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
      (∃ s ∈ dhKeys,
        z = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s),
             shiftTerm L₀ Δ (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).shape,
             (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).bytes) ∧
        DhNormalized (DY.DiffieHellman.dhPk s) ∧
        Transparent (DY.DiffieHellman.dhPk s) ∧
        ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk s)) := by
  intro z hz
  rcases gamma'_memo_shiftTerm hLaws hL0 h11 h16 h17 ht.1 ht.2.1
      (strictShiftSafe_to_shiftSafe ht.2.2.1 interp ks g0) ht.2.2.2 z hz with
      h1 | h2 | ⟨b, hb_sub, hzb, hdb, htb, hsb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr ⟨b, (dhFlipKeysOk_iff_forall_dhSkSubterms t).mp hdk b hb_sub, ?_,
      dhNormalized_dhPk.mpr hdb, transparent_dhPk.mpr htb, (shiftSafe_dhPk interp ks g0).mpr hsb⟩)
    have hsh : (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk b)).shape =
        DY.DiffieHellman.dhPk b :=
      gamma'_shape_of_transparent interp (bridgeSem interp ks) g0 (transparent_dhPk.mpr htb)
    have hby : (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk b)).bytes =
        pubBytes interp (gamma interp (bridgeSem interp ks) g0 b) :=
      gamma'_dhPk_bytes_noOrd interp (bridgeSem interp ks) g0 b
    have hshTerm : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk b) =
        DY.DiffieHellman.dhPk (shiftTerm L₀ Δ b) :=
      mapRandIdx_dhPk (shiftIdx L₀ Δ) b
    rw [hsh, hby, hshTerm]
    exact hzb

/-! ## 4. `DhKeysDisjoint` & Turnkey Builders -/

/-- Abstract disjointness premise for flipped `dhPk s` (`s ∈ dhKeys`) entries against legacy memo
entries, each other, extra-setup leaves, `TRState` anchor suffixes, and 1-byte / participant-name
literals. -/
@[expose] def DhKeysDisjoint (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S0 : OpaqueSymbolSemantics) (g0 : Ghost) (tr0 : ExecTrace)
    (vis0 : List VisEntry) (newTerms0 : List DY.Bytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) (dhKeys : List DY.Bytes) : Prop :=
  (∀ s ∈ dhKeys, ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
    (fun t => (gamma' interp' S0 g0 t).memo),
    gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
    (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1) ∧
  (∀ s₁ ∈ dhKeys, ∀ s₂ ∈ dhKeys,
    gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁) =
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂) →
    (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape =
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape) ∧
  (∀ s ∈ dhKeys,
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) ∧
    (∀ ls ∈ storedStates r0 tr0,
      ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
        gamma interp' S0 g0 (stateAnchorPair ls).2)
        (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) ∧
    (gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)).length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes,
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) ≠ lb))

/-- `SafeEntryReal`-style memo entry coverage allowing short `< 8`-byte entries or non-injective
`[0x01#8, 0x00#8]`-suffix entries outside `allCs`. -/
@[expose] def SafeCandEntry (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (allCs : List CandEntry) (y : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (y.1 ∈ pts ∧ y.2.2.length < 8) ∨
  (assumedInjective y.1 = false ∧
    (y.2.2.length < 8 ∨ List.IsSuffix [0x01#8, 0x00#8] y.2.2)) ∨
  (∃ c ∈ allCs, EntryCovered pts shapeFn c y)

private theorem shape_eq_of_candPairSafe_ai_notPt
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {c₁ c₂ : CandEntry}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes}
    (hai₁ : c₁.ai = true) (hnpt₁ : c₁.isPt = false)
    (hc₁ : EntryCovered pts shapeFn c₁ x₁) (hc₂ : EntryCovered pts shapeFn c₂ x₂)
    (hbytes : x₁.2.2 = x₂.2.2) (hsafe : candPairSafe c₁ c₂ = true) :
    x₁.2.1 = x₂.2.1 := by
  unfold candPairSafe at hsafe
  simp only [hai₁, hnpt₁, Bool.not_true, Bool.false_and, Bool.and_false,
    Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, Nat.beq_eq, decide_eq_true_eq] at hsafe
  rcases hsafe with hb_ne | ⟨hnz, htag_eq⟩
  · exact absurd (hc₁.1.trans (hbytes.trans hc₂.1.symm)) hb_ne
  · exact (hc₁.2.2.1 hnz).trans (htag_eq ▸ (hc₂.2.2.1 (htag_eq ▸ hnz)).symm)

private theorem candPairSafe_of_noCandCollisionHsBool
    {allCs : List CandEntry} {sfxs : List HwBytes}
    (hNoCol : noCandCollisionHsBool allCs allCs sfxs = true)
    {c₁ c₂ : CandEntry} (hc₁ : c₁ ∈ allCs) (hc₂ : c₂ ∈ allCs) (hbytes : c₁.bytes = c₂.bytes) :
    candPairSafe c₁ c₂ = true := by
  unfold noCandCollisionHsBool at hNoCol
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq, Bool.and_eq_true] at hNoCol
  have hbuck : c₂ ∈ trieBucket
      ((allCs ++ allCs).foldl
        (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
      (firstTwoBytesKey c₁.bytes) := by
    rw [hbytes]
    exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
      (Or.inl (List.mem_append_left _ hc₂))
  exact List.all_eq_true.mp (List.all_eq_true.mp hNoCol.2 c₁ hc₁) c₂ hbuck

private theorem no_suffix_of_noCandCollisionHsBool
    {allCs : List CandEntry} {sfxs : List HwBytes}
    (hNoCol : noCandCollisionHsBool allCs allCs sfxs = true)
    {c : CandEntry} (hc : c ∈ allCs) (hai : c.ai = true)
    {sfx : HwBytes} (hsfx : sfx ∈ sfxs) :
    ¬ List.IsSuffix sfx c.bytes := by
  unfold noCandCollisionHsBool at hNoCol
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq, Bool.and_eq_true] at hNoCol
  have h1 := List.all_eq_true.mp hNoCol.1 c hc
  simp only [hai, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 sfx hsfx
  intro hsub
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exact h2 hdrop

private theorem cand_ai_disjoint_of_shiftExtraLeavesDisjointBool
    {allCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true)
    {c : CandEntry} (hc : c ∈ allCs) (hai : c.ai = true) :
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 c.bytes) ∧
    (∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx c.bytes) ∧
    c.bytes.length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
  unfold shiftExtraLeavesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  have h1 := List.all_eq_true.mp hb.2 c hc
  simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨fun e he hsub => ?_, fun sfx hsfx hsub => ?_,
    bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · have h2 := List.all_eq_true.mp h1.1.1.1 e he
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop
  · have h2 := List.all_eq_true.mp h1.1.1.2 sfx hsfx
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop

/-- **Turnkey `ListCovers` `DhKeysDisjoint` Builder:**
Discharges `DhKeysDisjoint` directly from `ListCovers` (`hNew` + `hProxy`), `hDhCov`,
`noCandCollisionHsBool allCs allCs sfxs = true`, `hAnchors`, and
`shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true` — ZERO new certificates! -/
theorem dhKeysDisjoint_of_listCovers
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 pts dhKeys : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {allCs : List CandEntry} {sfxs anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hNew : ListCovers pts shapeFn allCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 g0 t).memo))
    (hProxy : ListCovers pts shapeFn allCs
      ((((vis0.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r0 tr0).flatMap trStateProxyRoots ++
        storedSecrets tr0 ++
        plaintextTerms vis0).flatMap fun t => (gamma' interp' S0 g0 t).memo))
    (hDhCov : ∀ s ∈ dhKeys, ∃ c ∈ allCs, c.ai = true ∧ c.isPt = false ∧
      EntryCovered pts shapeFn c
        (DY.DiffieHellman.dhPk s,
         (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
         gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)))
    (hNoCol : noCandCollisionHsBool allCs allCs sfxs = true)
    (hAnchors : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true) :
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves dhKeys := by
  have hcheck : ∀ {s : DY.Bytes} {c₁ : CandEntry} {y : DY.Bytes × DY.Bytes × HwBytes},
      c₁ ∈ allCs → c₁.ai = true → c₁.isPt = false →
      EntryCovered pts shapeFn c₁
        (DY.DiffieHellman.dhPk s,
         (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
         gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)) →
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
      (∃ c₂ ∈ allCs, EntryCovered pts shapeFn c₂ y) →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1 := by
    intro s c₁ y hc₁ hai₁ hnpt₁ hcov₁ hbytes ⟨c₂, hc₂, hcov₂⟩
    have hcb : c₁.bytes = c₂.bytes := hcov₁.1.trans (hbytes.trans hcov₂.1.symm)
    exact shape_eq_of_candPairSafe_ai_notPt hai₁ hnpt₁ hcov₁ hcov₂ hbytes
      (candPairSafe_of_noCandCollisionHsBool hNoCol hc₁ hc₂ hcb)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s hs
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsend], hmy⟩))
      · rcases serialize_localTR_memo interp' S0 g0 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes (hProxy y (List.mem_flatMap.mpr ⟨p, by
            simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hmp⟩))
        · exfalso
          have hdisj := (cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc₁ hai₁).2.1
            _ (hAnchors ls hls)
          rw [hcov₁.1, hbytes] at hdisj
          exact hdisj hsfx
      · exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsec], hmy⟩))
      · exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩))
    · exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes (hNew y hy_new)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s₁ hs₁
    obtain ⟨c₂, hc₂, _, _, hcov₂⟩ := hDhCov s₂ hs₂
    exact hcheck hc₁ hai₁ hnpt₁ hcov₁ hbytes ⟨c₂, hc₂, hcov₂⟩
  · intro s hs
    obtain ⟨c₁, hc₁, hai₁, _, hcov₁⟩ := hDhCov s hs
    obtain ⟨h1, h2, h3, h4⟩ := cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4
    exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-- **Turnkey `SafeCandEntry` `DhKeysDisjoint` Builder:**
For `SafeEntryReal`-style callers (`RealStep2` / `N20` / `SkippedKeyReplay` / `N39`) where every
entry in `(prefixTerms ++ newTerms0).flatMap memo` satisfies `SafeCandEntry pts shapeFn allCs`
and every `dhPk s` (`s ∈ dhKeys`) is covered by a `c ∈ allCs` with `8 ≤ c.bytes.length`. -/
theorem dhKeysDisjoint_of_safeEntry
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 pts dhKeys : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {allCs : List CandEntry} {sfxs anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hSafe : ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
      (fun t => (gamma' interp' S0 g0 t).memo), SafeCandEntry pts shapeFn allCs y)
    (hDhCov : ∀ s ∈ dhKeys, ∃ c ∈ allCs, c.ai = true ∧ c.isPt = false ∧ 8 ≤ c.bytes.length ∧
      EntryCovered pts shapeFn c
        (DY.DiffieHellman.dhPk s,
         (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
         gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)))
    (hNoCol : noCandCollisionHsBool allCs allCs sfxs = true)
    (h0100 : [0x01#8, 0x00#8] ∈ sfxs)
    (hAnchors : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true) :
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves dhKeys := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hlen8, hcov₁⟩ := hDhCov s hs
    have hcb₁ : c₁.bytes = gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) := hcov₁.1
    rcases hSafe y hy with ⟨_, hlt8⟩ | ⟨_, hlt8 | hsuf0100⟩ | ⟨c₂, hc₂, hcov₂⟩
    · rw [← hbytes, ← hcb₁] at hlt8; omega
    · rw [← hbytes, ← hcb₁] at hlt8; omega
    · exfalso
      rw [← hbytes, ← hcb₁] at hsuf0100
      exact no_suffix_of_noCandCollisionHsBool hNoCol hc₁ hai₁ h0100 hsuf0100
    · have hcb : c₁.bytes = c₂.bytes := hcb₁.trans (hbytes.trans hcov₂.1.symm)
      exact shape_eq_of_candPairSafe_ai_notPt hai₁ hnpt₁ hcov₁ hcov₂ hbytes
        (candPairSafe_of_noCandCollisionHsBool hNoCol hc₁ hc₂ hcb)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, _, hcov₁⟩ := hDhCov s₁ hs₁
    obtain ⟨c₂, hc₂, _, _, _, hcov₂⟩ := hDhCov s₂ hs₂
    have hcb : c₁.bytes = c₂.bytes := hcov₁.1.trans (hbytes.trans hcov₂.1.symm)
    exact shape_eq_of_candPairSafe_ai_notPt hai₁ hnpt₁ hcov₁ hcov₂ hbytes
      (candPairSafe_of_noCandCollisionHsBool hNoCol hc₁ hc₂ hcb)
  · intro s hs
    obtain ⟨c₁, hc₁, hai₁, _, _, hcov₁⟩ := hDhCov s hs
    obtain ⟨h1, h2, h3, h4⟩ := cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4
    exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-- Variant of `dhKeysDisjoint_of_safeEntry` taking separate `hNew` and `hProxy` (splitting
`storedStates` via `serialize_localTR_memo` automatically). -/
theorem dhKeysDisjoint_of_safeEntry_proxy
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 pts dhKeys : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {allCs : List CandEntry} {sfxs anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hNew : ∀ y ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
      SafeCandEntry pts shapeFn allCs y)
    (hProxy : ∀ y ∈ ((((vis0.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r0 tr0).flatMap trStateProxyRoots ++
        storedSecrets tr0 ++
        plaintextTerms vis0).flatMap fun t => (gamma' interp' S0 g0 t).memo),
      SafeCandEntry pts shapeFn allCs y)
    (hDhCov : ∀ s ∈ dhKeys, ∃ c ∈ allCs, c.ai = true ∧ c.isPt = false ∧ 8 ≤ c.bytes.length ∧
      EntryCovered pts shapeFn c
        (DY.DiffieHellman.dhPk s,
         (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
         gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)))
    (hNoCol : noCandCollisionHsBool allCs allCs sfxs = true)
    (h0100 : [0x01#8, 0x00#8] ∈ sfxs)
    (hAnchors : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true) :
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves dhKeys := by
  have hcheck : ∀ {s : DY.Bytes} {c₁ : CandEntry} {y : DY.Bytes × DY.Bytes × HwBytes},
      c₁ ∈ allCs → c₁.ai = true → c₁.isPt = false → 8 ≤ c₁.bytes.length →
      EntryCovered pts shapeFn c₁
        (DY.DiffieHellman.dhPk s,
         (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
         gamma interp' S0 g0 (DY.DiffieHellman.dhPk s)) →
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
      SafeCandEntry pts shapeFn allCs y →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1 := by
    intro s c₁ y hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes hse
    have hcb₁ : c₁.bytes = gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) := hcov₁.1
    rcases hse with ⟨_, hlt8⟩ | ⟨_, hlt8 | hsuf0100⟩ | ⟨c₂, hc₂, hcov₂⟩
    · rw [← hbytes, ← hcb₁] at hlt8; omega
    · rw [← hbytes, ← hcb₁] at hlt8; omega
    · exfalso
      rw [← hbytes, ← hcb₁] at hsuf0100
      exact no_suffix_of_noCandCollisionHsBool hNoCol hc₁ hai₁ h0100 hsuf0100
    · have hcb : c₁.bytes = c₂.bytes := hcb₁.trans (hbytes.trans hcov₂.1.symm)
      exact shape_eq_of_candPairSafe_ai_notPt hai₁ hnpt₁ hcov₁ hcov₂ hbytes
        (candPairSafe_of_noCandCollisionHsBool hNoCol hc₁ hc₂ hcb)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs y hy hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hlen8, hcov₁⟩ := hDhCov s hs
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsend], hmy⟩))
      · rcases serialize_localTR_memo interp' S0 g0 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes (hProxy y (List.mem_flatMap.mpr ⟨p, by
            simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hmp⟩))
        · exfalso
          have hdisj := (cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc₁ hai₁).2.1
            _ (hAnchors ls hls)
          rw [hcov₁.1, hbytes] at hdisj
          exact hdisj hsfx
      · exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsec], hmy⟩))
      · exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes
          (hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩))
    · exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes (hNew y hy_new)
  · intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨c₁, hc₁, hai₁, hnpt₁, hlen8, hcov₁⟩ := hDhCov s₁ hs₁
    obtain ⟨c₂, hc₂, _, _, _, hcov₂⟩ := hDhCov s₂ hs₂
    exact hcheck hc₁ hai₁ hnpt₁ hlen8 hcov₁ hbytes (Or.inr (Or.inr ⟨c₂, hc₂, hcov₂⟩))
  · intro s hs
    obtain ⟨c₁, hc₁, hai₁, _, _, hcov₁⟩ := hDhCov s hs
    obtain ⟨h1, h2, h3, h4⟩ := cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4
    exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-- **Turnkey `SafeCandEntry` `ExtraLeavesDisjoint` Builder:**
For `SafeEntryReal`-style callers (`RealStep2` / `N20` / `SkippedKeyReplay` / `N39`) where every
entry in `(prefixTerms ++ newTerms0).flatMap memo` satisfies `SafeCandEntry pts shapeFn allCs`,
every extra leaf has length `≥ 8`, and `[0x01#8, 0x00#8] ∈ anchorSfxs`. -/
theorem extraLeavesDisjoint_of_safeEntry
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {allCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hSafe : ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
      (fun t => (gamma' interp' S0 g0 t).memo), SafeCandEntry pts shapeFn allCs y)
    (hPtShort : ∀ y ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
      assumedInjective y.1 = true → y.1 ∈ pts → y.2.2.length < 8 →
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
          gamma interp' S0 g0 (stateAnchorPair ls).2) y.2.2) ∧
      y.2.2.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, y.2.2 ≠ lb))
    (hExLen8 : ∀ e ∈ extraLeaves, 8 ≤ e.2.2.length)
    (h0100 : [0x01#8, 0x00#8] ∈ anchorSfxs)
    (hAnchors : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  have hb' := hb
  unfold shiftExtraLeavesDisjointBool at hb'
  simp only [Bool.and_eq_true] at hb'
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, _⟩ := hb'
  have h_ex_ne_c : ∀ e ∈ extraLeaves, ∀ c ∈ allCs, e.2.2 ≠ c.bytes := fun e he c hc =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) c hc)
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx e.2.2 := by
    intro e he sfx hsfx hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he y hy heq
    have hy' : y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
        (fun t => (gamma' interp' S0 g0 t).memo) := by
      rw [List.flatMap_append]; exact hy
    have hlen8 := hExLen8 e he
    rcases hSafe y hy' with ⟨_, hlt8⟩ | ⟨_, hlt8 | hsuf0100⟩ | ⟨c, hc, hcov⟩
    · rw [← heq] at hlt8; omega
    · rw [← heq] at hlt8; omega
    · rw [← heq] at hsuf0100; exact h_ex_no_anc e he _ h0100 hsuf0100
    · exact h_ex_ne_c e he c hc (heq.trans hcov.1.symm)
  · intro e he ls hls
    exact h_ex_no_anc e he _ (hAnchors ls hls)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
      exact absurd hdrop h
  · intro e he
    have h1 := List.all_eq_true.mp hExLit e he
    simp only [Bool.and_eq_true] at h1
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro y hy hinj
    have hy' : y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
        (fun t => (gamma' interp' S0 g0 t).memo) := by
      rw [List.flatMap_append]; exact List.mem_append_right _ hy
    rcases hSafe y hy' with ⟨hpt, hlt8⟩ | ⟨hf, _⟩ | ⟨c, hc, hcov⟩
    · obtain ⟨hno_anc, hne1, hne_name⟩ := hPtShort y hy hinj hpt hlt8
      refine ⟨fun e he hsub => ?_, hno_anc, hne1, hne_name⟩
      have hlen_le := hsub.length_le
      have hlen8 := hExLen8 e he
      omega
    · rw [hinj] at hf; cases hf
    · obtain ⟨h1, h2, h3, h4⟩ :=
        cand_ai_disjoint_of_shiftExtraLeavesDisjointBool hb hc (hcov.2.1 hinj)
      rw [hcov.1] at h1 h2 h3 h4
      exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-- **Turnkey `RealDag` / `SafeMemo` `DhKeysDisjoint` Builder:**
Discharges `DhKeysDisjoint` directly from `shiftExtraLeavesBytesDisjointBool = true` together
with `hDhBytes`, `hDhInjAll`, `hDhPair`, and `hStsAnc`. -/
theorem dhKeysDisjoint_of_bytesBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 dhKeys : List DY.Bytes}
    {allBytes injBytes anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (hDhBytes : ∀ s ∈ dhKeys, gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) ∈ injBytes)
    (hDhInjAll : ∀ s ∈ dhKeys,
      ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
        (fun t => (gamma' interp' S0 g0 t).memo),
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1)
    (hDhPair : ∀ s₁ ∈ dhKeys, ∀ s₂ ∈ dhKeys,
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁) =
        gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂) →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape =
        (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape)
    (hStsAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs extraLeaves = true) :
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves dhKeys := by
  unfold shiftExtraLeavesBytesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  refine ⟨hDhInjAll, hDhPair, fun s hs => ?_⟩
  have h1 := List.all_eq_true.mp hb.2 _ (hDhBytes s hs)
  simp only [Bool.and_eq_true] at h1
  refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
    fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · have h2 := List.all_eq_true.mp h1.1.1.1 e he
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop
  · have h2 := List.all_eq_true.mp h1.1.1.2 _ (hStsAnc ls hls)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop

/-! ## 5. Drop-in `*_noOrd` Wrappers (`MemoCollision`, `Recv`, `BobStart`, `StepReads`) -/

private theorem assumedInjectiveKg_eq_legacy_noOrd (t : DY.Bytes) :
    assumedInjectiveKg t = assumedInjective t := rfl

private theorem filter_vis_flatMap_shift_noOrd (L₀ Δ : Nat)
    (k : DY.Libsignal.Composed.Refinement.VisEventKind) (vis0 : List VisEntry) :
    ((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == k)).flatMap (·.terms) =
      ((vis0.filter (·.kind == k)).flatMap (·.terms)).map (shiftTerm L₀ Δ) := by
  induction vis0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, shiftVisEntry]
    by_cases hv : (v.kind == k) = true <;> simp [hv, ih]

private theorem concatPrefixes_memo_all_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (assumedInjective x.1 = false ∧
          List.IsSuffix (gamma interp S g tail) x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (assumedInjective x.1 = false ∧
          ∃ p ∈ ps, x.2.2 = gamma interp S g p)
  | [], _, _, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil] at hx
    exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons] at hx
    dsimp only [DY.Concat.concat] at hx
    rw [gamma'_concat_noOrd] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos⟩ := hps p List.mem_cons_self
    have hps_tail : ∀ q ∈ ps, ∃ v : ByteArray, q = DY.Literal.literalToBytes v ∧ 0 < v.size :=
      fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hconcat_len_suf : ∀ (qs : List DY.Bytes),
        List.IsSuffix (gamma interp S g tail)
          (gamma interp S g (_root_.Comparse.concatPrefixes qs tail)) := by
      intro qs
      induction qs with
      | nil => rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
      | cons q qs' ihq =>
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
        unfold gamma; dsimp only [DY.Concat.concat]; rw [gamma'_concat_noOrd]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · exact SendRecvNoCol.assumedInjectiveKg_concat _ _
      · exact (hconcat_len_suf ps).trans (List.suffix_append _ _)
      · have hp_len : 0 < (gamma' interp S g p).bytes.length := by
          rw [hp_eq, gamma'_literalToBytes_noOrd]
          simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hv_pos
        have hsuf_le := (hconcat_len_suf ps).length_le
        rw [List.length_append]
        change (gamma interp S g tail).length <
          (gamma' interp S g p).bytes.length +
            (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
        omega
    · rw [hp_eq, gamma'_literalToBytes_noOrd] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp; subst hxp
      refine Or.inr (Or.inr ⟨?_, p, List.mem_cons_self, ?_⟩)
      · exact SendRecvNoCol.assumedInjectiveKg_lit { lit := v }
      · rw [hp_eq]; unfold gamma; rw [gamma'_literalToBytes_noOrd]; rfl
    · rcases concatPrefixes_memo_all_noOrd interp S g ps tail hps_tail x hxt with
          h1 | h2 | ⟨ha, q, hq, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨ha, q, List.mem_cons_of_mem _ hq, hb⟩)

private theorem bool_lit_len1_noOrd (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
    (∀ interp S g, (gamma interp S g p).length = 1) := by
  obtain ⟨ba, hsz, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  refine ⟨⟨ba, rfl, by omega⟩, fun interp S g => ?_⟩
  unfold gamma; rw [gamma'_literalToBytes_noOrd]
  simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hsz

private theorem slowNat_lit_pos_noOrd :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      (∀ interp S g, (gamma interp S g p).length = 1)
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact bool_lit_len1_noOrd false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact bool_lit_len1_noOrd true hb
    · exact slowNat_lit_pos_noOrd n hp'

private theorem serialize_pqxdh_memo_all_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' interp S g ls.state.sk).memo ∨
    (assumedInjective x.1 = false ∧
      List.IsSuffix (gamma interp S g ls.state.sk) x.2.2 ∧
      (gamma interp S g ls.state.sk).length < x.2.2.length) ∨
    (assumedInjective x.1 = false ∧
      (x.2.2.length = 1 ∨ x.2.2 ∈ shiftPqxdhSerNameBytes)) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge] at hx
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      ((gamma interp S g p).length = 1 ∨ gamma interp S g p ∈ shiftPqxdhSerNameBytes) := by
    intro p hp
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hnat | rfl) | (hb1 | hb2)
    · obtain ⟨hl, hval⟩ := slowNat_lit_pos_noOrd _ hnat; exact ⟨hl, Or.inl (hval interp S g)⟩
    · refine ⟨⟨ls.participant.toUTF8, rfl, ?_⟩, Or.inr ?_⟩
      · rcases hpart with h | h <;> rw [h]
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.alice_utf8_sizes.2; omega
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bob_utf8_sizes.2; omega
      · unfold gamma; rw [gamma'_literalToBytes_noOrd]
        rcases hpart with h | h <;>
          simp [h, node, ← pqxdhSerNameBytes_eq_shift, CleanLift.pqxdhSerNameBytes]
    · obtain ⟨hl, hval⟩ := bool_lit_len1_noOrd _ hb1; exact ⟨hl, Or.inl (hval interp S g)⟩
    · obtain ⟨hl, hval⟩ := bool_lit_len1_noOrd _ hb2; exact ⟨hl, Or.inl (hval interp S g)⟩
  rcases concatPrefixes_memo_all_noOrd interp S g _ ls.state.sk (fun p hp => (hps p hp).1) x hx with
      h1 | h2 | ⟨ha, p, hp, hxb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨ha, hxb ▸ (hps p hp).2⟩)

private theorem memo_concatPrefixes_sub_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes) (y : DY.Bytes × DY.Bytes × HwBytes),
      ((∃ p ∈ ps, y ∈ (gamma' interp S g p).memo) ∨ y ∈ (gamma' interp S g tail).memo) →
      y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo
  | [], _, _, h => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
    rcases h with ⟨_, hm, _⟩ | hy
    · cases hm
    · exact hy
  | p :: ps, tail, y, h => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    change y ∈ (gamma' interp S g (({ lhs := p, rhs := _root_.Comparse.concatPrefixes ps tail } :
      DY.Concat.Concat.SubF DY.Bytes).pack)).memo
    rw [gamma'_concat_noOrd]
    simp only [node, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    right
    rcases h with ⟨q, hq, hy⟩ | hy
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hy
      · exact Or.inr (memo_concatPrefixes_sub_noOrd interp S g ps tail y (Or.inl ⟨q, hq', hy⟩))
    · exact Or.inr (memo_concatPrefixes_sub_noOrd interp S g ps tail y (Or.inr hy))

private theorem memo_recvList_empty_sub_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) (y : DY.Bytes × DY.Bytes × HwBytes),
      y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes)).memo →
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_nil]
    exact hy
  | _ :: cs, y, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    exact memo_concatPrefixes_sub_noOrd interp S g _ _ y
      (Or.inr (memo_recvList_empty_sub_noOrd interp S g cs y hy))

private theorem memo_recvList_mem_sub_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {c : RecvChain}, c ∈ cs →
      ∀ {r : DY.Bytes},
        r ∈ [c.ratchetKey, c.chainKey] ++
            (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++
            (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx →
        ∀ y ∈ (gamma' interp S g r).memo,
        y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
          (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hc, _, _, _, _ => by cases hc
  | _ :: cs, c, hc, r, hr, y, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine memo_concatPrefixes_sub_noOrd interp S g _ _ y (Or.inl ⟨r, ?_, hy⟩)
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvChain_serialize_eq,
          Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq,
          Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    · exact memo_concatPrefixes_sub_noOrd interp S g _ _ y
        (Or.inr (memo_recvList_mem_sub_noOrd interp S g cs hc' hr y hy))

private theorem memo_recvList_getLast_tail_sub_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {cLast : RecvChain}, cs.getLast? = some cLast →
      ∀ y ∈ (gamma' interp S g (recvTailTerm cLast)).memo,
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, h, _, _ => by cases h
  | [c], cLast, h, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_nil,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvChain_serialize_eq]
    have hsplit : _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.ratchetKey ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.chainKey ++
            ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++
              (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize c.rIdx)))
        (DY.Literal.literalToBytes .empty) =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.ratchetKey ++
         (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize c.chainKey)
        (recvTailTerm c) := by
      rw [← List.append_assoc,
          ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_append_eq]
      rfl
    rw [hsplit]
    exact memo_concatPrefixes_sub_noOrd interp S g _ _ y (Or.inr hy)
  | _ :: d :: ds, cLast, h, y, hy => by
    rw [List.getLast?_cons_cons] at h
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    exact memo_concatPrefixes_sub_noOrd interp S g _ _ y
      (Or.inr (memo_recvList_getLast_tail_sub_noOrd interp S g (d :: ds) h y hy))

private theorem trStateProxyRoots_memo_sub_serialize_noOrd (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState TRState) {r : DY.Bytes}
    (hr : r ∈ trStateProxyRoots ls) {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' interp S g r).memo) :
    y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo ∨
      (assumedInjective y.1 = false ∧ y.2.2.length = 1) := by
  have hbool : ∀ (b : Bool),
      r ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b →
      assumedInjective y.1 = false ∧ y.2.2.length = 1 := by
    intro b hb
    obtain ⟨ba, hsz, hser⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hb; subst hb
    rw [gamma'_literalToBytes_noOrd] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    refine ⟨Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_lit_eq ba, ?_⟩
    simp only [ofByteArray, List.length_map, Array.length_toList]; exact hsz
  have hser := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_tr_eq_bridge ls
  have hsub_head : ∀ {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.participant ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.state.peer ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.myIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.peerIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.rk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.dhs ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.cks ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize ls.state.ns ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize ls.state.pn ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.sid ++
          ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize ls.state.initiator ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize ls.state.rIdx ++
          (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize ls.state.spqr))))))))))) →
      y ∈ (gamma' interp S g p).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := by
    intro p hp hyp; rw [hser]; exact memo_concatPrefixes_sub_noOrd interp S g _ _ y (Or.inl ⟨p, hp, hyp⟩)
  have hsub_tail : y ∈ (gamma' interp S g
      ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv)).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := by
    intro hyp; rw [hser]; exact memo_concatPrefixes_sub_noOrd interp S g _ _ y (Or.inr hyp)
  have hsb : ∀ b : DY.Bytes, b ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize b := by
    intro b; rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq]; simp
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
  · exact Or.inl (hsub_tail (memo_recvList_empty_sub_noOrd interp S g ls.state.recv y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_head (by simp [hsb]) hy)
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_mem_sub_noOrd interp S g ls.state.recv
        (List.mem_of_getLast? hlast) (by simp) y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact Or.inl (hsub_tail (memo_recvList_empty_sub_noOrd interp S g ls.state.recv y hy))
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_getLast_tail_sub_noOrd interp S g ls.state.recv hlast y hy))
  · exact Or.inl (hsub_tail (memo_recvList_mem_sub_noOrd interp S g ls.state.recv hc (by simp; tauto) y hy))

/-- **Universal `NoDhFlip`-Free `MemoCollisionOnKeygen` Refutation under `+Δ` Shift:**
Exact drop-in for `ShiftLiftMemo.not_memoCollisionOnKeygen_of_shift`, replacing `ShiftMemoTermOk`
with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_memoCollisionOnKeygen_of_shift_noOrd
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 dhKeys : List DY.Bytes}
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
    (hOkNew : ∀ t ∈ newTerms0, ShiftTermOk t)
    (hDkNew : ∀ t ∈ newTerms0, DhFlipKeysOk (· ∈ dhKeys) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk t)
    (hDkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), DhFlipKeysOk (· ∈ dhKeys) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, ShiftTermOk t)
    (hDkPts : ∀ t ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) := by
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
  have hshape_patch : ∀ u, (gamma' interp S0 g0 u).shape = (gamma' interp' S0 g0 u).shape := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.shape
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  have hgamma_patch : ∀ u, gamma interp S0 g0 u = gamma interp' S0 g0 u := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  have hshift_memo : ∀ t0, ShiftTermOk t0 → DhFlipKeysOk (· ∈ dhKeys) t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ t0)).memo,
        (∃ y ∈ (gamma' interp' S0 g0 t0).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2)) ∨
        (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ z = (randTerm ts sz, randTerm ts sz, bs)) ∨
        (∃ s ∈ dhKeys,
          z = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s),
               shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape,
               gamma interp' S0 g0 (DY.DiffieHellman.dhPk s))) := by
    intro t0 hok hdk z hz
    rcases gamma'_memo_shiftTerm_dhKeys hc.1 hL0 h11 h16 h17 hok hdk z hz with
        ⟨y, hy, hzy, _, _⟩ | hz16 | ⟨s, hs, hzs, _, _, _⟩
    · exact Or.inl ⟨y, hmemo_patch t0 ▸ hy, hzy⟩
    · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩)
    · refine Or.inr (Or.inr ⟨s, hs, ?_⟩)
      rw [← hshape_patch (DY.DiffieHellman.dhPk s), ← hgamma_patch (DY.DiffieHellman.dhPk s)]
      exact hzs
  have hshift_memo_noFlip : ∀ t0, ShiftMemoTermOk L₀ Δ t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ t0)).memo,
        (∃ y ∈ (gamma' interp' S0 g0 t0).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2)) ∨
        (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ z = (randTerm ts sz, randTerm ts sz, bs)) := by
    intro t0 hok z hz
    rcases gamma'_memo_shiftTerm_noFlip hc.1 hL0 h11 h16 h17 hok.1 hok.2.1 hok.2.2.1
        (strictShiftSafe_to_shiftSafe hok.2.2.2.1 interp ks g0) hok.2.2.2.2 z hz with
        ⟨y, hy, hzy, _, _⟩ | hz16
    · left; exact ⟨y, hmemo_patch t0 ▸ hy, hzy⟩
    · right; exact ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, hz16⟩
  have hshift_gamma : ∀ t0, ShiftTermOk t0 →
      gamma interp SN gN (shiftTerm L₀ Δ t0) = gamma interp' S0 g0 t0 := by
    intro t0 hok
    rw [← hgamma_patch t0]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hok.1
      (strictShiftSafe_to_shiftSafe hok.2.2.1 interp ks g0)
  have hsendsN : (((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == .send)).flatMap (·.terms)) =
      ((vis0.filter (·.kind == .send)).flatMap (·.terms)).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift_noOrd L₀ Δ .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry L₀ Δ)) =
      (plaintextTerms vis0).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift_noOrd L₀ Δ .pt vis0
  have hstsN : storedStatesN ks trN = (storedStates r0 tr0).map (shiftLocalTR L₀ Δ) :=
    shiftTraceRel_storedStates ks r0 hA hB hNeR hnA hnB hr
  obtain ⟨hExNeAll, hExAnc, hExPair, hExLit, hNewInjEx⟩ := hExDisj
  obtain ⟨hDhVsAll, hDhPair, hDhEx⟩ := hDhDisj
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hptsN, ← List.map_append] at hpt₁ hpt₂
  -- Classify `x₁ ∈ newN`
  have hx₁_cls :
      (∃ y₁ ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
        x₁ = (shiftTerm L₀ Δ y₁.1, shiftTerm L₀ Δ y₁.2.1, y₁.2.2)) ∨
      (∃ ts₁ sz₁ bs₁, (ts₁, sz₁, bs₁) ∈ extraLeaves ∧
        x₁ = (randTerm ts₁ sz₁, randTerm ts₁ sz₁, bs₁)) ∨
      (∃ s₁ ∈ dhKeys,
        x₁ = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s₁),
              shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape,
              gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁))) := by
    obtain ⟨t₁N, ht₁N, hmx₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁N
    rcases hshift_memo t₁ (hOkNew t₁ ht₁) (hDkNew t₁ ht₁) x₁ hmx₁ with
        ⟨y₁, hy₁, heq₁⟩ | hex₁ | hdh₁
    · exact Or.inl ⟨y₁, List.mem_flatMap.mpr ⟨t₁, ht₁, hy₁⟩, heq₁⟩
    · exact Or.inr (Or.inl hex₁)
    · exact Or.inr (Or.inr hdh₁)
  -- Classify `x₂ ∈ prefixN ++ newN`
  have hx₂_cls :
      (∃ y₂ ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 g0 t).memo)) ++
              (newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo)),
        x₂ = (shiftTerm L₀ Δ y₂.1, shiftTerm L₀ Δ y₂.2.1, y₂.2.2)) ∨
      (∃ ts₂ sz₂ bs₂, (ts₂, sz₂, bs₂) ∈ extraLeaves ∧
        x₂ = (randTerm ts₂ sz₂, randTerm ts₂ sz₂, bs₂)) ∨
      (∃ s₂ ∈ dhKeys,
        x₂ = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s₂),
              shiftTerm L₀ Δ (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape,
              gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂))) ∨
      (assumedInjective x₂.1 = false ∧
        ((∃ e ∈ extraLeaves, List.IsSuffix e.2.2 x₂.2.2 ∧ e.2.2.length < x₂.2.2.length) ∨
         (∃ ls ∈ storedStates r0 tr0,
            List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
              gamma interp' S0 g0 (stateAnchorPair ls).2) x₂.2.2) ∨
         (x₂.2.2.length = 1 ∨ x₂.2.2 ∈ shiftPqxdhSerNameBytes))) := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂N
      rw [hsendsN, hstsN, hptsN] at ht₂N
      simp only [List.mem_append, List.mem_map] at ht₂N
      rcases ht₂N with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
      · rcases hshift_memo t₂ (hOkSends t₂ hsend) (hDkSends t₂ hsend) x₂ hmx₂ with
            ⟨y₂, hy₂, heq₂⟩ | hex₂ | hdh₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, principalTerms, hsend]
        · exact Or.inr (Or.inl hex₂)
        · exact Or.inr (Or.inr (Or.inl hdh₂))
      · rcases serialize_localTR_memo interp SN gN (shiftLocalTR L₀ Δ ls) hmx₂ with
            ⟨rN, hrN, hmrN⟩ | ⟨hinj₂, hsuf₂⟩
        · rw [trStateProxyRoots_shiftLocalTR] at hrN
          obtain ⟨r0p, hr0p, rfl⟩ := List.mem_map.mp hrN
          rcases hshift_memo r0p (hOkSts ls hls r0p hr0p) (hDkSts ls hls r0p hr0p) x₂ hmrN with
              ⟨y₂, hy₂, heq₂⟩ | hex₂ | hdh₂
          · rcases trStateProxyRoots_memo_sub_serialize_noOrd interp' S0 g0 ls hr0p hy₂ with
                hsub | ⟨hai, hlen1⟩
            · refine Or.inl ⟨y₂, List.mem_append_left _
                (List.mem_flatMap.mpr ⟨DY.Comparse.serialize ls, ?_, hsub⟩), heq₂⟩
              simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩))
            · refine Or.inr (Or.inr (Or.inr ⟨?_, Or.inr (Or.inr (Or.inl ?_))⟩))
              · rw [heq₂, ← assumedInjectiveKg_eq_legacy_noOrd, assumedInjectiveKg_shiftTerm]; exact hai
              · rw [heq₂]; exact hlen1
          · exact Or.inr (Or.inl hex₂)
          · exact Or.inr (Or.inr (Or.inl hdh₂))
        · rw [stateAnchorPair_shiftLocalTR] at hsuf₂
          have ha1_mem : (stateAnchorPair ls).1 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          have ha2_mem : (stateAnchorPair ls).2 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          rw [hshift_gamma _ (hOkSts ls hls _ ha1_mem),
              hshift_gamma _ (hOkSts ls hls _ ha2_mem)] at hsuf₂
          exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inl ⟨ls, hls, hsuf₂⟩)⟩))
      · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
            ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
        · rcases hshift_memo_noFlip t0 hok_t0 x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂
          · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t0, ?_, hy₂⟩), heq₂⟩
            simp [prefixTerms, principalTerms, ht0_sec]
          · exact Or.inr (Or.inl hex₂)
        · rcases serialize_pqxdh_memo_all_noOrd interp SN gN ls hpart hmx₂ with
              hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
          · rw [hsk_eq, gamma'_randTerm_noOrd] at hmxsk
            simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
            exact Or.inr (Or.inl ⟨ts, sz, gN.σ ts sz, hmem_ex, hmxsk⟩)
          · have hγsk : gamma interp SN gN ls.state.sk = gN.σ ts sz := by
              rw [hsk_eq]; unfold gamma; rw [gamma'_randTerm_noOrd]; simp [hsz, node]
            rw [hγsk] at hsuf hlt
            exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inl ⟨(ts, sz, gN.σ ts sz), hmem_ex, hsuf, hlt⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inr hlit)⟩))
      · rcases hshift_memo t₂ (hOkPts t₂ hpt) (hDkPts t₂ hpt) x₂ hmx₂ with
            ⟨y₂, hy₂, heq₂⟩ | hex₂ | hdh₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, hpt]
        · exact Or.inr (Or.inl hex₂)
        · exact Or.inr (Or.inr (Or.inl hdh₂))
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂N
      rcases hshift_memo t₂ (hOkNew t₂ ht₂) (hDkNew t₂ ht₂) x₂ hmx₂ with
          ⟨y₂, hy₂, heq₂⟩ | hex₂ | hdh₂
      · exact Or.inl ⟨y₂, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₂, ht₂, hy₂⟩), heq₂⟩
      · exact Or.inr (Or.inl hex₂)
      · exact Or.inr (Or.inr (Or.inl hdh₂))
  -- Combine all 3 × 4 cases of `hx₁_cls` × `hx₂_cls`:
  rcases hx₁_cls with ⟨y₁, hy₁, rfl⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨hinj₂, hbad₂⟩
    · -- (M1, M1): direct black-box contradiction with legacy `hNoMemo0`!
      refine hNoMemo0 ⟨y₁, hy₁, y₂, hy₂, ?_, ?_, ?_, ?_, hbytes⟩
      · intro heq; exact hne_sh (congrArg (shiftTerm L₀ Δ) heq)
      · rcases hinj with h1 | h2
        · left; rwa [assumedInjectiveKg_shiftTerm] at h1
        · right; rwa [assumedInjectiveKg_shiftTerm] at h2
      · intro hp1
        have hp1N : shiftTerm L₀ Δ y₁.1 ∈ (plaintextTerms vis0 ++ newPts0).map (shiftTerm L₀ Δ) :=
          List.mem_map_of_mem hp1
        obtain ⟨hnot2, hinj2, hnk2⟩ := hpt₁ hp1N
        refine ⟨fun hp2 => hnot2 (List.mem_map_of_mem hp2), ?_,
          fun hk2 => hnk2 (shiftTerm_attackerKnows hr hk2)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj2
      · intro hp2
        have hp2N : shiftTerm L₀ Δ y₂.1 ∈ (plaintextTerms vis0 ++ newPts0).map (shiftTerm L₀ Δ) :=
          List.mem_map_of_mem hp2
        obtain ⟨hnot1, hinj1, hnk1⟩ := hpt₂ hp2N
        refine ⟨fun hp1 => hnot1 (List.mem_map_of_mem hp1), ?_,
          fun hk1 => hnk1 (shiftTerm_attackerKnows hr hk1)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj1
    · -- (M1, M2)
      exact hExNeAll (ts₂, sz₂, bs₂) he₂ y₁ (List.mem_append_right _ hy₁) hbytes.symm
    · -- (M1, M3)
      have hy₁_all : y₁ ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
          (fun t => (gamma' interp' S0 g0 t).memo) := by
        rw [List.flatMap_append]; exact List.mem_append_right _ hy₁
      exact hne_sh (congrArg (shiftTerm L₀ Δ) (hDhVsAll s₂ hs₂ y₁ hy₁_all hbytes.symm).symm)
    · -- (M1, NI)
      have hinj₁ : assumedInjective y₁.1 = true := by
        rcases hinj with h1 | h2
        · rwa [assumedInjectiveKg_shiftTerm] at h1
        · rw [assumedInjectiveKg_eq_legacy_noOrd, hinj₂] at h2; cases h2
      obtain ⟨hno_suf, hno_anc, hne1, hne_name⟩ := hNewInjEx y₁ hy₁ hinj₁
      rcases hbad₂ with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · exact hno_suf e he (hbytes ▸ hsuf)
      · exact hno_anc ls hls (hbytes ▸ hsuf)
      · exact hne1 (by rw [hbytes]; exact hlen1)
      · exact hne_name x₂.2.2 hname hbytes
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨_, hbad₂⟩
    · -- (M2, M1)
      exact hExNeAll (ts₁, sz₁, bs₁) he₁ y₂ hy₂ hbytes
    · -- (M2, M2)
      obtain ⟨rfl, rfl, _⟩ := hExPair (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · -- (M2, M3)
      exact (hDhEx s₂ hs₂).1 (ts₁, sz₁, bs₁) he₁ (by rw [hbytes])
    · -- (M2, NI)
      rcases hbad₂ with ⟨e, he, hsuf, hlt⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · rw [← hbytes] at hsuf hlt
        obtain ⟨_, _, heq_bs⟩ := hExPair (ts₁, sz₁, bs₁) he₁ e he hsuf
        rw [heq_bs] at hlt; omega
      · exact hExAnc (ts₁, sz₁, bs₁) he₁ ls hls (hbytes ▸ hsuf)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).1 (by rw [hbytes]; exact hlen1)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩ | ⟨_, hbad₂⟩
    · -- (M3, M1)
      have hy₂_all : y₂ ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
          (fun t => (gamma' interp' S0 g0 t).memo) := by
        rw [List.flatMap_append]; exact hy₂
      exact hne_sh (congrArg (shiftTerm L₀ Δ) (hDhVsAll s₁ hs₁ y₂ hy₂_all hbytes))
    · -- (M3, M2)
      exact (hDhEx s₁ hs₁).1 (ts₂, sz₂, bs₂) he₂ (by rw [← hbytes])
    · -- (M3, M3)
      exact hne_sh (congrArg (shiftTerm L₀ Δ) (hDhPair s₁ hs₁ s₂ hs₂ hbytes))
    · -- (M3, NI)
      dsimp only at hbytes
      obtain ⟨hno_suf, hno_anc, hne1, hne_name⟩ := hDhEx s₁ hs₁
      rcases hbad₂ with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · exact hno_suf e he (hbytes ▸ hsuf)
      · exact hno_anc ls hls (hbytes ▸ hsuf)
      · exact hne1 (by rw [hbytes]; exact hlen1)
      · exact hne_name x₂.2.2 hname hbytes

/-! ### Private `TrialCtxOk` Helpers for `RecvCollision` & `BobStart` Wrappers -/

private theorem availableStates_dh_and_safe_noOrd {L₀ Δ : Nat} {r0 : ProtocolSetup}
    {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hts : TraceShiftSafe L₀ tr0)
    {st : TRState} (hst : st ∈ availableStates r0 tr0) :
    ShiftLiftTrace.TRStateDhNorm st ∧ ShiftLiftSafe.TRStateStrictSafe st := by
  unfold availableStates storedStates at hst
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hls_mem
  cases hget : tr0.getLocalStateAt TRState i with
  | none => rw [hget] at hi; cases hi
  | some ls' =>
    rw [hget] at hi
    injection hi with h; subst h
    exact ⟨hr.trSt_dh i ls' hget, hts.trSt_safe i ls' hget⟩

private theorem dh_and_safe_consumeMessageKey_noOrd {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (hcons : consumeMessageKey c counter = some (seed, c'))
    (hck_dh : DhNormalized c.chainKey) (hck_s : StrictShiftSafe c.chainKey) :
    DhNormalized seed ∧ StrictShiftSafe seed := by
  unfold consumeMessageKey at hcons
  split at hcons
  · cases hcons
  · split at hcons
    · cases hcons
    · split at hcons
      · cases hcons
      · injection hcons with hp
        have hsd : seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 :=
          (congrArg Prod.fst hp).symm
        rw [hsd]
        exact ⟨(dhNormalized_kdfCk (dhNormalized_chainKeyAt hck_dh _)).2,
               (strictShiftSafe_kdfCk (strictShiftSafe_chainKeyAt hck_s _)).2⟩

private theorem whisperTrials_ok_noOrd
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {L₀ Δ : Nat} {tr0 trN : ExecTrace} {msg0 : TRSignalMsg}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hts : TraceShiftSafe L₀ tr0)
    (hrk_dh : DhNormalized msg0.ratchetKey) (hrk_s : StrictShiftSafe msg0.ratchetKey)
    (hpq_dh : DhNormalized msg0.pqRatchet) (hpq_s : StrictShiftSafe msg0.pqRatchet) :
    ∀ ctx ∈ whisperTrials interp' r0 S0 g0 tr0 msg0, TrialCtxOk ctx := by
  intro ctx hctx
  unfold whisperTrials at hctx
  split at hctx
  swap; · cases hctx
  obtain ⟨st, hst, hmem⟩ := List.mem_flatMap.mp hctx
  obtain ⟨hst_dh, hst_s⟩ := availableStates_dh_and_safe_noOrd hr hts hst
  have hown_ok : ∀ s ∈ ownKeys r0 tr0 st msg0, DhNormalized s ∧ StrictShiftSafe s := by
    intro s hs
    unfold ownKeys at hs
    obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hst'_dh, hst'_s⟩ :=
      availableStates_dh_and_safe_noOrd hr hts (List.mem_filter.mp hst'_f).1
    exact ⟨(dhNormalized_spqrRecvKey (x := { st := st'.spqr, msg := msg0.pqRatchet })).mpr
             ⟨hst'_dh.2.2.2.2.2.2.1, hpq_dh⟩,
           fun i ks g => (shiftSafe_spqrRecvKey i ks g (x := { st := st'.spqr, msg := msg0.pqRatchet })).mpr
             ⟨hst'_s.2.2.2.2.2.2.1 i ks g, hpq_s i ks g⟩⟩
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨c, hc, hctx_eq⟩ := List.mem_map.mp h1
    have hc_ok : DhNormalized c.chainKey ∧ StrictShiftSafe c.chainKey := by
      rcases List.mem_append.mp hc with hcf | hch
      · have hc_in := (List.mem_filter.mp hcf).1
        exact ⟨(hst_dh.2.2.2.2.2.2.2 c hc_in).2, (hst_s.2.2.2.2.2.2.2 c hc_in).2⟩
      · cases hf : findRecvChain st.recv msg0.ratchetKey with
        | some _ => rw [hf] at hch; cases hch
        | none =>
          rw [hf] at hch
          cases hhs : recvHalfStep st.toDRState msg0.ratchetKey with
          | none => rw [hhs] at hch; cases hch
          | some rc =>
            rw [hhs, List.mem_singleton] at hch; subst hch
            unfold recvHalfStep at hhs
            split at hhs
            · cases hhs
            · injection hhs with hrc; subst hrc
              exact ⟨(dhNormalized_createChain hst_dh.2.2.1 hrk_dh hst_dh.2.2.2.1).2,
                     (strictShiftSafe_createChain hst_s.2.2.1 hrk_s hst_s.2.2.2.1).2⟩
    cases hcons : consumeMessageKey c msg0.counter with
    | none =>
      rw [hcons] at hctx_eq; dsimp only at hctx_eq; subst hctx_eq
      exact ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1,
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | some sc =>
      obtain ⟨seed, c'⟩ := sc
      rw [hcons] at hctx_eq; dsimp only at hctx_eq; subst hctx_eq
      exact ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1, hown_ok,
        fun sd hsd => by
          injection hsd with h; subst h
          exact dh_and_safe_consumeMessageKey_noOrd hcons hc_ok.1 hc_ok.2⟩
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h2
    cases hev : tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      have hev_dh := hr.trEv_dh i ev hev
      have hev_s := hts.trEv_safe i ev hev
      rw [hev] at hi
      cases ev
      case SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi
        by_cases hcond : (findRecvChain st.recv pk).isSome = true ∧
            gamma interp' S0 g0 pk = gamma interp' S0 g0 msg0.ratchetKey ∧ n = msg0.counter
        · simp only [eq_true hcond, ↓reduceIte, Option.some.injEq] at hi; subst hi
          refine ⟨hst_dh.2.1, hst_s.2.1, hst_dh.1, hst_s.1, ?_, fun sd hsd => ?_⟩
          · intro x hx
            by_cases hsi : st.sessionInfo s.me = s
            · simp only [eq_true hsi, ↓reduceIte] at hx; exact hown_ok x hx
            · simp only [eq_false hsi, ↓reduceIte] at hx; cases hx
          · injection hsd with h; subst h; exact ⟨hev_dh.2.2, hev_s.2.2⟩
        · simp only [eq_false hcond, ↓reduceIte] at hi; cases hi
      all_goals cases hi

private theorem bobTrials_ok_noOrd
    {r0 : ProtocolSetup} {tr0 : ExecTrace} {p0 : PreKeyFields} {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (hNe : r0.alice ≠ r0.bob)
    (hek_dh : DhNormalized x0.ek) (hek_s : StrictShiftSafe x0.ek)
    (hct_dh : DhNormalized x0.ct) (hct_s : StrictShiftSafe x0.ct)
    (hrk_dh : DhNormalized msg0.ratchetKey) (hrk_s : StrictShiftSafe msg0.ratchetKey)
    (hpq_dh : DhNormalized msg0.pqRatchet) (hpq_s : StrictShiftSafe msg0.pqRatchet) :
    ∀ ctx ∈ bobTrials r0 tr0 p0 x0 msg0, TrialCtxOk ctx := by
  obtain ⟨hs0, hs1, hs2, hs4, hs6⟩ := setupSecret_eq r0 hNe
  obtain ⟨hp0, hp2, _⟩ := setupPublic_eq r0 hNe
  have hikA : r0.ikAPubTerm = DY.DiffieHellman.dhPk (randTerm 0 32) := by
    unfold ProtocolSetup.ikAPubTerm; rw [hp0, hs0]
  have hikB : r0.ikBSecTerm = randTerm 5 32 := hs1
  have hikBPub : r0.ikBPubTerm = DY.DiffieHellman.dhPk (randTerm 5 32) := by
    unfold ProtocolSetup.ikBPubTerm; rw [hp2, hs1]
  have hspk : r0.spkSecTerm = randTerm 10 32 := hs2
  have hpqsk : r0.pqskSecTerm = randTerm 16 64 := hs4
  have hs_0 : StrictShiftSafe (randTerm 0 32) := strictShiftSafe_randTerm (by decide)
  have hs_5 : StrictShiftSafe (randTerm 5 32) := strictShiftSafe_randTerm (by decide)
  have hs_10 : StrictShiftSafe (randTerm 10 32) := strictShiftSafe_randTerm (by decide)
  have hs_22 : StrictShiftSafe (randTerm 22 32) := strictShiftSafe_randTerm (by decide)
  have hikA_dh : DhNormalized r0.ikAPubTerm := by rw [hikA]; exact dhNormalized_dhPk.mpr (dhNormalized_randTerm 0 32)
  have hikA_s : StrictShiftSafe r0.ikAPubTerm := by rw [hikA]; exact strictShiftSafe_dhPk.mpr hs_0
  have hikBPub_dh : DhNormalized r0.ikBPubTerm := by rw [hikBPub]; exact dhNormalized_dhPk.mpr (dhNormalized_randTerm 5 32)
  have hikBPub_s : StrictShiftSafe r0.ikBPubTerm := by rw [hikBPub]; exact strictShiftSafe_dhPk.mpr hs_5
  intro ctx hctx
  unfold bobTrials at hctx
  split at hctx
  · cases hctx
  · next opk hopk =>
    dsimp only at hctx
    split at hctx
    · cases hctx
    · have hopk_ok : ∀ s, opk = some s → DhNormalized s ∧ StrictShiftSafe s := by
        intro s hs; subst hs
        cases hpid : p0.preKeyId with
        | none => rw [hpid] at hopk; cases hopk
        | some id =>
          rw [hpid] at hopk
          dsimp only at hopk
          by_cases hw_id : (r0.withOpk && id == r0.opkId) = true
          · simp only [eq_true hw_id, ↓reduceIte, Option.some.injEq] at hopk; subst hopk
            have hw : r0.withOpk = true := (Bool.and_eq_true _ _).mp hw_id |>.1
            unfold ProtocolSetup.opkSecTerm; rw [hs6 hw]; exact ⟨dhNormalized_randTerm 22 32, hs_22⟩
          · simp only [eq_false hw_id, ↓reduceIte] at hopk; cases hopk
      have hss_ok :
          let ss := (DY.Libsignal.PQXDH.errToOption
            (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct)
          DhNormalized ss ∧ StrictShiftSafe ss := by
        cases hkd : DY.PQKem.kemDecap r0.pqskSecTerm x0.ct with
        | none =>
          simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_none, hpqsk]
          exact ⟨(dhNormalized_kemRej (x := { sk := randTerm 16 64, cipher := x0.ct })).mpr
                   ⟨dhNormalized_randTerm 16 64, hct_dh⟩,
                 strictShiftSafe_kemRej_16 hct_s⟩
        | some ss =>
          simp only [DY.Libsignal.PQXDH.errToOption, Option.getD_some]
          have hdh_ss : DhNormalized ss := by
            dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hkd
            cases hv : x0.ct.view? DY.PQKem.Encap.SubF with
            | none => rw [hv] at hkd; cases hkd
            | some e =>
              rw [hv] at hkd; dsimp only at hkd
              have hpk := DY.Bytes.pack_view? DY.PQKem.Encap.SubF x0.ct
              rw [hv] at hpk; rw [← hpk, dhNormalized_kemEncap] at hct_dh
              cases hv2 : e.pk.view? DY.PQKem.Pk.SubF with
              | none => rw [hv2] at hkd; cases hkd
              | some p =>
                rw [hv2] at hkd; dsimp only at hkd
                split at hkd
                · injection hkd with hss_eq; subst hss_eq
                  exact (dhNormalized_kemSS (x := { pk := e.pk, entropy := e.entropy })).mpr hct_dh
                · cases hkd
          exact ⟨hdh_ss, strictShiftSafe_kemDecap hkd hct_s⟩
      have hikm_dh : DhNormalized (pqxdhIkm (agree r0.ikAPubTerm r0.spkSecTerm)
          (agree x0.ek r0.ikBSecTerm) (agree x0.ek r0.spkSecTerm)
          (opk.map (agree x0.ek ·))
          ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD
            (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct))) := by
        refine dhNormalized_pqxdhIkm
          (dhNormalized_agree hikA_dh (by rw [hspk]; exact dhNormalized_randTerm 10 32))
          (dhNormalized_agree hek_dh (by rw [hikB]; exact dhNormalized_randTerm 5 32))
          (dhNormalized_agree hek_dh (by rw [hspk]; exact dhNormalized_randTerm 10 32))
          (fun d hd => ?_) hss_ok.1
        cases hopk_c : opk with
        | none => rw [hopk_c] at hd; cases hd
        | some s =>
          rw [hopk_c] at hd; injection hd with hd; subst hd
          exact dhNormalized_agree hek_dh (hopk_ok s hopk_c).1
      have hikm_s : StrictShiftSafe (pqxdhIkm (agree r0.ikAPubTerm r0.spkSecTerm)
          (agree x0.ek r0.ikBSecTerm) (agree x0.ek r0.spkSecTerm)
          (opk.map (agree x0.ek ·))
          ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD
            (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct))) := by
        refine strictShiftSafe_pqxdhIkm
          (strictShiftSafe_agree hikA_s (by rw [hspk]; exact hs_10))
          (strictShiftSafe_agree hek_s (by rw [hikB]; exact hs_5))
          (strictShiftSafe_agree hek_s (by rw [hspk]; exact hs_10))
          (fun d hd => ?_) hss_ok.2
        cases hopk_c : opk with
        | none => rw [hopk_c] at hd; cases hd
        | some s =>
          rw [hopk_c] at hd; injection hd with hd; subst hd
          exact strictShiftSafe_agree hek_s (hopk_ok s hopk_c).2
      have hkeys_dh := dhNormalized_pqxdhKdf hikm_dh
      have hkeys_s := strictShiftSafe_pqxdhKdf hikm_s
      let keys := pqxdhKdf (pqxdhIkm (agree r0.ikAPubTerm r0.spkSecTerm)
        (agree x0.ek r0.ikBSecTerm) (agree x0.ek r0.spkSecTerm) (opk.map (agree x0.ek ·))
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap r0.pqskSecTerm x0.ct)).getD
          (DY.PQKem.kemRejKey r0.pqskSecTerm x0.ct)))
      let c : RecvChain :=
        { ratchetKey := msg0.ratchetKey,
          chainKey := (createChain keys.rk msg0.ratchetKey r0.spkSecTerm).2,
          index := 0, rIdx := 2 }
      have hck_dh : DhNormalized c.chainKey :=
        (dhNormalized_createChain hkeys_dh.1 hrk_dh (by rw [hspk]; exact dhNormalized_randTerm 10 32)).2
      have hck_s : StrictShiftSafe c.chainKey :=
        (strictShiftSafe_createChain hkeys_s.1 hrk_s (by rw [hspk]; exact hs_10)).2
      cases hcons : consumeMessageKey c msg0.counter with
      | none =>
        rw [hcons, List.mem_singleton] at hctx; subst hctx
        exact ⟨dhNormalized_serializedIk hikA_dh, strictShiftSafe_serializedIk hikA_s,
          dhNormalized_serializedIk hikBPub_dh, strictShiftSafe_serializedIk hikBPub_s,
          (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | some sc =>
        obtain ⟨seed, c'⟩ := sc
        rw [hcons, List.mem_singleton] at hctx; subst hctx
        refine ⟨dhNormalized_serializedIk hikA_dh, strictShiftSafe_serializedIk hikA_s,
          dhNormalized_serializedIk hikBPub_dh, strictShiftSafe_serializedIk hikBPub_s, ?_, ?_⟩
        · intro k hk
          have hmem_opt := Option.mem_toList.mp hk
          obtain ⟨r, hr_recv, rfl⟩ := Option.map_eq_some_iff.mp hmem_opt
          have hinit_dh : DhNormalized (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) :=
            (dhNormalized_spqrInit (x := { authKey := keys.pqr, params := DY.Libsignal.TripleRatchet.spqrB2A })).mpr
              ⟨hkeys_dh.2.2, dhNormalized_lit _⟩
          have hinit_s : StrictShiftSafe (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) :=
            strictShiftSafe_spqrInit hkeys_s.2.2 (strictShiftSafe_lit _)
          exact ⟨(dhNormalized_spqrRecv hinit_dh hpq_dh hr_recv).2,
                 (strictShiftSafe_spqrRecv hinit_s hpq_s hr_recv).2⟩
        · intro sd hsd
          injection hsd with h; subst h
          exact dh_and_safe_consumeMessageKey_noOrd hcons hck_dh hck_s

/-- **Drop-in `NoDhFlip`-Free `RecvCollisionOnKeygen` Refutation:**
Exact drop-in for `ShiftLiftNoCol.not_recvCollisionOnKeygen_of_shift`, replacing `ShiftMemoTermOk`
with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_recvCollisionOnKeygen_of_shift_noOrd
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {t0 : DY.Bytes} {msg0 : TRSignalMsg}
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
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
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
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have ht0_ok : ShiftTermOk t0 := hOkNew t0 List.mem_cons_self
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hmsg_dh := dhNormalized_parseTrSignalMsg ht0_ok.1 hp0
  have hmsg_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_ok.2.2.1
  have htr := whisperTrialsKeygen_eq_map_shift hc hcompat hgs0 hr hts hmsg_dh.2.2.1 hmsg_s.2.2.1
  have hctxs_ok := whisperTrials_ok_noOrd
    (interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
    (r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    (S0 := bridgeSem interp ks) (g0 := g0) hr hts hmsg_dh.2.2.1 hmsg_s.2.2.1
    hmsg_dh.2.2.2.2 hmsg_s.2.2.2.2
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
    exact not_memoCollisionOnKeygen_of_shift_noOrd (newPts0 := []) hc hcompat hgs0 hpref0 hprefN hr
      hNoPost hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts
      (fun h => hNoRecv0 (Or.inl h)) hExDisj hDhDisj hMemoKg
  · rw [htr] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hmsg_dh.1 hmsg_s.1 hmsg_dh.2.1
      hmsg_s.2.1 hsalts_ok hctxs_ok (fun h => hNoRecv0 (Or.inr h)) hMacKg

/-- **Drop-in `NoDhFlip`-Free `BobSessionStartCollidesOrImplicitRejectsOnKeygen` Refutation:**
Exact drop-in for `ShiftLiftNoCol.not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift`,
replacing `ShiftMemoTermOk` with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {pKg p0 : PreKeyFields}
    {x0 : PreKeyRep} {msg0 : TRSignalMsg}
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
    (hp0 : parseTrSignalMsg x0.msg = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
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
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hek_ok : ShiftTermOk x0.ek := hOkNew x0.ek (by simp)
  have hct_ok : ShiftTermOk x0.ct := hOkNew x0.ct (by simp)
  have hmsg_ok : ShiftTermOk x0.msg := hOkNew x0.msg (by simp)
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hNe : (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w).alice ≠
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w).bob := by
    simp [compRecordsReal]
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 hmac
  have hm_dh := dhNormalized_parseTrSignalMsg hmsg_ok.1 hp0
  have hm_s := strictShiftSafe_parseTrSignalMsg hp0 hmsg_ok.2.2.1
  have hbt := bobTrialsKeygen_eq_map_shift
    (interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
    (msg0 := msg0) hA hB hnA hnB hr hkpk hopk hbk hinner hct_ok.1
  have hctxs_ok := bobTrials_ok_noOrd
    (r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    (tr0 := tr0) (p0 := p0) (x0 := x0) (msg0 := msg0) hNe hek_ok.1 hek_ok.2.2.1 hct_ok.1 hct_ok.2.2.1
    hm_dh.2.2.1 hm_s.2.2.1 hm_dh.2.2.2.2 hm_s.2.2.2.2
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
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hgs0 hkpk hct_eq hct_ok.1
      hct_ok.2.2.1 (fun h => hNoBob0 (Or.inl h)) hKyberKg
  · change MemoCollisionOnKeygen interp ks (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (fun u => u.AttackerKnows trN) trN (vis0.map (shiftVisEntry L₀ Δ))
        ([(shiftPreKeyRep L₀ Δ x0).ek, (shiftPreKeyRep L₀ Δ x0).ct, (shiftPreKeyRep L₀ Δ x0).msg] ++
          (bobTrialsKeygen ks trN pKg (shiftPreKeyRep L₀ Δ x0) (shiftTRSignalMsg L₀ Δ msg0)).flatMap
            (trialTermsKg (salts0.map (shiftTerm L₀ Δ)) (shiftTRSignalMsg L₀ Δ msg0))) [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    exact not_memoCollisionOnKeygen_of_shift_noOrd (newPts0 := []) hc hcompat hgs0 hpref0 hprefN hr
      hNoPost hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts
      (fun h => hNoBob0 (Or.inr (Or.inl h))) hExDisj hDhDisj hMemoKg
  · rw [show bobTrialsKeygen ks trN pKg ⟨shiftTerm L₀ Δ x0.ek, shiftTerm L₀ Δ x0.ct, shiftTerm L₀ Δ x0.msg⟩ _ = _ from hbt] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hgs0 hr hm_dh.1 hm_s.1 hm_dh.2.1 hm_s.2.1
      hsalts_ok hctxs_ok (fun h => hNoBob0 (Or.inr (Or.inr h))) hMacKg

/-- One-shot `NoDhFlip`-free `.bobStart` helper for `not_readCollisionKeygen_of_recvSplits`:
combines `not_stepReadsCollision_bobStart_of_shift` with `not_kyberMismatchOnKeygen_of_shift`. -/
theorem not_stepReadsCollision_bobStart_of_shift_noOrd
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis₁N : List VisEntry} {saltsN : List DY.Bytes} {input : HwBytes}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrIdx : UInt32}
    {pKg p0 : PreKeyFields} {x0 : PreKeyRep}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hpKg : parsePreKeyWire input = some pKg)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hek : tr0.getMessageSentAt mh.ek = some x0.ek)
    (hct : tr0.getMessageSentAt mh.ct = some x0.ct)
    (hmsg : tr0.getMessageSentAt mh.msg = some x0.msg)
    (hdh_ct : DhNormalized x0.ct) (hs_ct : StrictShiftSafe x0.ct)
    (hNoKyber0 : ¬ KyberMismatchOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 p0 x0) :
    ¬ StepReadsCollisionOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        trN vis₁N saltsN input
        (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)
          (.bobStart b a kh regA mh pqIdx spqrIdx)) :=
  not_stepReadsCollision_bobStart_of_shift hr hpKg hek hct hmsg
    (not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hgs0 hkpk hct_eq hdh_ct hs_ct
      hNoKyber0)

/-- One-shot `NoDhFlip`-free `.messageDecrypt` helper for `not_readCollisionKeygen_of_recvSplits`:
combines `not_stepReadsCollision_decrypt_of_shift` with `not_recvCollisionOnKeygen_of_shift_noOrd`. -/
theorem not_stepReadsCollision_decrypt_of_shift_noOrd
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {input : HwBytes}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrIdx : UInt32}
    {t0 : DY.Bytes} {msg0 : TRSignalMsg}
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
    (hmsg : tr0.getMessageSentAt msgIdx = some t0)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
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
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) input
        (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)
          (.messageDecrypt me stateIdx msgIdx pqIdx spqrIdx)) :=
  not_stepReadsCollision_decrypt_of_shift hr hmsg
    (not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hgs0 hpref0 hprefN hr hts hNoPost
      hsalts_ok hp0 hmac hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts
      hNoRecv0 hExDisj hDhDisj)

/-- One-shot `NoDhFlip`-free `.messageDecryptSkipped` helper for
`not_readCollisionKeygen_of_recvSplits`: combines `not_stepReadsCollision_decryptSkipped_of_shift`
with `not_recvCollisionOnKeygen_of_shift_noOrd`. -/
theorem not_stepReadsCollision_decryptSkipped_of_shift_noOrd
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {input : HwBytes}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrIdx : UInt32}
    {t0 : DY.Bytes} {msg0 : TRSignalMsg}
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
    (hmsg : tr0.getMessageSentAt msgIdx = some t0)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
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
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) input
        (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)
          (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrIdx)) :=
  not_stepReadsCollision_decryptSkipped_of_shift hr hmsg
    (not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hgs0 hpref0 hprefN hr hts hNoPost
      hsalts_ok hp0 hmac hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts
      hNoRecv0 hExDisj hDhDisj)

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
