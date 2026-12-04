/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic

/-!
# Universal `+Δ` Shift `MemoCollisionOnKeygen` Refutation (`ShiftLiftMemo`)

Lifts ANY legacy `0-sorry` clean-prefix `¬ MemoCollisionOn` proof (whether certified by
`noCandCollisionHsBool` / `CandEntry` or by `RealDag` / `RealSafeMemo` / `SafeMemoR`) onto
`MemoCollisionOnKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0)`:

1. Kernel-reducible extra-setup leaf disjointness checkers (`shiftUtf8HwBytes`,
   `shiftPqxdhSerNameBytes`, `shiftExtraLeavesKg`, `shiftExtraLeavesDisjointBool`,
   `shiftExtraLeavesBytesDisjointBool`) using `utf8HwBytes` instead of `@[extern]` `String.toUTF8`;
2. `NoDhFlip`, `ShiftMemoTermOk`, decidable checker `shiftMemoTermOkBool`, `shiftTerm_serialize_pqxdh`,
   `stateAnchorPair_shiftLocalTR`, and `trStateProxyRoots_shiftLocalTR`;
3. Exact M3-free 2-way memo decomposition (`gamma'_memo_shiftTerm_noFlip`) under `NoDhFlip`;
4. Automatic `storedSecretsKg_decomp` (for any post-setup `runSteps` trace) separating legacy
   `storedSecrets` from the 3 or 4 extra/changed `PQXDHState` leaves in `shiftExtraLeavesKg`;
5. Black-box `not_memoCollisionOnKeygen_of_shift`, plus turnkey `RealDag`/`SafeMemo` wrapper
   `not_memoCollisionOnKeygen_of_shift_bytes` and `CandEntry` wrapper
   `not_memoCollisionOnKeygen_of_shift_candHsBool`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction torsionShift
   x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (RecvChain TRState)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step VisEntry
   assumedInjective clamp concretizeAll concretizeConcat concretizeDh concretizeDhPk concretizeKdf
   concretizeKemEncap concretizeKemPk concretizeKemRej concretizeKemSS concretizeLit
   concretizeRandom concretizeSign concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey
   concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeSym concretizeTrWire concretizeTrunc concretizeVariant concretizeVk gamma gamma' litOf
   node ofByteArray opaqueNode plaintextTerms prefixTerms principalTerms pubBytes randTerm runSteps
   setupTrace spqrKeyNode storedSecrets storedStates trWireBytes variantBytes)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup MemoCollisionOnKeygen assumedInjectiveKg keygenLrKyberSeed
   keygenOpkSec keygenOtKyberSeed keygenSpkSec plaintextTermsKg prefixTermsKeygen
   principalTermsKeygen realOpaqueSem setupTraceN storedSecretsKg storedStatesN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry EntryCovered ListCovers)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_cases at?_append_of_lt proj_inj)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr1 setupTr2 setupTr3 setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind rec_eq_concretizeAll)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk baseLen bridgeSem extraDelta
   gamma'_patchInterpForKeygen patchInterpForKeygen setupTr4_length setupTr5_length
   setupTraceNExplicit setupTraceN_eq_explicit setupTraceN_length_eq setupTrace_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe Transparent
   dhNormalized_concat dhNormalized_dhPk dhNormalized_dh_pack
   dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_kemRej
   dhNormalized_kemSS dhNormalized_lit dhNormalized_randTerm dhNormalized_sign
   dhNormalized_spqrChainKey dhNormalized_spqrInit dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt
   dhNormalized_spqrSendKey dhNormalized_spqrSendMsg dhNormalized_spqrSendSt dhNormalized_sym
   dhNormalized_trWire dhNormalized_trunc dhNormalized_var dhNormalized_vk mapRandIdx
   mapRandIdx_concat mapRandIdx_dhPk mapRandIdx_dh_pack mapRandIdx_kdf mapRandIdx_kemEncap
   mapRandIdx_kemPk mapRandIdx_kemRej mapRandIdx_kemSS mapRandIdx_lit mapRandIdx_rand
   mapRandIdx_randTerm mapRandIdx_sign mapRandIdx_spqrChainKey mapRandIdx_spqrInit
   mapRandIdx_spqrRecvKey mapRandIdx_spqrRecvSt mapRandIdx_spqrSendKey mapRandIdx_spqrSendMsg
   mapRandIdx_spqrSendSt mapRandIdx_sym mapRandIdx_trWire mapRandIdx_trunc mapRandIdx_var
   mapRandIdx_view?_dhPk mapRandIdx_vk noOpaqueInDh_concat noOpaqueInDh_dhPk noOpaqueInDh_dh_pack
   noOpaqueInDh_kdf noOpaqueInDh_kemEncap noOpaqueInDh_kemPk noOpaqueInDh_kemRej
   noOpaqueInDh_kemSS noOpaqueInDh_lit noOpaqueInDh_randTerm noOpaqueInDh_sign
   noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit noOpaqueInDh_spqrRecvKey noOpaqueInDh_spqrRecvSt
   noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg noOpaqueInDh_spqrSendSt noOpaqueInDh_sym
   noOpaqueInDh_trWire noOpaqueInDh_trunc noOpaqueInDh_var noOpaqueInDh_vk noRand11_17_concat
   noRand11_17_dhPk noRand11_17_dh_pack noRand11_17_kdf noRand11_17_kemEncap noRand11_17_kemPk
   noRand11_17_kemRej noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm noRand11_17_sign
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym
   noRand11_17_trWire noRand11_17_trunc noRand11_17_var noRand11_17_vk shiftDRState shiftGhost
   shiftIdx shiftIdx_of_lt shiftRecvChain shiftSafe_concat shiftSafe_dhPk shiftSafe_dh_pack
   shiftSafe_kdf shiftSafe_kemEncap shiftSafe_kemPk shiftSafe_kemRej shiftSafe_kemSS
   shiftSafe_randTerm shiftSafe_sign shiftSafe_spqrChainKey shiftSafe_spqrInit shiftSafe_spqrRecvKey
   shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg shiftSafe_spqrSendSt
   shiftSafe_sym shiftSafe_trWire shiftSafe_trunc shiftSafe_var shiftSafe_vk shiftTRState
   shiftTerm transparent_concat transparent_dhPk transparent_dh_pack
   transparent_kdf transparent_lit transparent_randTerm transparent_sym transparent_trunc
   transparent_var)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (dhNormalized_gamma'_shape gamma'_shape_shiftTerm gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel shiftLocalPQXDH shiftLocalTR shiftTerm_attackerKnows
   shiftTraceRel_storedStates shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StrictShiftSafe assumedInjectiveKg_shiftTerm strictShiftSafe_concat
   strictShiftSafe_dhPk strictShiftSafe_kdf strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
   strictShiftSafe_kemRej_16 strictShiftSafe_kemSS strictShiftSafe_lit
   strictShiftSafe_randTerm strictShiftSafe_sym strictShiftSafe_to_shiftSafe
   strictShiftSafe_trunc strictShiftSafe_vk)

/-! ## 1. Kernel-Reducible Extra-Setup Leaf Disjointness Checkers -/

/-- Pure kernel-reducible UTF-8 encoding of `s` as `HwBytes` (avoids `@[extern]` `String.toUTF8`). -/
@[expose] def shiftUtf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

theorem ofByteArray_toUTF8_eq_shift (s : String) :
    ofByteArray s.toUTF8 = shiftUtf8HwBytes s := by
  unfold ofByteArray shiftUtf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

/-- Kernel-reducible participant name bytes appearing in `Comparse.serialize` of `PQXDHState`
records for `"alice"` or `"bob"`. -/
@[expose] def shiftPqxdhSerNameBytes : List HwBytes :=
  [shiftUtf8HwBytes "alice", shiftUtf8HwBytes "bob"]

theorem pqxdhSerNameBytes_eq_shift :
    CleanLift.pqxdhSerNameBytes = shiftPqxdhSerNameBytes := by
  unfold CleanLift.pqxdhSerNameBytes shiftPqxdhSerNameBytes
  rw [ofByteArray_toUTF8_eq_shift "alice", ofByteArray_toUTF8_eq_shift "bob"]

/-- Exact list of changed (`16`) and extra (`[L₀, L₀ + Δ)`) `PQXDHState` secret-key leaves in
`setupTraceN ks` relative to legacy `setupTrace r0` (`nA = 0`, `nB = if withOpk then 1 else 0`).
Note `(22, 32)` (Bob's OPK when `withOpk = true`) is already in legacy `setupTrace r0` with the
exact same bytes, so it is NOT an extra leaf. -/
@[expose] def shiftExtraLeavesKg (ks : KeygenSetup) (withOpk : Bool) :
    List (Nat × Nat × HwBytes) :=
  if withOpk then
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (26, 64, keygenOtKyberSeed ks.coinsB 0),
     (32, 32, keygenSpkSec ks.coinsA),
     (38, 64, keygenLrKyberSeed ks.coinsA)]
  else
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenSpkSec ks.coinsA),
     (28, 64, keygenLrKyberSeed ks.coinsA)]

/-- Kernel-reducible extra-setup disjointness checker for `CandEntry`-based proofs.
Close with `by decide +kernel` or `rfl_kernel`. -/
@[expose] def shiftExtraLeavesDisjointBool (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allCs.all fun c => e.2.2 != c.bytes) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (allCs.all fun c =>
    !c.ai ||
      ((extraLeaves.all fun e =>
          !(decide (e.2.2.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - e.2.2.length) == e.2.2))) &&
       (anchorSfxs.all fun sfx =>
          !(decide (sfx.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - sfx.length) == sfx))) &&
       (c.bytes.length != 1) &&
       (shiftPqxdhSerNameBytes.all fun lb => c.bytes != lb)))

/-- Kernel-reducible extra-setup disjointness checker for `RealDag` / `SafeMemo`-based proofs
(takes `allBytes`, `injBytes`, `anchorSfxs`, and `shiftExtraLeavesKg ks w.withOpk`).
Close with `by decide +kernel` or `rfl_kernel`. -/
@[expose] def shiftExtraLeavesBytesDisjointBool (allBytes injBytes anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allBytes.all fun b => e.2.2 != b) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (injBytes.all fun b =>
    (extraLeaves.all fun e =>
        !(decide (e.2.2.length ≤ b.length) &&
          (b.drop (b.length - e.2.2.length) == e.2.2))) &&
     (anchorSfxs.all fun sfx =>
        !(decide (sfx.length ≤ b.length) &&
          (b.drop (b.length - sfx.length) == sfx))) &&
     (b.length != 1) &&
     (shiftPqxdhSerNameBytes.all fun lb => b != lb))

/-! ## 2. `NoDhFlip`, `ShiftMemoTermOk`, & Decidable Checker `shiftMemoTermOkBool` -/

private def ndfRand : DY.Bytes.PartialFunction DY.Random.Random Prop := fun _ _ => True
private def ndfLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Prop := fun _ _ => True
private def ndfConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x r => r x.lhs ∧ r x.rhs
private def ndfDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Prop :=
  fun x r => r x.sk
private def ndfDh (L₀ Δ : Nat) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Prop :=
  fun x r => (∀ a, x.pk = DY.DiffieHellman.dhPk a → shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ a) ∧
    r x.pk ∧ r x.sk
private def ndfKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Prop :=
  fun x r => r x.salt ∧ r x.ikm
private def ndfSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x r => r x.key ∧ r x.iv ∧ r x.msg
private def ndfTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Prop :=
  fun x r => r x.input
private def ndfVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x r => r x.key
private def ndfKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Prop :=
  fun x r => r x.sk
private def ndfKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x r => r x.pk ∧ r x.entropy
private def ndfKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Prop :=
  fun x r => r x.pk ∧ r x.entropy
private def ndfKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Prop :=
  fun x r => r x.sk ∧ r x.cipher
private def ndfVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Prop :=
  fun x r => r x.sk
private def ndfSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Prop :=
  fun x r => r x.sk ∧ r x.nonce ∧ r x.msg
private def ndfSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x r => r x.authKey ∧ r x.params
private def ndfSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def ndfSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def ndfSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Prop :=
  fun x r => r x.st ∧ r x.coins
private def ndfSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x r => r x.st ∧ r x.msg
private def ndfSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Prop :=
  fun x r => r x.st ∧ r x.msg
private def ndfSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Prop :=
  fun x r => r x.authKey ∧ r x.params ∧ r x.idx
private def ndfTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x r => r x.senderRatchetKey ∧ r x.ciphertext ∧ r x.pqRatchet

private abbrev ndfLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop
  | 0 => ndfLit
private abbrev ndfConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop
  | 0 => ndfConcat
private abbrev ndfDhFuns (L₀ Δ : Nat) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop
  | 0 => ndfDhPk
  | 1 => ndfDh L₀ Δ
private abbrev ndfKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop
  | 0 => ndfKdf
private abbrev ndfSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop
  | 0 => ndfSym
private abbrev ndfTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop
  | 0 => ndfTrunc
private abbrev ndfVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop
  | 0 => ndfVar
private abbrev ndfKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => ndfKemPk
  | 1 => ndfKemEncap
  | 2 => ndfKemSS
  | 3 => ndfKemRej
private abbrev ndfSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop
  | 0 => ndfVk
  | 1 => ndfSign
private abbrev ndfSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => ndfSpqrInit
  | 1 => ndfSpqrSendSt
  | 2 => ndfSpqrSendKey
  | 3 => ndfSpqrSendMsg
  | 4 => ndfSpqrRecvSt
  | 5 => ndfSpqrRecvKey
  | 6 => ndfSpqrChainKey
private abbrev ndfTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop
  | 0 => ndfTrWire

private abbrev ndfAllFuns (L₀ Δ : Nat) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => ndfRand
  | 1 => DY.Bytes.PartialFunction.combine ndfLitFuns
  | 2 => DY.Bytes.PartialFunction.combine ndfConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (ndfDhFuns L₀ Δ)
  | 4 => DY.Bytes.PartialFunction.combine ndfKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ndfSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ndfTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ndfVarFuns
  | 8 => DY.Bytes.PartialFunction.combine ndfKemFuns
  | 9 => DY.Bytes.PartialFunction.combine ndfSigFuns
  | 10 => DY.Bytes.PartialFunction.combine ndfSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ndfTrWireFuns

private abbrev noDhFlipFn (L₀ Δ : Nat) : DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (ndfAllFuns L₀ Δ)

/-- No `Dh.SubF` subterm `{ pk := dhPk a, sk := b }` of `t` flips its canonical `≤` order under
`shiftTerm L₀ Δ`. -/
def NoDhFlip (L₀ Δ : Nat) (t : DY.Bytes) : Prop :=
  t.rec (noDhFlipFn L₀ Δ)

section NoDhFlipUnfold
unseal DY.Bytes

private theorem rec_eq_noDhFlip (L₀ Δ : Nat)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (noDhFlipFn L₀ Δ) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [noDhFlipFn, ndfAllFuns, ndfLitFuns, ndfConcatFuns, ndfDhFuns,
        ndfKdfFuns, ndfSymFuns, ndfTruncFuns, ndfVarFuns, ndfKemFuns, ndfSigFuns, ndfSpqrFuns,
        ndfTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    NoDhFlip L₀ Δ (DY.BytesView.pack x) ↔ pf x (fun y _ => NoDhFlip L₀ Δ y) := by
  unfold NoDhFlip; rw [@DY.Bytes.rec_eq _ F _ _ Prop pf (noDhFlipFn L₀ Δ) hsub x]

theorem noDhFlip_randTerm (L₀ Δ ts sz : Nat) : NoDhFlip L₀ Δ (randTerm ts sz) :=
  (rec_eq_noDhFlip L₀ Δ ndfRand ⟨ts, sz⟩).mpr trivial
theorem noDhFlip_lit (L₀ Δ : Nat) (b : ByteArray) : NoDhFlip L₀ Δ (DY.Literal.literalToBytes b) :=
  (rec_eq_noDhFlip L₀ Δ ndfLit { lit := b }).mpr trivial
theorem noDhFlip_concat {L₀ Δ : Nat} {l r : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.Concat.concat l r) ↔ NoDhFlip L₀ Δ l ∧ NoDhFlip L₀ Δ r :=
  rec_eq_noDhFlip L₀ Δ ndfConcat { lhs := l, rhs := r }
theorem noDhFlip_dhPk {L₀ Δ : Nat} {s : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.DiffieHellman.dhPk s) ↔ NoDhFlip L₀ Δ s :=
  rec_eq_noDhFlip L₀ Δ ndfDhPk { sk := s }
theorem noDhFlip_dh_pack {L₀ Δ : Nat} {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔
      (∀ a, x.pk = DY.DiffieHellman.dhPk a → shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ a) ∧
      NoDhFlip L₀ Δ x.pk ∧ NoDhFlip L₀ Δ x.sk :=
  rec_eq_noDhFlip L₀ Δ (ndfDh L₀ Δ) x
theorem noDhFlip_kdf {L₀ Δ : Nat} {a b : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.KdfExtract.kdfExtract a b) ↔ NoDhFlip L₀ Δ a ∧ NoDhFlip L₀ Δ b :=
  rec_eq_noDhFlip L₀ Δ ndfKdf { salt := a, ikm := b }
theorem noDhFlip_sym {L₀ Δ : Nat} {k i m : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.SymEnc.symEnc k i m) ↔ NoDhFlip L₀ Δ k ∧ NoDhFlip L₀ Δ i ∧ NoDhFlip L₀ Δ m :=
  rec_eq_noDhFlip L₀ Δ ndfSym { key := k, iv := i, msg := m }
theorem noDhFlip_trunc {L₀ Δ : Nat} {m : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.Trunc.trunc8 m) ↔ NoDhFlip L₀ Δ m :=
  rec_eq_noDhFlip L₀ Δ ndfTrunc { input := m }
theorem noDhFlip_var {L₀ Δ : Nat} {x : DY.X25519.Variant.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.key :=
  rec_eq_noDhFlip L₀ Δ ndfVar x
theorem noDhFlip_kemPk {L₀ Δ : Nat} {s : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.PQKem.kemPk s) ↔ NoDhFlip L₀ Δ s :=
  rec_eq_noDhFlip L₀ Δ ndfKemPk { sk := s }
theorem noDhFlip_kemEncap {L₀ Δ : Nat} {x : DY.PQKem.Encap.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.pk ∧ NoDhFlip L₀ Δ x.entropy :=
  rec_eq_noDhFlip L₀ Δ ndfKemEncap x
theorem noDhFlip_kemSS {L₀ Δ : Nat} {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.pk ∧ NoDhFlip L₀ Δ x.entropy :=
  rec_eq_noDhFlip L₀ Δ ndfKemSS x
theorem noDhFlip_kemRej {L₀ Δ : Nat} {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.sk ∧ NoDhFlip L₀ Δ x.cipher :=
  rec_eq_noDhFlip L₀ Δ ndfKemRej x
theorem noDhFlip_vk {L₀ Δ : Nat} {s : DY.Bytes} :
    NoDhFlip L₀ Δ (DY.Signature.vk s) ↔ NoDhFlip L₀ Δ s :=
  rec_eq_noDhFlip L₀ Δ ndfVk { sk := s }
theorem noDhFlip_sign {L₀ Δ : Nat} {x : DY.Signature.Sign.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.sk ∧ NoDhFlip L₀ Δ x.nonce ∧ NoDhFlip L₀ Δ x.msg :=
  rec_eq_noDhFlip L₀ Δ ndfSign x
theorem noDhFlip_spqrInit {L₀ Δ : Nat} {x : DY.Spqr.InitState.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.authKey ∧ NoDhFlip L₀ Δ x.params :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrInit x
theorem noDhFlip_spqrSendSt {L₀ Δ : Nat} {x : DY.Spqr.SendState.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.st ∧ NoDhFlip L₀ Δ x.coins :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrSendSt x
theorem noDhFlip_spqrSendKey {L₀ Δ : Nat} {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.st ∧ NoDhFlip L₀ Δ x.coins :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrSendKey x
theorem noDhFlip_spqrSendMsg {L₀ Δ : Nat} {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.st ∧ NoDhFlip L₀ Δ x.coins :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrSendMsg x
theorem noDhFlip_spqrRecvSt {L₀ Δ : Nat} {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.st ∧ NoDhFlip L₀ Δ x.msg :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrRecvSt x
theorem noDhFlip_spqrRecvKey {L₀ Δ : Nat} {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.st ∧ NoDhFlip L₀ Δ x.msg :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrRecvKey x
theorem noDhFlip_spqrChainKey {L₀ Δ : Nat} {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔ NoDhFlip L₀ Δ x.authKey ∧ NoDhFlip L₀ Δ x.params ∧ NoDhFlip L₀ Δ x.idx :=
  rec_eq_noDhFlip L₀ Δ ndfSpqrChainKey x
theorem noDhFlip_trWire {L₀ Δ : Nat} {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    NoDhFlip L₀ Δ x.pack ↔
      NoDhFlip L₀ Δ x.senderRatchetKey ∧ NoDhFlip L₀ Δ x.ciphertext ∧ NoDhFlip L₀ Δ x.pqRatchet :=
  rec_eq_noDhFlip L₀ Δ ndfTrWire x

end NoDhFlipUnfold

/-- Combined structural precondition for exact M3-free `gamma'_memo_shiftTerm_noFlip`. -/
@[expose] def ShiftMemoTermOk (L₀ Δ : Nat) (t : DY.Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ NoDhFlip L₀ Δ t ∧ StrictShiftSafe t ∧ NoRand11_17 t

theorem shiftMemoTermOk_lit (L₀ Δ : Nat) (b : ByteArray) :
    ShiftMemoTermOk L₀ Δ (DY.Literal.literalToBytes b) :=
  ⟨dhNormalized_lit b, noOpaqueInDh_lit b, noDhFlip_lit L₀ Δ b,
   strictShiftSafe_lit b, noRand11_17_lit b⟩

theorem shiftMemoTermOk_randTerm_of_ok {L₀ Δ ts sz : Nat}
    (h : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    ShiftMemoTermOk L₀ Δ (randTerm ts sz) := by
  refine ⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz,
    noDhFlip_randTerm L₀ Δ ts sz, strictShiftSafe_randTerm (Or.inr h), ?_⟩
  exact (noRand11_17_randTerm ts sz).mpr (fun ⟨h1, h2⟩ =>
    h ⟨by rcases h1 with rfl | rfl <;> omega, h2⟩)

theorem shiftMemoTermOk_concat {L₀ Δ : Nat} {l r : DY.Bytes}
    (hl : ShiftMemoTermOk L₀ Δ l) (hr : ShiftMemoTermOk L₀ Δ r) :
    ShiftMemoTermOk L₀ Δ (DY.Concat.concat l r) :=
  ⟨dhNormalized_concat.mpr ⟨hl.1, hr.1⟩,
   noOpaqueInDh_concat.mpr ⟨hl.2.1, hr.2.1⟩,
   noDhFlip_concat.mpr ⟨hl.2.2.1, hr.2.2.1⟩,
   strictShiftSafe_concat.mpr ⟨hl.2.2.2.1, hr.2.2.2.1⟩,
   noRand11_17_concat.mpr ⟨hl.2.2.2.2, hr.2.2.2.2⟩⟩

private theorem shiftMemoTermOk_concatPrefixes {L₀ Δ : Nat} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, ShiftMemoTermOk L₀ Δ p) → ShiftMemoTermOk L₀ Δ tail →
      ShiftMemoTermOk L₀ Δ (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]; exact ht
  | p :: ps, _, hps, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    exact shiftMemoTermOk_concat (hps p List.mem_cons_self)
      (shiftMemoTermOk_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem shiftMemoTermOk_bool_mem {L₀ Δ : Nat} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    ShiftMemoTermOk L₀ Δ p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftMemoTermOk_lit L₀ Δ ba

private theorem shiftMemoTermOk_slowNat_mem {L₀ Δ : Nat} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      ShiftMemoTermOk L₀ Δ p
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact shiftMemoTermOk_bool_mem false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact shiftMemoTermOk_bool_mem true hb
    · exact shiftMemoTermOk_slowNat_mem n hp'

private theorem shiftMemoTermOk_uint32_mem {L₀ Δ : Nat} (x : UInt32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    ShiftMemoTermOk L₀ Δ p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  exact shiftMemoTermOk_lit L₀ Δ ba

private theorem shiftMemoTermOk_slowString_mem {L₀ Δ : Nat} (s : String) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    ShiftMemoTermOk L₀ Δ p := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact shiftMemoTermOk_slowNat_mem _ hnat
  · exact shiftMemoTermOk_lit L₀ Δ _

private theorem shiftMemoTermOk_slowBytes_mem {L₀ Δ : Nat} {b : DY.Bytes}
    (hb : ShiftMemoTermOk L₀ Δ b) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize b) :
    ShiftMemoTermOk L₀ Δ p := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact shiftMemoTermOk_slowNat_mem _ hnat
  · exact hb

theorem shiftMemoTermOk_serialize_pqxdh {L₀ Δ : Nat}
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hsk : ShiftMemoTermOk L₀ Δ ls.state.sk) :
    ShiftMemoTermOk L₀ Δ (DY.Comparse.serialize ls) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
  refine shiftMemoTermOk_concatPrefixes (fun p hp => ?_) hsk
  simp only [List.mem_append] at hp
  rcases hp with hs | hb1 | hb2
  · exact shiftMemoTermOk_slowString_mem _ hs
  · exact shiftMemoTermOk_bool_mem _ hb1
  · exact shiftMemoTermOk_bool_mem _ hb2

private theorem shiftMemoTermOk_recvList {L₀ Δ : Nat} :
    ∀ (cs : List RecvChain),
      (∀ c ∈ cs, ShiftMemoTermOk L₀ Δ c.ratchetKey ∧ ShiftMemoTermOk L₀ Δ c.chainKey) →
      ShiftMemoTermOk L₀ Δ
        ((_root_.Comparse.ExtensibleMessageFormat.list
          (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)
  | [], _ => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_nil]
    exact shiftMemoTermOk_lit L₀ Δ .empty
  | c :: cs, hcs => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    refine shiftMemoTermOk_concatPrefixes (fun p hp => ?_)
      (shiftMemoTermOk_recvList cs (fun d hd => hcs d (List.mem_cons_of_mem _ hd)))
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvChain_serialize_eq] at hp
    simp only [List.mem_append] at hp
    have hc := hcs c List.mem_cons_self
    rcases hp with hrk | hck | hi | hr
    · exact shiftMemoTermOk_slowBytes_mem hc.1 hrk
    · exact shiftMemoTermOk_slowBytes_mem hc.2 hck
    · exact shiftMemoTermOk_uint32_mem _ hi
    · exact shiftMemoTermOk_slowNat_mem _ hr

/-- `ShiftMemoTermOk` on `DY.Comparse.serialize ls` follows directly from `ShiftMemoTermOk` on
the fields of `ls.state` (without unfolding `serialize`!). -/
theorem shiftMemoTermOk_serialize_localTR {L₀ Δ : Nat}
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : ShiftMemoTermOk L₀ Δ ls.state.myIk)
    (hpeerIk : ShiftMemoTermOk L₀ Δ ls.state.peerIk)
    (hrk : ShiftMemoTermOk L₀ Δ ls.state.rk)
    (hdhs : ShiftMemoTermOk L₀ Δ ls.state.dhs)
    (hcks : ShiftMemoTermOk L₀ Δ ls.state.cks)
    (hsid : ShiftMemoTermOk L₀ Δ ls.state.sid)
    (hspqr : ShiftMemoTermOk L₀ Δ ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv,
      ShiftMemoTermOk L₀ Δ c.ratchetKey ∧ ShiftMemoTermOk L₀ Δ c.chainKey) :
    ShiftMemoTermOk L₀ Δ (DY.Comparse.serialize ls) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_tr_eq_bridge]
  refine shiftMemoTermOk_concatPrefixes (fun p hp => ?_) (shiftMemoTermOk_recvList _ hrecv)
  simp only [List.mem_append] at hp
  rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact shiftMemoTermOk_slowString_mem _ h1
  · exact shiftMemoTermOk_slowString_mem _ h2
  · exact shiftMemoTermOk_slowBytes_mem hmyIk h3
  · exact shiftMemoTermOk_slowBytes_mem hpeerIk h4
  · exact shiftMemoTermOk_slowBytes_mem hrk h5
  · exact shiftMemoTermOk_slowBytes_mem hdhs h6
  · exact shiftMemoTermOk_slowBytes_mem hcks h7
  · exact shiftMemoTermOk_uint32_mem _ h8
  · exact shiftMemoTermOk_uint32_mem _ h9
  · exact shiftMemoTermOk_slowBytes_mem hsid h10
  · exact shiftMemoTermOk_bool_mem _ h11
  · exact shiftMemoTermOk_slowNat_mem _ h12
  · exact shiftMemoTermOk_slowBytes_mem hspqr h13

/-- Alternative helper: `ShiftMemoTermOk` on `DY.Comparse.serialize ls` follows from
`ShiftMemoTermOk` on `trStateProxyRoots ls`. -/
theorem shiftMemoTermOk_serialize_localTR_of_proxyRoots {L₀ Δ : Nat}
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hroots : ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk L₀ Δ r) :
    ShiftMemoTermOk L₀ Δ (DY.Comparse.serialize ls) := by
  refine shiftMemoTermOk_serialize_localTR ls ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · exact hroots _ (by unfold trStateProxyRoots; simp)
  · intro c hc
    refine ⟨hroots _ ?_, hroots _ ?_⟩
    · unfold trStateProxyRoots; simp only [List.mem_append, List.mem_flatMap]; right; exact ⟨c, hc, by simp⟩
    · unfold trStateProxyRoots; simp only [List.mem_append, List.mem_flatMap]; right; exact ⟨c, hc, by simp⟩

/-! ### Decidable 1-Pass Checker `shiftMemoTermOkBool` -/

/-- Fast O(1) head check for `randTerm 16 64` (never inspects `Literal` byte payloads). -/
@[expose] def isRand16_64 (t : DY.Bytes) : Bool :=
  match t.view? DY.Random.Random with
  | some r => r.timestamp == 16 && r.size == 64
  | none => false

private theorem eq_rand16_64_of_isRand16_64 {t : DY.Bytes} (h : isRand16_64 t = true) :
    t = randTerm 16 64 := by
  unfold isRand16_64 at h
  cases hv : t.view? DY.Random.Random with
  | none => rw [hv] at h; cases h
  | some r =>
    rw [hv, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    have hp := DY.Bytes.pack_view? DY.Random.Random t
    rw [hv] at hp
    rcases r with ⟨ts, sz⟩; dsimp only at h
    rw [← hp, h.1, h.2]; rfl

@[expose] def smRand : DY.Bytes.PartialFunction DY.Random.Random (Bool × Bool) :=
  fun x _ => (x.size != 0,
    x.size == 0 || !((x.timestamp == 11 || x.timestamp == 16 || x.timestamp == 17) && x.size == 64))
@[expose] def smLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF (Bool × Bool) :=
  fun _ _ => (true, true)
@[expose] def smConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF (Bool × Bool) :=
  fun x r => let a := r x.lhs; let b := r x.rhs; (a.1 && b.1, a.2 && b.2)
@[expose] def smDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF (Bool × Bool) :=
  fun x r => r x.sk
@[expose] def smDh (L₀ Δ : Nat) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF (Bool × Bool) :=
  fun x r =>
    let a := r x.pk
    let b := r x.sk
    let ordOk : Bool :=
      match x.pk.view? DY.DiffieHellman.DhPk.SubF with
      | none => true
      | some p => decide (x.sk ≤ p.sk) && decide (shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ p.sk)
    (a.1 && b.1, ordOk && a.1 && b.1 && a.2 && b.2)
@[expose] def smKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF (Bool × Bool) :=
  fun x r => let a := r x.salt; let b := r x.ikm; (a.1 && b.1, a.2 && b.2)
@[expose] def smSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF (Bool × Bool) :=
  fun x r => let a := r x.key; let b := r x.iv; let c := r x.msg
    (a.1 && b.1 && c.1, a.2 && b.2 && c.2)
@[expose] def smTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF (Bool × Bool) :=
  fun x r => r x.input
@[expose] def smVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF (Bool × Bool) :=
  fun x r => r x.key
@[expose] def smKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF (Bool × Bool) :=
  fun x _ => (false, isRand16_64 x.sk)
@[expose] def smKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF (Bool × Bool) :=
  fun x r => (false, (r x.pk).2 && (r x.entropy).2)
@[expose] def smKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF (Bool × Bool) :=
  fun x r => (false, (r x.pk).2 && (r x.entropy).2)
@[expose] def smKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF (Bool × Bool) :=
  fun x r => (false, isRand16_64 x.sk && (r x.cipher).2)
@[expose] def smVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF (Bool × Bool) :=
  fun x r => (false, (r x.sk).2)
@[expose] def smSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF (Bool × Bool) :=
  fun _ _ => (false, false)
@[expose] def smSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF (Bool × Bool) :=
  fun x r => (false, (r x.authKey).2 && (r x.params).2)
@[expose] def smSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF (Bool × Bool) :=
  fun x r => (false, (r x.st).2 && (r x.coins).2)
@[expose] def smSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF (Bool × Bool) :=
  fun x r => (false, (r x.st).2 && (r x.coins).2)
@[expose] def smSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF (Bool × Bool) :=
  fun x r => (false, (r x.st).2 && (r x.coins).2)
@[expose] def smSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF (Bool × Bool) :=
  fun x r => (false, (r x.st).2 && (r x.msg).2)
@[expose] def smSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF (Bool × Bool) :=
  fun x r => (false, (r x.st).2 && (r x.msg).2)
@[expose] def smSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF (Bool × Bool) :=
  fun x r => (false, (r x.authKey).2 && (r x.params).2 && (r x.idx).2)
@[expose] def smTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF (Bool × Bool) :=
  fun x r => (false, (r x.senderRatchetKey).2 && (r x.ciphertext).2 && (r x.pqRatchet).2)

abbrev smLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) (Bool × Bool)
  | 0 => smLit
abbrev smConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) (Bool × Bool)
  | 0 => smConcat
abbrev smDhFuns (L₀ Δ : Nat) : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) (Bool × Bool)
  | 0 => smDhPk
  | 1 => smDh L₀ Δ
abbrev smKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) (Bool × Bool)
  | 0 => smKdf
abbrev smSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) (Bool × Bool)
  | 0 => smSym
abbrev smTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) (Bool × Bool)
  | 0 => smTrunc
abbrev smVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) (Bool × Bool)
  | 0 => smVar
abbrev smKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) (Bool × Bool)
  | 0 => smKemPk
  | 1 => smKemEncap
  | 2 => smKemSS
  | 3 => smKemRej
abbrev smSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) (Bool × Bool)
  | 0 => smVk
  | 1 => smSign
abbrev smSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) (Bool × Bool)
  | 0 => smSpqrInit
  | 1 => smSpqrSendSt
  | 2 => smSpqrSendKey
  | 3 => smSpqrSendMsg
  | 4 => smSpqrRecvSt
  | 5 => smSpqrRecvKey
  | 6 => smSpqrChainKey
abbrev smTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) (Bool × Bool)
  | 0 => smTrWire

abbrev smAllFuns (L₀ Δ : Nat) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) (Bool × Bool)
  | 0 => smRand
  | 1 => DY.Bytes.PartialFunction.combine smLitFuns
  | 2 => DY.Bytes.PartialFunction.combine smConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (smDhFuns L₀ Δ)
  | 4 => DY.Bytes.PartialFunction.combine smKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine smSymFuns
  | 6 => DY.Bytes.PartialFunction.combine smTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine smVarFuns
  | 8 => DY.Bytes.PartialFunction.combine smKemFuns
  | 9 => DY.Bytes.PartialFunction.combine smSigFuns
  | 10 => DY.Bytes.PartialFunction.combine smSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine smTrWireFuns

abbrev shiftMemoAuxFn (L₀ Δ : Nat) : DY.Bytes.Function (Bool × Bool) :=
  DY.Bytes.PartialFunction.combine (smAllFuns L₀ Δ)

/-- 1-pass computable `(isTransparent, isShiftMemoTermOk)` checker on `DY.Bytes`. -/
@[expose] def shiftMemoAux (L₀ Δ : Nat) (t : DY.Bytes) : Bool × Bool :=
  t.rec (shiftMemoAuxFn L₀ Δ)

/-- Decidable 1-pass checker for `ShiftMemoTermOk L₀ Δ t`. Never inspects `Literal` byte payloads,
so callers can discharge `ShiftMemoTermOk` on concrete lists via `by decide +kernel`. -/
@[expose] def shiftMemoTermOkBool (L₀ Δ : Nat) (t : DY.Bytes) : Bool :=
  (shiftMemoAux L₀ Δ t).2

section ShiftMemoAuxSound
unseal DY.Bytes

private theorem rec_eq_shiftMemoAux (L₀ Δ : Nat)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F (Bool × Bool)) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (shiftMemoAuxFn L₀ Δ) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [shiftMemoAuxFn, smAllFuns, smLitFuns, smConcatFuns, smDhFuns,
        smKdfFuns, smSymFuns, smTruncFuns, smVarFuns, smKemFuns, smSigFuns, smSpqrFuns,
        smTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    shiftMemoAux L₀ Δ (DY.BytesView.pack x) = pf x (fun y _ => shiftMemoAux L₀ Δ y) := by
  unfold shiftMemoAux
  exact @DY.Bytes.rec_eq _ F _ _ (Bool × Bool) pf (shiftMemoAuxFn L₀ Δ) hsub x

private theorem shiftMemoAux_sound (L₀ Δ : Nat) (t : DY.Bytes) :
    ((shiftMemoAux L₀ Δ t).1 = true → Transparent t) ∧
    ((shiftMemoAux L₀ Δ t).2 = true → ShiftMemoTermOk L₀ Δ t) := by
  refine composedBytes_ind
    (P := fun u =>
      ((shiftMemoAux L₀ Δ u).1 = true → Transparent u) ∧
      ((shiftMemoAux L₀ Δ u).2 = true → ShiftMemoTermOk L₀ Δ u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x
    rw [rec_eq_shiftMemoAux L₀ Δ smRand x]; dsimp only [smRand]
    refine ⟨fun h => (transparent_randTerm x.timestamp x.size).mpr (bne_iff_ne.mp h), fun h => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases h with h0 | hne
    · refine ⟨dhNormalized_randTerm _ _, noOpaqueInDh_randTerm _ _, noDhFlip_randTerm _ _ _ _,
        strictShiftSafe_randTerm (Or.inl h0),
        (noRand11_17_randTerm _ _).mpr (fun ⟨_, h64⟩ => by omega)⟩
    · refine shiftMemoTermOk_randTerm_of_ok (fun ⟨hts, h64⟩ => ?_)
      rcases hne with ⟨⟨h11, h16⟩, h17⟩ | h64'
      · rcases hts with h1 | h2 | h3 <;> contradiction
      · exact h64' h64
  -- 2. Literal
  · intro x
    rw [rec_eq_shiftMemoAux L₀ Δ smLit x]; dsimp only [smLit]
    exact ⟨fun _ => transparent_lit x.lit, fun _ => shiftMemoTermOk_lit L₀ Δ x.lit⟩
  -- 3. Concat
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smConcat x]; dsimp only [smConcat]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Bool.and_eq_true] at h
      exact transparent_concat.mpr ⟨ih1.1 h.1, ih2.1 h.2⟩
    · rw [Bool.and_eq_true] at h
      exact shiftMemoTermOk_concat (ih1.2 h.1) (ih2.2 h.2)
  -- 4. DhPk
  · intro x ih
    rw [rec_eq_shiftMemoAux L₀ Δ smDhPk x]; dsimp only [smDhPk]
    refine ⟨fun h => transparent_dhPk.mpr (ih.1 h), fun h => ?_⟩
    have ho := ih.2 h
    exact ⟨dhNormalized_dhPk.mpr ho.1, noOpaqueInDh_dhPk.mpr ho.2.1, noDhFlip_dhPk.mpr ho.2.2.1,
      strictShiftSafe_dhPk.mpr ho.2.2.2.1, noRand11_17_dhPk.mpr ho.2.2.2.2⟩
  -- 5. Dh
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ (smDh L₀ Δ) x]; dsimp only [smDh]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Bool.and_eq_true] at h
      exact transparent_dh_pack.mpr ⟨ih1.1 h.1, ih2.1 h.2⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hord, ht1⟩, ht2⟩, ho1⟩, ho2⟩ := h
      have h1 := ih1.2 ho1; have h2 := ih2.2 ho2
      have hord_dh : ∀ s, x.pk = DY.DiffieHellman.dhPk s →
          x.sk ≤ s ∧ shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ s := by
        intro s hs
        have hv : x.pk.view? DY.DiffieHellman.DhPk.SubF = some { sk := s } := by
          rw [hs]; exact DY.BytesView.view_pack ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
        rw [hv, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hord
        exact hord
      refine ⟨dhNormalized_dh_pack.mpr ⟨fun s hs => (hord_dh s hs).1, h1.1, h2.1⟩,
        noOpaqueInDh_dh_pack.mpr ⟨fun a ha => ⟨transparent_dhPk.mp (ha ▸ ih1.1 ht1), ih2.1 ht2⟩,
          h1.2.1, h2.2.1⟩,
        noDhFlip_dh_pack.mpr ⟨fun s hs => (hord_dh s hs).2, h1.2.2.1, h2.2.2.1⟩,
        fun i ks g => (shiftSafe_dh_pack i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
        noRand11_17_dh_pack.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 6. Kdf
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smKdf x]; dsimp only [smKdf]
    refine ⟨fun h => by rw [Bool.and_eq_true] at h; exact transparent_kdf.mpr ⟨ih1.1 h.1, ih2.1 h.2⟩,
      fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_kdf.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_kdf.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_kdf.mpr ⟨h1.2.2.1, h2.2.2.1⟩, strictShiftSafe_kdf.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
      noRand11_17_kdf.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 7. Sym
  · intro x ih1 ih2 ih3
    rw [rec_eq_shiftMemoAux L₀ Δ smSym x]; dsimp only [smSym]
    refine ⟨fun h => by simp only [Bool.and_eq_true] at h; exact transparent_sym.mpr ⟨ih1.1 h.1.1, ih2.1 h.1.2, ih3.1 h.2⟩,
      fun h => ?_⟩
    simp only [Bool.and_eq_true] at h
    have h1 := ih1.2 h.1.1; have h2 := ih2.2 h.1.2; have h3 := ih3.2 h.2
    exact ⟨dhNormalized_sym.mpr ⟨h1.1, h2.1, h3.1⟩, noOpaqueInDh_sym.mpr ⟨h1.2.1, h2.2.1, h3.2.1⟩,
      noDhFlip_sym.mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
      strictShiftSafe_sym.mpr ⟨h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1⟩,
      noRand11_17_sym.mpr ⟨h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2⟩⟩
  -- 8. Trunc
  · intro x ih
    rw [rec_eq_shiftMemoAux L₀ Δ smTrunc x]; dsimp only [smTrunc]
    refine ⟨fun h => transparent_trunc.mpr (ih.1 h), fun h => ?_⟩
    have ho := ih.2 h
    exact ⟨dhNormalized_trunc.mpr ho.1, noOpaqueInDh_trunc.mpr ho.2.1, noDhFlip_trunc.mpr ho.2.2.1,
      strictShiftSafe_trunc.mpr ho.2.2.2.1, noRand11_17_trunc.mpr ho.2.2.2.2⟩
  -- 9. Variant
  · intro x ih
    rw [rec_eq_shiftMemoAux L₀ Δ smVar x]; dsimp only [smVar]
    refine ⟨fun h => transparent_var.mpr (ih.1 h), fun h => ?_⟩
    have ho := ih.2 h
    exact ⟨dhNormalized_var.mpr ho.1, noOpaqueInDh_var.mpr ho.2.1, noDhFlip_var.mpr ho.2.2.1,
      fun i ks g => (shiftSafe_var i ks g).mpr (ho.2.2.2.1 i ks g), noRand11_17_var.mpr ho.2.2.2.2⟩
  -- 10. KemPk
  · intro x _
    rw [rec_eq_shiftMemoAux L₀ Δ smKemPk x]; dsimp only [smKemPk]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    have hEq := eq_rand16_64_of_isRand16_64 h
    change ShiftMemoTermOk L₀ Δ (DY.PQKem.kemPk x.sk); rw [hEq]
    exact ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm _ _),
      noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm _ _),
      noDhFlip_kemPk.mpr (noDhFlip_randTerm _ _ _ _),
      strictShiftSafe_kemPk_16,
      noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by omega))⟩
  -- 11. KemEncap
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smKemEncap x]; dsimp only [smKemEncap]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_kemEncap.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_kemEncap.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_kemEncap.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      strictShiftSafe_kemEncap h1.2.2.2.1 h2.2.2.2.1,
      noRand11_17_kemEncap.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 12. KemSS
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smKemSS x]; dsimp only [smKemSS]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_kemSS.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_kemSS.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_kemSS.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      strictShiftSafe_kemSS h1.2.2.2.1 h2.2.2.2.1,
      noRand11_17_kemSS.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 13. KemRej
  · intro x _ ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smKemRej x]; dsimp only [smKemRej]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h2 := ih2.2 h.2
    have hEq := eq_rand16_64_of_isRand16_64 h.1
    have hpx : x.pack = DY.PQKem.kemRejKey (randTerm 16 64) x.cipher := by
      rcases x with ⟨sk, ct⟩; dsimp only at hEq; rw [hEq]; rfl
    rw [hpx]
    exact ⟨dhNormalized_kemRej.mpr ⟨dhNormalized_randTerm _ _, h2.1⟩,
      noOpaqueInDh_kemRej.mpr ⟨noOpaqueInDh_randTerm _ _, h2.2.1⟩,
      noDhFlip_kemRej.mpr ⟨noDhFlip_randTerm _ _ _ _, h2.2.2.1⟩,
      strictShiftSafe_kemRej_16 h2.2.2.2.1,
      noRand11_17_kemRej.mpr ⟨(noRand11_17_randTerm 16 64).mpr (by omega), h2.2.2.2.2⟩⟩
  -- 14. Vk
  · intro x ih
    rw [rec_eq_shiftMemoAux L₀ Δ smVk x]; dsimp only [smVk]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    have ho := ih.2 h
    exact ⟨dhNormalized_vk.mpr ho.1, noOpaqueInDh_vk.mpr ho.2.1, noDhFlip_vk.mpr ho.2.2.1,
      strictShiftSafe_vk ho.2.2.2.1, noRand11_17_vk.mpr ho.2.2.2.2⟩
  -- 15. Sign
  · intro x _ _ _
    rw [rec_eq_shiftMemoAux L₀ Δ smSign x]; dsimp only [smSign]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (Bool.false_ne_true h)⟩
  -- 16. SpqrInit
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrInit x]; dsimp only [smSpqrInit]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrInit.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrInit.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrInit.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrInit i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrInit.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 17. SpqrSendSt
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrSendSt x]; dsimp only [smSpqrSendSt]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrSendSt.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendSt.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrSendSt.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendSt i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrSendSt.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 18. SpqrSendKey
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrSendKey x]; dsimp only [smSpqrSendKey]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrSendKey.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendKey.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrSendKey.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendKey i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrSendKey.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 19. SpqrSendMsg
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrSendMsg x]; dsimp only [smSpqrSendMsg]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrSendMsg.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrSendMsg.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrSendMsg.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrSendMsg i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrSendMsg.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 20. SpqrRecvSt
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrRecvSt x]; dsimp only [smSpqrRecvSt]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrRecvSt.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrRecvSt.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrRecvSt.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrRecvSt i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrRecvSt.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 21. SpqrRecvKey
  · intro x ih1 ih2
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrRecvKey x]; dsimp only [smSpqrRecvKey]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    rw [Bool.and_eq_true] at h; have h1 := ih1.2 h.1; have h2 := ih2.2 h.2
    exact ⟨dhNormalized_spqrRecvKey.mpr ⟨h1.1, h2.1⟩, noOpaqueInDh_spqrRecvKey.mpr ⟨h1.2.1, h2.2.1⟩,
      noDhFlip_spqrRecvKey.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrRecvKey i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g⟩,
      noRand11_17_spqrRecvKey.mpr ⟨h1.2.2.2.2, h2.2.2.2.2⟩⟩
  -- 22. SpqrChainKey
  · intro x ih1 ih2 ih3
    rw [rec_eq_shiftMemoAux L₀ Δ smSpqrChainKey x]; dsimp only [smSpqrChainKey]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    simp only [Bool.and_eq_true] at h
    have h1 := ih1.2 h.1.1; have h2 := ih2.2 h.1.2; have h3 := ih3.2 h.2
    exact ⟨dhNormalized_spqrChainKey.mpr ⟨h1.1, h2.1, h3.1⟩,
      noOpaqueInDh_spqrChainKey.mpr ⟨h1.2.1, h2.2.1, h3.2.1⟩,
      noDhFlip_spqrChainKey.mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
      fun i ks g => (shiftSafe_spqrChainKey i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g, h3.2.2.2.1 i ks g⟩,
      noRand11_17_spqrChainKey.mpr ⟨h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2⟩⟩
  -- 23. TrWire
  · intro x ih1 ih2 ih3
    rw [rec_eq_shiftMemoAux L₀ Δ smTrWire x]; dsimp only [smTrWire]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun h => ?_⟩
    simp only [Bool.and_eq_true] at h
    have h1 := ih1.2 h.1.1; have h2 := ih2.2 h.1.2; have h3 := ih3.2 h.2
    exact ⟨dhNormalized_trWire.mpr ⟨h1.1, h2.1, h3.1⟩,
      noOpaqueInDh_trWire.mpr ⟨h1.2.1, h2.2.1, h3.2.1⟩,
      noDhFlip_trWire.mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
      fun i ks g => (shiftSafe_trWire i ks g).mpr ⟨h1.2.2.2.1 i ks g, h2.2.2.2.1 i ks g, h3.2.2.2.1 i ks g⟩,
      noRand11_17_trWire.mpr ⟨h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2⟩⟩

end ShiftMemoAuxSound

theorem shiftMemoTermOk_of_bool {L₀ Δ : Nat} {t : DY.Bytes}
    (h : shiftMemoTermOkBool L₀ Δ t = true) : ShiftMemoTermOk L₀ Δ t :=
  (shiftMemoAux_sound L₀ Δ t).2 h

theorem shiftMemoTermOk_all_of_bool {L₀ Δ : Nat} {ts : List DY.Bytes}
    (h : ts.all (shiftMemoTermOkBool L₀ Δ) = true) :
    ∀ t ∈ ts, ShiftMemoTermOk L₀ Δ t :=
  fun t ht => shiftMemoTermOk_of_bool (List.all_eq_true.mp h t ht)

/-! ## 3. `Comparse.serialize`, `stateAnchorPair`, & `trStateProxyRoots` Commutation -/

private theorem shiftTerm_concatPrefixes (L₀ Δ : Nat) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      shiftTerm L₀ Δ (_root_.Comparse.concatPrefixes ps tail) =
        _root_.Comparse.concatPrefixes (ps.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ tail)
  | [], _ => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil,
        List.map_nil,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
  | p :: ps, tail => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons,
        List.map_cons,
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    unfold shiftTerm; rw [mapRandIdx_concat]; exact congrArg _ (shiftTerm_concatPrefixes L₀ Δ ps tail)

private theorem map_shiftTerm_bool (L₀ Δ : Nat) (b : Bool) :
    ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact mapRandIdx_lit (shiftIdx L₀ Δ) { lit := ba }

private theorem map_shiftTerm_slowNat (L₀ Δ : Nat) :
    ∀ (n : Nat),
      ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).map
        (shiftTerm L₀ Δ) =
      (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n
  | 0 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero]
    exact map_shiftTerm_bool L₀ Δ false
  | n + 1 => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ,
        List.map_append, map_shiftTerm_bool, map_shiftTerm_slowNat L₀ Δ n]

private theorem map_shiftTerm_uint32 (L₀ Δ : Nat) (x : UInt32) :
    ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton x
  rw [hser]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact mapRandIdx_lit (shiftIdx L₀ Δ) { lit := ba }

private theorem map_shiftTerm_slowString (L₀ Δ : Nat) (s : String) :
    ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s).map
      (shiftTerm L₀ Δ) =
    (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq,
      List.map_append, map_shiftTerm_slowNat]
  simp only [List.map_cons, List.map_nil]
  rw [show shiftTerm L₀ Δ (DY.Literal.literalToBytes s.toUTF8) = DY.Literal.literalToBytes s.toUTF8
    from mapRandIdx_lit (shiftIdx L₀ Δ) { lit := s.toUTF8 }]

private theorem shiftTerm_empty (L₀ Δ : Nat) :
    shiftTerm L₀ Δ (_root_.Comparse.BytesLike.empty : DY.Bytes) = _root_.Comparse.BytesLike.empty :=
  mapRandIdx_lit (shiftIdx L₀ Δ) { lit := .empty }

private theorem shiftTerm_recvTailTerm (L₀ Δ : Nat) (c : RecvChain) :
    shiftTerm L₀ Δ (recvTailTerm c) = recvTailTerm (shiftRecvChain L₀ Δ c) := by
  unfold recvTailTerm
  rw [shiftTerm_concatPrefixes, List.map_append, map_shiftTerm_uint32, map_shiftTerm_slowNat,
      shiftTerm_empty]
  rfl

theorem shiftTerm_serialize_pqxdh (L₀ Δ : Nat) (ls : DY.PersistentLocalState.LocalState PQXDHState) :
    shiftTerm L₀ Δ (DY.Comparse.serialize ls) = DY.Comparse.serialize (shiftLocalPQXDH L₀ Δ ls) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge,
      shiftTerm_concatPrefixes]
  simp only [List.map_append, map_shiftTerm_slowString, map_shiftTerm_bool, shiftLocalPQXDH]

theorem stateAnchorPair_shiftLocalTR (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState TRState) :
    stateAnchorPair (shiftLocalTR L₀ Δ ls) =
      (shiftTerm L₀ Δ (stateAnchorPair ls).1, shiftTerm L₀ Δ (stateAnchorPair ls).2) := by
  unfold stateAnchorPair
  dsimp only [shiftLocalTR, shiftTRState, shiftDRState]
  rw [List.getLast?_map]
  cases ls.state.recv.getLast? with
  | none =>
    simp only [Option.map_none, shiftTerm_empty]
  | some c =>
    simp only [Option.map_some, shiftRecvChain, shiftTerm_recvTailTerm]

theorem trStateProxyRoots_shiftLocalTR (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState TRState) :
    trStateProxyRoots (shiftLocalTR L₀ Δ ls) =
      (trStateProxyRoots ls).map (shiftTerm L₀ Δ) := by
  unfold trStateProxyRoots
  rw [stateAnchorPair_shiftLocalTR]
  dsimp only [shiftLocalTR, shiftTRState, shiftDRState]
  simp only [List.map_append, map_shiftTerm_bool, map_shiftTerm_slowString,
    map_shiftTerm_uint32, map_shiftTerm_slowNat, List.map_cons, List.map_nil, shiftTerm_empty,
    List.map_flatMap, List.flatMap_map]
  congr 1

/-! ## 4. Exact M3-Free 2-Way `memo` Decomposition Under `NoDhFlip` -/

section GammaMemoNoFlip
unseal DY.Bytes

private theorem gamma'_rand_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Random.Random DY.Bytes) :
    gamma' interp S g x.pack =
      if x.size = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ x.timestamp x.size) x.pack x.pack [] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeRandom g) x]; rfl

private theorem gamma'_randTerm_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] :=
  gamma'_rand_m interp S g ⟨ts, sz⟩

private theorem gamma'_lit_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma' interp S g x.pack = node (ofByteArray x.lit) x.pack x.pack [] := by
  unfold gamma'; rw [rec_eq_concretizeAll concretizeLit x]; rfl

private theorem gamma'_literalToBytes_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes v) =
      node (ofByteArray v) (DY.Literal.literalToBytes v) (DY.Literal.literalToBytes v) [] :=
  gamma'_lit_m interp S g { lit := v }

private theorem gamma'_concat_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Concat.Concat.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let l := gamma' interp S g x.lhs
      let r := gamma' interp S g x.rhs
      node (l.bytes ++ r.bytes) x.pack ({ x with lhs := l.shape, rhs := r.shape }).pack [l, r] := by
  unfold gamma'; rw [rec_eq_concretizeAll concretizeConcat x]; rfl

private theorem gamma'_dhPk_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      node ((interp x25519PublicKeySymbol [DY.Libsignal.Composed.Refinement.clamp s.bytes]).getD [])
        x.pack ({ x with sk := s.shape }).pack [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeDhPk interp) x]; rfl

private theorem gamma'_dh_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk
      let s := gamma' interp S g x.sk
      node ((interp x25519AgreementSymbol
        [DY.Libsignal.Composed.Refinement.clamp s.bytes, p.bytes]).getD [])
        x.pack ({ x with pk := p.shape, sk := s.shape }).pack [p, s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeDh interp) x]; rfl

private theorem gamma'_kdf_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.salt
      let b := gamma' interp S g x.ikm
      node (ByteSpecs.hmacWith (sha256CompressFunction interp)
        a.bytes b.bytes) x.pack ({ x with salt := a.shape, ikm := b.shape }).pack [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKdf interp) x]; rfl

private theorem gamma'_sym_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key
      let i := gamma' interp S g x.iv
      let m := gamma' interp S g x.msg
      node ((interp aesCbcEncryptSymbol [m.bytes, k.bytes, i.bytes.take 16]).getD [])
        x.pack ({ x with key := k.shape, iv := i.shape, msg := m.shape }).pack [k, i, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSym interp) x]; rfl

private theorem gamma'_trunc_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let m := gamma' interp S g x.input
      node (m.bytes.take 8) x.pack ({ x with input := m.shape }).pack [m] := by
  unfold gamma'; rw [rec_eq_concretizeAll concretizeTrunc x]; rfl

private theorem gamma'_var_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key
      node (variantBytes (torsionShift interp k.bytes x.torsion) x.variation)
        x.pack ({ x with key := k.shape }).pack [k] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeVariant interp) x]; rfl

private theorem gamma'_kemPk_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.PQKem.Pk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      opaqueNode (S.kemPk s.bytes) [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemPk S) x]; rfl

private theorem gamma'_kemEncap_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk
      let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [p.bytes, e.bytes]).getD []).take 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemEncap interp) x]; rfl

private theorem gamma'_kemSS_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk
      let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [p.bytes, e.bytes]).getD []).drop 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemSS interp S) x]; rfl

private theorem gamma'_kemRej_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      let c := gamma' interp S g x.cipher
      node (S.kemDecap s.bytes c.bytes) x.pack ({ x with sk := s.shape, cipher := c.shape }).pack [s, c] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemRej S) x]; rfl

private theorem gamma'_vk_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Signature.Vk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      opaqueNode (S.vk s.bytes) [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeVk S) x]; rfl

private theorem gamma'_sign_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      let n := gamma' interp S g x.nonce
      let m := gamma' interp S g x.msg
      opaqueNode (S.sign s.bytes n.bytes m.bytes) [s, n, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSign S) x]; rfl

private theorem gamma'_spqrInit_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey
      let p := gamma' interp S g x.params
      opaqueNode (S.init a.bytes p.bytes) [a, p] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S) x]; rfl

private theorem gamma'_spqrSendSt_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.st
      let c := gamma' interp S g x.coins
      opaqueNode (S.sendState s.bytes c.bytes) [s, c] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendState S) x]; rfl

private theorem gamma'_spqrSendKey_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.st
      let c := gamma' interp S g x.coins
      spqrKeyNode (S.sendKey s.bytes c.bytes) [s, c] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendKey S) x]; rfl

private theorem gamma'_spqrSendMsg_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.st
      let c := gamma' interp S g x.coins
      opaqueNode (S.sendMsg s.bytes c.bytes) [s, c] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendMsg S) x]; rfl

private theorem gamma'_spqrRecvSt_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.st
      let m := gamma' interp S g x.msg
      opaqueNode (S.recvState s.bytes m.bytes) [s, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvState S) x]; rfl

private theorem gamma'_spqrRecvKey_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.st
      let m := gamma' interp S g x.msg
      spqrKeyNode (S.recvKey s.bytes m.bytes) [s, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvKey S) x]; rfl

private theorem gamma'_spqrChainKey_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey
      let p := gamma' interp S g x.params
      let i := gamma' interp S g x.idx
      spqrKeyNode (S.chainKey a.bytes p.bytes i.bytes) [a, p, i] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrChainKey S) x]; rfl

private theorem gamma'_trWire_m (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let rk := gamma' interp S g x.senderRatchetKey
      let ct := gamma' interp S g x.ciphertext
      let pq := gamma' interp S g x.pqRatchet
      let ev := { x.encodingVariation with
        fields := .extra 6 (.bytes (g.addr x.pack)) 0 0 :: x.encodingVariation.fields }
      node (trWireBytes (g.addr x.pack) x.encodingVariation
          { version := x.version.toNat, ratchetKey := rk.bytes, counter := x.counter.toNat,
            previousCounter := x.previousCounter.toNat, ciphertext := ct.bytes } pq.bytes)
        x.pack
        ({ x with senderRatchetKey := rk.shape, ciphertext := ct.shape, pqRatchet := pq.shape,
                  encodingVariation := ev }).pack
        [rk, ct, pq] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeTrWire g) x]; rfl

/-- Exact 2-way `memo` decomposition (M1 or M2, **zero M3**!) under `NoDhFlip L₀ Δ t`. -/
theorem gamma'_memo_shiftTerm_noFlip
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hfl : NoDhFlip L₀ Δ t)
    (hs : ShiftSafe interp ks g0 t) (hn11 : NoRand11_17 t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
      z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hgam : ∀ {u}, DhNormalized u → ShiftSafe interp ks g0 u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu
  have hshp : ∀ {u}, DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u →
      (gamma' interp SN gN (shiftTerm L₀ Δ u)).shape =
        shiftTerm L₀ Δ (gamma' interp S0 g0 u).shape :=
    fun hdu hnou hsu => gamma'_shape_shiftTerm hLaws hL0 h11 h16 h17 hdu hnou hsu
  have hhead : ∀ {u}, DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u →
      (u, (gamma' interp S0 g0 u).shape, (gamma' interp S0 g0 u).bytes) ∈
        (gamma' interp S0 g0 u).memo →
      (∃ y ∈ (gamma' interp S0 g0 u).memo,
        (shiftTerm L₀ Δ u, (gamma' interp SN gN (shiftTerm L₀ Δ u)).shape,
          (gamma' interp SN gN (shiftTerm L₀ Δ u)).bytes) =
          (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
      (shiftTerm L₀ Δ u, (gamma' interp SN gN (shiftTerm L₀ Δ u)).shape,
          (gamma' interp SN gN (shiftTerm L₀ Δ u)).bytes) =
        (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) := by
    intro u hdu hnou hsu hmem
    left
    refine ⟨(u, (gamma' interp S0 g0 u).shape, (gamma' interp S0 g0 u).bytes), hmem, ?_,
      hdu, dhNormalized_gamma'_shape interp S0 g0 hdu hnou⟩
    rw [hshp hdu hnou hsu]
    exact Prod.ext rfl (Prod.ext rfl (hgam hdu hsu))
  have hmono : ∀ {u v : DY.Bytes} {z},
      (∀ y ∈ (gamma' interp S0 g0 u).memo, y ∈ (gamma' interp S0 g0 v).memo) →
      ((∃ y ∈ (gamma' interp S0 g0 u).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
       z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)) →
      ((∃ y ∈ (gamma' interp S0 g0 v).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
       z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)) :=
    fun hm h => h.imp (fun ⟨y, hy, h1⟩ => ⟨y, hm y hy, h1⟩) id
  revert hd hno hfl hs hn11
  refine composedBytes_ind
    (P := fun u =>
      DhNormalized u → NoOpaqueInDh u → NoDhFlip L₀ Δ u → ShiftSafe interp ks g0 u → NoRand11_17 u →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ u)).memo,
        (∃ y ∈ (gamma' interp S0 g0 u).memo,
          z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
          DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
        z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x hd hno _ hs _ z hz
    have hpack : shiftTerm L₀ Δ x.pack = randTerm (shiftIdx L₀ Δ x.timestamp) x.size :=
      mapRandIdx_rand (shiftIdx L₀ Δ) x
    rw [hpack, gamma'_randTerm_m] at hz
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte, List.not_mem_nil] at hz
    · simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hz; subst hz
      have hmem0 : (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∈
          (gamma' interp S0 g0 x.pack).memo := by
        rw [gamma'_rand_m]; simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton]
      have h1 := hhead hd hno hs hmem0
      rw [hpack, gamma'_randTerm_m (S := SN) (g := gN)] at h1; simp only [h0, ↓reduceIte, node] at h1; exact h1
  -- 2. Literal
  · intro x hd hno _ hs _ z hz
    have hpack : shiftTerm L₀ Δ x.pack = x.pack := mapRandIdx_lit (shiftIdx L₀ Δ) x
    rw [hpack, gamma'_lit_m] at hz
    simp only [node, List.flatMap_nil, List.mem_singleton] at hz; subst hz
    have hmem0 : (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∈
        (gamma' interp S0 g0 x.pack).memo := by
      rw [gamma'_lit_m]; simp only [node, List.flatMap_nil, List.mem_singleton]
    have h1 := hhead hd hno hs hmem0; rw [hpack, gamma'_lit_m (S := SN) (g := gN)] at h1; exact h1
  -- 3. Concat
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.Concat.concat x.lhs x.rhs) at hd; rw [dhNormalized_concat] at hd
    change NoOpaqueInDh (DY.Concat.concat x.lhs x.rhs) at hno; rw [noOpaqueInDh_concat] at hno
    change NoDhFlip L₀ Δ (DY.Concat.concat x.lhs x.rhs) at hfl; rw [noDhFlip_concat] at hfl
    change ShiftSafe interp ks g0 (DY.Concat.concat x.lhs x.rhs) at hs; rw [shiftSafe_concat] at hs
    change NoRand11_17 (DY.Concat.concat x.lhs x.rhs) at hn11; rw [noRand11_17_concat] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ lhs := shiftTerm L₀ Δ x.lhs, rhs := shiftTerm L₀ Δ x.rhs } :
          DY.Concat.Concat.SubF DY.Bytes).pack := mapRandIdx_concat (shiftIdx L₀ Δ) x.lhs x.rhs
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.lhs).memo ∨ y ∈ (gamma' interp S0 g0 x.rhs).memo := by
      intro y; rw [gamma'_concat_m]; simp [node]
    rw [hpack, gamma'_concat_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_concat_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 4. DhPk
  · intro x ih hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.DiffieHellman.dhPk x.sk) at hd; rw [dhNormalized_dhPk] at hd
    change NoOpaqueInDh (DY.DiffieHellman.dhPk x.sk) at hno; rw [noOpaqueInDh_dhPk] at hno
    change NoDhFlip L₀ Δ (DY.DiffieHellman.dhPk x.sk) at hfl; rw [noDhFlip_dhPk] at hfl
    change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk x.sk) at hs; rw [shiftSafe_dhPk] at hs
    change NoRand11_17 (DY.DiffieHellman.dhPk x.sk) at hn11; rw [noRand11_17_dhPk] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ sk := shiftTerm L₀ Δ x.sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack :=
      mapRandIdx_dhPk (shiftIdx L₀ Δ) x.sk
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.sk).memo := by
      intro y; rw [gamma'_dhPk_m]; simp [node]
    rw [hpack, gamma'_dhPk_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | hz1
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_dhPk_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (ih hd hno hfl hs hn11 z hz1)
  -- 5. Dh (NO FLIP thanks to `hfl`!)
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [noDhFlip_dh_pack] at hfl; rw [shiftSafe_dh_pack] at hs; rw [noRand11_17_dh_pack] at hn11
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.sk).memo := by
      intro y; rw [gamma'_dh_m]; simp [node]
    have hpack' : shiftTerm L₀ Δ x.pack =
        ({ pk := shiftTerm L₀ Δ x.pk, sk := shiftTerm L₀ Δ x.sk } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      have hpack : shiftTerm L₀ Δ x.pack =
          DY.DiffieHellman.dh (shiftTerm L₀ Δ x.pk) (shiftTerm L₀ Δ x.sk) :=
        mapRandIdx_dh_pack (shiftIdx L₀ Δ) x
      rw [hpack]
      cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
      | none =>
        have hnone_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF = none := by
          unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
        simp only [DY.DiffieHellman.dh, hnone_s]
      | some p =>
        have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
          have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk
          rw [hv] at hp; exact hp.symm
        have hview_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF =
            some { sk := shiftTerm L₀ Δ p.sk } := by
          unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
        have hle : shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ p.sk := hfl.1 p.sk hpk_eq
        simp only [DY.DiffieHellman.dh, hview_s, hle, ↓reduceIte]
        rw [hpk_eq]
        change _ = ({ pk := mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk p.sk), sk := _ } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
        rw [mapRandIdx_dhPk]; rfl
    rw [hpack', gamma'_dh_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack', gamma'_dh_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
        (ih1 hd.2.1 hno.2.1 hfl.2.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (ih2 hd.2.2 hno.2.2 hfl.2.2 hs.2 hn11.2 z hz2)
  -- 6. KdfExtract
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at hd; rw [dhNormalized_kdf] at hd
    change NoOpaqueInDh (DY.KdfExtract.kdfExtract x.salt x.ikm) at hno; rw [noOpaqueInDh_kdf] at hno
    change NoDhFlip L₀ Δ (DY.KdfExtract.kdfExtract x.salt x.ikm) at hfl; rw [noDhFlip_kdf] at hfl
    change ShiftSafe interp ks g0 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs; rw [shiftSafe_kdf] at hs
    change NoRand11_17 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hn11; rw [noRand11_17_kdf] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ salt := shiftTerm L₀ Δ x.salt, ikm := shiftTerm L₀ Δ x.ikm } :
          DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack := mapRandIdx_kdf (shiftIdx L₀ Δ) x.salt x.ikm
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.salt).memo ∨ y ∈ (gamma' interp S0 g0 x.ikm).memo := by
      intro y; rw [gamma'_kdf_m]; simp [node]
    rw [hpack, gamma'_kdf_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_kdf_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 7. SymEnc
  · intro x ih1 ih2 ih3 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hd; rw [dhNormalized_sym] at hd
    change NoOpaqueInDh (DY.SymEnc.symEnc x.key x.iv x.msg) at hno; rw [noOpaqueInDh_sym] at hno
    change NoDhFlip L₀ Δ (DY.SymEnc.symEnc x.key x.iv x.msg) at hfl; rw [noDhFlip_sym] at hfl
    change ShiftSafe interp ks g0 (DY.SymEnc.symEnc x.key x.iv x.msg) at hs; rw [shiftSafe_sym] at hs
    change NoRand11_17 (DY.SymEnc.symEnc x.key x.iv x.msg) at hn11; rw [noRand11_17_sym] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ key := shiftTerm L₀ Δ x.key, iv := shiftTerm L₀ Δ x.iv, msg := shiftTerm L₀ Δ x.msg } :
          DY.SymEnc.Enc.SubF DY.Bytes).pack := mapRandIdx_sym (shiftIdx L₀ Δ) x.key x.iv x.msg
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.key).memo ∨ y ∈ (gamma' interp S0 g0 x.iv).memo ∨
        y ∈ (gamma' interp S0 g0 x.msg).memo := by
      intro y; rw [gamma'_sym_m]; simp [node]
    rw [hpack, gamma'_sym_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2 | hz3
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_sym_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr (Or.inl hy))))
        (ih2 hd.2.1 hno.2.1 hfl.2.1 hs.2.1 hn11.2.1 z hz2)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr (Or.inr hy))))
        (ih3 hd.2.2 hno.2.2 hfl.2.2 hs.2.2 hn11.2.2 z hz3)
  -- 8. Trunc8
  · intro x ih hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.Trunc.trunc8 x.input) at hd; rw [dhNormalized_trunc] at hd
    change NoOpaqueInDh (DY.Trunc.trunc8 x.input) at hno; rw [noOpaqueInDh_trunc] at hno
    change NoDhFlip L₀ Δ (DY.Trunc.trunc8 x.input) at hfl; rw [noDhFlip_trunc] at hfl
    change ShiftSafe interp ks g0 (DY.Trunc.trunc8 x.input) at hs; rw [shiftSafe_trunc] at hs
    change NoRand11_17 (DY.Trunc.trunc8 x.input) at hn11; rw [noRand11_17_trunc] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ input := shiftTerm L₀ Δ x.input } : DY.Trunc.Trunc8.SubF DY.Bytes).pack :=
      mapRandIdx_trunc (shiftIdx L₀ Δ) x.input
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.input).memo := by
      intro y; rw [gamma'_trunc_m]; simp [node]
    rw [hpack, gamma'_trunc_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | hz1
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_trunc_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (ih hd hno hfl hs hn11 z hz1)
  -- 9. Variant
  · intro x ih hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_var] at hd; rw [noOpaqueInDh_var] at hno
    rw [noDhFlip_var] at hfl; rw [shiftSafe_var] at hs; rw [noRand11_17_var] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ x with key := shiftTerm L₀ Δ x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
      mapRandIdx_var (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.key).memo := by
      intro y; rw [gamma'_var_m]; simp [node]
    rw [hpack, gamma'_var_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | hz1
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_var_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (ih hd hno hfl hs hn11 z hz1)
  -- 10. KemPk
  · intro x ih hd hno hfl hs hn11 z hz
    change DhNormalized (DY.PQKem.kemPk x.sk) at hd; rw [dhNormalized_kemPk] at hd
    change NoOpaqueInDh (DY.PQKem.kemPk x.sk) at hno; rw [noOpaqueInDh_kemPk] at hno
    change NoDhFlip L₀ Δ (DY.PQKem.kemPk x.sk) at hfl; rw [noDhFlip_kemPk] at hfl
    change ShiftSafe interp ks g0 (DY.PQKem.kemPk x.sk) at hs; rw [shiftSafe_kemPk] at hs
    change NoRand11_17 (DY.PQKem.kemPk x.sk) at hn11; rw [noRand11_17_kemPk] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ sk := shiftTerm L₀ Δ x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack :=
      mapRandIdx_kemPk (shiftIdx L₀ Δ) x.sk
    rw [hpack, gamma'_kemPk_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    rcases hs with h16_eq | ⟨hs_sk, _⟩
    · rw [h16_eq] at hz
      have hsh16 : shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 := by
        unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
      rw [hsh16, gamma'_randTerm_m] at hz
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, List.flatMap_nil,
        List.mem_singleton] at hz
      rw [hz]; right
      have h16_gN : gN.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
        simp [gN, shiftGhost, show (16 : Nat) < L₀ by omega, KeygenSetup.fresh]
      rw [h16_gN]
    · exact hmono (fun y hy => by rw [gamma'_kemPk_m]; simp [opaqueNode, hy])
        (ih hd hno hfl hs_sk hn11 z hz)
  -- 11. KemEncap
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemEncap] at hd; rw [noOpaqueInDh_kemEncap] at hno
    rw [noDhFlip_kemEncap] at hfl; rw [shiftSafe_kemEncap] at hs; rw [noRand11_17_kemEncap] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ pk := shiftTerm L₀ Δ x.pk, entropy := shiftTerm L₀ Δ x.entropy } :
          DY.PQKem.Encap.SubF DY.Bytes).pack := mapRandIdx_kemEncap (shiftIdx L₀ Δ) x
    have he_eq : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes =
        (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    rw [hpack, gamma'_kemEncap_m] at hz; dsimp only at hz
    by_cases h32 : (gamma' interp S0 g0 x.entropy).bytes.length = 32
    · have h32N : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes.length = 32 := by
        rw [he_eq]; exact h32
      simp only [h32N, ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hz
      have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
          y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
          y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.entropy).memo := by
        intro y; rw [gamma'_kemEncap_m]; simp [h32, node]
      rcases hz with rfl | hz1 | hz2
      · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
        rw [hpack, gamma'_kemEncap_m (S := SN) (g := gN)] at h1; simp only [h32N, ↓reduceIte] at h1; exact h1
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
          (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
    · have h32N : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes.length ≠ 32 := by
        rw [he_eq]; exact h32
      simp only [h32N, ↓reduceIte, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hz
      have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
          y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.entropy).memo := by
        intro y; rw [gamma'_kemEncap_m]; simp [h32, opaqueNode]
      rcases hz with hz1 | hz2
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inl hy)) (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 12. KemSS
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemSS] at hd; rw [noOpaqueInDh_kemSS] at hno
    rw [noDhFlip_kemSS] at hfl; rw [shiftSafe_kemSS] at hs; rw [noRand11_17_kemSS] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ pk := shiftTerm L₀ Δ x.pk, entropy := shiftTerm L₀ Δ x.entropy } :
          DY.PQKem.SharedSecret.SubF DY.Bytes).pack := mapRandIdx_kemSS (shiftIdx L₀ Δ) x
    have he_eq : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes =
        (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    rw [hpack, gamma'_kemSS_m] at hz; dsimp only at hz
    by_cases h32 : (gamma' interp S0 g0 x.entropy).bytes.length = 32
    · have h32N : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes.length = 32 := by
        rw [he_eq]; exact h32
      simp only [h32N, ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hz
      have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
          y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
          y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.entropy).memo := by
        intro y; rw [gamma'_kemSS_m]; simp [h32, node]
      rcases hz with rfl | hz1 | hz2
      · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
        rw [hpack, gamma'_kemSS_m (S := SN) (g := gN)] at h1; simp only [h32N, ↓reduceIte] at h1; exact h1
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
          (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
    · have h32N : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes.length ≠ 32 := by
        rw [he_eq]; exact h32
      simp only [h32N, ↓reduceIte, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hz
      have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
          y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.entropy).memo := by
        intro y; rw [gamma'_kemSS_m]; simp [h32, opaqueNode]
      rcases hz with hz1 | hz2
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inl hy)) (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 13. KemRej
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno
    rw [noDhFlip_kemRej] at hfl; rw [shiftSafe_kemRej] at hs; rw [noRand11_17_kemRej] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ sk := shiftTerm L₀ Δ x.sk, cipher := shiftTerm L₀ Δ x.cipher } :
          DY.PQKem.RejKey.SubF DY.Bytes).pack := mapRandIdx_kemRej (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.sk).memo ∨ y ∈ (gamma' interp S0 g0 x.cipher).memo := by
      intro y; rw [gamma'_kemRej_m]; simp [node]
    rw [hpack, gamma'_kemRej_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [hpack, gamma'_kemRej_m (S := SN) (g := gN)] at h1; exact h1
    · rcases hs.1 with h16_eq | ⟨hs_sk, _⟩
      · rw [h16_eq] at hz1
        have hsh16 : shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 := by
          unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
        rw [hsh16, gamma'_randTerm_m] at hz1
        simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, List.flatMap_nil,
          List.mem_singleton] at hz1
        rw [hz1]; right
        have h16_gN : gN.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
          simp [gN, shiftGhost, show (16 : Nat) < L₀ by omega, KeygenSetup.fresh]
        rw [h16_gN]
      · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          (ih1 hd.1 hno.1 hfl.1 hs_sk hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 14. Vk
  · intro x ih hd hno hfl hs hn11 z hz
    change DhNormalized (DY.Signature.vk x.sk) at hd; rw [dhNormalized_vk] at hd
    change NoOpaqueInDh (DY.Signature.vk x.sk) at hno; rw [noOpaqueInDh_vk] at hno
    change NoDhFlip L₀ Δ (DY.Signature.vk x.sk) at hfl; rw [noDhFlip_vk] at hfl
    change ShiftSafe interp ks g0 (DY.Signature.vk x.sk) at hs; rw [shiftSafe_vk] at hs
    change NoRand11_17 (DY.Signature.vk x.sk) at hn11; rw [noRand11_17_vk] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ sk := shiftTerm L₀ Δ x.sk } : DY.Signature.Vk.SubF DY.Bytes).pack :=
      mapRandIdx_vk (shiftIdx L₀ Δ) x.sk
    rw [hpack, gamma'_vk_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    exact hmono (fun y hy => by rw [gamma'_vk_m]; simp [opaqueNode, hy]) (ih hd hno hfl hs hn11 z hz)
  -- 15. Sign
  · intro x ih1 ih2 ih3 hd hno hfl hs hn11 z hz
    rw [dhNormalized_sign] at hd; rw [noOpaqueInDh_sign] at hno
    rw [noDhFlip_sign] at hfl; rw [shiftSafe_sign] at hs; rw [noRand11_17_sign] at hn11
    have hpack : shiftTerm L₀ Δ x.pack =
        ({ sk := shiftTerm L₀ Δ x.sk, nonce := shiftTerm L₀ Δ x.nonce, msg := shiftTerm L₀ Δ x.msg } :
          DY.Signature.Sign.SubF DY.Bytes).pack := mapRandIdx_sign (shiftIdx L₀ Δ) x
    rw [hpack, gamma'_sign_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2 | hz3
    · exact hmono (fun y hy => by rw [gamma'_sign_m]; simp [opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · rcases hs.2.1 with h11_eq | h17_eq | ⟨hs_n, _, _⟩
      · exact False.elim ((noRand11_17_randTerm 11 64).mp (h11_eq ▸ hn11.2.1) ⟨Or.inl rfl, rfl⟩)
      · exact False.elim ((noRand11_17_randTerm 17 64).mp (h17_eq ▸ hn11.2.1) ⟨Or.inr rfl, rfl⟩)
      · exact hmono (fun y hy => by rw [gamma'_sign_m]; simp [opaqueNode, hy])
          (ih2 hd.2.1 hno.2.1 hfl.2.1 hs_n hn11.2.1 z hz2)
    · exact hmono (fun y hy => by rw [gamma'_sign_m]; simp [opaqueNode, hy])
        (ih3 hd.2.2 hno.2.2 hfl.2.2 hs.2.2 hn11.2.2 z hz3)
  -- 16. SpqrInit
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrInit] at hd; rw [noOpaqueInDh_spqrInit] at hno
    rw [noDhFlip_spqrInit] at hfl; rw [shiftSafe_spqrInit] at hs; rw [noRand11_17_spqrInit] at hn11
    have hpack := mapRandIdx_spqrInit (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrInit_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrInit_m]; simp [opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrInit_m]; simp [opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 17. SpqrSendSt
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrSendSt] at hd; rw [noOpaqueInDh_spqrSendSt] at hno
    rw [noDhFlip_spqrSendSt] at hfl; rw [shiftSafe_spqrSendSt] at hs; rw [noRand11_17_spqrSendSt] at hn11
    have hpack := mapRandIdx_spqrSendSt (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrSendSt_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrSendSt_m]; simp [opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrSendSt_m]; simp [opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 18. SpqrSendKey
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrSendKey] at hd; rw [noOpaqueInDh_spqrSendKey] at hno
    rw [noDhFlip_spqrSendKey] at hfl; rw [shiftSafe_spqrSendKey] at hs; rw [noRand11_17_spqrSendKey] at hn11
    have hpack := mapRandIdx_spqrSendKey (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrSendKey_m] at hz
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrSendKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrSendKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 19. SpqrSendMsg
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrSendMsg] at hd; rw [noOpaqueInDh_spqrSendMsg] at hno
    rw [noDhFlip_spqrSendMsg] at hfl; rw [shiftSafe_spqrSendMsg] at hs; rw [noRand11_17_spqrSendMsg] at hn11
    have hpack := mapRandIdx_spqrSendMsg (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrSendMsg_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrSendMsg_m]; simp [opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrSendMsg_m]; simp [opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 20. SpqrRecvSt
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrRecvSt] at hd; rw [noOpaqueInDh_spqrRecvSt] at hno
    rw [noDhFlip_spqrRecvSt] at hfl; rw [shiftSafe_spqrRecvSt] at hs; rw [noRand11_17_spqrRecvSt] at hn11
    have hpack := mapRandIdx_spqrRecvSt (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrRecvSt_m] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrRecvSt_m]; simp [opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrRecvSt_m]; simp [opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 21. SpqrRecvKey
  · intro x ih1 ih2 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrRecvKey] at hd; rw [noOpaqueInDh_spqrRecvKey] at hno
    rw [noDhFlip_spqrRecvKey] at hfl; rw [shiftSafe_spqrRecvKey] at hs; rw [noRand11_17_spqrRecvKey] at hn11
    have hpack := mapRandIdx_spqrRecvKey (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrRecvKey_m] at hz
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact hmono (fun y hy => by rw [gamma'_spqrRecvKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrRecvKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih2 hd.2 hno.2 hfl.2 hs.2 hn11.2 z hz2)
  -- 22. SpqrChainKey
  · intro x ih1 ih2 ih3 hd hno hfl hs hn11 z hz
    rw [dhNormalized_spqrChainKey] at hd; rw [noOpaqueInDh_spqrChainKey] at hno
    rw [noDhFlip_spqrChainKey] at hfl; rw [shiftSafe_spqrChainKey] at hs
    rw [noRand11_17_spqrChainKey] at hn11
    have hpack := mapRandIdx_spqrChainKey (shiftIdx L₀ Δ) x
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_spqrChainKey_m] at hz
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2 | hz3
    · exact hmono (fun y hy => by rw [gamma'_spqrChainKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => by rw [gamma'_spqrChainKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih2 hd.2.1 hno.2.1 hfl.2.1 hs.2.1 hn11.2.1 z hz2)
    · exact hmono (fun y hy => by rw [gamma'_spqrChainKey_m]; simp [spqrKeyNode, opaqueNode, hy])
        (ih3 hd.2.2 hno.2.2 hfl.2.2 hs.2.2 hn11.2.2 z hz3)
  -- 23. TrWire
  · intro x ih1 ih2 ih3 hd hno hfl hs hn11 z hz
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno
    rw [noDhFlip_trWire] at hfl; rw [shiftSafe_trWire] at hs; rw [noRand11_17_trWire] at hn11
    have hpack := mapRandIdx_trWire (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.senderRatchetKey).memo ∨
        y ∈ (gamma' interp S0 g0 x.ciphertext).memo ∨
        y ∈ (gamma' interp S0 g0 x.pqRatchet).memo := by
      intro y; rw [gamma'_trWire_m]; simp [node]
    rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_trWire_m] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2 | hz3
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl))
      rw [show shiftTerm L₀ Δ x.pack = _ from hpack, gamma'_trWire_m (S := SN) (g := gN)] at h1; exact h1
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
        (ih1 hd.1 hno.1 hfl.1 hs.1 hn11.1 z hz1)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr (Or.inl hy))))
        (ih2 hd.2.1 hno.2.1 hfl.2.1 hs.2.1 hn11.2.1 z hz2)
    · exact hmono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr (Or.inr hy))))
        (ih3 hd.2.2 hno.2.2 hfl.2.2 hs.2.2 hn11.2.2 z hz3)

private theorem concatPrefixes_memo_all_m (interp : ExternInterpretation)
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
    rw [gamma'_concat_m] at hx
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
        unfold gamma; dsimp only [DY.Concat.concat]; rw [gamma'_concat_m]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_concat _ _
      · exact (hconcat_len_suf ps).trans (List.suffix_append _ _)
      · have hp_len : 0 < (gamma' interp S g p).bytes.length := by
          rw [hp_eq, gamma'_literalToBytes_m]
          simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hv_pos
        have hsuf_le := (hconcat_len_suf ps).length_le
        rw [List.length_append]
        change (gamma interp S g tail).length <
          (gamma' interp S g p).bytes.length +
            (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
        omega
    · rw [hp_eq, gamma'_literalToBytes_m] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp; subst hxp
      refine Or.inr (Or.inr ⟨?_, p, List.mem_cons_self, ?_⟩)
      · exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_lit { lit := v }
      · rw [hp_eq]; unfold gamma; rw [gamma'_literalToBytes_m]; rfl
    · rcases concatPrefixes_memo_all_m interp S g ps tail hps_tail x hxt with h1 | h2 | ⟨ha, q, hq, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨ha, q, List.mem_cons_of_mem _ hq, hb⟩)

private theorem bool_lit_len1_m (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
    (∀ interp S g, (gamma interp S g p).length = 1) := by
  obtain ⟨ba, hsz, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  refine ⟨⟨ba, rfl, by omega⟩, fun interp S g => ?_⟩
  unfold gamma; rw [gamma'_literalToBytes_m]
  simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hsz

private theorem slowNat_lit_pos_m :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      (∀ interp S g, (gamma interp S g p).length = 1)
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact bool_lit_len1_m false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact bool_lit_len1_m true hb
    · exact slowNat_lit_pos_m n hp'

private theorem serialize_pqxdh_memo_all_shift (interp : ExternInterpretation)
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
    · obtain ⟨hl, hval⟩ := slowNat_lit_pos_m _ hnat; exact ⟨hl, Or.inl (hval interp S g)⟩
    · refine ⟨⟨ls.participant.toUTF8, rfl, ?_⟩, Or.inr ?_⟩
      · rcases hpart with h | h <;> rw [h]
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.alice_utf8_sizes.2; omega
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bob_utf8_sizes.2; omega
      · unfold gamma; rw [gamma'_literalToBytes_m]
        rcases hpart with h | h <;> simp [h, node, ← pqxdhSerNameBytes_eq_shift, CleanLift.pqxdhSerNameBytes]
    · obtain ⟨hl, hval⟩ := bool_lit_len1_m _ hb1; exact ⟨hl, Or.inl (hval interp S g)⟩
    · obtain ⟨hl, hval⟩ := bool_lit_len1_m _ hb2; exact ⟨hl, Or.inl (hval interp S g)⟩
  rcases concatPrefixes_memo_all_m interp S g _ ls.state.sk (fun p hp => (hps p hp).1) x hx with
      h1 | h2 | ⟨ha, p, hp, hxb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨ha, hxb ▸ (hps p hp).2⟩)

private theorem memo_concatPrefixes_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes) (y : DY.Bytes × DY.Bytes × HwBytes),
      ((∃ p ∈ ps, y ∈ (gamma' interp S g p).memo) ∨ y ∈ (gamma' interp S g tail).memo) →
      y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo
  | [], tail, y, h => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
    rcases h with ⟨_, hmem, _⟩ | hy
    · cases hmem
    · exact hy
  | p :: ps, tail, y, h => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    change y ∈ (gamma' interp S g (({ lhs := p, rhs := _root_.Comparse.concatPrefixes ps tail } :
      DY.Concat.Concat.SubF DY.Bytes).pack)).memo
    rw [gamma'_concat_m]
    simp only [node, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    right
    rcases h with ⟨q, hq, hy⟩ | hy
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hy
      · exact Or.inr (memo_concatPrefixes_sub interp S g ps tail y (Or.inl ⟨q, hq', hy⟩))
    · exact Or.inr (memo_concatPrefixes_sub interp S g ps tail y (Or.inr hy))

private theorem memo_recvList_empty_sub (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) (y : DY.Bytes × DY.Bytes × HwBytes),
      y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes)).memo →
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_nil]
    exact hy
  | c :: cs, y, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr (memo_recvList_empty_sub interp S g cs y hy))

private theorem memo_recvList_mem_sub (interp : ExternInterpretation)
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
  | d :: cs, c, hc, r, hr, y, hy => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine memo_concatPrefixes_sub interp S g _ _ y (Or.inl ⟨r, ?_, hy⟩)
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvChain_serialize_eq,
          Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq,
          Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    · exact memo_concatPrefixes_sub interp S g _ _ y
        (Or.inr (memo_recvList_mem_sub interp S g cs hc' hr y hy))

private theorem memo_recvList_getLast_tail_sub (interp : ExternInterpretation)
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
    exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr hy)
  | c :: d :: ds, cLast, h, y, hy => by
    rw [List.getLast?_cons_cons] at h
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.recvList_serialize_cons]
    exact memo_concatPrefixes_sub interp S g _ _ y
      (Or.inr (memo_recvList_getLast_tail_sub interp S g (d :: ds) h y hy))

private theorem trStateProxyRoots_memo_sub_serialize (interp : ExternInterpretation)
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
    rw [gamma'_literalToBytes_m] at hy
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
    intro p hp hyp; rw [hser]; exact memo_concatPrefixes_sub interp S g _ _ y (Or.inl ⟨p, hp, hyp⟩)
  have hsub_tail : y ∈ (gamma' interp S g
      ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv)).memo →
      y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo := by
    intro hyp; rw [hser]; exact memo_concatPrefixes_sub interp S g _ _ y (Or.inr hyp)
  have hsb : ∀ b : DY.Bytes, b ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := DY.Bytes)).serialize b := by
    intro b
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowBytes_serialize_eq]
    simp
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
  · exact Or.inl (hsub_tail (memo_recvList_empty_sub interp S g ls.state.recv y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none =>
      rw [hlast] at hy; exact Or.inl (hsub_head (by simp [hsb]) hy)
    | some cLast =>
      rw [hlast] at hy
      have hcMem : cLast ∈ ls.state.recv := List.mem_of_getLast? hlast
      exact Or.inl (hsub_tail (memo_recvList_mem_sub interp S g ls.state.recv hcMem (by simp) y hy))
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none =>
      rw [hlast] at hy; exact Or.inl (hsub_tail (memo_recvList_empty_sub interp S g ls.state.recv y hy))
    | some cLast =>
      rw [hlast] at hy
      exact Or.inl (hsub_tail (memo_recvList_getLast_tail_sub interp S g ls.state.recv hlast y hy))
  · exact Or.inl (hsub_tail (memo_recvList_mem_sub interp S g ls.state.recv hc (by simp; tauto) y hy))

end GammaMemoNoFlip

/-! ## 5. Prefix Preservation & Automatic `storedSecretsKg` Decomposition -/

private theorem le_step (s : Step) (tr : ExecTrace) :
    tr ≤ s.next tr :=
  ((DY.Libsignal.Composed.reachability.step s.toInput).2.run tr).2.property

theorem le_runSteps : ∀ (ss : List Step) (tr : ExecTrace),
    tr ≤ runSteps ss tr
  | [], _ => DY.Trace.le_refl _
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (le_step s tr) (le_runSteps ss (s.next tr))

private theorem getLocalStateAt_of_le {S : Type}
    [DY.ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))]
    {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {i : Nat} (hlt : i < tr₁.length) :
    tr₂.getLocalStateAt S i = tr₁.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt
  have hlt2 : i < tr₂.length := Nat.lt_of_lt_of_le hlt (DY.Trace.length_le tr₁ tr₂ hle)
  simp only [DY.Trace.at?, hlt, hlt2, ↓reduceDIte]
  rw [← DY.Trace.at_le tr₁ tr₂ i hlt hle]

private theorem at?_ge_len_m {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (h : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  have hlt : ¬ i < tr.length := by omega
  simp only [DY.Trace.at?, hlt, ↓reduceDIte]

/-- From `setupTrace r0 ≤ tr0` and `(storedSecrets tr0).length = (storedSecrets (setupTrace r0)).length`,
no `PQXDHState` is stored at any index `i ≥ (setupTrace r0).length`. -/
theorem noPostPqSt_of_storedSecrets_len {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (hpref : setupTrace r0 ≤ tr0)
    (hlen : (storedSecrets tr0).length = (storedSecrets (setupTrace r0)).length) :
    ∀ i, (setupTrace r0).length ≤ i → tr0.getLocalStateAt PQXDHState i = none := by
  intro i hi
  by_cases hlt : i < tr0.length
  · have hrange : List.range tr0.length =
        List.range (setupTrace r0).length ++
        List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length) := by
      have hle := DY.Trace.length_le _ _ hpref
      conv_lhs => rw [show tr0.length = (setupTrace r0).length + (tr0.length - (setupTrace r0).length) by omega]
      rw [List.range_add]
      congr 1
      rw [List.range'_eq_map_range]
    have hsplit : storedSecrets tr0 =
        storedSecrets (setupTrace r0) ++
        (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
          (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) := by
      unfold storedSecrets
      rw [hrange, List.filterMap_append]
      congr 1
      refine List.filterMap_congr fun j hj => ?_
      rw [getLocalStateAt_of_le hpref (List.mem_range.mp hj)]
    have htail_nil :
        (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
          (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) = [] := by
      rw [hsplit, List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hi_mem : i ∈ List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length) := by
      rw [List.mem_range'_1]; omega
    cases hget : tr0.getLocalStateAt PQXDHState i with
    | none => rfl
    | some ls =>
      have hmem : DY.Comparse.serialize ls ∈
          (List.range' (setupTrace r0).length (tr0.length - (setupTrace r0).length)).filterMap
            (fun j => (tr0.getLocalStateAt PQXDHState j).map DY.Comparse.serialize) :=
        List.mem_filterMap.mpr ⟨i, hi_mem, by rw [hget]; rfl⟩
      rw [htail_nil] at hmem; cases hmem
  · unfold DY.ExecTrace.getLocalStateAt
    rw [at?_ge_len_m tr0 (by omega)]; rfl

private theorem append_pqSt_pres {E : Type} [DY.ExecTraceTypes.Has E]
    {P : DY.PersistentLocalState.LocalState PQXDHState → Prop}
    {tr : ExecTrace} (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (htr : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → P ls) :
    ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (tr.append e) i = some ls → P ls := by
  intro i ls hls
  unfold DY.ExecTrace.getLocalStateAt at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx0⟩ | ⟨_, hq⟩
  · exact htr i x.st (by simp [DY.ExecTrace.getLocalStateAt, hx0])
  · rw [hnone] at hq; cases hq

private theorem append_pqSt_st
    {P : DY.PersistentLocalState.LocalState PQXDHState → Prop}
    {tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (htr : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls → P ls)
    (hp : P ⟨p, st⟩) :
    ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (tr.append (StE p st)) i = some ls → P ls := by
  intro i ls hls
  unfold DY.ExecTrace.getLocalStateAt at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx0⟩ | ⟨_, hq⟩
  · exact htr i x.st (by simp [DY.ExecTrace.getLocalStateAt, hx0])
  · rw [StE, proj_inj] at hq; injection hq with hq; subst hq; exact hp

private theorem setupTrace_pqSt_props (r0 : ProtocolSetup)
    (hA : r0.alice = "alice") (hB : r0.bob = "bob") :
    (setupTrace r0).length = baseLen r0.withOpk ∧
    (∀ i ls, (setupTrace r0).getLocalStateAt PQXDHState i = some ls →
      ls = ⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ ∨
      ShiftMemoTermOk (baseLen r0.withOpk) (extraDelta r0.withOpk) ls.state.sk) := by
  have hNe : r0.alice ≠ r0.bob := by rw [hA, hB]; decide
  have htr := setupTrace_eq_explicit r0 hNe
  rw [hA, hB] at htr
  have hlen : (setupTrace r0).length = baseLen r0.withOpk := by
    rw [htr]; cases r0.withOpk
    · simp only [Bool.false_eq_true, ↓reduceIte, baseLen]; exact setupTr4_length "alice" "bob"
    · simp only [↓reduceIte, baseLen]; exact setupTr5_length "alice" "bob"
  refine ⟨hlen, ?_⟩
  rw [htr]
  let P : DY.PersistentLocalState.LocalState PQXDHState → Prop := fun ls =>
    ls = ⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ ∨
    ShiftMemoTermOk (baseLen r0.withOpk) (extraDelta r0.withOpk) ls.state.sk
  have hnil : ∀ i ls, DY.ExecTrace.getLocalStateAt PQXDHState (DY.Trace.nil : ExecTrace) i = some ls → P ls := by
    intro i ls h; unfold DY.ExecTrace.getLocalStateAt at h
    rw [at?_ge_len_m _ (by rw [DY.Trace.length_eq_1]; omega)] at h; cases h
  have h1 : ∀ i ls, (setupTr1 "alice").getLocalStateAt PQXDHState i = some ls → P ls := by
    unfold setupTr1
    refine append_pqSt_st _ _ (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl hnil))))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))
  have h2 : ∀ i ls, (setupTr2 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls := by
    unfold setupTr2
    refine append_pqSt_st _ _ (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h1))))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))
  have h3 : ∀ i ls, (setupTr3 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls := by
    unfold setupTr3
    refine append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h2)))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide)))))
  have h4 : ∀ i ls, (setupTr4 "alice" "bob").getLocalStateAt PQXDHState i = some ls → P ls := by
    unfold setupTr4
    refine append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h3)))
      (Or.inl rfl)))
  cases hw : r0.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [P] at h4; rw [hw] at h4; exact h4
  · simp only [↓reduceIte]
    dsimp only [P] at h4; rw [hw] at h4
    unfold setupTr5
    refine append_pqSt_pres _ rfl (append_pqSt_st _ _
      (append_pqSt_pres _ rfl (append_pqSt_pres _ rfl h4))
      (Or.inr (shiftMemoTermOk_randTerm_of_ok (by decide))))

private theorem appendGenSpk_len_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenSpk tr p ik).length = tr.length + 6 := by
  simp [appendGenSpk, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem appendGenPq_len_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenPq tr p ik).length = tr.length + 6 := by
  simp [appendGenPq, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem appendGenSpk_pqSt_lt_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    {j : Nat} (hj : j < tr.length) :
    (appendGenSpk tr p ik).getLocalStateAt PQXDHState j = tr.getLocalStateAt PQXDHState j := by
  unfold DY.ExecTrace.getLocalStateAt appendGenSpk
  iterate 5 rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
  rw [at?_append_of_lt _ _ hj]

private theorem appendGenPq_pqSt_lt_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    {j : Nat} (hj : j < tr.length) :
    (appendGenPq tr p ik).getLocalStateAt PQXDHState j = tr.getLocalStateAt PQXDHState j := by
  unfold DY.ExecTrace.getLocalStateAt appendGenPq
  iterate 5 rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
  rw [at?_append_of_lt _ _ hj]

private theorem appendGenSpk_pqSt_ge_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    {j : Nat} (hj : tr.length ≤ j) {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (hls : (appendGenSpk tr p ik).getLocalStateAt PQXDHState j = some ls) :
    ls = ⟨p, { kind := .signedPrekey, sk := randTerm tr.length 32 }⟩ := by
  unfold DY.ExecTrace.getLocalStateAt appendGenSpk at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩
  · rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
    rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
    rcases at?_append_cases hx with ⟨hlt, _⟩ | ⟨_, hq⟩
    · omega
    · cases hq
  · rw [StE, proj_inj] at hq; injection hq with hq; subst hq; rfl

private theorem appendGenPq_pqSt_ge_m (tr : ExecTrace) (p : Participant) (ik : DY.Bytes)
    {j : Nat} (hj : tr.length ≤ j) {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (hls : (appendGenPq tr p ik).getLocalStateAt PQXDHState j = some ls) :
    ls = ⟨p, { kind := .pqPrekey, sk := randTerm tr.length 64 }⟩ := by
  unfold DY.ExecTrace.getLocalStateAt appendGenPq at hls
  rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
  rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩
  · rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
    rcases at?_append_cases hx with ⟨_, hx⟩ | ⟨_, hq⟩; swap; · cases hq
    rcases at?_append_cases hx with ⟨hlt, _⟩ | ⟨_, hq⟩
    · omega
    · cases hq
  · rw [StE, proj_inj] at hq; injection hq with hq; subst hq; rfl

private theorem setupTraceN_pqSt_mid_props (ks : KeygenSetup) (withOpk : Bool)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = if withOpk then 1 else 0) :
    (setupTraceN ks).length = baseLen withOpk + extraDelta withOpk ∧
    (∀ j ls, baseLen withOpk ≤ j → j < baseLen withOpk + extraDelta withOpk →
      (setupTraceN ks).getLocalStateAt PQXDHState j = some ls →
      (ls.participant = "alice" ∨ ls.participant = "bob") ∧
      ∃ ts sz, sz ≠ 0 ∧ baseLen withOpk ≤ ts ∧ ts < baseLen withOpk + extraDelta withOpk ∧
        ls.state.sk = randTerm ts sz ∧
        (ts, sz, ks.fresh ts sz) ∈ shiftExtraLeavesKg ks withOpk) := by
  have hNe : ks.alice ≠ ks.bob := by rw [hA, hB]; decide
  have hlen : (setupTraceN ks).length = baseLen withOpk + extraDelta withOpk :=
    setupTraceN_length_eq ks hNe hnA hnB
  refine ⟨hlen, fun j ls hj1 hj2 hls => ?_⟩
  rw [setupTraceN_eq_explicit ks hNe hnA hnB, hA, hB] at hls
  cases withOpk with
  | false =>
    simp only [setupTraceNExplicit, baseLen, extraDelta, Bool.false_eq_true, ↓reduceIte] at hj1 hj2 hls ⊢
    let t1 := appendGenSpk (setupTr4 "alice" "bob") "alice" (randTerm 0 32)
    have ht1_len : t1.length = 28 := by
      dsimp only [t1]; rw [appendGenSpk_len_m, setupTr4_length]
    by_cases h28 : 28 ≤ j
    · have hls_eq := appendGenPq_pqSt_ge_m t1 "alice" (randTerm 0 32) (by omega) hls
      rw [ht1_len] at hls_eq; subst hls_eq
      refine ⟨Or.inl rfl, 28, 64, by decide, by decide, by decide, rfl, ?_⟩
      simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]
    · rw [appendGenPq_pqSt_lt_m t1 "alice" (randTerm 0 32) (by omega)] at hls
      have hls_eq := appendGenSpk_pqSt_ge_m (setupTr4 "alice" "bob") "alice" (randTerm 0 32)
        (by rw [setupTr4_length]; omega) hls
      rw [setupTr4_length] at hls_eq; subst hls_eq
      refine ⟨Or.inl rfl, 22, 32, by decide, by decide, by decide, rfl, ?_⟩
      simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]
  | true =>
    simp only [setupTraceNExplicit, baseLen, extraDelta, ↓reduceIte] at hj1 hj2 hls ⊢
    let t1 := appendGenPq (setupTr5 "alice" "bob") "bob" (randTerm 5 32)
    let t2 := appendGenSpk t1 "alice" (randTerm 0 32)
    have ht1_len : t1.length = 32 := by
      dsimp only [t1]; rw [appendGenPq_len_m, setupTr5_length]
    have ht2_len : t2.length = 38 := by
      dsimp only [t2]; rw [appendGenSpk_len_m, ht1_len]
    by_cases h38 : 38 ≤ j
    · have hls_eq := appendGenPq_pqSt_ge_m t2 "alice" (randTerm 0 32) (by omega) hls
      rw [ht2_len] at hls_eq; subst hls_eq
      refine ⟨Or.inl rfl, 38, 64, by decide, by decide, by decide, rfl, ?_⟩
      simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]
    · rw [appendGenPq_pqSt_lt_m t2 "alice" (randTerm 0 32) (by omega)] at hls
      by_cases h32 : 32 ≤ j
      · have hls_eq := appendGenSpk_pqSt_ge_m t1 "alice" (randTerm 0 32) (by omega) hls
        rw [ht1_len] at hls_eq; subst hls_eq
        refine ⟨Or.inl rfl, 32, 32, by decide, by decide, by decide, rfl, ?_⟩
        simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]
      · rw [appendGenSpk_pqSt_lt_m t1 "alice" (randTerm 0 32) (by omega)] at hls
        have hls_eq := appendGenPq_pqSt_ge_m (setupTr5 "alice" "bob") "bob" (randTerm 5 32)
          (by rw [setupTr5_length]; omega) hls
        rw [setupTr5_length] at hls_eq; subst hls_eq
        refine ⟨Or.inr rfl, 26, 64, by decide, by decide, by decide, rfl, ?_⟩
        simp [shiftExtraLeavesKg, KeygenSetup.fresh, hnB]

/-- Decomposes every element of `storedSecretsKg trN` into either:
1. `shiftTerm L₀ Δ t0` for a legacy `t0 ∈ storedSecrets tr0` with `ShiftMemoTermOk L₀ Δ t0`, or
2. `DY.Comparse.serialize ls` for one of the 3 or 4 changed/extra `PQXDHState` leaves in
   `shiftExtraLeavesKg ks w.withOpk`. -/
theorem storedSecretsKg_decomp {ks : KeygenSetup} {w : PQXDHSpqrSetup} {interp' : ExternInterpretation}
    {g0 : Ghost} {tr0 trN : ExecTrace}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = if w.withOpk then 1 else 0)
    (hpref0 : setupTrace (compRecordsReal interp' w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    {t : DY.Bytes} (ht : t ∈ storedSecretsKg trN) :
    (∃ t0 ∈ storedSecrets tr0,
      t = shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0 ∧
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t0) ∨
    (∃ ls : DY.PersistentLocalState.LocalState PQXDHState,
      t = DY.Comparse.serialize ls ∧
      (ls.participant = "alice" ∨ ls.participant = "bob") ∧
      ∃ ts sz, sz ≠ 0 ∧ ls.state.sk = randTerm ts sz ∧
        (ts, sz, (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0).σ ts sz) ∈
          shiftExtraLeavesKg ks w.withOpk) := by
  let r0 := compRecordsReal interp' w
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hr0A : r0.alice = "alice" := rfl
  have hr0B : r0.bob = "bob" := rfl
  have hr0Opk : r0.withOpk = w.withOpk := rfl
  obtain ⟨hlen0, hsetup0⟩ := setupTrace_pqSt_props r0 hr0A hr0B
  obtain ⟨hlenN, hmidN⟩ := setupTraceN_pqSt_mid_props ks w.withOpk hA hB hnA hnB
  unfold storedSecretsKg at ht
  obtain ⟨j, hj_mem, hj_eq⟩ := List.mem_filterMap.mp ht
  have hj_lt : j < trN.length := List.mem_range.mp hj_mem
  cases hgetN : trN.getLocalStateAt PQXDHState j with
  | none => rw [hgetN] at hj_eq; cases hj_eq
  | some lsN =>
    rw [hgetN, Option.map_some, Option.some.injEq] at hj_eq; subst hj_eq
    by_cases hlt1 : j < L₀
    · have hshj : shiftIdx L₀ Δ j = j := shiftIdx_of_lt hlt1
      have hgetN' := hr.pqSt_eq j
      rw [hshj, hgetN] at hgetN'
      cases hget0 : tr0.getLocalStateAt PQXDHState j with
      | none => rw [hget0] at hgetN'; cases hgetN'
      | some ls0 =>
        rw [hget0, Option.map_some, Option.some.injEq] at hgetN'
        have hgetS0 : (setupTrace r0).getLocalStateAt PQXDHState j = some ls0 := by
          rw [← getLocalStateAt_of_le hpref0 (by rw [hlen0, hr0Opk]; exact hlt1)]; exact hget0
        rcases hsetup0 j ls0 hgetS0 with rfl | hok_sk
        · right
          refine ⟨lsN, rfl, ?_, 16, 64, by decide, ?_, ?_⟩
          · rw [hgetN']; right; rfl
          · rw [hgetN']; dsimp only [shiftLocalPQXDH]
            unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
          · have h16 : gN.σ 16 64 = keygenLrKyberSeed ks.coinsB := by
              simp [gN, shiftGhost, show (16 : Nat) < L₀ by omega, KeygenSetup.fresh]
            rw [h16]; cases w.withOpk <;> simp [shiftExtraLeavesKg]
        · left
          refine ⟨DY.Comparse.serialize ls0, ?_, ?_, shiftMemoTermOk_serialize_pqxdh ls0 hok_sk⟩
          · unfold storedSecrets
            exact List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_of_lt_of_le hlt1 hr.len0_ge),
              by rw [hget0]; rfl⟩
          · rw [hgetN', shiftTerm_serialize_pqxdh]
    · by_cases hlt2 : j < L₀ + Δ
      · have hgetSN : (setupTraceN ks).getLocalStateAt PQXDHState j = some lsN := by
          rw [← getLocalStateAt_of_le hprefN (by rw [hlenN]; exact hlt2)]; exact hgetN
        obtain ⟨hpart, ts, sz, hsz, hts1, hts2, hsk, hmem_ex⟩ := hmidN j lsN (by omega) hlt2 hgetSN
        right
        refine ⟨lsN, rfl, hpart, ts, sz, hsz, hsk, ?_⟩
        have hgN_eq : gN.σ ts sz = ks.fresh ts sz := by
          dsimp only [gN, shiftGhost]
          simp only [show ¬ ts < L₀ by omega, show ts < L₀ + Δ from hts2, ↓reduceIte]
        rw [hgN_eq]; exact hmem_ex
      · -- `j ≥ L₀ + Δ`: impossible since `hNoPost` says `tr0` has no `PQXDHState` at `i ≥ L₀`!
        have hi_ge : L₀ ≤ j - Δ := by omega
        have hsh : shiftIdx L₀ Δ (j - Δ) = j := by
          unfold shiftIdx; simp only [show ¬ (j - Δ < L₀) by omega, ↓reduceIte]; omega
        have hgetN' := hr.pqSt_eq (j - Δ)
        rw [hsh, hgetN, hNoPost (j - Δ) hi_ge] at hgetN'
        cases hgetN'

/-! ## 6. Universal `MemoCollisionOnKeygen` Refutation (Black-Box + `Bytes` + `CandEntry`) -/

/-- Abstract extra-setup leaf disjointness premise against legacy memo entries and anchor suffixes. -/
@[expose] def ExtraLeavesDisjoint
    (interp' : ExternInterpretation) (r0 : ProtocolSetup) (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (tr0 : ExecTrace) (vis0 : List VisEntry) (newTerms0 : List DY.Bytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Prop :=
  let memo0 := fun t => (gamma' interp' S0 g0 t).memo
  let allMemo0 := ((prefixTerms r0 tr0 vis0).flatMap memo0) ++ (newTerms0.flatMap memo0)
  (∀ e ∈ extraLeaves, ∀ y ∈ allMemo0, e.2.2 ≠ y.2.2) ∧
  (∀ e ∈ extraLeaves, ∀ ls ∈ storedStates r0 tr0,
    ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
      gamma interp' S0 g0 (stateAnchorPair ls).2) e.2.2) ∧
  (∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves,
    List.IsSuffix e₂.2.2 e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2) ∧
  (∀ e ∈ extraLeaves, e.2.2.length ≠ 1 ∧ ∀ lb ∈ shiftPqxdhSerNameBytes, e.2.2 ≠ lb) ∧
  (∀ y ∈ newTerms0.flatMap memo0, assumedInjective y.1 = true →
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 y.2.2) ∧
    (∀ ls ∈ storedStates r0 tr0,
      ¬ List.IsSuffix (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
        gamma interp' S0 g0 (stateAnchorPair ls).2) y.2.2) ∧
    y.2.2.length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, y.2.2 ≠ lb))

private theorem assumedInjectiveKg_eq_legacy (t : DY.Bytes) :
    assumedInjectiveKg t = assumedInjective t := rfl

private theorem filter_vis_flatMap_shift (L₀ Δ : Nat) (k : DY.Libsignal.Composed.Refinement.VisEventKind)
    (vis0 : List VisEntry) :
    ((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == k)).flatMap (·.terms) =
      ((vis0.filter (·.kind == k)).flatMap (·.terms)).map (shiftTerm L₀ Δ) := by
  induction vis0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, shiftVisEntry]
    by_cases hv : (v.kind == k) = true <;> simp [hv, ih]

/-- **Universal Black-Box `MemoCollisionOnKeygen` Refutation under `+Δ` Shift:**
Lifts ANY legacy `hNoMemo0 : ¬ MemoCollisionOn interp' r0 (bridgeSem interp ks) g0 ...`
directly to `¬ MemoCollisionOnKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0)`! -/
theorem not_memoCollisionOnKeygen_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 : List DY.Bytes}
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
    (hOkNew : ∀ t ∈ newTerms0, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk)) :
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
  have hgamma_patch : ∀ u, gamma interp S0 g0 u = gamma interp' S0 g0 u := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 u).symm
  -- Helper: `memo` classification for any shifted `ShiftMemoTermOk` term `t0`
  have hshift_memo : ∀ t0, ShiftMemoTermOk L₀ Δ t0 →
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
  have hshift_gamma : ∀ t0, ShiftMemoTermOk L₀ Δ t0 →
      gamma interp SN gN (shiftTerm L₀ Δ t0) = gamma interp' S0 g0 t0 := by
    intro t0 hok
    rw [← hgamma_patch t0]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hok.1
      (strictShiftSafe_to_shiftSafe hok.2.2.2.1 interp ks g0)
  have hsendsN : (((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == .send)).flatMap (·.terms)) =
      ((vis0.filter (·.kind == .send)).flatMap (·.terms)).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift L₀ Δ .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry L₀ Δ)) =
      (plaintextTerms vis0).map (shiftTerm L₀ Δ) :=
    filter_vis_flatMap_shift L₀ Δ .pt vis0
  have hstsN : storedStatesN ks trN = (storedStates r0 tr0).map (shiftLocalTR L₀ Δ) :=
    shiftTraceRel_storedStates ks r0 hA hB hNeR hnA hnB hr
  obtain ⟨hExNeAll, hExAnc, hExPair, hExLit, hNewInjEx⟩ := hExDisj
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hptsN, ← List.map_append] at hpt₁ hpt₂
  -- Classify `x₁ ∈ newN`
  have hx₁_cls :
      (∃ y₁ ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
        x₁ = (shiftTerm L₀ Δ y₁.1, shiftTerm L₀ Δ y₁.2.1, y₁.2.2)) ∨
      (∃ ts₁ sz₁ bs₁, (ts₁, sz₁, bs₁) ∈ extraLeaves ∧ x₁ = (randTerm ts₁ sz₁, randTerm ts₁ sz₁, bs₁)) := by
    obtain ⟨t₁N, ht₁N, hmx₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁N
    rcases hshift_memo t₁ (hOkNew t₁ ht₁) x₁ hmx₁ with ⟨y₁, hy₁, heq₁⟩ | hex₁
    · exact Or.inl ⟨y₁, List.mem_flatMap.mpr ⟨t₁, ht₁, hy₁⟩, heq₁⟩
    · exact Or.inr hex₁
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
         (x₂.2.2.length = 1 ∨ x₂.2.2 ∈ shiftPqxdhSerNameBytes))) := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂N
      rw [hsendsN, hstsN, hptsN] at ht₂N
      simp only [List.mem_append, List.mem_map] at ht₂N
      rcases ht₂N with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
      · rcases hshift_memo t₂ (hOkSends t₂ hsend) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, principalTerms, hsend]
        · exact Or.inr (Or.inl hex₂)
      · rcases serialize_localTR_memo interp SN gN (shiftLocalTR L₀ Δ ls) hmx₂ with
            ⟨rN, hrN, hmrN⟩ | ⟨hinj₂, hsuf₂⟩
        · rw [trStateProxyRoots_shiftLocalTR] at hrN
          obtain ⟨r0p, hr0p, rfl⟩ := List.mem_map.mp hrN
          rcases hshift_memo r0p (hOkSts ls hls r0p hr0p) x₂ hmrN with ⟨y₂, hy₂, heq₂⟩ | hex₂
          · rcases trStateProxyRoots_memo_sub_serialize interp' S0 g0 ls hr0p hy₂ with hsub | ⟨hai, hlen1⟩
            · refine Or.inl ⟨y₂, List.mem_append_left _
                (List.mem_flatMap.mpr ⟨DY.Comparse.serialize ls, ?_, hsub⟩), heq₂⟩
              simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩))
            · refine Or.inr (Or.inr ⟨?_, Or.inr (Or.inr (Or.inl ?_))⟩)
              · rw [heq₂, ← assumedInjectiveKg_eq_legacy, assumedInjectiveKg_shiftTerm]; exact hai
              · rw [heq₂]; exact hlen1
          · exact Or.inr (Or.inl hex₂)
        · rw [stateAnchorPair_shiftLocalTR] at hsuf₂
          have ha1_mem : (stateAnchorPair ls).1 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          have ha2_mem : (stateAnchorPair ls).2 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          rw [hshift_gamma _ (hOkSts ls hls _ ha1_mem),
              hshift_gamma _ (hOkSts ls hls _ ha2_mem)] at hsuf₂
          exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inl ⟨ls, hls, hsuf₂⟩)⟩)
      · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
            ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
        · rcases hshift_memo t0 hok_t0 x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂
          · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t0, ?_, hy₂⟩), heq₂⟩
            simp [prefixTerms, principalTerms, ht0_sec]
          · exact Or.inr (Or.inl hex₂)
        · rcases serialize_pqxdh_memo_all_shift interp SN gN ls hpart hmx₂ with
              hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
          · rw [hsk_eq, gamma'_randTerm_m] at hmxsk
            simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
            exact Or.inr (Or.inl ⟨ts, sz, gN.σ ts sz, hmem_ex, hmxsk⟩)
          · have hγsk : gamma interp SN gN ls.state.sk = gN.σ ts sz := by
              rw [hsk_eq]; unfold gamma; rw [gamma'_randTerm_m]; simp [hsz, node]
            rw [hγsk] at hsuf hlt
            exact Or.inr (Or.inr ⟨hinj₂, Or.inl ⟨(ts, sz, gN.σ ts sz), hmem_ex, hsuf, hlt⟩⟩)
          · exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inr hlit)⟩)
      · rcases hshift_memo t₂ (hOkPts t₂ hpt) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂
        · refine Or.inl ⟨y₂, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t₂, ?_, hy₂⟩), heq₂⟩
          simp [prefixTerms, hpt]
        · exact Or.inr (Or.inl hex₂)
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂N
      rcases hshift_memo t₂ (hOkNew t₂ ht₂) x₂ hmx₂ with ⟨y₂, hy₂, heq₂⟩ | hex₂
      · exact Or.inl ⟨y₂, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t₂, ht₂, hy₂⟩), heq₂⟩
      · exact Or.inr (Or.inl hex₂)
  -- Combine `hx₁_cls` and `hx₂_cls`:
  rcases hx₁_cls with ⟨y₁, hy₁, rfl⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hinj₂, hbad₂⟩
    · -- M1 vs M1: direct black-box contradiction with legacy `hNoMemo0`!
      refine hNoMemo0 ⟨y₁, hy₁, y₂, hy₂, ?_, ?_, ?_, ?_, hbytes⟩
      · intro heq; exact hne_sh (congrArg (shiftTerm L₀ Δ) heq)
      · rcases hinj with h1 | h2
        · left; rwa [assumedInjectiveKg_shiftTerm] at h1
        · right; rwa [assumedInjectiveKg_shiftTerm] at h2
      · intro hp1
        have hp1N : shiftTerm L₀ Δ y₁.1 ∈ (plaintextTerms vis0 ++ newPts0).map (shiftTerm L₀ Δ) :=
          List.mem_map_of_mem hp1
        obtain ⟨hnot2, hinj2, hnk2⟩ := hpt₁ hp1N
        refine ⟨fun hp2 => hnot2 (List.mem_map_of_mem hp2), ?_, fun hk2 => hnk2 (shiftTerm_attackerKnows hr hk2)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj2
      · intro hp2
        have hp2N : shiftTerm L₀ Δ y₂.1 ∈ (plaintextTerms vis0 ++ newPts0).map (shiftTerm L₀ Δ) :=
          List.mem_map_of_mem hp2
        obtain ⟨hnot1, hinj1, hnk1⟩ := hpt₂ hp2N
        refine ⟨fun hp1 => hnot1 (List.mem_map_of_mem hp1), ?_, fun hk1 => hnk1 (shiftTerm_attackerKnows hr hk1)⟩
        rwa [assumedInjectiveKg_shiftTerm] at hinj1
    · -- M1 vs ExtraLeaf
      exact hExNeAll (ts₂, sz₂, bs₂) he₂ y₁ (List.mem_append_right _ hy₁) hbytes.symm
    · -- M1 vs non-injective PQXDHState / TRState anchor concat/lit
      have hinj₁ : assumedInjective y₁.1 = true := by
        rcases hinj with h1 | h2
        · rwa [assumedInjectiveKg_shiftTerm] at h1
        · rw [assumedInjectiveKg_eq_legacy, hinj₂] at h2; cases h2
      obtain ⟨hno_suf, hno_anc, hne1, hne_name⟩ := hNewInjEx y₁ hy₁ hinj₁
      rcases hbad₂ with ⟨e, he, hsuf, _⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · exact hno_suf e he (hbytes ▸ hsuf)
      · exact hno_anc ls hls (hbytes ▸ hsuf)
      · exact hne1 (by rw [hbytes]; exact hlen1)
      · exact hne_name x₂.2.2 hname hbytes
  · rcases hx₂_cls with ⟨y₂, hy₂, rfl⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, hbad₂⟩
    · -- ExtraLeaf vs M1
      exact hExNeAll (ts₁, sz₁, bs₁) he₁ y₂ hy₂ hbytes
    · -- ExtraLeaf vs ExtraLeaf
      obtain ⟨rfl, rfl, _⟩ := hExPair (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · -- ExtraLeaf vs non-injective PQXDHState / TRState anchor concat/lit
      rcases hbad₂ with ⟨e, he, hsuf, hlt⟩ | ⟨ls, hls, hsuf⟩ | (hlen1 | hname)
      · rw [← hbytes] at hsuf hlt
        obtain ⟨_, _, heq_bs⟩ := hExPair (ts₁, sz₁, bs₁) he₁ e he hsuf
        rw [heq_bs] at hlt; omega
      · exact hExAnc (ts₁, sz₁, bs₁) he₁ ls hls (hbytes ▸ hsuf)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).1 (by rw [hbytes]; exact hlen1)
      · exact (hExLit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes

/-- **Turnkey `RealDag` / `SafeMemo` `ExtraLeavesDisjoint` Builder:**
Discharges `ExtraLeavesDisjoint` directly from a single kernel-reducible
`shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs extraLeaves = true` check
(`by decide +kernel` / `rfl_kernel`). -/
theorem extraLeavesDisjoint_of_bytesBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 : List DY.Bytes}
    {allBytes injBytes anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (hNewCov : ∀ y ∈ newTerms0.flatMap (fun t => (gamma' interp' S0 g0 t).memo),
      y.2.2 ∈ allBytes ∧ (assumedInjective y.1 = true → y.2.2 ∈ injBytes))
    (hSendCov : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ∀ y ∈ (gamma' interp' S0 g0 t).memo, y.2.2 ∈ allBytes)
    (hStsCov : ∀ ls ∈ storedStates r0 tr0,
      (∀ p ∈ trStateProxyRoots ls, ∀ y ∈ (gamma' interp' S0 g0 p).memo, y.2.2 ∈ allBytes) ∧
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hSecCov : ∀ t ∈ storedSecrets tr0, ∀ y ∈ (gamma' interp' S0 g0 t).memo,
      y.2.2 ∈ allBytes ∨ ∃ sfx ∈ anchorSfxs, List.IsSuffix sfx y.2.2)
    (hPtsCov : ∀ t ∈ plaintextTerms vis0, ∀ y ∈ (gamma' interp' S0 g0 t).memo, y.2.2 ∈ allBytes)
    (hb : shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  unfold shiftExtraLeavesBytesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hb
  have h_ex_ne_b : ∀ e ∈ extraLeaves, ∀ b ∈ allBytes, e.2.2 ≠ b := fun e he b hb' =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) b hb')
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx e.2.2 := by
    intro e he sfx hsfx hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · exact h_ex_ne_b e he _ (hSendCov t hsend y hmy)
      · rcases serialize_localTR_memo interp' S0 g0 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact h_ex_ne_b e he _ ((hStsCov ls hls).1 p hp y hmp)
        · intro heq; rw [← heq] at hsfx
          exact h_ex_no_anc e he _ (hStsCov ls hls).2 hsfx
      · rcases hSecCov t hsec y hmy with hall | ⟨sfx, hsfx, hsub⟩
        · exact h_ex_ne_b e he _ hall
        · intro heq; rw [← heq] at hsub
          exact h_ex_no_anc e he sfx hsfx hsub
      · exact h_ex_ne_b e he _ (hPtsCov t hpt y hmy)
    · exact h_ex_ne_b e he _ (hNewCov y hy_new).1
  · intro e he ls hls
    exact h_ex_no_anc e he _ (hStsCov ls hls).2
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
    have hb_in : y.2.2 ∈ injBytes := (hNewCov y hy).2 hinj
    have h1 := List.all_eq_true.mp hInjEx y.2.2 hb_in
    simp only [Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 _ (hStsCov ls hls).2
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
      exact h2 hdrop

/-- **Turnkey `CandEntry` `ExtraLeavesDisjoint` Builder:**
Discharges `ExtraLeavesDisjoint` directly from `ListCovers` + `shiftExtraLeavesDisjointBool = true`
(`by decide +kernel` / `rfl_kernel`). -/
theorem extraLeavesDisjoint_of_candHsBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 newPts0 : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {allCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hNew : ListCovers (plaintextTerms vis0 ++ newPts0) shapeFn allCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 g0 t).memo))
    (hProxy : ListCovers (plaintextTerms vis0 ++ newPts0) shapeFn allCs
      ((((vis0.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r0 tr0).flatMap trStateProxyRoots ++
        storedSecrets tr0 ++
        plaintextTerms vis0).flatMap fun t => (gamma' interp' S0 g0 t).memo))
    (hAnchors : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  have hb_bytes : shiftExtraLeavesBytesDisjointBool (allCs.map (·.bytes))
      ((allCs.filter (·.ai)).map (·.bytes)) anchorSfxs extraLeaves = true := by
    unfold shiftExtraLeavesDisjointBool at hb
    unfold shiftExtraLeavesBytesDisjointBool
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_filter] at hb ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    refine ⟨⟨⟨⟨fun e he _ ⟨c, hc, hcb⟩ => hcb ▸ h1 e he c hc, h2⟩, h3⟩, h4⟩,
      fun _ ⟨c, ⟨hc, hai⟩, hcb⟩ => ?_⟩
    subst hcb
    have hc5 := h5 c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc5
    exact hc5
  refine extraLeavesDisjoint_of_bytesBool ?_ ?_ ?_ ?_ ?_ hb_bytes
  · intro y hy
    obtain ⟨c, hc, hcov⟩ := hNew y hy
    refine ⟨List.mem_map.mpr ⟨c, hc, hcov.1⟩, fun hinj =>
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hcov.2.1 hinj⟩, hcov.1⟩⟩
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro ls hls
    refine ⟨fun p hp y hy => ?_, hAnchors ls hls⟩
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨p, by
      simp only [List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact Or.inl (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
  · intro t ht y hy
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩

/-- One-shot `RealDag`/`SafeMemo` `MemoCollisionOnKeygen` refutation combining
`not_memoCollisionOnKeygen_of_shift` with `extraLeavesDisjoint_of_bytesBool`. -/
theorem not_memoCollisionOnKeygen_of_shift_bytes
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 : List DY.Bytes} {allBytes injBytes anchorSfxs : List HwBytes}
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
    (hOkNew : ∀ t ∈ newTerms0, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hNewCov : ∀ y ∈ newTerms0.flatMap
      (fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t).memo),
      y.2.2 ∈ allBytes ∧ (assumedInjective y.1 = true → y.2.2 ∈ injBytes))
    (hSendCov : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t).memo, y.2.2 ∈ allBytes)
    (hStsCov : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      (∀ p ∈ trStateProxyRoots ls,
        ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 p).memo, y.2.2 ∈ allBytes) ∧
      (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
       gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hSecCov : ∀ t ∈ storedSecrets tr0,
      ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t).memo,
      y.2.2 ∈ allBytes ∨ ∃ sfx ∈ anchorSfxs, List.IsSuffix sfx y.2.2)
    (hPtsCov : ∀ t ∈ plaintextTerms vis0,
      ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t).memo, y.2.2 ∈ allBytes)
    (hb : shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs
      (shiftExtraLeavesKg ks w.withOpk) = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) :=
  not_memoCollisionOnKeygen_of_shift hc hcompat hgs0 hpref0 hprefN hr hNoPost hOkNew hOkSends
    hOkSts hOkPts hNoMemo0
    (extraLeavesDisjoint_of_bytesBool hNewCov hSendCov hStsCov hSecCov hPtsCov hb)

/-- One-shot `CandEntry` `MemoCollisionOnKeygen` refutation combining
`not_memoCollisionOnKeygen_of_shift` with `extraLeavesDisjoint_of_candHsBool`. -/
theorem not_memoCollisionOnKeygen_of_shift_candHsBool
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {allCs : List CandEntry} {anchorSfxs : List HwBytes}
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
    (hOkNew : ∀ t ∈ newTerms0, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0,
      ShiftMemoTermOk (baseLen w.withOpk) (extraDelta w.withOpk) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hNew : ListCovers (plaintextTerms vis0 ++ newPts0) shapeFn allCs
      (newTerms0.flatMap fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t).memo))
    (hProxy : ListCovers (plaintextTerms vis0 ++ newPts0) shapeFn allCs
      ((((vis0.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates
          (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0).flatMap
          trStateProxyRoots ++
        storedSecrets tr0 ++
        plaintextTerms vis0).flatMap
        fun t => (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 t).memo))
    (hAnchors : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
       gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesDisjointBool allCs anchorSfxs (shiftExtraLeavesKg ks w.withOpk) = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) :=
  not_memoCollisionOnKeygen_of_shift hc hcompat hgs0 hpref0 hprefN hr hNoPost hOkNew hOkSends
    hOkSts hOkPts hNoMemo0 (extraLeavesDisjoint_of_candHsBool hNew hProxy hAnchors hb)

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
