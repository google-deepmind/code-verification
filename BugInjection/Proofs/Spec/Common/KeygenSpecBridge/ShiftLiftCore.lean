/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Core `+Δ` Term Shift, Structural Invariants, and `gamma'` Lift for `KeygenSpecBridge.ShiftLift`

Provides the pure injective timestamp shift `shiftIdx L₀ Δ` / `shiftTerm L₀ Δ` (and its left
inverse `unshiftIdx L₀ Δ` / `unshiftTerm L₀ Δ`) lifting legacy `setupTrace r0` (`L₀ = 22` or `26`)
terms onto `setupTraceN ks` (`L₀ + Δ = 34` or `44`) while keeping `DY.DiffieHellman.dh` canonical:

1. `mapRandIdx` / `shiftTerm` / `unshiftTerm` with exact 23-constructor unfolding equations,
   length/constructor/view preservation, left-inverse `unshiftTerm_shiftTerm`, and injectivity
   `shiftTerm_inj_of_dhNormalized`;
2. Structural predicates `DhNormalized`, `Transparent`, `NoOpaqueInDh`, `ShiftSafe`,
   `NoRand11_17`, and `dhSkSubterms`;
3. 12-theory commutation (`dh`, `agree`, `pqxdhIkm`, `pqxdhKdf`, `hmac`, `hkdfBlock*`, `kdfRk`,
   `kdfCk`, `createChain`, `trMsgKeys`, `computeMac`, `trHonestWireMsg`, `symDec`, `kemDecap`,
   `verify`, `spqrSend`, `spqrRecv`, `chainKeyAt`, `split`, `parseTrSignalMsg`, `assumedInjective`,
   `spqrHeaded`, `serialize` for `LocalState TRState` and `LocalState PQXDHState`);
4. `shiftGhost` and exact `gamma'` lift (`gamma_shiftTerm`, `gamma'_shape_shiftTerm`,
   `gamma'_memo_shiftTerm`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH
  (HandshakeKeys PQXDHState agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState MessageKeys RecvChain SessionInfo TRSignalMsg TRState chainKeyAt computeMac createChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte parseTrSignalMsg trHonestWireMsg
   trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics clamp gamma gamma' litOf node opaqueNode pubBytes
   randTerm spqrHeaded)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup assumedInjectiveKg keygenLrKyberNonce keygenLrKyberSeed keygenSpkNonce realKemDecap
   realKemPk realOpaqueSem realXeddsaSignSym spqrHeadedKg)
open Symbolic.BugInjection (fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem bridgeSem_spqr_eq_realOpaqueSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind rec_eq_concretizeAll)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq)

/-! ## 1. Pure Timestamp Index Shift (`shiftIdx`, `unshiftIdx`) -/

/-- Shifts post-setup trace indices (`≥ L₀`) up by `Δ`, leaving setup indices (`< L₀`) fixed. -/
@[expose] def shiftIdx (L₀ Δ i : Nat) : Nat :=
  if i < L₀ then i else i + Δ

/-- Left inverse of `shiftIdx L₀ Δ` (maps `< L₀` identically and `≥ L₀` down by `Δ`). -/
@[expose] def unshiftIdx (L₀ Δ i : Nat) : Nat :=
  if i < L₀ then i else i - Δ

theorem shiftIdx_of_lt {L₀ Δ i : Nat} (h : i < L₀) : shiftIdx L₀ Δ i = i := by
  simp [shiftIdx, h]

theorem shiftIdx_of_ge {L₀ Δ i : Nat} (h : L₀ ≤ i) : shiftIdx L₀ Δ i = i + Δ := by
  have hnot : ¬ (i < L₀) := by omega
  simp [shiftIdx, hnot]

theorem unshiftIdx_shiftIdx (L₀ Δ i : Nat) : unshiftIdx L₀ Δ (shiftIdx L₀ Δ i) = i := by
  unfold shiftIdx unshiftIdx
  split <;> rename_i h
  · simp
  · have hnot : ¬ (i + Δ < L₀) := by omega
    simp [hnot]

theorem shiftIdx_inj {L₀ Δ i j : Nat} (h : shiftIdx L₀ Δ i = shiftIdx L₀ Δ j) : i = j := by
  have h' := congrArg (unshiftIdx L₀ Δ) h
  simpa [unshiftIdx_shiftIdx] using h'

theorem shiftIdx_lt_iff {L₀ Δ i : Nat} : shiftIdx L₀ Δ i < L₀ ↔ i < L₀ := by
  unfold shiftIdx; split <;> omega

theorem shiftIdx_lt_add {L₀ Δ i n : Nat} (h : i < n) (hn : L₀ ≤ n) :
    shiftIdx L₀ Δ i < n + Δ := by
  unfold shiftIdx; split <;> omega

/-! ## 2. Generic Random-Timestamp Homomorphism (`mapRandIdx`, `shiftTerm`, `unshiftTerm`) -/

private def mrRand (f : Nat → Nat) : DY.Bytes.PartialFunction DY.Random.Random DY.Bytes :=
  fun x _ => randTerm (f x.timestamp) x.size
private def mrLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF DY.Bytes :=
  fun x _ => x.pack
private def mrConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF DY.Bytes :=
  fun x rec => DY.Concat.concat (rec x.lhs) (rec x.rhs)
private def mrDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF DY.Bytes :=
  fun x rec => DY.DiffieHellman.dhPk (rec x.sk)
private def mrDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF DY.Bytes :=
  fun x rec => DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
private def mrKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF DY.Bytes :=
  fun x rec => DY.KdfExtract.kdfExtract (rec x.salt) (rec x.ikm)
private def mrSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF DY.Bytes :=
  fun x rec => DY.SymEnc.symEnc (rec x.key) (rec x.iv) (rec x.msg)
private def mrTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF DY.Bytes :=
  fun x rec => DY.Trunc.trunc8 (rec x.input)
private def mrVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF DY.Bytes :=
  fun x rec => ({ x with key := rec x.key } : DY.X25519.Variant.SubF DY.Bytes).pack
private def mrKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF DY.Bytes :=
  fun x rec => DY.PQKem.kemPk (rec x.sk)
private def mrKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF DY.Bytes :=
  fun x rec => ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.Encap.SubF DY.Bytes).pack
private def mrKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF DY.Bytes :=
  fun x rec =>
    ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
private def mrKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF DY.Bytes :=
  fun x rec => ({ sk := rec x.sk, cipher := rec x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack
private def mrVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF DY.Bytes :=
  fun x rec => DY.Signature.vk (rec x.sk)
private def mrSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF DY.Bytes :=
  fun x rec => DY.Signature.sign (rec x.sk) (rec x.nonce) (rec x.msg)
private def mrSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF DY.Bytes :=
  fun x rec => ({ authKey := rec x.authKey, params := rec x.params } : DY.Spqr.InitState.SubF DY.Bytes).pack
private def mrSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendState.SubF DY.Bytes).pack
private def mrSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack
private def mrSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack
private def mrSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack
private def mrSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF DY.Bytes :=
  fun x rec => ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
private def mrSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF DY.Bytes :=
  fun x rec =>
    ({ authKey := rec x.authKey, params := rec x.params, idx := rec x.idx } :
      DY.Spqr.ChainKey.SubF DY.Bytes).pack
private def mrTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF DY.Bytes :=
  fun x rec =>
    ({ x with senderRatchetKey := rec x.senderRatchetKey,
              ciphertext := rec x.ciphertext,
              pqRatchet := rec x.pqRatchet } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack

private abbrev mrLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) DY.Bytes
  | 0 => mrLit
private abbrev mrConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) DY.Bytes
  | 0 => mrConcat
private abbrev mrDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) DY.Bytes
  | 0 => mrDhPk
  | 1 => mrDh
private abbrev mrKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) DY.Bytes
  | 0 => mrKdf
private abbrev mrSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) DY.Bytes
  | 0 => mrSym
private abbrev mrTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) DY.Bytes
  | 0 => mrTrunc
private abbrev mrVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) DY.Bytes
  | 0 => mrVar
private abbrev mrKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) DY.Bytes
  | 0 => mrKemPk
  | 1 => mrKemEncap
  | 2 => mrKemSS
  | 3 => mrKemRej
private abbrev mrSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) DY.Bytes
  | 0 => mrVk
  | 1 => mrSign
private abbrev mrSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) DY.Bytes
  | 0 => mrSpqrInit
  | 1 => mrSpqrSendSt
  | 2 => mrSpqrSendKey
  | 3 => mrSpqrSendMsg
  | 4 => mrSpqrRecvSt
  | 5 => mrSpqrRecvKey
  | 6 => mrSpqrChainKey
private abbrev mrTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) DY.Bytes
  | 0 => mrTrWire

private abbrev mrAllFuns (f : Nat → Nat) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) DY.Bytes
  | 0 => mrRand f
  | 1 => DY.Bytes.PartialFunction.combine mrLitFuns
  | 2 => DY.Bytes.PartialFunction.combine mrConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine mrDhFuns
  | 4 => DY.Bytes.PartialFunction.combine mrKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine mrSymFuns
  | 6 => DY.Bytes.PartialFunction.combine mrTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine mrVarFuns
  | 8 => DY.Bytes.PartialFunction.combine mrKemFuns
  | 9 => DY.Bytes.PartialFunction.combine mrSigFuns
  | 10 => DY.Bytes.PartialFunction.combine mrSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine mrTrWireFuns

private abbrev mapRandIdxFn (f : Nat → Nat) : DY.Bytes.Function DY.Bytes :=
  DY.Bytes.PartialFunction.combine (mrAllFuns f)

/-- Applies `f` to every `Random` timestamp inside `t`, re-canonicalizing `Dh.SubF` via
`DY.DiffieHellman.dh` and preserving all other constructors homomorphically. -/
def mapRandIdx (f : Nat → Nat) (t : DY.Bytes) : DY.Bytes :=
  t.rec (mapRandIdxFn f)

/-- Pure `+Δ` term shift preserving setup timestamps `< L₀` and shifting `≥ L₀` by `+Δ`. -/
@[expose] def shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) : DY.Bytes :=
  mapRandIdx (shiftIdx L₀ Δ) t

/-- Left inverse of `shiftTerm L₀ Δ` on `DhNormalized` terms. -/
@[expose] def unshiftTerm (L₀ Δ : Nat) (t : DY.Bytes) : DY.Bytes :=
  mapRandIdx (unshiftIdx L₀ Δ) t

section MapRandIdxUnfold
unseal DY.Bytes

private theorem rec_eq_mapRandIdx (f : Nat → Nat)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F DY.Bytes) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (mapRandIdxFn f) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [mapRandIdxFn, mrAllFuns, mrLitFuns, mrConcatFuns, mrDhFuns,
        mrKdfFuns, mrSymFuns, mrTruncFuns, mrVarFuns, mrKemFuns, mrSigFuns, mrSpqrFuns,
        mrTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    mapRandIdx f (DY.BytesView.pack x) = pf x (fun y _ => mapRandIdx f y) :=
  @DY.Bytes.rec_eq _ F _ _ DY.Bytes pf (mapRandIdxFn f) hsub x

theorem mapRandIdx_rand (f : Nat → Nat) (x : DY.Random.Random DY.Bytes) :
    mapRandIdx f x.pack = randTerm (f x.timestamp) x.size :=
  rec_eq_mapRandIdx f (mrRand f) x

theorem mapRandIdx_randTerm (f : Nat → Nat) (ts sz : Nat) :
    mapRandIdx f (randTerm ts sz) = randTerm (f ts) sz :=
  mapRandIdx_rand f ⟨ts, sz⟩

theorem mapRandIdx_lit (f : Nat → Nat) (x : DY.Literal.Literal.SubF DY.Bytes) :
    mapRandIdx f x.pack = x.pack :=
  rec_eq_mapRandIdx f mrLit x

theorem mapRandIdx_literalToBytes (f : Nat → Nat) (b : ByteArray) :
    mapRandIdx f (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  mapRandIdx_lit f { lit := b }

theorem mapRandIdx_litOf (f : Nat → Nat) (v : HwBytes) :
    mapRandIdx f (litOf v) = litOf v :=
  mapRandIdx_lit f _

theorem mapRandIdx_concat (f : Nat → Nat) (l r : DY.Bytes) :
    mapRandIdx f (DY.Concat.concat l r) = DY.Concat.concat (mapRandIdx f l) (mapRandIdx f r) :=
  rec_eq_mapRandIdx f mrConcat { lhs := l, rhs := r }

theorem mapRandIdx_dhPk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.DiffieHellman.dhPk s) = DY.DiffieHellman.dhPk (mapRandIdx f s) :=
  rec_eq_mapRandIdx f mrDhPk { sk := s }

theorem mapRandIdx_dh_pack (f : Nat → Nat) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    mapRandIdx f x.pack = DY.DiffieHellman.dh (mapRandIdx f x.pk) (mapRandIdx f x.sk) :=
  rec_eq_mapRandIdx f mrDh x

theorem mapRandIdx_kdf (f : Nat → Nat) (s i : DY.Bytes) :
    mapRandIdx f (DY.KdfExtract.kdfExtract s i) =
      DY.KdfExtract.kdfExtract (mapRandIdx f s) (mapRandIdx f i) :=
  rec_eq_mapRandIdx f mrKdf { salt := s, ikm := i }

theorem mapRandIdx_sym (f : Nat → Nat) (k i m : DY.Bytes) :
    mapRandIdx f (DY.SymEnc.symEnc k i m) =
      DY.SymEnc.symEnc (mapRandIdx f k) (mapRandIdx f i) (mapRandIdx f m) :=
  rec_eq_mapRandIdx f mrSym { key := k, iv := i, msg := m }

theorem mapRandIdx_trunc (f : Nat → Nat) (a : DY.Bytes) :
    mapRandIdx f (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 (mapRandIdx f a) :=
  rec_eq_mapRandIdx f mrTrunc { input := a }

theorem mapRandIdx_var (f : Nat → Nat) (x : DY.X25519.Variant.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ x with key := mapRandIdx f x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrVar x

theorem mapRandIdx_kemPk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.PQKem.kemPk s) = DY.PQKem.kemPk (mapRandIdx f s) :=
  rec_eq_mapRandIdx f mrKemPk { sk := s }

theorem mapRandIdx_kemEncap (f : Nat → Nat) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ pk := mapRandIdx f x.pk, entropy := mapRandIdx f x.entropy } :
        DY.PQKem.Encap.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrKemEncap x

theorem mapRandIdx_kemSS (f : Nat → Nat) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ pk := mapRandIdx f x.pk, entropy := mapRandIdx f x.entropy } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrKemSS x

theorem mapRandIdx_kemRej (f : Nat → Nat) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ sk := mapRandIdx f x.sk, cipher := mapRandIdx f x.cipher } :
        DY.PQKem.RejKey.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrKemRej x

theorem mapRandIdx_vk (f : Nat → Nat) (s : DY.Bytes) :
    mapRandIdx f (DY.Signature.vk s) = DY.Signature.vk (mapRandIdx f s) :=
  rec_eq_mapRandIdx f mrVk { sk := s }

theorem mapRandIdx_sign (f : Nat → Nat) (x : DY.Signature.Sign.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      DY.Signature.sign (mapRandIdx f x.sk) (mapRandIdx f x.nonce) (mapRandIdx f x.msg) :=
  rec_eq_mapRandIdx f mrSign x

theorem mapRandIdx_spqrInit (f : Nat → Nat) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ authKey := mapRandIdx f x.authKey, params := mapRandIdx f x.params } :
        DY.Spqr.InitState.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrInit x

theorem mapRandIdx_spqrSendSt (f : Nat → Nat) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ st := mapRandIdx f x.st, coins := mapRandIdx f x.coins } :
        DY.Spqr.SendState.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrSendSt x

theorem mapRandIdx_spqrSendKey (f : Nat → Nat) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ st := mapRandIdx f x.st, coins := mapRandIdx f x.coins } :
        DY.Spqr.SendKey.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrSendKey x

theorem mapRandIdx_spqrSendMsg (f : Nat → Nat) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ st := mapRandIdx f x.st, coins := mapRandIdx f x.coins } :
        DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrSendMsg x

theorem mapRandIdx_spqrRecvSt (f : Nat → Nat) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ st := mapRandIdx f x.st, msg := mapRandIdx f x.msg } :
        DY.Spqr.RecvState.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrRecvSt x

theorem mapRandIdx_spqrRecvKey (f : Nat → Nat) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ st := mapRandIdx f x.st, msg := mapRandIdx f x.msg } :
        DY.Spqr.RecvKey.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrRecvKey x

theorem mapRandIdx_spqrChainKey (f : Nat → Nat) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ authKey := mapRandIdx f x.authKey, params := mapRandIdx f x.params,
         idx := mapRandIdx f x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrSpqrChainKey x

theorem mapRandIdx_trWire (f : Nat → Nat) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    mapRandIdx f x.pack =
      ({ x with senderRatchetKey := mapRandIdx f x.senderRatchetKey,
                ciphertext := mapRandIdx f x.ciphertext,
                pqRatchet := mapRandIdx f x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
  rec_eq_mapRandIdx f mrTrWire x

end MapRandIdxUnfold

theorem mapRandIdx_dh (f : Nat → Nat) (a b : DY.Bytes) :
    mapRandIdx f (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (mapRandIdx f a) (mapRandIdx f b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [mapRandIdx_dh_pack]
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    split
    · rw [mapRandIdx_dh_pack]
      change DY.DiffieHellman.dh (mapRandIdx f (DY.DiffieHellman.dhPk s.sk)) _ = _
      rw [← ha_eq]
    · rw [mapRandIdx_dh_pack]
      change DY.DiffieHellman.dh (mapRandIdx f (DY.DiffieHellman.dhPk b)) (mapRandIdx f s.sk) = _
      rw [mapRandIdx_dhPk, DY.DiffieHellman.dh_commutes, ← mapRandIdx_dhPk, ← ha_eq]

theorem shiftTerm_dh (L₀ Δ : Nat) (a b : DY.Bytes) :
    shiftTerm L₀ Δ (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (shiftTerm L₀ Δ a) (shiftTerm L₀ Δ b) :=
  mapRandIdx_dh (shiftIdx L₀ Δ) a b

theorem unshiftTerm_dh (L₀ Δ : Nat) (a b : DY.Bytes) :
    unshiftTerm L₀ Δ (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (unshiftTerm L₀ Δ a) (unshiftTerm L₀ Δ b) :=
  mapRandIdx_dh (unshiftIdx L₀ Δ) a b

section BasicLengths
unseal DY.Bytes

theorem length_randTerm (ts sz : Nat) : (randTerm ts sz).length = sz := by
  unfold randTerm
  rw [DY.Bytes.length.eq]
  exact DY.Random.Random.length_eq_1 ts sz _

theorem length_kdfExtract (salt ikm : DY.Bytes) :
    (DY.KdfExtract.kdfExtract salt ikm).length = 32 := by
  change (({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).length = 32
  rw [DY.Bytes.length.eq]
  exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt, ikm } _

theorem length_trunc8 (a : DY.Bytes) :
    (DY.Trunc.trunc8 a).length = Nat.min a.length DY.Trunc.trunc8Length := by
  change (({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).length = _
  rw [DY.Bytes.length.eq]
  rfl

end BasicLengths

theorem length_computeMac (macKey senderIk receiverIk wire : DY.Bytes) :
    (computeMac macKey senderIk receiverIk wire).length = 8 := by
  unfold computeMac hmac
  rw [length_trunc8, length_kdfExtract]
  rfl

/-! ## 3. Exact Constructor Index and `view?` Preservation for `mapRandIdx` -/

private def ciRand : DY.Bytes.PartialFunction DY.Random.Random Nat := fun _ _ => 0
private def ciLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Nat := fun _ _ => 1
private def ciConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Nat := fun _ _ => 2
private def ciDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Nat := fun _ _ => 3
private def ciDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Nat := fun _ _ => 4
private def ciKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Nat := fun _ _ => 5
private def ciSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Nat := fun _ _ => 6
private def ciTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Nat := fun _ _ => 7
private def ciVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Nat := fun _ _ => 8
private def ciKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Nat := fun _ _ => 9
private def ciKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Nat := fun _ _ => 10
private def ciKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Nat := fun _ _ => 11
private def ciKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Nat := fun _ _ => 12
private def ciVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Nat := fun _ _ => 13
private def ciSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Nat := fun _ _ => 14
private def ciSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Nat := fun _ _ => 15
private def ciSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Nat := fun _ _ => 16
private def ciSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Nat := fun _ _ => 17
private def ciSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Nat := fun _ _ => 18
private def ciSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Nat := fun _ _ => 19
private def ciSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Nat := fun _ _ => 20
private def ciSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Nat := fun _ _ => 21
private def ciTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Nat := fun _ _ => 22

private abbrev ciLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Nat
  | 0 => ciLit
private abbrev ciConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Nat
  | 0 => ciConcat
private abbrev ciDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Nat
  | 0 => ciDhPk | 1 => ciDh
private abbrev ciKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Nat
  | 0 => ciKdf
private abbrev ciSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Nat
  | 0 => ciSym
private abbrev ciTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Nat
  | 0 => ciTrunc
private abbrev ciVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Nat
  | 0 => ciVar
private abbrev ciKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Nat
  | 0 => ciKemPk | 1 => ciKemEncap | 2 => ciKemSS | 3 => ciKemRej
private abbrev ciSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Nat
  | 0 => ciVk | 1 => ciSign
private abbrev ciSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Nat
  | 0 => ciSpqrInit | 1 => ciSpqrSendSt | 2 => ciSpqrSendKey | 3 => ciSpqrSendMsg
  | 4 => ciSpqrRecvSt | 5 => ciSpqrRecvKey | 6 => ciSpqrChainKey
private abbrev ciTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Nat
  | 0 => ciTrWire

private abbrev ciAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Nat
  | 0 => ciRand
  | 1 => DY.Bytes.PartialFunction.combine ciLitFuns
  | 2 => DY.Bytes.PartialFunction.combine ciConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine ciDhFuns
  | 4 => DY.Bytes.PartialFunction.combine ciKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ciSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ciTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ciVarFuns
  | 8 => DY.Bytes.PartialFunction.combine ciKemFuns
  | 9 => DY.Bytes.PartialFunction.combine ciSigFuns
  | 10 => DY.Bytes.PartialFunction.combine ciSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ciTrWireFuns

private abbrev ctorFn : DY.Bytes.Function Nat := DY.Bytes.PartialFunction.combine ciAllFuns

private def ctorIdx (t : DY.Bytes) : Nat := t.rec ctorFn

section CtorIdxUnfold
unseal DY.Bytes

private theorem rec_eq_ctorFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Nat) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf ctorFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [ctorFn, ciAllFuns, ciLitFuns, ciConcatFuns, ciDhFuns, ciKdfFuns,
        ciSymFuns, ciTruncFuns, ciVarFuns, ciKemFuns, ciSigFuns, ciSpqrFuns, ciTrWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    ctorIdx (DY.BytesView.pack x) = pf x (fun y _ => ctorIdx y) :=
  @DY.Bytes.rec_eq _ F _ _ Nat pf ctorFn hsub x

private theorem ctorIdx_rand (x : DY.Random.Random DY.Bytes) : ctorIdx x.pack = 0 := rec_eq_ctorFn ciRand x
private theorem ctorIdx_lit (x : DY.Literal.Literal.SubF DY.Bytes) : ctorIdx x.pack = 1 := rec_eq_ctorFn ciLit x
private theorem ctorIdx_concat (x : DY.Concat.Concat.SubF DY.Bytes) : ctorIdx x.pack = 2 := rec_eq_ctorFn ciConcat x
private theorem ctorIdx_dhPk (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) : ctorIdx x.pack = 3 := rec_eq_ctorFn ciDhPk x
private theorem ctorIdx_dh (x : DY.DiffieHellman.Dh.SubF DY.Bytes) : ctorIdx x.pack = 4 := rec_eq_ctorFn ciDh x
private theorem ctorIdx_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) : ctorIdx x.pack = 5 := rec_eq_ctorFn ciKdf x
private theorem ctorIdx_sym (x : DY.SymEnc.Enc.SubF DY.Bytes) : ctorIdx x.pack = 6 := rec_eq_ctorFn ciSym x
private theorem ctorIdx_trunc (x : DY.Trunc.Trunc8.SubF DY.Bytes) : ctorIdx x.pack = 7 := rec_eq_ctorFn ciTrunc x
private theorem ctorIdx_var (x : DY.X25519.Variant.SubF DY.Bytes) : ctorIdx x.pack = 8 := rec_eq_ctorFn ciVar x
private theorem ctorIdx_kemPk (x : DY.PQKem.Pk.SubF DY.Bytes) : ctorIdx x.pack = 9 := rec_eq_ctorFn ciKemPk x
private theorem ctorIdx_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) : ctorIdx x.pack = 10 := rec_eq_ctorFn ciKemEncap x
private theorem ctorIdx_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) : ctorIdx x.pack = 11 := rec_eq_ctorFn ciKemSS x
private theorem ctorIdx_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) : ctorIdx x.pack = 12 := rec_eq_ctorFn ciKemRej x
private theorem ctorIdx_vk (x : DY.Signature.Vk.SubF DY.Bytes) : ctorIdx x.pack = 13 := rec_eq_ctorFn ciVk x
private theorem ctorIdx_sign (x : DY.Signature.Sign.SubF DY.Bytes) : ctorIdx x.pack = 14 := rec_eq_ctorFn ciSign x
private theorem ctorIdx_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) : ctorIdx x.pack = 15 := rec_eq_ctorFn ciSpqrInit x
private theorem ctorIdx_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) : ctorIdx x.pack = 16 := rec_eq_ctorFn ciSpqrSendSt x
private theorem ctorIdx_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) : ctorIdx x.pack = 17 := rec_eq_ctorFn ciSpqrSendKey x
private theorem ctorIdx_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) : ctorIdx x.pack = 18 := rec_eq_ctorFn ciSpqrSendMsg x
private theorem ctorIdx_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) : ctorIdx x.pack = 19 := rec_eq_ctorFn ciSpqrRecvSt x
private theorem ctorIdx_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) : ctorIdx x.pack = 20 := rec_eq_ctorFn ciSpqrRecvKey x
private theorem ctorIdx_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) : ctorIdx x.pack = 21 := rec_eq_ctorFn ciSpqrChainKey x
private theorem ctorIdx_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) : ctorIdx x.pack = 22 := rec_eq_ctorFn ciTrWire x

end CtorIdxUnfold

private theorem ctorIdx_dh_fun (p s : DY.Bytes) : ctorIdx (DY.DiffieHellman.dh p s) = 4 := by
  simp only [DY.DiffieHellman.dh]
  cases p.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact ctorIdx_dh _
  | some _ => dsimp only; split <;> exact ctorIdx_dh _

private theorem mapRandIdx_ctorIdx (f : Nat → Nat) (t : DY.Bytes) :
    ctorIdx (mapRandIdx f t) = ctorIdx t := by
  refine composedBytes_ind (P := fun u => ctorIdx (mapRandIdx f u) = ctorIdx u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [mapRandIdx_rand]; unfold randTerm; rw [ctorIdx_rand, ctorIdx_rand]
  · intro x; rw [mapRandIdx_lit]
  · intro x _ _; change ctorIdx (mapRandIdx f (DY.Concat.concat x.lhs x.rhs)) = _
    rw [mapRandIdx_concat]; exact (ctorIdx_concat _).trans (ctorIdx_concat x).symm
  · intro x _; change ctorIdx (mapRandIdx f (DY.DiffieHellman.dhPk x.sk)) = _
    rw [mapRandIdx_dhPk]; exact (ctorIdx_dhPk _).trans (ctorIdx_dhPk x).symm
  · intro x _ _; rw [mapRandIdx_dh_pack, ctorIdx_dh_fun, ctorIdx_dh]
  · intro x _ _; change ctorIdx (mapRandIdx f (DY.KdfExtract.kdfExtract x.salt x.ikm)) = _
    rw [mapRandIdx_kdf]; exact (ctorIdx_kdf _).trans (ctorIdx_kdf x).symm
  · intro x _ _ _; change ctorIdx (mapRandIdx f (DY.SymEnc.symEnc x.key x.iv x.msg)) = _
    rw [mapRandIdx_sym]; exact (ctorIdx_sym _).trans (ctorIdx_sym x).symm
  · intro x _; change ctorIdx (mapRandIdx f (DY.Trunc.trunc8 x.input)) = _
    rw [mapRandIdx_trunc]; exact (ctorIdx_trunc _).trans (ctorIdx_trunc x).symm
  · intro x _; rw [mapRandIdx_var, ctorIdx_var, ctorIdx_var]
  · intro x _; change ctorIdx (mapRandIdx f (DY.PQKem.kemPk x.sk)) = _
    rw [mapRandIdx_kemPk]; exact (ctorIdx_kemPk _).trans (ctorIdx_kemPk x).symm
  · intro x _ _; rw [mapRandIdx_kemEncap, ctorIdx_kemEncap, ctorIdx_kemEncap]
  · intro x _ _; rw [mapRandIdx_kemSS, ctorIdx_kemSS, ctorIdx_kemSS]
  · intro x _ _; rw [mapRandIdx_kemRej, ctorIdx_kemRej, ctorIdx_kemRej]
  · intro x _; change ctorIdx (mapRandIdx f (DY.Signature.vk x.sk)) = _
    rw [mapRandIdx_vk]; exact (ctorIdx_vk _).trans (ctorIdx_vk x).symm
  · intro x _ _ _; rw [mapRandIdx_sign]
    exact (ctorIdx_sign _).trans (ctorIdx_sign x).symm
  · intro x _ _; rw [mapRandIdx_spqrInit, ctorIdx_spqrInit, ctorIdx_spqrInit]
  · intro x _ _; rw [mapRandIdx_spqrSendSt, ctorIdx_spqrSendSt, ctorIdx_spqrSendSt]
  · intro x _ _; rw [mapRandIdx_spqrSendKey, ctorIdx_spqrSendKey, ctorIdx_spqrSendKey]
  · intro x _ _; rw [mapRandIdx_spqrSendMsg, ctorIdx_spqrSendMsg, ctorIdx_spqrSendMsg]
  · intro x _ _; rw [mapRandIdx_spqrRecvSt, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvSt]
  · intro x _ _; rw [mapRandIdx_spqrRecvKey, ctorIdx_spqrRecvKey, ctorIdx_spqrRecvKey]
  · intro x _ _ _; rw [mapRandIdx_spqrChainKey, ctorIdx_spqrChainKey, ctorIdx_spqrChainKey]
  · intro x _ _ _; rw [mapRandIdx_trWire, ctorIdx_trWire, ctorIdx_trWire]

private theorem mapRandIdx_view?_eq_map
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hCtor : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (g : F DY.Bytes → F DY.Bytes) (f : Nat → Nat)
    (hPack : ∀ x : F DY.Bytes, mapRandIdx f (DY.BytesView.pack x) = DY.BytesView.pack (g x))
    (t : DY.Bytes) :
    (mapRandIdx f t).view? F = (t.view? F).map g := by
  cases hv : t.view? F with
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp
    rw [← hp, hPack, DY.BytesView.view_pack]
    rfl
  | none =>
    cases hv' : (mapRandIdx f t).view? F with
    | none => rfl
    | some y =>
      have hp := DY.Bytes.pack_view? F (mapRandIdx f t)
      rw [hv'] at hp
      have hc : ctorIdx t = k := by
        rw [← mapRandIdx_ctorIdx f t, ← hp, hCtor]
      have hs := hInv t hc
      rw [hv] at hs
      cases hs

private theorem ctorIdx_inv_aux (t : DY.Bytes) :
    (ctorIdx t = 0 → (t.view? DY.Random.Random).isSome = true) ∧
    (ctorIdx t = 1 → (t.view? DY.Literal.Literal.SubF).isSome = true) ∧
    (ctorIdx t = 2 → (t.view? DY.Concat.Concat.SubF).isSome = true) ∧
    (ctorIdx t = 3 → (t.view? DY.DiffieHellman.DhPk.SubF).isSome = true) ∧
    (ctorIdx t = 4 → (t.view? DY.DiffieHellman.Dh.SubF).isSome = true) ∧
    (ctorIdx t = 5 → (t.view? DY.KdfExtract.KdfExtract.SubF).isSome = true) ∧
    (ctorIdx t = 6 → (t.view? DY.SymEnc.Enc.SubF).isSome = true) ∧
    (ctorIdx t = 7 → (t.view? DY.Trunc.Trunc8.SubF).isSome = true) ∧
    (ctorIdx t = 8 → (t.view? DY.X25519.Variant.SubF).isSome = true) ∧
    (ctorIdx t = 9 → (t.view? DY.PQKem.Pk.SubF).isSome = true) ∧
    (ctorIdx t = 10 → (t.view? DY.PQKem.Encap.SubF).isSome = true) ∧
    (ctorIdx t = 11 → (t.view? DY.PQKem.SharedSecret.SubF).isSome = true) ∧
    (ctorIdx t = 14 → (t.view? DY.Signature.Sign.SubF).isSome = true) ∧
    (ctorIdx t = 15 → (t.view? DY.Spqr.InitState.SubF).isSome = true) ∧
    (ctorIdx t = 16 → (t.view? DY.Spqr.SendState.SubF).isSome = true) ∧
    (ctorIdx t = 17 → (t.view? DY.Spqr.SendKey.SubF).isSome = true) ∧
    (ctorIdx t = 18 → (t.view? DY.Spqr.SendMsg.SubF).isSome = true) ∧
    (ctorIdx t = 19 → (t.view? DY.Spqr.RecvState.SubF).isSome = true) ∧
    (ctorIdx t = 20 → (t.view? DY.Spqr.RecvKey.SubF).isSome = true) ∧
    (ctorIdx t = 21 → (t.view? DY.Spqr.ChainKey.SubF).isSome = true) ∧
    (ctorIdx t = 22 → (t.view? DY.TrWire.TrWireMsg.SubF).isSome = true) := by
  refine composedBytes_ind
    (P := fun u =>
      (ctorIdx u = 0 → (u.view? DY.Random.Random).isSome = true) ∧
      (ctorIdx u = 1 → (u.view? DY.Literal.Literal.SubF).isSome = true) ∧
      (ctorIdx u = 2 → (u.view? DY.Concat.Concat.SubF).isSome = true) ∧
      (ctorIdx u = 3 → (u.view? DY.DiffieHellman.DhPk.SubF).isSome = true) ∧
      (ctorIdx u = 4 → (u.view? DY.DiffieHellman.Dh.SubF).isSome = true) ∧
      (ctorIdx u = 5 → (u.view? DY.KdfExtract.KdfExtract.SubF).isSome = true) ∧
      (ctorIdx u = 6 → (u.view? DY.SymEnc.Enc.SubF).isSome = true) ∧
      (ctorIdx u = 7 → (u.view? DY.Trunc.Trunc8.SubF).isSome = true) ∧
      (ctorIdx u = 8 → (u.view? DY.X25519.Variant.SubF).isSome = true) ∧
      (ctorIdx u = 9 → (u.view? DY.PQKem.Pk.SubF).isSome = true) ∧
      (ctorIdx u = 10 → (u.view? DY.PQKem.Encap.SubF).isSome = true) ∧
      (ctorIdx u = 11 → (u.view? DY.PQKem.SharedSecret.SubF).isSome = true) ∧
      (ctorIdx u = 14 → (u.view? DY.Signature.Sign.SubF).isSome = true) ∧
      (ctorIdx u = 15 → (u.view? DY.Spqr.InitState.SubF).isSome = true) ∧
      (ctorIdx u = 16 → (u.view? DY.Spqr.SendState.SubF).isSome = true) ∧
      (ctorIdx u = 17 → (u.view? DY.Spqr.SendKey.SubF).isSome = true) ∧
      (ctorIdx u = 18 → (u.view? DY.Spqr.SendMsg.SubF).isSome = true) ∧
      (ctorIdx u = 19 → (u.view? DY.Spqr.RecvState.SubF).isSome = true) ∧
      (ctorIdx u = 20 → (u.view? DY.Spqr.RecvKey.SubF).isSome = true) ∧
      (ctorIdx u = 21 → (u.view? DY.Spqr.ChainKey.SubF).isSome = true) ∧
      (ctorIdx u = 22 → (u.view? DY.TrWire.TrWireMsg.SubF).isSome = true))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; simp only [ctorIdx_rand, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x; simp only [ctorIdx_lit, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_concat, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_dhPk, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_dh, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kdf, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _ _; simp only [ctorIdx_sym, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_trunc, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_var, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_kemPk, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kemEncap, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kemSS, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kemRej, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _; simp only [ctorIdx_vk, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _ _; simp only [ctorIdx_sign, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrInit, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendSt, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendMsg, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrRecvSt, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrRecvKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _ _; simp only [ctorIdx_spqrChainKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _ _; simp only [ctorIdx_trWire, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]

theorem mapRandIdx_view?_rand (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Random.Random =
      (t.view? DY.Random.Random).map (fun x => ⟨f x.timestamp, x.size⟩) :=
  mapRandIdx_view?_eq_map 0 ctorIdx_rand (fun u => (ctorIdx_inv_aux u).1) _ f (mapRandIdx_rand f) t

theorem mapRandIdx_view?_lit (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  have h := mapRandIdx_view?_eq_map 1 ctorIdx_lit (fun u => (ctorIdx_inv_aux u).2.1) id f
    (mapRandIdx_lit f) t
  simpa using h

theorem mapRandIdx_view?_concat (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Concat.Concat.SubF =
      (t.view? DY.Concat.Concat.SubF).map
        (fun x => { lhs := mapRandIdx f x.lhs, rhs := mapRandIdx f x.rhs }) :=
  mapRandIdx_view?_eq_map 2 ctorIdx_concat (fun u => (ctorIdx_inv_aux u).2.2.1) _ f
    (fun x => mapRandIdx_concat f x.lhs x.rhs) t

theorem mapRandIdx_view?_dhPk (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.DiffieHellman.DhPk.SubF =
      (t.view? DY.DiffieHellman.DhPk.SubF).map (fun x => { sk := mapRandIdx f x.sk }) :=
  mapRandIdx_view?_eq_map 3 ctorIdx_dhPk (fun u => (ctorIdx_inv_aux u).2.2.2.1) _ f
    (fun x => mapRandIdx_dhPk f x.sk) t

theorem mapRandIdx_view?_symEnc (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.SymEnc.Enc.SubF =
      (t.view? DY.SymEnc.Enc.SubF).map
        (fun x => { key := mapRandIdx f x.key, iv := mapRandIdx f x.iv, msg := mapRandIdx f x.msg }) :=
  mapRandIdx_view?_eq_map 6 ctorIdx_sym (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.1) _ f
    (fun x => mapRandIdx_sym f x.key x.iv x.msg) t

theorem mapRandIdx_view?_var (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := mapRandIdx f x.key }) :=
  mapRandIdx_view?_eq_map 8 ctorIdx_var (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.1) _ f
    (mapRandIdx_var f) t

theorem mapRandIdx_view?_kemPk (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.PQKem.Pk.SubF =
      (t.view? DY.PQKem.Pk.SubF).map (fun x => { sk := mapRandIdx f x.sk }) :=
  mapRandIdx_view?_eq_map 9 ctorIdx_kemPk (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.1) _ f
    (fun x => mapRandIdx_kemPk f x.sk) t

theorem mapRandIdx_view?_kemEncap (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.PQKem.Encap.SubF =
      (t.view? DY.PQKem.Encap.SubF).map
        (fun x => { pk := mapRandIdx f x.pk, entropy := mapRandIdx f x.entropy }) :=
  mapRandIdx_view?_eq_map 10 ctorIdx_kemEncap (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.1) _ f
    (mapRandIdx_kemEncap f) t

theorem mapRandIdx_view?_sign (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Signature.Sign.SubF =
      (t.view? DY.Signature.Sign.SubF).map
        (fun x => { sk := mapRandIdx f x.sk, nonce := mapRandIdx f x.nonce, msg := mapRandIdx f x.msg }) :=
  mapRandIdx_view?_eq_map 14 ctorIdx_sign
    (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.1) _ f (mapRandIdx_sign f) t

theorem mapRandIdx_view?_spqrInit (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map
        (fun x => { authKey := mapRandIdx f x.authKey, params := mapRandIdx f x.params }) :=
  mapRandIdx_view?_eq_map 15 ctorIdx_spqrInit
    (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.1) _ f (mapRandIdx_spqrInit f) t

theorem mapRandIdx_view?_trWire (f : Nat → Nat) (t : DY.Bytes) :
    (mapRandIdx f t).view? DY.TrWire.TrWireMsg.SubF =
      (t.view? DY.TrWire.TrWireMsg.SubF).map
        (fun x => { x with senderRatchetKey := mapRandIdx f x.senderRatchetKey,
                           ciphertext := mapRandIdx f x.ciphertext,
                           pqRatchet := mapRandIdx f x.pqRatchet }) :=
  mapRandIdx_view?_eq_map 22 ctorIdx_trWire
    (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) _ f
    (mapRandIdx_trWire f) t

private theorem mapRandIdx_isSome_iff
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hCtor : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (f : Nat → Nat) (t : DY.Bytes) :
    ((mapRandIdx f t).view? F).isSome = (t.view? F).isSome := by
  have hiff : ∀ u : DY.Bytes, (u.view? F).isSome = true ↔ ctorIdx u = k := by
    intro u; constructor
    · intro hs
      cases hv : u.view? F with
      | none => rw [hv] at hs; cases hs
      | some x =>
        have hp := DY.Bytes.pack_view? F u; rw [hv] at hp; rw [← hp, hCtor]
    · exact hInv u
  apply Bool.eq_iff_iff.mpr
  rw [hiff, hiff, mapRandIdx_ctorIdx]

theorem mapRandIdx_assumedInjectiveKg (f : Nat → Nat) (t : DY.Bytes) :
    assumedInjectiveKg (mapRandIdx f t) = assumedInjectiveKg t := by
  unfold assumedInjectiveKg
  rw [mapRandIdx_view?_rand,
      mapRandIdx_isSome_iff 3 ctorIdx_dhPk (fun u => (ctorIdx_inv_aux u).2.2.2.1),
      mapRandIdx_isSome_iff 4 ctorIdx_dh (fun u => (ctorIdx_inv_aux u).2.2.2.2.1),
      mapRandIdx_isSome_iff 5 ctorIdx_kdf (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.1),
      mapRandIdx_isSome_iff 6 ctorIdx_sym (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 7 ctorIdx_trunc (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 10 ctorIdx_kemEncap (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 11 ctorIdx_kemSS (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.1)]
  cases t.view? DY.Random.Random <;> rfl

theorem mapRandIdx_spqrHeadedKg (f : Nat → Nat) (t : DY.Bytes) :
    spqrHeadedKg (mapRandIdx f t) = spqrHeadedKg t := by
  unfold spqrHeadedKg
  rw [mapRandIdx_isSome_iff 15 ctorIdx_spqrInit (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 16 ctorIdx_spqrSendSt (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 17 ctorIdx_spqrSendKey (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 18 ctorIdx_spqrSendMsg (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 19 ctorIdx_spqrRecvSt (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 20 ctorIdx_spqrRecvKey (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
      mapRandIdx_isSome_iff 21 ctorIdx_spqrChainKey (fun u => (ctorIdx_inv_aux u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]

theorem spqrHeadedKg_eq_spqrHeaded (t : DY.Bytes) : spqrHeadedKg t = spqrHeaded t := rfl

/-! ## 4. Structural Predicates (`DhNormalized`, `Transparent`, `NoOpaqueInDh`, `ShiftSafe`, `NoRand11_17`) -/

private structure TermPredSpec where
  pRand : Nat → Nat → Prop := fun _ _ => True
  pDh : DY.DiffieHellman.Dh.SubF DY.Bytes → Prop := fun _ => True
  pKemPk : DY.Bytes → Prop → Prop := fun _ r => r
  pKemRej : DY.Bytes → Prop → Prop → Prop := fun _ r1 r2 => r1 ∧ r2
  pSign : DY.Bytes → Prop → Prop → Prop → Prop := fun _ r1 r2 r3 => r1 ∧ r2 ∧ r3
  pKemEncap : Prop := True
  pKemSS : Prop := True
  pVk : Prop := True
  pSpqr : Prop := True
  pTrWire : Prop := True

private def tpRand (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Random.Random Prop :=
  fun x _ => s.pRand x.timestamp x.size
private def tpLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Prop := fun _ _ => True
private def tpConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x rec => rec x.lhs ∧ rec x.rhs
private def tpDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Prop :=
  fun x rec => rec x.sk
private def tpDh (s : TermPredSpec) : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Prop :=
  fun x rec => s.pDh x ∧ rec x.pk ∧ rec x.sk
private def tpKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Prop :=
  fun x rec => rec x.salt ∧ rec x.ikm
private def tpSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x rec => rec x.key ∧ rec x.iv ∧ rec x.msg
private def tpTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Prop :=
  fun x rec => rec x.input
private def tpVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x rec => rec x.key
private def tpKemPk (s : TermPredSpec) : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Prop :=
  fun x rec => s.pKemPk x.sk (rec x.sk)
private def tpKemEncap (s : TermPredSpec) : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x rec => s.pKemEncap ∧ rec x.pk ∧ rec x.entropy
private def tpKemSS (s : TermPredSpec) : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Prop :=
  fun x rec => s.pKemSS ∧ rec x.pk ∧ rec x.entropy
private def tpKemRej (s : TermPredSpec) : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Prop :=
  fun x rec => s.pKemRej x.sk (rec x.sk) (rec x.cipher)
private def tpVk (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Prop :=
  fun x rec => s.pVk ∧ rec x.sk
private def tpSign (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Prop :=
  fun x rec => s.pSign x.nonce (rec x.sk) (rec x.nonce) (rec x.msg)
private def tpSpqrInit (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.authKey ∧ rec x.params
private def tpSpqrSendSt (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.st ∧ rec x.coins
private def tpSpqrSendKey (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.st ∧ rec x.coins
private def tpSpqrSendMsg (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.st ∧ rec x.coins
private def tpSpqrRecvSt (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.st ∧ rec x.msg
private def tpSpqrRecvKey (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.st ∧ rec x.msg
private def tpSpqrChainKey (s : TermPredSpec) : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Prop :=
  fun x rec => s.pSpqr ∧ rec x.authKey ∧ rec x.params ∧ rec x.idx
private def tpTrWire (s : TermPredSpec) : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x rec => s.pTrWire ∧ rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private abbrev tpLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop
  | 0 => tpLit
private abbrev tpConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop
  | 0 => tpConcat
private abbrev tpDhFuns (s : TermPredSpec) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop
  | 0 => tpDhPk | 1 => tpDh s
private abbrev tpKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop
  | 0 => tpKdf
private abbrev tpSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop
  | 0 => tpSym
private abbrev tpTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop
  | 0 => tpTrunc
private abbrev tpVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop
  | 0 => tpVar
private abbrev tpKemFuns (s : TermPredSpec) :
    (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => tpKemPk s | 1 => tpKemEncap s | 2 => tpKemSS s | 3 => tpKemRej s
private abbrev tpSigFuns (s : TermPredSpec) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop
  | 0 => tpVk s | 1 => tpSign s
private abbrev tpSpqrFuns (s : TermPredSpec) :
    (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => tpSpqrInit s | 1 => tpSpqrSendSt s | 2 => tpSpqrSendKey s | 3 => tpSpqrSendMsg s
  | 4 => tpSpqrRecvSt s | 5 => tpSpqrRecvKey s | 6 => tpSpqrChainKey s
private abbrev tpTrWireFuns (s : TermPredSpec) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop
  | 0 => tpTrWire s

private abbrev tpAllFuns (s : TermPredSpec) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => tpRand s
  | 1 => DY.Bytes.PartialFunction.combine tpLitFuns
  | 2 => DY.Bytes.PartialFunction.combine tpConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine (tpDhFuns s)
  | 4 => DY.Bytes.PartialFunction.combine tpKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine tpSymFuns
  | 6 => DY.Bytes.PartialFunction.combine tpTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine tpVarFuns
  | 8 => DY.Bytes.PartialFunction.combine (tpKemFuns s)
  | 9 => DY.Bytes.PartialFunction.combine (tpSigFuns s)
  | 10 => DY.Bytes.PartialFunction.combine (tpSpqrFuns s)
  | 11 => DY.Bytes.PartialFunction.combine (tpTrWireFuns s)

private abbrev termPredFn (s : TermPredSpec) : DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (tpAllFuns s)

private def TermPred (s : TermPredSpec) (t : DY.Bytes) : Prop :=
  t.rec (termPredFn s)

section TermPredUnfold
unseal DY.Bytes

private theorem rec_eq_termPred (s : TermPredSpec)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (termPredFn s) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [termPredFn, tpAllFuns, tpLitFuns, tpConcatFuns, tpDhFuns,
        tpKdfFuns, tpSymFuns, tpTruncFuns, tpVarFuns, tpKemFuns, tpSigFuns, tpSpqrFuns,
        tpTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    TermPred s (DY.BytesView.pack x) = pf x (fun y _ => TermPred s y) :=
  @DY.Bytes.rec_eq _ F _ _ Prop pf (termPredFn s) hsub x

private theorem termPred_rand (s : TermPredSpec) (x : DY.Random.Random DY.Bytes) :
    TermPred s x.pack ↔ s.pRand x.timestamp x.size := by rw [rec_eq_termPred s (tpRand s)]; rfl
private theorem termPred_lit (s : TermPredSpec) (x : DY.Literal.Literal.SubF DY.Bytes) :
    TermPred s x.pack ↔ True := by rw [rec_eq_termPred s tpLit]; rfl
private theorem termPred_concat (s : TermPredSpec) (l r : DY.Bytes) :
    TermPred s (DY.Concat.concat l r) ↔ TermPred s l ∧ TermPred s r := by
  change TermPred s ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s tpConcat]; rfl
private theorem termPred_dhPk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.DiffieHellman.dhPk k) ↔ TermPred s k := by
  change TermPred s ({ sk := k } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s tpDhPk]; rfl
private theorem termPred_dh_pack (s : TermPredSpec) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pDh x ∧ TermPred s x.pk ∧ TermPred s x.sk := by
  rw [rec_eq_termPred s (tpDh s)]; rfl
private theorem termPred_kdf (s : TermPredSpec) (a b : DY.Bytes) :
    TermPred s (DY.KdfExtract.kdfExtract a b) ↔ TermPred s a ∧ TermPred s b := by
  change TermPred s ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s tpKdf]; rfl
private theorem termPred_sym (s : TermPredSpec) (k i m : DY.Bytes) :
    TermPred s (DY.SymEnc.symEnc k i m) ↔ TermPred s k ∧ TermPred s i ∧ TermPred s m := by
  change TermPred s ({ key := k, iv := i, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s tpSym]; rfl
private theorem termPred_trunc (s : TermPredSpec) (a : DY.Bytes) :
    TermPred s (DY.Trunc.trunc8 a) ↔ TermPred s a := by
  change TermPred s ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s tpTrunc]; rfl
private theorem termPred_var (s : TermPredSpec) (x : DY.X25519.Variant.SubF DY.Bytes) :
    TermPred s x.pack ↔ TermPred s x.key := by rw [rec_eq_termPred s tpVar]; rfl
private theorem termPred_kemPk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.PQKem.kemPk k) ↔ s.pKemPk k (TermPred s k) := by
  change TermPred s ({ sk := k } : DY.PQKem.Pk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s (tpKemPk s)]; rfl
private theorem termPred_kemEncap (s : TermPredSpec) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pKemEncap ∧ TermPred s x.pk ∧ TermPred s x.entropy := by
  rw [rec_eq_termPred s (tpKemEncap s)]; rfl
private theorem termPred_kemSS (s : TermPredSpec) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pKemSS ∧ TermPred s x.pk ∧ TermPred s x.entropy := by
  rw [rec_eq_termPred s (tpKemSS s)]; rfl
private theorem termPred_kemRej (s : TermPredSpec) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pKemRej x.sk (TermPred s x.sk) (TermPred s x.cipher) := by
  rw [rec_eq_termPred s (tpKemRej s)]; rfl
private theorem termPred_vk (s : TermPredSpec) (k : DY.Bytes) :
    TermPred s (DY.Signature.vk k) ↔ s.pVk ∧ TermPred s k := by
  change TermPred s ({ sk := k } : DY.Signature.Vk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_termPred s (tpVk s)]; rfl
private theorem termPred_sign (s : TermPredSpec) (x : DY.Signature.Sign.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSign x.nonce (TermPred s x.sk) (TermPred s x.nonce) (TermPred s x.msg) := by
  rw [rec_eq_termPred s (tpSign s)]; rfl
private theorem termPred_spqrInit (s : TermPredSpec) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.authKey ∧ TermPred s x.params := by
  rw [rec_eq_termPred s (tpSpqrInit s)]; rfl
private theorem termPred_spqrSendSt (s : TermPredSpec) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.st ∧ TermPred s x.coins := by
  rw [rec_eq_termPred s (tpSpqrSendSt s)]; rfl
private theorem termPred_spqrSendKey (s : TermPredSpec) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.st ∧ TermPred s x.coins := by
  rw [rec_eq_termPred s (tpSpqrSendKey s)]; rfl
private theorem termPred_spqrSendMsg (s : TermPredSpec) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.st ∧ TermPred s x.coins := by
  rw [rec_eq_termPred s (tpSpqrSendMsg s)]; rfl
private theorem termPred_spqrRecvSt (s : TermPredSpec) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.st ∧ TermPred s x.msg := by
  rw [rec_eq_termPred s (tpSpqrRecvSt s)]; rfl
private theorem termPred_spqrRecvKey (s : TermPredSpec) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.st ∧ TermPred s x.msg := by
  rw [rec_eq_termPred s (tpSpqrRecvKey s)]; rfl
private theorem termPred_spqrChainKey (s : TermPredSpec) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    TermPred s x.pack ↔ s.pSpqr ∧ TermPred s x.authKey ∧ TermPred s x.params ∧ TermPred s x.idx := by
  rw [rec_eq_termPred s (tpSpqrChainKey s)]; rfl
private theorem termPred_trWire (s : TermPredSpec) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    TermPred s x.pack ↔
      s.pTrWire ∧ TermPred s x.senderRatchetKey ∧ TermPred s x.ciphertext ∧ TermPred s x.pqRatchet := by
  rw [rec_eq_termPred s (tpTrWire s)]; rfl

end TermPredUnfold

/-- Every `Dh.SubF` subterm of `t` satisfies the canonical `DY.DiffieHellman.dh` ordering
(`pk = dhPk s → sk ≤ s`). -/
def DhNormalized (t : DY.Bytes) : Prop :=
  TermPred { pDh := fun x => ∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s } t

/-- Purely algebraic transparent subterm (no opaque primitives or zero-length `Random`),
guaranteeing `(gamma' interp S g t).shape = t` for every `interp, S, g`. -/
def Transparent (t : DY.Bytes) : Prop :=
  TermPred {
    pRand := fun _ sz => sz ≠ 0
    pKemPk := fun _ _ => False
    pKemRej := fun _ _ _ => False
    pSign := fun _ _ _ _ => False
    pKemEncap := False
    pKemSS := False
    pVk := False
    pSpqr := False
    pTrWire := False
  } t

/-- Every `Dh.SubF` subterm `{ pk := dhPk a, sk := b }` of `t` has `Transparent a ∧ Transparent b`,
ensuring exact `gamma'` shape preservation even if `shiftTerm` reorders `dh`. -/
def NoOpaqueInDh (t : DY.Bytes) : Prop :=
  TermPred { pDh := fun x => ∀ a, x.pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent x.sk } t

/-- Legacy term safety invariant for `bridgeSem interp ks` → `realOpaqueSem interp` lifting:
`randTerm 16 64` appears only under `kemPk`/`kemRejKey`, `randTerm 11 64` and `randTerm 17 64`
appear only as `sign` nonces, and no other `kemPk`/`kemRejKey`/`sign` argument collides with
`fillFresh 11/16/17 64`. -/
def ShiftSafe (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost) (t : DY.Bytes) : Prop :=
  TermPred {
    pRand := fun ts sz => sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)
    pKemPk := fun sk rSk =>
      sk = randTerm 16 64 ∨ (rSk ∧ gamma interp (bridgeSem interp ks) g0 sk ≠ fillFresh 16 64)
    pKemRej := fun sk rSk rC =>
      (sk = randTerm 16 64 ∨ (rSk ∧ gamma interp (bridgeSem interp ks) g0 sk ≠ fillFresh 16 64)) ∧ rC
    pSign := fun nonce rSk rN rM =>
      rSk ∧
      (nonce = randTerm 11 64 ∨ nonce = randTerm 17 64 ∨
        (rN ∧ gamma interp (bridgeSem interp ks) g0 nonce ≠ fillFresh 11 64 ∧
              gamma interp (bridgeSem interp ks) g0 nonce ≠ fillFresh 17 64)) ∧
      rM
  } t

/-- `t` contains neither `randTerm 11 64` nor `randTerm 17 64` anywhere (holds for every term in
`prefixTerms` and `newTerms`, which contain no setup signatures). -/
def NoRand11_17 (t : DY.Bytes) : Prop :=
  TermPred { pRand := fun ts sz => ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64) } t

/-! ### Unfolding and Closure Lemmas for Structural Predicates -/

theorem dhNormalized_randTerm (ts sz : Nat) : DhNormalized (randTerm ts sz) :=
  (termPred_rand _ ⟨ts, sz⟩).mpr trivial
theorem dhNormalized_lit (b : ByteArray) : DhNormalized (DY.Literal.literalToBytes b) :=
  (termPred_lit _ { lit := b }).mpr trivial
theorem dhNormalized_litOf (v : HwBytes) : DhNormalized (litOf v) := dhNormalized_lit _
theorem dhNormalized_concat {l r : DY.Bytes} :
    DhNormalized (DY.Concat.concat l r) ↔ DhNormalized l ∧ DhNormalized r := termPred_concat _ l r
theorem dhNormalized_dhPk {s : DY.Bytes} :
    DhNormalized (DY.DiffieHellman.dhPk s) ↔ DhNormalized s := termPred_dhPk _ s
theorem dhNormalized_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    DhNormalized x.pack ↔
      (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧ DhNormalized x.pk ∧ DhNormalized x.sk :=
  termPred_dh_pack _ x
theorem dhNormalized_kdf {a b : DY.Bytes} :
    DhNormalized (DY.KdfExtract.kdfExtract a b) ↔ DhNormalized a ∧ DhNormalized b := termPred_kdf _ a b
theorem dhNormalized_sym {k i m : DY.Bytes} :
    DhNormalized (DY.SymEnc.symEnc k i m) ↔ DhNormalized k ∧ DhNormalized i ∧ DhNormalized m :=
  termPred_sym _ k i m
theorem dhNormalized_trunc {a : DY.Bytes} :
    DhNormalized (DY.Trunc.trunc8 a) ↔ DhNormalized a := termPred_trunc _ a
theorem dhNormalized_var {x : DY.X25519.Variant.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.key := termPred_var _ x
theorem dhNormalized_kemPk {s : DY.Bytes} :
    DhNormalized (DY.PQKem.kemPk s) ↔ DhNormalized s := termPred_kemPk _ s
theorem dhNormalized_kemEncap {x : DY.PQKem.Encap.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.pk ∧ DhNormalized x.entropy := by
  unfold DhNormalized; rw [termPred_kemEncap]; simp
theorem dhNormalized_kemSS {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.pk ∧ DhNormalized x.entropy := by
  unfold DhNormalized; rw [termPred_kemSS]; simp
theorem dhNormalized_kemRej {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.sk ∧ DhNormalized x.cipher := termPred_kemRej _ x
theorem dhNormalized_vk {s : DY.Bytes} :
    DhNormalized (DY.Signature.vk s) ↔ DhNormalized s := by
  unfold DhNormalized; rw [termPred_vk]; simp
theorem dhNormalized_sign {x : DY.Signature.Sign.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.sk ∧ DhNormalized x.nonce ∧ DhNormalized x.msg :=
  termPred_sign _ x
theorem dhNormalized_spqrInit {x : DY.Spqr.InitState.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.authKey ∧ DhNormalized x.params := by
  unfold DhNormalized; rw [termPred_spqrInit]; simp
theorem dhNormalized_spqrSendSt {x : DY.Spqr.SendState.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.st ∧ DhNormalized x.coins := by
  unfold DhNormalized; rw [termPred_spqrSendSt]; simp
theorem dhNormalized_spqrSendKey {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.st ∧ DhNormalized x.coins := by
  unfold DhNormalized; rw [termPred_spqrSendKey]; simp
theorem dhNormalized_spqrSendMsg {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.st ∧ DhNormalized x.coins := by
  unfold DhNormalized; rw [termPred_spqrSendMsg]; simp
theorem dhNormalized_spqrRecvSt {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.st ∧ DhNormalized x.msg := by
  unfold DhNormalized; rw [termPred_spqrRecvSt]; simp
theorem dhNormalized_spqrRecvKey {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.st ∧ DhNormalized x.msg := by
  unfold DhNormalized; rw [termPred_spqrRecvKey]; simp
theorem dhNormalized_spqrChainKey {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    DhNormalized x.pack ↔ DhNormalized x.authKey ∧ DhNormalized x.params ∧ DhNormalized x.idx := by
  unfold DhNormalized; rw [termPred_spqrChainKey]; simp
theorem dhNormalized_trWire {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    DhNormalized x.pack ↔
      DhNormalized x.senderRatchetKey ∧ DhNormalized x.ciphertext ∧ DhNormalized x.pqRatchet := by
  unfold DhNormalized; rw [termPred_trWire]; simp

theorem dhNormalized_dh {a b : DY.Bytes} (ha : DhNormalized a) (hb : DhNormalized b) :
    DhNormalized (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [dhNormalized_dh_pack]
    refine ⟨fun s hs => ?_, ha, hb⟩
    dsimp only at hs
    rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ s.sk
    · simp only [hle, ↓reduceIte]
      rw [dhNormalized_dh_pack]
      refine ⟨fun s' hs' => ?_, by change DhNormalized (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
      have hseq : s' = s.sk := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
      rw [hseq]; exact hle
    · simp only [hle, ↓reduceIte]
      have hle' : s.sk ≤ b := (Std.Total.total (r := (· ≤ ·)) b s.sk).resolve_left hle
      rw [dhNormalized_dh_pack]
      refine ⟨fun s' hs' => ?_, ?_, ?_⟩
      · have hseq : s' = b := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
        rw [hseq]; exact hle'
      · change DhNormalized (DY.DiffieHellman.dhPk b); rw [dhNormalized_dhPk]; exact hb
      · rw [ha_eq, dhNormalized_dhPk] at ha; exact ha

theorem dhNormalized_mapRandIdx (f : Nat → Nat) (t : DY.Bytes) :
    DhNormalized (mapRandIdx f t) := by
  refine composedBytes_ind (P := fun u => DhNormalized (mapRandIdx f u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [mapRandIdx_rand]; exact dhNormalized_randTerm _ _
  · intro x; rw [mapRandIdx_lit]; exact dhNormalized_lit x.lit
  · intro x h1 h2; change DhNormalized (mapRandIdx f (DY.Concat.concat x.lhs x.rhs))
    rw [mapRandIdx_concat, dhNormalized_concat]; exact ⟨h1, h2⟩
  · intro x h1; change DhNormalized (mapRandIdx f (DY.DiffieHellman.dhPk x.sk))
    rw [mapRandIdx_dhPk, dhNormalized_dhPk]; exact h1
  · intro x h1 h2; rw [mapRandIdx_dh_pack]; exact dhNormalized_dh h1 h2
  · intro x h1 h2; change DhNormalized (mapRandIdx f (DY.KdfExtract.kdfExtract x.salt x.ikm))
    rw [mapRandIdx_kdf, dhNormalized_kdf]; exact ⟨h1, h2⟩
  · intro x h1 h2 h3; change DhNormalized (mapRandIdx f (DY.SymEnc.symEnc x.key x.iv x.msg))
    rw [mapRandIdx_sym, dhNormalized_sym]; exact ⟨h1, h2, h3⟩
  · intro x h1; change DhNormalized (mapRandIdx f (DY.Trunc.trunc8 x.input))
    rw [mapRandIdx_trunc, dhNormalized_trunc]; exact h1
  · intro x h1; rw [mapRandIdx_var, dhNormalized_var]; exact h1
  · intro x h1; change DhNormalized (mapRandIdx f (DY.PQKem.kemPk x.sk))
    rw [mapRandIdx_kemPk, dhNormalized_kemPk]; exact h1
  · intro x h1 h2; rw [mapRandIdx_kemEncap, dhNormalized_kemEncap]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_kemSS, dhNormalized_kemSS]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_kemRej, dhNormalized_kemRej]; exact ⟨h1, h2⟩
  · intro x h1; change DhNormalized (mapRandIdx f (DY.Signature.vk x.sk))
    rw [mapRandIdx_vk, dhNormalized_vk]; exact h1
  · intro x h1 h2 h3; rw [mapRandIdx_sign]
    exact dhNormalized_sign.mpr ⟨h1, h2, h3⟩
  · intro x h1 h2; rw [mapRandIdx_spqrInit, dhNormalized_spqrInit]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_spqrSendSt, dhNormalized_spqrSendSt]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_spqrSendKey, dhNormalized_spqrSendKey]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_spqrSendMsg, dhNormalized_spqrSendMsg]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_spqrRecvSt, dhNormalized_spqrRecvSt]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [mapRandIdx_spqrRecvKey, dhNormalized_spqrRecvKey]; exact ⟨h1, h2⟩
  · intro x h1 h2 h3; rw [mapRandIdx_spqrChainKey, dhNormalized_spqrChainKey]; exact ⟨h1, h2, h3⟩
  · intro x h1 h2 h3; rw [mapRandIdx_trWire, dhNormalized_trWire]; exact ⟨h1, h2, h3⟩

private theorem dh_pack_of_ord (x : DY.DiffieHellman.Dh.SubF DY.Bytes)
    (hord : ∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) :
    DY.DiffieHellman.dh x.pk x.sk = x.pack := by
  simp only [DY.DiffieHellman.dh]
  cases hp : x.pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => rfl
  | some s =>
    have hpk : x.pk = DY.DiffieHellman.dhPk s.sk := by
      have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk
      rw [hp] at hv; exact hv.symm
    dsimp only
    simp only [hord s.sk hpk, ↓reduceIte]
    cases x; dsimp only at hpk ⊢; rw [hpk]; rfl

theorem mapRandIdx_comp_id {f g : Nat → Nat} (hfg : ∀ i, g (f i) = i) {t : DY.Bytes}
    (hd : DhNormalized t) :
    mapRandIdx g (mapRandIdx f t) = t := by
  refine composedBytes_ind (P := fun u => DhNormalized u → mapRandIdx g (mapRandIdx f u) = u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd
  · intro x _; rw [mapRandIdx_rand, mapRandIdx_randTerm, hfg]; rfl
  · intro x _; rw [mapRandIdx_lit, mapRandIdx_lit]
  · intro x h1 h2 h; change DhNormalized (DY.Concat.concat x.lhs x.rhs) at h
    rw [dhNormalized_concat] at h
    change mapRandIdx g (mapRandIdx f (DY.Concat.concat x.lhs x.rhs)) = DY.Concat.concat x.lhs x.rhs
    rw [mapRandIdx_concat, mapRandIdx_concat, h1 h.1, h2 h.2]
  · intro x h1 h; change DhNormalized (DY.DiffieHellman.dhPk x.sk) at h
    rw [dhNormalized_dhPk] at h
    change mapRandIdx g (mapRandIdx f (DY.DiffieHellman.dhPk x.sk)) = DY.DiffieHellman.dhPk x.sk
    rw [mapRandIdx_dhPk, mapRandIdx_dhPk, h1 h]
  · intro x h1 h2 h; rw [dhNormalized_dh_pack] at h
    rw [mapRandIdx_dh_pack, mapRandIdx_dh, h1 h.2.1, h2 h.2.2]
    exact dh_pack_of_ord x h.1
  · intro x h1 h2 h; change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at h
    rw [dhNormalized_kdf] at h
    change mapRandIdx g (mapRandIdx f (DY.KdfExtract.kdfExtract x.salt x.ikm)) = _
    rw [mapRandIdx_kdf, mapRandIdx_kdf, h1 h.1, h2 h.2]; rfl
  · intro x h1 h2 h3 h; change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    rw [dhNormalized_sym] at h
    change mapRandIdx g (mapRandIdx f (DY.SymEnc.symEnc x.key x.iv x.msg)) = _
    rw [mapRandIdx_sym, mapRandIdx_sym, h1 h.1, h2 h.2.1, h3 h.2.2]; rfl
  · intro x h1 h; change DhNormalized (DY.Trunc.trunc8 x.input) at h
    rw [dhNormalized_trunc] at h
    change mapRandIdx g (mapRandIdx f (DY.Trunc.trunc8 x.input)) = _
    rw [mapRandIdx_trunc, mapRandIdx_trunc, h1 h]; rfl
  · intro x h1 h; rw [dhNormalized_var] at h
    rw [mapRandIdx_var, mapRandIdx_var, h1 h]
  · intro x h1 h; change DhNormalized (DY.PQKem.kemPk x.sk) at h
    rw [dhNormalized_kemPk] at h
    change mapRandIdx g (mapRandIdx f (DY.PQKem.kemPk x.sk)) = _
    rw [mapRandIdx_kemPk, mapRandIdx_kemPk, h1 h]; rfl
  · intro x h1 h2 h; rw [dhNormalized_kemEncap] at h
    rw [mapRandIdx_kemEncap, mapRandIdx_kemEncap, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_kemSS] at h
    rw [mapRandIdx_kemSS, mapRandIdx_kemSS, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_kemRej] at h
    rw [mapRandIdx_kemRej, mapRandIdx_kemRej, h1 h.1, h2 h.2]
  · intro x h1 h; change DhNormalized (DY.Signature.vk x.sk) at h
    rw [dhNormalized_vk] at h
    change mapRandIdx g (mapRandIdx f (DY.Signature.vk x.sk)) = _
    rw [mapRandIdx_vk, mapRandIdx_vk, h1 h]; rfl
  · intro x h1 h2 h3 h; rw [dhNormalized_sign] at h
    rw [mapRandIdx_sign]
    have hsign : DY.Signature.sign (mapRandIdx f x.sk) (mapRandIdx f x.nonce) (mapRandIdx f x.msg) =
        ({ sk := mapRandIdx f x.sk, nonce := mapRandIdx f x.nonce,
           msg := mapRandIdx f x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack := rfl
    rw [hsign, mapRandIdx_sign, h1 h.1, h2 h.2.1, h3 h.2.2]; rfl
  · intro x h1 h2 h; rw [dhNormalized_spqrInit] at h
    rw [mapRandIdx_spqrInit, mapRandIdx_spqrInit, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_spqrSendSt] at h
    rw [mapRandIdx_spqrSendSt, mapRandIdx_spqrSendSt, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_spqrSendKey] at h
    rw [mapRandIdx_spqrSendKey, mapRandIdx_spqrSendKey, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_spqrSendMsg] at h
    rw [mapRandIdx_spqrSendMsg, mapRandIdx_spqrSendMsg, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_spqrRecvSt] at h
    rw [mapRandIdx_spqrRecvSt, mapRandIdx_spqrRecvSt, h1 h.1, h2 h.2]
  · intro x h1 h2 h; rw [dhNormalized_spqrRecvKey] at h
    rw [mapRandIdx_spqrRecvKey, mapRandIdx_spqrRecvKey, h1 h.1, h2 h.2]
  · intro x h1 h2 h3 h; rw [dhNormalized_spqrChainKey] at h
    rw [mapRandIdx_spqrChainKey, mapRandIdx_spqrChainKey, h1 h.1, h2 h.2.1, h3 h.2.2]
  · intro x h1 h2 h3 h; rw [dhNormalized_trWire] at h
    rw [mapRandIdx_trWire, mapRandIdx_trWire, h1 h.1, h2 h.2.1, h3 h.2.2]

theorem unshiftTerm_shiftTerm (L₀ Δ : Nat) {t : DY.Bytes} (hd : DhNormalized t) :
    unshiftTerm L₀ Δ (shiftTerm L₀ Δ t) = t :=
  mapRandIdx_comp_id (unshiftIdx_shiftIdx L₀ Δ) hd

theorem shiftTerm_inj_of_dhNormalized (L₀ Δ : Nat) {t₁ t₂ : DY.Bytes}
    (h₁ : DhNormalized t₁) (h₂ : DhNormalized t₂)
    (heq : shiftTerm L₀ Δ t₁ = shiftTerm L₀ Δ t₂) : t₁ = t₂ := by
  have h := congrArg (unshiftTerm L₀ Δ) heq
  rwa [unshiftTerm_shiftTerm L₀ Δ h₁, unshiftTerm_shiftTerm L₀ Δ h₂] at h

/-! ### `Transparent`, `NoOpaqueInDh`, `ShiftSafe`, `NoRand11_17` Helpers -/

theorem transparent_randTerm (ts sz : Nat) : Transparent (randTerm ts sz) ↔ sz ≠ 0 :=
  termPred_rand _ ⟨ts, sz⟩
theorem transparent_lit (b : ByteArray) : Transparent (DY.Literal.literalToBytes b) :=
  (termPred_lit _ { lit := b }).mpr trivial
theorem transparent_concat {l r : DY.Bytes} :
    Transparent (DY.Concat.concat l r) ↔ Transparent l ∧ Transparent r := termPred_concat _ l r
theorem transparent_dhPk {s : DY.Bytes} :
    Transparent (DY.DiffieHellman.dhPk s) ↔ Transparent s := termPred_dhPk _ s
theorem transparent_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    Transparent x.pack ↔ Transparent x.pk ∧ Transparent x.sk := by
  unfold Transparent; rw [termPred_dh_pack]; simp
theorem transparent_kdf {a b : DY.Bytes} :
    Transparent (DY.KdfExtract.kdfExtract a b) ↔ Transparent a ∧ Transparent b := termPred_kdf _ a b
theorem transparent_sym {k i m : DY.Bytes} :
    Transparent (DY.SymEnc.symEnc k i m) ↔ Transparent k ∧ Transparent i ∧ Transparent m :=
  termPred_sym _ k i m
theorem transparent_trunc {a : DY.Bytes} :
    Transparent (DY.Trunc.trunc8 a) ↔ Transparent a := termPred_trunc _ a
theorem transparent_var {x : DY.X25519.Variant.SubF DY.Bytes} :
    Transparent x.pack ↔ Transparent x.key := termPred_var _ x

theorem transparent_dh {a b : DY.Bytes} (ha : Transparent a) (hb : Transparent b) :
    Transparent (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [transparent_dh_pack]; exact ⟨ha, hb⟩
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · rw [transparent_dh_pack]
      exact ⟨by change Transparent (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
    · rw [transparent_dh_pack]
      rw [ha_eq, transparent_dhPk] at ha
      exact ⟨by change Transparent (DY.DiffieHellman.dhPk b); rw [transparent_dhPk]; exact hb, ha⟩

theorem transparent_mapRandIdx (f : Nat → Nat) {t : DY.Bytes} (ht : Transparent t) :
    Transparent (mapRandIdx f t) := by
  refine composedBytes_ind (P := fun u => Transparent u → Transparent (mapRandIdx f u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · intro x h; rw [mapRandIdx_rand, transparent_randTerm]; exact (termPred_rand _ x).mp h
  · intro x _; rw [mapRandIdx_lit]; exact transparent_lit x.lit
  · intro x h1 h2 h; change Transparent (DY.Concat.concat x.lhs x.rhs) at h
    rw [transparent_concat] at h
    change Transparent (mapRandIdx f (DY.Concat.concat x.lhs x.rhs))
    rw [mapRandIdx_concat, transparent_concat]; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h; change Transparent (DY.DiffieHellman.dhPk x.sk) at h
    rw [transparent_dhPk] at h
    change Transparent (mapRandIdx f (DY.DiffieHellman.dhPk x.sk))
    rw [mapRandIdx_dhPk, transparent_dhPk]; exact h1 h
  · intro x h1 h2 h; rw [transparent_dh_pack] at h
    rw [mapRandIdx_dh_pack]; exact transparent_dh (h1 h.1) (h2 h.2)
  · intro x h1 h2 h; change Transparent (DY.KdfExtract.kdfExtract x.salt x.ikm) at h
    rw [transparent_kdf] at h
    change Transparent (mapRandIdx f (DY.KdfExtract.kdfExtract x.salt x.ikm))
    rw [mapRandIdx_kdf, transparent_kdf]; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h3 h; change Transparent (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    rw [transparent_sym] at h
    change Transparent (mapRandIdx f (DY.SymEnc.symEnc x.key x.iv x.msg))
    rw [mapRandIdx_sym, transparent_sym]; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  · intro x h1 h; change Transparent (DY.Trunc.trunc8 x.input) at h
    rw [transparent_trunc] at h
    change Transparent (mapRandIdx f (DY.Trunc.trunc8 x.input))
    rw [mapRandIdx_trunc, transparent_trunc]; exact h1 h
  · intro x h1 h; rw [transparent_var] at h
    rw [mapRandIdx_var, transparent_var]; exact h1 h
  · intro x _ h; change Transparent (DY.PQKem.kemPk x.sk) at h; unfold Transparent at h; rw [termPred_kemPk] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemEncap] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemSS] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemRej] at h; exact False.elim h
  · intro x _ h; change Transparent (DY.Signature.vk x.sk) at h; unfold Transparent at h; rw [termPred_vk] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_sign] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrInit] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendKey] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendMsg] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_spqrChainKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_trWire] at h; exact False.elim h.1

section TransparentGamma
unseal DY.Bytes

theorem gamma'_shape_of_transparent (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (ht : Transparent t) :
    (gamma' interp S g t).shape = t := by
  refine composedBytes_ind (P := fun u => Transparent u → (gamma' interp S g u).shape = u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · intro x h
    have hne : x.size ≠ 0 := (termPred_rand _ x).mp h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g)]
    simp [DY.Libsignal.Composed.Refinement.concretizeRandom, hne, node]
  · intro x _
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit]; rfl
  · intro x h1 h2 h; change Transparent (DY.Concat.concat x.lhs x.rhs) at h
    rw [transparent_concat] at h
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeConcat, node]
    change ({ x with lhs := (gamma' interp S g x.lhs).shape,
                     rhs := (gamma' interp S g x.rhs).shape } : DY.Concat.Concat.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h; change Transparent (DY.DiffieHellman.dhPk x.sk) at h
    rw [transparent_dhPk] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk, node]
    change ({ x with sk := (gamma' interp S g x.sk).shape } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  · intro x h1 h2 h; rw [transparent_dh_pack] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeDh, node]
    change ({ x with pk := (gamma' interp S g x.pk).shape,
                     sk := (gamma' interp S g x.sk).shape } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h2 h; change Transparent (DY.KdfExtract.kdfExtract x.salt x.ikm) at h
    rw [transparent_kdf] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKdf, node]
    change ({ x with salt := (gamma' interp S g x.salt).shape,
                     ikm := (gamma' interp S g x.ikm).shape } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2]
  · intro x h1 h2 h3 h; change Transparent (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    rw [transparent_sym] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeSym, node]
    change ({ x with key := (gamma' interp S g x.key).shape,
                     iv := (gamma' interp S g x.iv).shape,
                     msg := (gamma' interp S g x.msg).shape } : DY.SymEnc.Enc.SubF DY.Bytes).pack = x.pack
    rw [h1 h.1, h2 h.2.1, h3 h.2.2]
  · intro x h1 h; change Transparent (DY.Trunc.trunc8 x.input) at h
    rw [transparent_trunc] at h
    unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeTrunc, node]
    change ({ x with input := (gamma' interp S g x.input).shape } : DY.Trunc.Trunc8.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  · intro x h1 h; rw [transparent_var] at h
    unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeVariant, node]
    change ({ x with key := (gamma' interp S g x.key).shape } : DY.X25519.Variant.SubF DY.Bytes).pack = x.pack
    rw [h1 h]
  · intro x _ h; change Transparent (DY.PQKem.kemPk x.sk) at h; unfold Transparent at h; rw [termPred_kemPk] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemEncap] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemSS] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemRej] at h; exact False.elim h
  · intro x _ h; change Transparent (DY.Signature.vk x.sk) at h; unfold Transparent at h; rw [termPred_vk] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_sign] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrInit] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendKey] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendMsg] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_spqrChainKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_trWire] at h; exact False.elim h.1

end TransparentGamma

theorem noOpaqueInDh_randTerm (ts sz : Nat) : NoOpaqueInDh (randTerm ts sz) :=
  (termPred_rand _ ⟨ts, sz⟩).mpr trivial
theorem noOpaqueInDh_lit (b : ByteArray) : NoOpaqueInDh (DY.Literal.literalToBytes b) :=
  (termPred_lit _ { lit := b }).mpr trivial
theorem noOpaqueInDh_concat {l r : DY.Bytes} :
    NoOpaqueInDh (DY.Concat.concat l r) ↔ NoOpaqueInDh l ∧ NoOpaqueInDh r := termPred_concat _ l r
theorem noOpaqueInDh_dhPk {s : DY.Bytes} :
    NoOpaqueInDh (DY.DiffieHellman.dhPk s) ↔ NoOpaqueInDh s := termPred_dhPk _ s
theorem noOpaqueInDh_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔
      (∀ a, x.pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent x.sk) ∧
      NoOpaqueInDh x.pk ∧ NoOpaqueInDh x.sk := termPred_dh_pack _ x
theorem noOpaqueInDh_kdf {a b : DY.Bytes} :
    NoOpaqueInDh (DY.KdfExtract.kdfExtract a b) ↔ NoOpaqueInDh a ∧ NoOpaqueInDh b := termPred_kdf _ a b
theorem noOpaqueInDh_sym {k i m : DY.Bytes} :
    NoOpaqueInDh (DY.SymEnc.symEnc k i m) ↔ NoOpaqueInDh k ∧ NoOpaqueInDh i ∧ NoOpaqueInDh m :=
  termPred_sym _ k i m
theorem noOpaqueInDh_trunc {a : DY.Bytes} :
    NoOpaqueInDh (DY.Trunc.trunc8 a) ↔ NoOpaqueInDh a := termPred_trunc _ a
theorem noOpaqueInDh_var {x : DY.X25519.Variant.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.key := termPred_var _ x
theorem noOpaqueInDh_kemPk {s : DY.Bytes} :
    NoOpaqueInDh (DY.PQKem.kemPk s) ↔ NoOpaqueInDh s := termPred_kemPk _ s
theorem noOpaqueInDh_kemEncap {x : DY.PQKem.Encap.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.pk ∧ NoOpaqueInDh x.entropy := by
  unfold NoOpaqueInDh; rw [termPred_kemEncap]; simp
theorem noOpaqueInDh_kemSS {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.pk ∧ NoOpaqueInDh x.entropy := by
  unfold NoOpaqueInDh; rw [termPred_kemSS]; simp
theorem noOpaqueInDh_kemRej {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.sk ∧ NoOpaqueInDh x.cipher := termPred_kemRej _ x
theorem noOpaqueInDh_vk {s : DY.Bytes} :
    NoOpaqueInDh (DY.Signature.vk s) ↔ NoOpaqueInDh s := by
  unfold NoOpaqueInDh; rw [termPred_vk]; simp
theorem noOpaqueInDh_sign {x : DY.Signature.Sign.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.sk ∧ NoOpaqueInDh x.nonce ∧ NoOpaqueInDh x.msg :=
  termPred_sign _ x
theorem noOpaqueInDh_spqrInit {x : DY.Spqr.InitState.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.authKey ∧ NoOpaqueInDh x.params := by
  unfold NoOpaqueInDh; rw [termPred_spqrInit]; simp
theorem noOpaqueInDh_spqrSendSt {x : DY.Spqr.SendState.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.st ∧ NoOpaqueInDh x.coins := by
  unfold NoOpaqueInDh; rw [termPred_spqrSendSt]; simp
theorem noOpaqueInDh_spqrSendKey {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.st ∧ NoOpaqueInDh x.coins := by
  unfold NoOpaqueInDh; rw [termPred_spqrSendKey]; simp
theorem noOpaqueInDh_spqrSendMsg {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.st ∧ NoOpaqueInDh x.coins := by
  unfold NoOpaqueInDh; rw [termPred_spqrSendMsg]; simp
theorem noOpaqueInDh_spqrRecvSt {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.st ∧ NoOpaqueInDh x.msg := by
  unfold NoOpaqueInDh; rw [termPred_spqrRecvSt]; simp
theorem noOpaqueInDh_spqrRecvKey {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.st ∧ NoOpaqueInDh x.msg := by
  unfold NoOpaqueInDh; rw [termPred_spqrRecvKey]; simp
theorem noOpaqueInDh_spqrChainKey {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔ NoOpaqueInDh x.authKey ∧ NoOpaqueInDh x.params ∧ NoOpaqueInDh x.idx := by
  unfold NoOpaqueInDh; rw [termPred_spqrChainKey]; simp
theorem noOpaqueInDh_trWire {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    NoOpaqueInDh x.pack ↔
      NoOpaqueInDh x.senderRatchetKey ∧ NoOpaqueInDh x.ciphertext ∧ NoOpaqueInDh x.pqRatchet := by
  unfold NoOpaqueInDh; rw [termPred_trWire]; simp

theorem noOpaqueInDh_of_transparent {t : DY.Bytes} (ht : Transparent t) : NoOpaqueInDh t := by
  refine composedBytes_ind (P := fun u => Transparent u → NoOpaqueInDh u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · intro x _; exact noOpaqueInDh_randTerm _ _
  · intro x _; exact noOpaqueInDh_lit _
  · intro x h1 h2 h; change Transparent (DY.Concat.concat x.lhs x.rhs) at h
    rw [transparent_concat] at h; exact noOpaqueInDh_concat.mpr ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h; change Transparent (DY.DiffieHellman.dhPk x.sk) at h
    rw [transparent_dhPk] at h; exact noOpaqueInDh_dhPk.mpr (h1 h)
  · intro x h1 h2 h; rw [transparent_dh_pack] at h
    rw [noOpaqueInDh_dh_pack]
    refine ⟨fun a ha => ⟨?_, h.2⟩, h1 h.1, h2 h.2⟩
    have hp := h.1; rw [ha, transparent_dhPk] at hp; exact hp
  · intro x h1 h2 h; change Transparent (DY.KdfExtract.kdfExtract x.salt x.ikm) at h
    rw [transparent_kdf] at h; exact noOpaqueInDh_kdf.mpr ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h3 h; change Transparent (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    rw [transparent_sym] at h; exact noOpaqueInDh_sym.mpr ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  · intro x h1 h; change Transparent (DY.Trunc.trunc8 x.input) at h
    rw [transparent_trunc] at h; exact noOpaqueInDh_trunc.mpr (h1 h)
  · intro x h1 h; rw [transparent_var] at h; exact noOpaqueInDh_var.mpr (h1 h)
  · intro x _ h; change Transparent (DY.PQKem.kemPk x.sk) at h; unfold Transparent at h; rw [termPred_kemPk] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemEncap] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemSS] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_kemRej] at h; exact False.elim h
  · intro x _ h; change Transparent (DY.Signature.vk x.sk) at h; unfold Transparent at h; rw [termPred_vk] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_sign] at h; exact False.elim h
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrInit] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendKey] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrSendMsg] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvSt] at h; exact False.elim h.1
  · intro x _ _ h; unfold Transparent at h; rw [termPred_spqrRecvKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_spqrChainKey] at h; exact False.elim h.1
  · intro x _ _ _ h; unfold Transparent at h; rw [termPred_trWire] at h; exact False.elim h.1

theorem noOpaqueInDh_dh {a b : DY.Bytes}
    (ha : NoOpaqueInDh a) (hb : NoOpaqueInDh b)
    (htr : ∀ s, a = DY.DiffieHellman.dhPk s → Transparent s ∧ Transparent b) :
    NoOpaqueInDh (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [noOpaqueInDh_dh_pack]
    refine ⟨fun s hs => ?_, ha, hb⟩
    dsimp only at hs
    rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    obtain ⟨hts, htb⟩ := htr s.sk ha_eq
    dsimp only; split
    · rw [noOpaqueInDh_dh_pack]
      refine ⟨fun s' hs' => ?_, by change NoOpaqueInDh (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
      have hseq : s' = s.sk := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
      rw [hseq]; exact ⟨hts, htb⟩
    · rw [noOpaqueInDh_dh_pack]
      refine ⟨fun s' hs' => ?_, ?_, ?_⟩
      · have hseq : s' = b := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs')).symm
        rw [hseq]; exact ⟨htb, hts⟩
      · change NoOpaqueInDh (DY.DiffieHellman.dhPk b); rw [noOpaqueInDh_dhPk]; exact hb
      · rw [ha_eq, noOpaqueInDh_dhPk] at ha; exact ha

theorem shiftSafe_randTerm (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    (ts sz : Nat) :
    ShiftSafe interp ks g0 (randTerm ts sz) ↔
      sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64) :=
  termPred_rand _ ⟨ts, sz⟩
theorem shiftSafe_lit (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    (b : ByteArray) : ShiftSafe interp ks g0 (DY.Literal.literalToBytes b) :=
  (termPred_lit _ { lit := b }).mpr trivial
theorem shiftSafe_litOf (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    (v : HwBytes) : ShiftSafe interp ks g0 (litOf v) := shiftSafe_lit interp ks g0 _
theorem shiftSafe_concat (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {l r : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.Concat.concat l r) ↔
      ShiftSafe interp ks g0 l ∧ ShiftSafe interp ks g0 r := termPred_concat _ l r
theorem shiftSafe_dhPk (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {s : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk s) ↔ ShiftSafe interp ks g0 s := termPred_dhPk _ s
theorem shiftSafe_dh_pack (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔ ShiftSafe interp ks g0 x.pk ∧ ShiftSafe interp ks g0 x.sk := by
  unfold ShiftSafe; rw [termPred_dh_pack]; simp
theorem shiftSafe_kdf (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {a b : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.KdfExtract.kdfExtract a b) ↔
      ShiftSafe interp ks g0 a ∧ ShiftSafe interp ks g0 b := termPred_kdf _ a b
theorem shiftSafe_sym (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {k i m : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.SymEnc.symEnc k i m) ↔
      ShiftSafe interp ks g0 k ∧ ShiftSafe interp ks g0 i ∧ ShiftSafe interp ks g0 m :=
  termPred_sym _ k i m
theorem shiftSafe_trunc (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {a : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.Trunc.trunc8 a) ↔ ShiftSafe interp ks g0 a := termPred_trunc _ a
theorem shiftSafe_var (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.X25519.Variant.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔ ShiftSafe interp ks g0 x.key := termPred_var _ x
theorem shiftSafe_kemPk (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {s : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.PQKem.kemPk s) ↔
      s = randTerm 16 64 ∨
      (ShiftSafe interp ks g0 s ∧ gamma interp (bridgeSem interp ks) g0 s ≠ fillFresh 16 64) :=
  termPred_kemPk _ s
theorem shiftSafe_kemEncap (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.PQKem.Encap.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.pk ∧ ShiftSafe interp ks g0 x.entropy := by
  unfold ShiftSafe; rw [termPred_kemEncap]; simp
theorem shiftSafe_kemSS (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.pk ∧ ShiftSafe interp ks g0 x.entropy := by
  unfold ShiftSafe; rw [termPred_kemSS]; simp
theorem shiftSafe_kemRej (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      (x.sk = randTerm 16 64 ∨
        (ShiftSafe interp ks g0 x.sk ∧ gamma interp (bridgeSem interp ks) g0 x.sk ≠ fillFresh 16 64)) ∧
      ShiftSafe interp ks g0 x.cipher := termPred_kemRej _ x
theorem shiftSafe_vk (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {s : DY.Bytes} :
    ShiftSafe interp ks g0 (DY.Signature.vk s) ↔ ShiftSafe interp ks g0 s := by
  unfold ShiftSafe; rw [termPred_vk]; simp
theorem shiftSafe_sign (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Signature.Sign.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.sk ∧
      (x.nonce = randTerm 11 64 ∨ x.nonce = randTerm 17 64 ∨
        (ShiftSafe interp ks g0 x.nonce ∧
          gamma interp (bridgeSem interp ks) g0 x.nonce ≠ fillFresh 11 64 ∧
          gamma interp (bridgeSem interp ks) g0 x.nonce ≠ fillFresh 17 64)) ∧
      ShiftSafe interp ks g0 x.msg := termPred_sign _ x
theorem shiftSafe_spqrInit (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.InitState.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.authKey ∧ ShiftSafe interp ks g0 x.params := by
  unfold ShiftSafe; rw [termPred_spqrInit]; simp
theorem shiftSafe_spqrSendSt (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.SendState.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.st ∧ ShiftSafe interp ks g0 x.coins := by
  unfold ShiftSafe; rw [termPred_spqrSendSt]; simp
theorem shiftSafe_spqrSendKey (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.st ∧ ShiftSafe interp ks g0 x.coins := by
  unfold ShiftSafe; rw [termPred_spqrSendKey]; simp
theorem shiftSafe_spqrSendMsg (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.st ∧ ShiftSafe interp ks g0 x.coins := by
  unfold ShiftSafe; rw [termPred_spqrSendMsg]; simp
theorem shiftSafe_spqrRecvSt (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.st ∧ ShiftSafe interp ks g0 x.msg := by
  unfold ShiftSafe; rw [termPred_spqrRecvSt]; simp
theorem shiftSafe_spqrRecvKey (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.st ∧ ShiftSafe interp ks g0 x.msg := by
  unfold ShiftSafe; rw [termPred_spqrRecvKey]; simp
theorem shiftSafe_spqrChainKey (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.authKey ∧ ShiftSafe interp ks g0 x.params ∧ ShiftSafe interp ks g0 x.idx := by
  unfold ShiftSafe; rw [termPred_spqrChainKey]; simp
theorem shiftSafe_trWire (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    ShiftSafe interp ks g0 x.pack ↔
      ShiftSafe interp ks g0 x.senderRatchetKey ∧ ShiftSafe interp ks g0 x.ciphertext ∧
      ShiftSafe interp ks g0 x.pqRatchet := by
  unfold ShiftSafe; rw [termPred_trWire]; simp

theorem shiftSafe_dh (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost)
    {a b : DY.Bytes} (ha : ShiftSafe interp ks g0 a) (hb : ShiftSafe interp ks g0 b) :
    ShiftSafe interp ks g0 (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [shiftSafe_dh_pack]; exact ⟨ha, hb⟩
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · rw [shiftSafe_dh_pack]
      exact ⟨by change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
    · rw [shiftSafe_dh_pack]
      rw [ha_eq, shiftSafe_dhPk] at ha
      exact ⟨by change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk b); rw [shiftSafe_dhPk]; exact hb, ha⟩

theorem noRand11_17_randTerm (ts sz : Nat) :
    NoRand11_17 (randTerm ts sz) ↔ ¬ ((ts = 11 ∨ ts = 17) ∧ sz = 64) :=
  termPred_rand _ ⟨ts, sz⟩
theorem noRand11_17_lit (b : ByteArray) : NoRand11_17 (DY.Literal.literalToBytes b) :=
  (termPred_lit _ { lit := b }).mpr trivial
theorem noRand11_17_concat {l r : DY.Bytes} :
    NoRand11_17 (DY.Concat.concat l r) ↔ NoRand11_17 l ∧ NoRand11_17 r := termPred_concat _ l r
theorem noRand11_17_dhPk {s : DY.Bytes} :
    NoRand11_17 (DY.DiffieHellman.dhPk s) ↔ NoRand11_17 s := termPred_dhPk _ s
theorem noRand11_17_dh_pack {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.pk ∧ NoRand11_17 x.sk := by
  unfold NoRand11_17; rw [termPred_dh_pack]; simp
theorem noRand11_17_kdf {a b : DY.Bytes} :
    NoRand11_17 (DY.KdfExtract.kdfExtract a b) ↔ NoRand11_17 a ∧ NoRand11_17 b := termPred_kdf _ a b
theorem noRand11_17_sym {k i m : DY.Bytes} :
    NoRand11_17 (DY.SymEnc.symEnc k i m) ↔ NoRand11_17 k ∧ NoRand11_17 i ∧ NoRand11_17 m :=
  termPred_sym _ k i m
theorem noRand11_17_trunc {a : DY.Bytes} :
    NoRand11_17 (DY.Trunc.trunc8 a) ↔ NoRand11_17 a := termPred_trunc _ a
theorem noRand11_17_var {x : DY.X25519.Variant.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.key := termPred_var _ x
theorem noRand11_17_kemPk {s : DY.Bytes} :
    NoRand11_17 (DY.PQKem.kemPk s) ↔ NoRand11_17 s := termPred_kemPk _ s
theorem noRand11_17_kemEncap {x : DY.PQKem.Encap.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.pk ∧ NoRand11_17 x.entropy := by
  unfold NoRand11_17; rw [termPred_kemEncap]; simp
theorem noRand11_17_kemSS {x : DY.PQKem.SharedSecret.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.pk ∧ NoRand11_17 x.entropy := by
  unfold NoRand11_17; rw [termPred_kemSS]; simp
theorem noRand11_17_kemRej {x : DY.PQKem.RejKey.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.sk ∧ NoRand11_17 x.cipher := termPred_kemRej _ x
theorem noRand11_17_vk {s : DY.Bytes} :
    NoRand11_17 (DY.Signature.vk s) ↔ NoRand11_17 s := by
  unfold NoRand11_17; rw [termPred_vk]; simp
theorem noRand11_17_sign {x : DY.Signature.Sign.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.sk ∧ NoRand11_17 x.nonce ∧ NoRand11_17 x.msg :=
  termPred_sign _ x
theorem noRand11_17_spqrInit {x : DY.Spqr.InitState.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.authKey ∧ NoRand11_17 x.params := by
  unfold NoRand11_17; rw [termPred_spqrInit]; simp
theorem noRand11_17_spqrSendSt {x : DY.Spqr.SendState.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.st ∧ NoRand11_17 x.coins := by
  unfold NoRand11_17; rw [termPred_spqrSendSt]; simp
theorem noRand11_17_spqrSendKey {x : DY.Spqr.SendKey.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.st ∧ NoRand11_17 x.coins := by
  unfold NoRand11_17; rw [termPred_spqrSendKey]; simp
theorem noRand11_17_spqrSendMsg {x : DY.Spqr.SendMsg.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.st ∧ NoRand11_17 x.coins := by
  unfold NoRand11_17; rw [termPred_spqrSendMsg]; simp
theorem noRand11_17_spqrRecvSt {x : DY.Spqr.RecvState.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.st ∧ NoRand11_17 x.msg := by
  unfold NoRand11_17; rw [termPred_spqrRecvSt]; simp
theorem noRand11_17_spqrRecvKey {x : DY.Spqr.RecvKey.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.st ∧ NoRand11_17 x.msg := by
  unfold NoRand11_17; rw [termPred_spqrRecvKey]; simp
theorem noRand11_17_spqrChainKey {x : DY.Spqr.ChainKey.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔ NoRand11_17 x.authKey ∧ NoRand11_17 x.params ∧ NoRand11_17 x.idx := by
  unfold NoRand11_17; rw [termPred_spqrChainKey]; simp
theorem noRand11_17_trWire {x : DY.TrWire.TrWireMsg.SubF DY.Bytes} :
    NoRand11_17 x.pack ↔
      NoRand11_17 x.senderRatchetKey ∧ NoRand11_17 x.ciphertext ∧ NoRand11_17 x.pqRatchet := by
  unfold NoRand11_17; rw [termPred_trWire]; simp

theorem noRand11_17_dh {a b : DY.Bytes} (ha : NoRand11_17 a) (hb : NoRand11_17 b) :
    NoRand11_17 (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [noRand11_17_dh_pack]; exact ⟨ha, hb⟩
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · rw [noRand11_17_dh_pack]
      exact ⟨by change NoRand11_17 (DY.DiffieHellman.dhPk s.sk); rw [← ha_eq]; exact ha, hb⟩
    · rw [noRand11_17_dh_pack]
      rw [ha_eq, noRand11_17_dhPk] at ha
      exact ⟨by change NoRand11_17 (DY.DiffieHellman.dhPk b); rw [noRand11_17_dhPk]; exact hb, ha⟩

/-! ## 5. Collecting `Dh.SubF` Secret Keys (`dhSkSubterms`) -/

private def dskRand : DY.Bytes.PartialFunction DY.Random.Random (List DY.Bytes) := fun _ _ => []
private def dskLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF (List DY.Bytes) := fun _ _ => []
private def dskConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF (List DY.Bytes) :=
  fun x rec => rec x.lhs ++ rec x.rhs
private def dskDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF (List DY.Bytes) :=
  fun x rec => rec x.sk
private def dskDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF (List DY.Bytes) :=
  fun x rec =>
    (match x.pk.view? DY.DiffieHellman.DhPk.SubF with | some _ => [x.sk] | none => []) ++
    rec x.pk ++ rec x.sk
private def dskKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF (List DY.Bytes) :=
  fun x rec => rec x.salt ++ rec x.ikm
private def dskSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF (List DY.Bytes) :=
  fun x rec => rec x.key ++ rec x.iv ++ rec x.msg
private def dskTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF (List DY.Bytes) :=
  fun x rec => rec x.input
private def dskVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF (List DY.Bytes) :=
  fun x rec => rec x.key
private def dskKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF (List DY.Bytes) :=
  fun x rec => rec x.sk
private def dskKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF (List DY.Bytes) :=
  fun x rec => rec x.pk ++ rec x.entropy
private def dskKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF (List DY.Bytes) :=
  fun x rec => rec x.pk ++ rec x.entropy
private def dskKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF (List DY.Bytes) :=
  fun x rec => rec x.sk ++ rec x.cipher
private def dskVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF (List DY.Bytes) :=
  fun x rec => rec x.sk
private def dskSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF (List DY.Bytes) :=
  fun x rec => rec x.sk ++ rec x.nonce ++ rec x.msg
private def dskSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF (List DY.Bytes) :=
  fun x rec => rec x.authKey ++ rec x.params
private def dskSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF (List DY.Bytes) :=
  fun x rec => rec x.st ++ rec x.coins
private def dskSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF (List DY.Bytes) :=
  fun x rec => rec x.st ++ rec x.coins
private def dskSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF (List DY.Bytes) :=
  fun x rec => rec x.st ++ rec x.coins
private def dskSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF (List DY.Bytes) :=
  fun x rec => rec x.st ++ rec x.msg
private def dskSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF (List DY.Bytes) :=
  fun x rec => rec x.st ++ rec x.msg
private def dskSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF (List DY.Bytes) :=
  fun x rec => rec x.authKey ++ rec x.params ++ rec x.idx
private def dskTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF (List DY.Bytes) :=
  fun x rec => rec x.senderRatchetKey ++ rec x.ciphertext ++ rec x.pqRatchet

private abbrev dskLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) (List DY.Bytes) | 0 => dskLit
private abbrev dskConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) (List DY.Bytes) | 0 => dskConcat
private abbrev dskDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) (List DY.Bytes) | 0 => dskDhPk | 1 => dskDh
private abbrev dskKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) (List DY.Bytes) | 0 => dskKdf
private abbrev dskSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) (List DY.Bytes) | 0 => dskSym
private abbrev dskTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) (List DY.Bytes) | 0 => dskTrunc
private abbrev dskVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) (List DY.Bytes) | 0 => dskVar
private abbrev dskKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) (List DY.Bytes) | 0 => dskKemPk | 1 => dskKemEncap | 2 => dskKemSS | 3 => dskKemRej
private abbrev dskSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) (List DY.Bytes) | 0 => dskVk | 1 => dskSign
private abbrev dskSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) (List DY.Bytes)
  | 0 => dskSpqrInit | 1 => dskSpqrSendSt | 2 => dskSpqrSendKey | 3 => dskSpqrSendMsg
  | 4 => dskSpqrRecvSt | 5 => dskSpqrRecvKey | 6 => dskSpqrChainKey
private abbrev dskTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) (List DY.Bytes) | 0 => dskTrWire

private abbrev dskAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) (List DY.Bytes)
  | 0 => dskRand
  | 1 => DY.Bytes.PartialFunction.combine dskLitFuns
  | 2 => DY.Bytes.PartialFunction.combine dskConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine dskDhFuns
  | 4 => DY.Bytes.PartialFunction.combine dskKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine dskSymFuns
  | 6 => DY.Bytes.PartialFunction.combine dskTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine dskVarFuns
  | 8 => DY.Bytes.PartialFunction.combine dskKemFuns
  | 9 => DY.Bytes.PartialFunction.combine dskSigFuns
  | 10 => DY.Bytes.PartialFunction.combine dskSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine dskTrWireFuns

private abbrev dhSkFn : DY.Bytes.Function (List DY.Bytes) := DY.Bytes.PartialFunction.combine dskAllFuns

/-- Lists every `sk` appearing in a `Dh.SubF { pk := dhPk _, sk }` subterm of `t`. -/
def dhSkSubterms (t : DY.Bytes) : List DY.Bytes := t.rec dhSkFn

section DhSkUnfold
unseal DY.Bytes

private theorem rec_eq_dhSkFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F (List DY.Bytes)) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf dhSkFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [dhSkFn, dskAllFuns, dskLitFuns, dskConcatFuns, dskDhFuns,
        dskKdfFuns, dskSymFuns, dskTruncFuns, dskVarFuns, dskKemFuns, dskSigFuns, dskSpqrFuns,
        dskTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    dhSkSubterms (DY.BytesView.pack x) = pf x (fun y _ => dhSkSubterms y) :=
  @DY.Bytes.rec_eq _ F _ _ (List DY.Bytes) pf dhSkFn hsub x

theorem dhSkSubterms_rand (x : DY.Random.Random DY.Bytes) : dhSkSubterms x.pack = [] := rec_eq_dhSkFn dskRand x
theorem dhSkSubterms_lit (x : DY.Literal.Literal.SubF DY.Bytes) : dhSkSubterms x.pack = [] := rec_eq_dhSkFn dskLit x
theorem dhSkSubterms_concat (l r : DY.Bytes) :
    dhSkSubterms (DY.Concat.concat l r) = dhSkSubterms l ++ dhSkSubterms r :=
  rec_eq_dhSkFn dskConcat { lhs := l, rhs := r }
theorem dhSkSubterms_dhPk (s : DY.Bytes) :
    dhSkSubterms (DY.DiffieHellman.dhPk s) = dhSkSubterms s := rec_eq_dhSkFn dskDhPk { sk := s }
theorem dhSkSubterms_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    dhSkSubterms x.pack =
      (match x.pk.view? DY.DiffieHellman.DhPk.SubF with | some _ => [x.sk] | none => []) ++
        dhSkSubterms x.pk ++ dhSkSubterms x.sk := rec_eq_dhSkFn dskDh x
theorem dhSkSubterms_kdf (a b : DY.Bytes) :
    dhSkSubterms (DY.KdfExtract.kdfExtract a b) = dhSkSubterms a ++ dhSkSubterms b :=
  rec_eq_dhSkFn dskKdf { salt := a, ikm := b }
theorem dhSkSubterms_sym (k i m : DY.Bytes) :
    dhSkSubterms (DY.SymEnc.symEnc k i m) = dhSkSubterms k ++ dhSkSubterms i ++ dhSkSubterms m :=
  rec_eq_dhSkFn dskSym { key := k, iv := i, msg := m }
theorem dhSkSubterms_trunc (a : DY.Bytes) :
    dhSkSubterms (DY.Trunc.trunc8 a) = dhSkSubterms a := rec_eq_dhSkFn dskTrunc { input := a }
theorem dhSkSubterms_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.key := rec_eq_dhSkFn dskVar x
theorem dhSkSubterms_kemPk (s : DY.Bytes) :
    dhSkSubterms (DY.PQKem.kemPk s) = dhSkSubterms s := rec_eq_dhSkFn dskKemPk { sk := s }
theorem dhSkSubterms_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.pk ++ dhSkSubterms x.entropy := rec_eq_dhSkFn dskKemEncap x
theorem dhSkSubterms_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.pk ++ dhSkSubterms x.entropy := rec_eq_dhSkFn dskKemSS x
theorem dhSkSubterms_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.sk ++ dhSkSubterms x.cipher := rec_eq_dhSkFn dskKemRej x
theorem dhSkSubterms_vk (s : DY.Bytes) :
    dhSkSubterms (DY.Signature.vk s) = dhSkSubterms s := rec_eq_dhSkFn dskVk { sk := s }
theorem dhSkSubterms_sign (x : DY.Signature.Sign.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.sk ++ dhSkSubterms x.nonce ++ dhSkSubterms x.msg :=
  rec_eq_dhSkFn dskSign x
theorem dhSkSubterms_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.authKey ++ dhSkSubterms x.params := rec_eq_dhSkFn dskSpqrInit x
theorem dhSkSubterms_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.st ++ dhSkSubterms x.coins := rec_eq_dhSkFn dskSpqrSendSt x
theorem dhSkSubterms_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.st ++ dhSkSubterms x.coins := rec_eq_dhSkFn dskSpqrSendKey x
theorem dhSkSubterms_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.st ++ dhSkSubterms x.coins := rec_eq_dhSkFn dskSpqrSendMsg x
theorem dhSkSubterms_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.st ++ dhSkSubterms x.msg := rec_eq_dhSkFn dskSpqrRecvSt x
theorem dhSkSubterms_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.st ++ dhSkSubterms x.msg := rec_eq_dhSkFn dskSpqrRecvKey x
theorem dhSkSubterms_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    dhSkSubterms x.pack = dhSkSubterms x.authKey ++ dhSkSubterms x.params ++ dhSkSubterms x.idx :=
  rec_eq_dhSkFn dskSpqrChainKey x
theorem dhSkSubterms_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    dhSkSubterms x.pack =
      dhSkSubterms x.senderRatchetKey ++ dhSkSubterms x.ciphertext ++ dhSkSubterms x.pqRatchet :=
  rec_eq_dhSkFn dskTrWire x

end DhSkUnfold

/-! ## 6. 12-Theory Commutation Lemmas for `shiftTerm` / `mapRandIdx` -/

theorem mapRandIdx_bytesToLiteral (f : Nat → Nat) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (mapRandIdx f t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, mapRandIdx_view?_lit]

theorem mapRandIdx_normalizeX25519Key (f : Nat → Nat) (t : DY.Bytes) :
    mapRandIdx f (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (mapRandIdx f t) := by
  simp only [DY.X25519.normalizeX25519Key, mapRandIdx_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem mapRandIdx_x25519LowOrder (f : Nat → Nat) (t : DY.Bytes) :
    DY.X25519.x25519LowOrder (mapRandIdx f t) = DY.X25519.x25519LowOrder t := by
  unfold DY.X25519.x25519LowOrder
  rw [← mapRandIdx_normalizeX25519Key, mapRandIdx_bytesToLiteral]

theorem mapRandIdx_isCanonicalKey (f : Nat → Nat) (t : DY.Bytes) :
    DY.X25519.isCanonicalKey (mapRandIdx f t) = DY.X25519.isCanonicalKey t := by
  unfold DY.X25519.isCanonicalKey
  rw [mapRandIdx_view?_var, mapRandIdx_x25519LowOrder]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem mapRandIdx_agree (f : Nat → Nat) (pk sk : DY.Bytes) :
    mapRandIdx f (agree pk sk) = agree (mapRandIdx f pk) (mapRandIdx f sk) := by
  unfold agree
  rw [mapRandIdx_dh, mapRandIdx_normalizeX25519Key]

theorem mapRandIdx_lit_str (f : Nat → Nat) (s : String) :
    mapRandIdx f (lit s) = lit s := mapRandIdx_literalToBytes f _

theorem mapRandIdx_litByte (f : Nat → Nat) (b : UInt8) :
    mapRandIdx f (litByte b) = litByte b := mapRandIdx_literalToBytes f _

theorem mapRandIdx_encodeEC (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (encodeEC k) = encodeEC (mapRandIdx f k) := by
  simp only [encodeEC, mapRandIdx_concat, mapRandIdx_litByte]

theorem mapRandIdx_encodeKEM (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (encodeKEM k) = encodeKEM (mapRandIdx f k) := by
  simp only [encodeKEM, mapRandIdx_concat, mapRandIdx_litByte]

theorem mapRandIdx_serializedIk (f : Nat → Nat) (k : DY.Bytes) :
    mapRandIdx f (serializedIk k) = serializedIk (mapRandIdx f k) := by
  simp only [serializedIk, DY.Libsignal.PQXDH.encodeEC, mapRandIdx_concat, mapRandIdx_litByte]

theorem mapRandIdx_hmac (f : Nat → Nat) (k m : DY.Bytes) :
    mapRandIdx f (hmac k m) = hmac (mapRandIdx f k) (mapRandIdx f m) := mapRandIdx_kdf f k m

theorem mapRandIdx_hkdfBlock1 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock1 prk info) = hkdfBlock1 (mapRandIdx f prk) (mapRandIdx f info) := by
  simp only [hkdfBlock1, mapRandIdx_hmac, mapRandIdx_concat, mapRandIdx_litByte]

theorem mapRandIdx_hkdfBlock2 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock2 prk info) = hkdfBlock2 (mapRandIdx f prk) (mapRandIdx f info) := by
  simp only [hkdfBlock2, mapRandIdx_hmac, mapRandIdx_concat, mapRandIdx_hkdfBlock1, mapRandIdx_litByte]

theorem mapRandIdx_hkdfBlock3 (f : Nat → Nat) (prk info : DY.Bytes) :
    mapRandIdx f (hkdfBlock3 prk info) = hkdfBlock3 (mapRandIdx f prk) (mapRandIdx f info) := by
  simp only [hkdfBlock3, mapRandIdx_hmac, mapRandIdx_concat, mapRandIdx_hkdfBlock2, mapRandIdx_litByte]

theorem mapRandIdx_pqxdhIkm (f : Nat → Nat) (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes)
    (ss : DY.Bytes) :
    mapRandIdx f (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkm (mapRandIdx f dh1) (mapRandIdx f dh2) (mapRandIdx f dh3)
        (dh4.map (mapRandIdx f)) (mapRandIdx f ss) := by
  cases dh4 <;>
    simp [pqxdhIkm, DY.Libsignal.PQXDH.discontinuity, mapRandIdx_concat, mapRandIdx_literalToBytes]

@[expose] def shiftHandshakeKeys (L₀ Δ : Nat) (k : HandshakeKeys) : HandshakeKeys :=
  { rk := shiftTerm L₀ Δ k.rk, ck := shiftTerm L₀ Δ k.ck, pqr := shiftTerm L₀ Δ k.pqr }

@[expose] def shiftRecvChain (L₀ Δ : Nat) (c : RecvChain) : RecvChain :=
  { c with ratchetKey := shiftTerm L₀ Δ c.ratchetKey, chainKey := shiftTerm L₀ Δ c.chainKey }

@[expose] def shiftDRState (L₀ Δ : Nat) (st : DRState) : DRState :=
  { st with
    myIk := shiftTerm L₀ Δ st.myIk
    peerIk := shiftTerm L₀ Δ st.peerIk
    rk := shiftTerm L₀ Δ st.rk
    dhs := shiftTerm L₀ Δ st.dhs
    cks := shiftTerm L₀ Δ st.cks
    sid := shiftTerm L₀ Δ st.sid
    recv := st.recv.map (shiftRecvChain L₀ Δ) }

@[expose] def shiftTRState (L₀ Δ : Nat) (st : TRState) : TRState :=
  { toDRState := shiftDRState L₀ Δ st.toDRState
    spqr := shiftTerm L₀ Δ st.spqr }

@[expose] def shiftSessionInfo (L₀ Δ : Nat) (s : SessionInfo) : SessionInfo :=
  { s with sid := shiftTerm L₀ Δ s.sid }

@[expose] def shiftTRSignalMsg (L₀ Δ : Nat) (msg : TRSignalMsg) : TRSignalMsg :=
  { wire := shiftTerm L₀ Δ msg.wire
    mac := shiftTerm L₀ Δ msg.mac
    version := msg.version
    ratchetKey := shiftTerm L₀ Δ msg.ratchetKey
    counter := msg.counter
    ciphertext := shiftTerm L₀ Δ msg.ciphertext
    pqRatchet := shiftTerm L₀ Δ msg.pqRatchet }

theorem shiftTerm_pqxdhKdf (L₀ Δ : Nat) (ikm : DY.Bytes) :
    shiftHandshakeKeys L₀ Δ (pqxdhKdf ikm) = pqxdhKdf (shiftTerm L₀ Δ ikm) := by
  simp [shiftHandshakeKeys, shiftTerm, pqxdhKdf, DY.Libsignal.TripleRatchet.zeroSalt,
    DY.Libsignal.PQXDH.pqxdhLabel, mapRandIdx_hmac, mapRandIdx_hkdfBlock1, mapRandIdx_hkdfBlock2,
    mapRandIdx_hkdfBlock3, mapRandIdx_lit_str, mapRandIdx_literalToBytes]

theorem mapRandIdx_kdfRk (f : Nat → Nat) (rk dhOut : DY.Bytes) :
    (mapRandIdx f (kdfRk rk dhOut).1, mapRandIdx f (kdfRk rk dhOut).2) =
      kdfRk (mapRandIdx f rk) (mapRandIdx f dhOut) := by
  simp [kdfRk, mapRandIdx_hmac, mapRandIdx_hkdfBlock1, mapRandIdx_hkdfBlock2, mapRandIdx_lit_str]

theorem mapRandIdx_createChain (f : Nat → Nat) (rk theirPk ourSk : DY.Bytes) :
    (mapRandIdx f (createChain rk theirPk ourSk).1,
     mapRandIdx f (createChain rk theirPk ourSk).2) =
      createChain (mapRandIdx f rk) (mapRandIdx f theirPk) (mapRandIdx f ourSk) := by
  simp only [createChain, mapRandIdx_kdfRk, mapRandIdx_agree]

theorem mapRandIdx_kdfCk (f : Nat → Nat) (ck : DY.Bytes) :
    (mapRandIdx f (kdfCk ck).1, mapRandIdx f (kdfCk ck).2) = kdfCk (mapRandIdx f ck) := by
  simp [kdfCk, mapRandIdx_hmac, mapRandIdx_litByte]

theorem mapRandIdx_chainKeyAt (f : Nat → Nat) (ck : DY.Bytes) :
    ∀ n, mapRandIdx f (chainKeyAt ck n) = chainKeyAt (mapRandIdx f ck) n
  | 0 => rfl
  | n + 1 => by
    simp only [chainKeyAt]
    rw [mapRandIdx_chainKeyAt f _ n]
    have h1 := congrArg Prod.fst (mapRandIdx_kdfCk f ck)
    dsimp only at h1; rw [h1]

theorem mapRandIdx_trMsgKeys (f : Nat → Nat) (pqSalt seed : DY.Bytes) :
    ({ cipherKey := mapRandIdx f (trMsgKeys pqSalt seed).cipherKey
       macKey := mapRandIdx f (trMsgKeys pqSalt seed).macKey
       iv := mapRandIdx f (trMsgKeys pqSalt seed).iv } : MessageKeys) =
      trMsgKeys (mapRandIdx f pqSalt) (mapRandIdx f seed) := by
  simp [trMsgKeys, mapRandIdx_hmac, mapRandIdx_hkdfBlock1, mapRandIdx_hkdfBlock2,
    mapRandIdx_hkdfBlock3, mapRandIdx_lit_str]

theorem mapRandIdx_computeMac (f : Nat → Nat) (macKey senderIk receiverIk wire : DY.Bytes) :
    mapRandIdx f (computeMac macKey senderIk receiverIk wire) =
      computeMac (mapRandIdx f macKey) (mapRandIdx f senderIk) (mapRandIdx f receiverIk)
        (mapRandIdx f wire) := by
  simp only [computeMac, hmac, mapRandIdx_trunc, mapRandIdx_kdf, mapRandIdx_concat]

theorem mapRandIdx_trHonestWireMsg (f : Nat → Nat) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) :
    mapRandIdx f (trHonestWireMsg rk c pc ct pq) =
      trHonestWireMsg (mapRandIdx f rk) c pc (mapRandIdx f ct) (mapRandIdx f pq) :=
  mapRandIdx_trWire f _

theorem mapRandIdx_spqrEmptyMsg (f : Nat → Nat) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (mapRandIdx f t) = DY.Spqr.spqrEmptyMsg t := by
  unfold DY.Spqr.spqrEmptyMsg; rw [mapRandIdx_bytesToLiteral]

theorem mapRandIdx_spqrParamsDir? (f : Nat → Nat) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (mapRandIdx f t) = DY.Spqr.spqrParamsDir? t := by
  unfold DY.Spqr.spqrParamsDir?; rw [mapRandIdx_bytesToLiteral]

theorem mapRandIdx_spqrSend (f : Nat → Nat) (st coins : DY.Bytes) :
    (mapRandIdx f (DY.Spqr.spqrSend st coins).1,
     mapRandIdx f (DY.Spqr.spqrSend st coins).2.1,
     mapRandIdx f (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (mapRandIdx f st) (mapRandIdx f coins) := by
  simp only [DY.Spqr.spqrSend, mapRandIdx_spqrSendSt, mapRandIdx_spqrSendMsg,
    mapRandIdx_view?_spqrInit]
  cases st.view? DY.Spqr.InitState.SubF with
  | none =>
    simp only [Option.map_none, mapRandIdx_spqrSendKey]
  | some x =>
    simp only [Option.map_some, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrIndexTerm,
      mapRandIdx_spqrChainKey, mapRandIdx_literalToBytes]

theorem mapRandIdx_spqrRecv (f : Nat → Nat) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (mapRandIdx f r.1, mapRandIdx f r.2)) =
      DY.Spqr.spqrRecv (mapRandIdx f st) (mapRandIdx f msg) idx := by
  simp only [DY.Spqr.spqrRecv, mapRandIdx_spqrEmptyMsg, mapRandIdx_view?_spqrInit]
  split
  · rfl
  · cases st.view? DY.Spqr.InitState.SubF with
    | none =>
      simp only [Option.map_none, Option.map_some, mapRandIdx_spqrRecvSt, mapRandIdx_spqrRecvKey]
    | some x =>
      simp only [Option.map_some, mapRandIdx_spqrParamsDir?]
      cases DY.Spqr.spqrParamsDir? x.params with
      | none => rfl
      | some dir =>
        simp only [Option.map_some, mapRandIdx_spqrRecvSt]
        split
        · simp [DY.Spqr.zeroKey, mapRandIdx_literalToBytes]
        · simp [DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrDirectionParams,
            DY.Spqr.encodeSpqrIndexTerm, mapRandIdx_spqrChainKey, mapRandIdx_literalToBytes]

theorem shiftTerm_parseTrSignalMsg_of_mac_length8 (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hlen : (shiftTerm L₀ Δ msg.mac).length = 8) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) := by
  unfold parseTrSignalMsg at hp ⊢
  rcases hsplit : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hp; cases hp
  · rw [hsplit] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp
      injection hp with hmsg
      subst hmsg
      have hcat : DY.Concat.concat wire mac = t :=
        DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsplit
      rw [← hcat]; unfold shiftTerm; rw [mapRandIdx_concat]
      have hsub : (DY.Concat.concat (mapRandIdx (shiftIdx L₀ Δ) wire)
            (mapRandIdx (shiftIdx L₀ Δ) mac)).length - DY.Trunc.trunc8Length =
          (mapRandIdx (shiftIdx L₀ Δ) wire).length := by
        rw [DY.Concat.length_concat]; change _ + (shiftTerm L₀ Δ mac).length - _ = _
        rw [hlen]; unfold DY.Trunc.trunc8Length; omega
      rw [hsub, DY.Concat.split_concat]
      unfold DY.TrWire.trWireMsgFields? at hwf
      dsimp only [bind, Option.bind, DY.TrWire.trWireMsgFields?]
      rw [mapRandIdx_view?_trWire, hwf]
      rfl

theorem shiftTerm_parseTrSignalMsg_of_computeMac (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    {mk sIk rIk w : DY.Bytes}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : msg.mac = computeMac mk sIk rIk w) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp (by
    rw [hmac]; unfold shiftTerm; rw [mapRandIdx_computeMac, length_computeMac])

theorem shiftTerm_parseTrSignalMsg_of_trunc8_kdf (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) := by
  obtain ⟨a, b, hu⟩ := hmac
  exact shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp (by
    rw [hu]; unfold shiftTerm; rw [mapRandIdx_trunc, mapRandIdx_kdf, length_trunc8, length_kdfExtract]; rfl)

theorem shiftTerm_parseTrSignalMsg_of_litOf (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    {v : HwBytes}
    (hp : parseTrSignalMsg t = some msg)
    (hlit : msg.mac = litOf v) (hlen : v.length = 8) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp (by
    rw [hlit]; unfold shiftTerm; rw [mapRandIdx_litOf,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd.length_litOf, hlen])

theorem shiftTerm_symDec (L₀ Δ : Nat) {k iv ct : DY.Bytes}
    (hk : DhNormalized k) (hiv : DhNormalized iv) (hct : DhNormalized ct) :
    (DY.SymEnc.symDec k iv ct).map (shiftTerm L₀ Δ) =
      DY.SymEnc.symDec (shiftTerm L₀ Δ k) (shiftTerm L₀ Δ iv) (shiftTerm L₀ Δ ct) := by
  simp only [DY.SymEnc.symDec, shiftTerm, mapRandIdx_view?_symEnc]
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp; rw [← hp] at hct
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hct
    rw [dhNormalized_sym] at hct
    simp only [Option.map_some]
    by_cases h1 : k = x.key ∧ iv = x.iv
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, Option.map_some]; rfl
    · have h2 : ¬ (shiftTerm L₀ Δ k = shiftTerm L₀ Δ x.key ∧
                   shiftTerm L₀ Δ iv = shiftTerm L₀ Δ x.iv) := by
        rintro ⟨he1, he2⟩
        exact h1 ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hk hct.1 he1,
                  shiftTerm_inj_of_dhNormalized L₀ Δ hiv hct.2.1 he2⟩
      simp only [shiftTerm] at h2
      simp only [h1, h2, ↓reduceIte, Option.map_none]

theorem shiftTerm_kemDecap (L₀ Δ : Nat) {sk ct : DY.Bytes}
    (hsk : DhNormalized sk) (hct : DhNormalized ct) :
    (DY.PQKem.kemDecap sk ct : Option DY.Bytes).map (shiftTerm L₀ Δ) =
      DY.PQKem.kemDecap (shiftTerm L₀ Δ sk) (shiftTerm L₀ Δ ct) := by
  simp only [DY.PQKem.kemDecap, shiftTerm, mapRandIdx_view?_kemEncap]
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp, dhNormalized_kemEncap] at hct
    simp only [Option.map_some, mapRandIdx_view?_kemPk]
    cases hpk : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rfl
    | some p =>
      have hp2 := DY.Bytes.pack_view? DY.PQKem.Pk.SubF x.pk
      rw [hpk] at hp2
      have hpsk : DhNormalized p.sk := by
        have h1 := hct.1; rw [← hp2] at h1
        change DhNormalized (DY.PQKem.kemPk p.sk) at h1
        exact dhNormalized_kemPk.mp h1
      simp only [Option.map_some]
      by_cases h1 : sk = p.sk
      · simp only [h1, ↓reduceIte, Option.map_some]
        exact congrArg some (mapRandIdx_kemSS (shiftIdx L₀ Δ) { pk := x.pk, entropy := x.entropy })
      · have h2 : shiftTerm L₀ Δ sk ≠ shiftTerm L₀ Δ p.sk :=
          fun heq => h1 (shiftTerm_inj_of_dhNormalized L₀ Δ hsk hpsk heq)
        simp only [shiftTerm] at h2
        simp only [h1, h2, ↓reduceIte, Option.map_none]

theorem shiftTerm_verify (L₀ Δ : Nat) {vk msg sig : DY.Bytes}
    (hvk : DhNormalized vk) (hmsg : DhNormalized msg) (hsig : DhNormalized sig) :
    DY.Signature.verify (shiftTerm L₀ Δ vk) (shiftTerm L₀ Δ msg) (shiftTerm L₀ Δ sig) =
      DY.Signature.verify vk msg sig := by
  simp only [DY.Signature.verify]
  have hvs : (shiftTerm L₀ Δ sig).view? DY.Signature.Sign.SubF =
      (sig.view? DY.Signature.Sign.SubF).map (fun x =>
        { sk := shiftTerm L₀ Δ x.sk, nonce := shiftTerm L₀ Δ x.nonce, msg := shiftTerm L₀ Δ x.msg }) :=
    mapRandIdx_view?_sign (shiftIdx L₀ Δ) sig
  rw [hvs]
  cases hv : sig.view? DY.Signature.Sign.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF sig
    rw [hv] at hp; rw [← hp, dhNormalized_sign] at hsig
    simp only [Option.map_some]
    have hm : (shiftTerm L₀ Δ msg = shiftTerm L₀ Δ x.msg) ↔ (msg = x.msg) :=
      ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hmsg hsig.2.2, congrArg (shiftTerm L₀ Δ)⟩
    have hv' : (shiftTerm L₀ Δ vk = DY.Signature.vk (shiftTerm L₀ Δ x.sk)) ↔
        (vk = DY.Signature.vk x.sk) := by
      unfold shiftTerm; rw [← mapRandIdx_vk]
      exact ⟨shiftTerm_inj_of_dhNormalized L₀ Δ hvk (dhNormalized_vk.mpr hsig.1),
             congrArg (shiftTerm L₀ Δ)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, hm]
    exact and_congr_right fun _ => hv'

/-! ### Serialization Commutation (`LocalState PQXDHState`) -/

private theorem mapRandIdx_concatPrefixes (f : Nat → Nat) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      mapRandIdx f (_root_.Comparse.concatPrefixes ps tail) =
        _root_.Comparse.concatPrefixes (ps.map (mapRandIdx f)) (mapRandIdx f tail)
  | [], tail => by simp [concatPrefixes_nil]
  | p :: ps, tail => by
    simp only [concatPrefixes_cons, List.map_cons, mapRandIdx_concat,
      mapRandIdx_concatPrefixes f ps tail]

private theorem mapRandIdx_bool_serialize (f : Nat → Nat) (b : Bool) :
    ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b).map
        (mapRandIdx f) =
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser]; simp [mapRandIdx_literalToBytes]

private theorem mapRandIdx_slowNat_serialize (f : Nat → Nat) :
    ∀ n : Nat,
      ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n).map
          (mapRandIdx f) =
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n
  | 0 => by rw [slowNat_serialize_zero]; exact mapRandIdx_bool_serialize f false
  | n + 1 => by
    rw [slowNat_serialize_succ, List.map_append, mapRandIdx_bool_serialize,
      mapRandIdx_slowNat_serialize f n]

private theorem mapRandIdx_slowString_serialize (f : Nat → Nat) (s : String) :
    ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s).map
        (mapRandIdx f) =
      (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s := by
  rw [slowString_serialize_eq, List.map_append, List.map_singleton, mapRandIdx_slowNat_serialize,
    mapRandIdx_literalToBytes]

theorem shiftTerm_serialize_localPQXDH (L₀ Δ : Nat)
    (ls : DY.PersistentLocalState.LocalState PQXDHState) :
    shiftTerm L₀ Δ (DY.Comparse.serialize ls : DY.Bytes) =
      DY.Comparse.serialize
        ({ ls with state := { ls.state with sk := shiftTerm L₀ Δ ls.state.sk } } :
          DY.PersistentLocalState.LocalState PQXDHState) := by
  rw [serialize_local_pqxdh_eq_bridge ls, serialize_local_pqxdh_eq_bridge]
  change mapRandIdx (shiftIdx L₀ Δ) _ = _
  rw [mapRandIdx_concatPrefixes]
  congr 1
  simp only [List.map_append, mapRandIdx_slowString_serialize, mapRandIdx_bool_serialize]

/-! ## 7. `shiftGhost` -/

/-- Lifts a legacy ghost `g0` onto `setupTraceN ks` (`baseLen + extraDelta`):
- setup timestamps `ts < L₀` agree with `g0` except `{(11,64), (16,64), (17,64)}`, which read
  `ks.fresh`;
- extra setup timestamps `L₀ ≤ ts < L₀ + Δ` read `ks.fresh`;
- post-setup timestamps `ts ≥ L₀ + Δ` read `g0.σ (ts - Δ)`;
- `addr` recovers legacy `g0.addr` via `unshiftTerm L₀ Δ`. -/
@[expose] def shiftGhost (ks : KeygenSetup) (L₀ Δ : Nat) (g0 : Ghost) : Ghost where
  σ ts sz :=
    if ts < L₀ then
      if (ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64 then ks.fresh ts sz else g0.σ ts sz
    else if ts < L₀ + Δ then ks.fresh ts sz
    else g0.σ (ts - Δ) sz
  addr t := g0.addr (unshiftTerm L₀ Δ t)

theorem shiftGhost_sigma_shiftIdx (ks : KeygenSetup) {L₀ Δ ts sz : Nat} (g0 : Ghost)
    (hne : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    (shiftGhost ks L₀ Δ g0).σ (shiftIdx L₀ Δ ts) sz = g0.σ ts sz := by
  unfold shiftGhost shiftIdx
  dsimp only
  by_cases hlt : ts < L₀
  · simp only [hlt, ↓reduceIte, hne]
  · have h1 : ¬ (ts + Δ < L₀) := by omega
    have h2 : ¬ (ts + Δ < L₀ + Δ) := by omega
    simp only [hlt, h1, h2, ↓reduceIte, Nat.add_sub_cancel]

theorem shiftGhost_addr_shiftTerm (ks : KeygenSetup) (L₀ Δ : Nat) (g0 : Ghost)
    {t : DY.Bytes} (hd : DhNormalized t) :
    (shiftGhost ks L₀ Δ g0).addr (shiftTerm L₀ Δ t) = g0.addr t := by
  dsimp only [shiftGhost]
  rw [unshiftTerm_shiftTerm L₀ Δ hd]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
