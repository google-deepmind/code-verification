/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthSend.Wire -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.StateSizePure

/-!
# SPQR V1 `StatePbOooBounded` and Polynomial Codec Weight Bounds

Lifts `SpqrOooBounded` to `StatePbOooBounded` across `decodeState`, tracks chain params across
decoding/updates, and relates raw polynomial encoder/decoder sizes to their decoded weights.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPureB

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.TRREF.SpqrSemOf
open Symbolic.Swarm.TRREF.GrowthRecv
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open CryptoVerification.SpqrV1.ProtoRepr

/-- `SpqrOooBounded` lifted to decoded `PqRatchetStatePB`. -/
@[expose] def StatePbOooBounded {V1StatePB : Type} (statePb : PqRatchetStatePB V1StatePB) : Prop :=
  (∀ c ∈ statePb.chain, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
  (∀ v ∈ statePb.versionNegotiation, ∀ p ∈ v.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000)

theorem statePbOooBounded_of_decodeState (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st : Bytes) (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB) (hb : SpqrOooBounded st)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb) :
    StatePbOooBounded statePb := by
  unfold decodeState at hdec; split at hdec
  · injection hdec with hst; subst hst; exact ⟨(by intro c hc; cases hc), (by intro v hv; cases hv)⟩
  · dsimp only [spqrDepsWithMac] at hdec
    cases hp : Proto.decodeState st with
    | error _ => simp [hp] at hdec
    | ok rawSt => rw [hp] at hdec; dsimp only at hdec; injection hdec with hst; subst hst; exact hb rawSt hp

theorem chain_new_params (hkdf : HkdfFn) (k : Bytes) (dir : Direction) (params : ChainParamsPB) (c : Chain)
    (h : Chain.new hkdf k dir params = .ok c) : c.params = params := by
  unfold Chain.new at h; injection h with hc; subst hc; rfl

theorem chainFromVersionNegotiation_params (hkdf : HkdfFn) (vn : VersionNegotiationPB) (c : Chain)
    (h : chainFromVersionNegotiation hkdf vn = .ok c) : vn.chainParams = some c.params := by
  unfold chainFromVersionNegotiation at h
  cases hd : Direction.fromI32? vn.direction with
  | none => simp [hd, Bind.bind, Except.bind] at h
  | some dir =>
    cases hp : vn.chainParams with
    | none => simp [hd, hp, Bind.bind, Except.bind] at h
    | some params =>
      simp only [hd, hp, Bind.bind, Except.bind] at h
      rw [chain_new_params hkdf vn.authKey dir params c h]

theorem chain_fromPb_params (pb : ChainPB) (c : Chain) (h : Chain.fromPb pb = .ok c) : pb.params = some c.params := by
  unfold Chain.fromPb at h
  cases hd : Direction.fromI32? pb.direction with
  | none => simp [hd, Bind.bind, Except.bind] at h
  | some dir =>
    cases hl : Chain.linksFromPb pb.links with
    | error _ => simp [hd, hl, Bind.bind, Except.bind] at h
    | ok links =>
      cases hp : pb.params with
      | none => simp [hd, hl, hp, Bind.bind, Except.bind] at h
      | some params => simp only [hd, hl, hp, Bind.bind, Except.bind] at h; injection h with hc; subst hc; rfl

theorem chain_addEpoch_params (hkdf : HkdfFn) (c0 : Chain) (es : EpochSecret) (c1 : Chain)
    (h : c0.addEpoch hkdf es = .ok c1) : c1.params = c0.params := by
  unfold Chain.addEpoch at h; split at h; · contradiction
  · split at h; · contradiction
    · injection h with hc; subst hc; rfl

@[scoped simp] theorem chain_intoPb_params (c : Chain) : c.intoPb.params = some c.params := rfl

@[scoped simp] theorem pure_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) : (pure x >>= f) = f x := rfl
@[scoped simp] theorem ok_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl
@[scoped simp] theorem except_mapError_eq_ok_iff {ε ε' α : Type} {f : ε → ε'}
    {m : Except ε α} {a : α} : m.mapError f = .ok a ↔ m = .ok a := by cases m <;> simp [Except.mapError]
@[scoped simp] theorem liftSpqrPanic_eq_ok {α : Type} {r : Except SpqrPanic α} {v : α} :
    liftSpqrPanic r = .ok v ↔ r = .ok v := by cases r <;> simp [liftSpqrPanic]
@[scoped simp] theorem statesResult_ofPanic_eq_ok {ε α : Type} [ToStatesPanic ε]
    {r : Except ε α} {v : α} : StatesResult.ofPanic r = .ok v ↔ r = .ok v := by
  cases r <;> simp [StatesResult.ofPanic]

theorem rawOptAuth_eq_optAuthWeight : ∀ (o : Option ProtoAuthenticator), optRaw rawAuth o = optAuthWeight o
  | none => rfl
  | some _ => rfl

theorem sum_map_add_const (xs : List Bytes) (c : Nat) :
    (xs.map (fun b => b.length + c)).sum = bytesSum xs + c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, bytesSum_cons, List.length_cons, Nat.mul_succ, ih]; omega

theorem polyEncoder_fromPb_raw_le_weight {pb : PolynomialEncoder} {enc : PolyEncoder}
    (h : PolyEncoder.fromPb (pbToProtoPolyEncoder pb) = .ok (.ok enc)) :
    rawPolyEnc pb ≤ encWeight pb + 352 := by
  unfold PolyEncoder.fromPb at h; split at h
  · split at h
    · simp [pure, Except.pure] at h
    · split at h
      · simp [pure, Except.pure] at h
      · rename_i h1 h2 h3
        have hpts : pb.pts.length = 16 := by simpa [pbToProtoPolyEncoder, NUM_POLYS, CHUNK_SIZE, bne_iff_ne] using h3
        have hpolys : pb.polys.length = 0 := by
          cases hpol : pb.polys with | nil => rfl | cons _ _ => simp [pbToProtoPolyEncoder, hpol] at h2
        simp only [rawPolyEnc, encWeight, sum_map_add_const, hpts, hpolys]; omega
  · split at h
    · rename_i h1 h2
      have hpts : pb.pts.length = 0 := by
        cases hpt : pb.pts with | nil => rfl | cons _ _ => simp [pbToProtoPolyEncoder, hpt] at h1
      have hpolys : pb.polys.length = 16 := by simpa [pbToProtoPolyEncoder, NUM_POLYS, CHUNK_SIZE, beq_iff_eq] using h2
      simp only [rawPolyEnc, encWeight, sum_map_add_const, hpts, hpolys]; omega
    · simp [pure, Except.pure] at h

theorem encoderFromPbStateDecode_raw_le_weight {pb? : Option PolynomialEncoder} {enc : PolyEncoder}
    (h : encoderFromPbStateDecode spqrPolyApi pb? = .ok enc) :
    rawPolyEnc (protoPolyEncoderToPb enc.intoPb) ≤ optEncWeight pb? + 352 := by
  have hraw := encoderFromPbStateDecode_raw_le h
  unfold encoderFromPbStateDecode spqrPolyApi at h
  cases pb? with
  | none => contradiction
  | some pb =>
    dsimp only [] at h; rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    have h1' := except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h1)
    cases res with
    | error _ => contradiction
    | ok enc' =>
      have hinj := Except.ok.inj h2; subst hinj
      have hpb := polyEncoder_fromPb_raw_le_weight h1'
      simp only [optRaw_some, optEncWeight, optWeight] at hraw ⊢; omega

theorem polyDecoder_fromPb_raw_le_weight {pb : PolynomialDecoder} {dec : PolyDecoder}
    (h : PolyDecoder.fromPb (pbToProtoPolyDecoder pb) = .ok (.ok dec)) :
    rawPolyDec pb ≤ decWeight pb + 352 := by
  unfold PolyDecoder.fromPb at h; split at h
  · simp [pure, Except.pure] at h
  · rename_i h1
    have hpts : pb.pts.length = 16 := by simpa [pbToProtoPolyDecoder, NUM_POLYS, CHUNK_SIZE, bne_iff_ne] using h1
    simp only [rawPolyDec, decWeight, sum_map_add_const, hpts]; omega

theorem decoderFromPbStateDecode_raw_le_weight {pb? : Option PolynomialDecoder} {dec : PolyDecoder}
    (h : decoderFromPbStateDecode spqrPolyApi pb? = .ok dec) :
    rawPolyDec (protoPolyDecoderToPb dec.intoPb) ≤ optDecWeight pb? + 352 := by
  have hraw := (decoderFromPbStateDecode_raw_le h).1
  unfold decoderFromPbStateDecode spqrPolyApi at h
  cases pb? with
  | none => contradiction
  | some pb =>
    dsimp only [] at h; rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    have h1' := except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h1)
    cases res with
    | error _ => contradiction
    | ok dec' =>
      have hinj := Except.ok.inj h2; subst hinj
      have hpb := polyDecoder_fromPb_raw_le_weight h1'
      simp only [optRaw_some, optDecWeight, optWeight] at hraw ⊢; omega

end Symbolic.Swarm.TRREF.GrowthRecvPureB
