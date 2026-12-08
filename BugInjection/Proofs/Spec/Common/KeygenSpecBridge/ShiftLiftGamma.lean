/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Exact `gamma'` Preservation Under `+Δ` Shift (`KeygenSpecBridge.ShiftLiftGamma`)

Proves that shifting a legacy term `t` via `shiftTerm L₀ Δ` under `shiftGhost ks L₀ Δ g0` and
`realOpaqueSem interp` preserves the concrete evaluation of `gamma' interp (bridgeSem interp ks) g0`:

1. `gamma_shiftTerm`: exact byte equality (`gamma`);
2. `dhNormalized_gamma'_shape` and `gamma'_shape_shiftTerm`: exact shape commutation, even when
   `DY.DiffieHellman.dh` canonical ordering flips under `+Δ`;
3. `gamma'_memo_shiftTerm`: every memo entry of `gamma' ... (shiftTerm L₀ Δ t)` is either
   - `(M1)` the `shiftTerm`-image of a legacy memo entry `(y.1, y.2.1, y.2.2)` with `DhNormalized`
     term & shape,
   - `(M2)` the Bob last-resort Kyber seed leaf `(randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)`, or
   - `(M3)` a flipped `dhPk (shiftTerm L₀ Δ b)` public-key entry for some `b ∈ dhSkSubterms t`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcEncryptSymbol sha256CompressFunction torsionShift
   x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics clamp gamma gamma' litOf node ofByteArray opaqueNode
   pubBytes randTerm spqrKeyNode trWireBytes variantBytes)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup keygenLrKyberNonce keygenLrKyberSeed keygenSpkNonce realKemDecap realKemPk
   realOpaqueSem realXeddsaSignSym)
open Symbolic.BugInjection (fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem bridgeSem_spqr_eq_realOpaqueSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind rec_eq_concretizeAll)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe Transparent dhNormalized_concat dhNormalized_dh
   dhNormalized_dhPk dhNormalized_dh_pack dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk
   dhNormalized_kemRej dhNormalized_kemSS dhNormalized_lit dhNormalized_litOf dhNormalized_mapRandIdx
   dhNormalized_randTerm dhNormalized_sign dhNormalized_spqrChainKey dhNormalized_spqrInit
   dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt dhNormalized_spqrSendKey dhNormalized_spqrSendMsg
   dhNormalized_spqrSendSt dhNormalized_sym dhNormalized_trWire dhNormalized_trunc dhNormalized_var
   dhNormalized_vk dhSkSubterms dhSkSubterms_concat dhSkSubterms_dhPk dhSkSubterms_dh_pack
   dhSkSubterms_kdf dhSkSubterms_kemEncap dhSkSubterms_kemPk dhSkSubterms_kemRej dhSkSubterms_kemSS
   dhSkSubterms_lit dhSkSubterms_rand dhSkSubterms_sign dhSkSubterms_spqrChainKey
   dhSkSubterms_spqrInit dhSkSubterms_spqrRecvKey dhSkSubterms_spqrRecvSt dhSkSubterms_spqrSendKey
   dhSkSubterms_spqrSendMsg dhSkSubterms_spqrSendSt dhSkSubterms_sym dhSkSubterms_trWire
   dhSkSubterms_trunc dhSkSubterms_var dhSkSubterms_vk gamma'_shape_of_transparent mapRandIdx mapRandIdx_concat
   mapRandIdx_dhPk mapRandIdx_dh_pack mapRandIdx_kdf mapRandIdx_kemEncap mapRandIdx_kemPk
   mapRandIdx_kemRej mapRandIdx_kemSS mapRandIdx_lit mapRandIdx_litOf mapRandIdx_rand
   mapRandIdx_randTerm mapRandIdx_sign mapRandIdx_spqrChainKey mapRandIdx_spqrInit
   mapRandIdx_spqrRecvKey mapRandIdx_spqrRecvSt mapRandIdx_spqrSendKey mapRandIdx_spqrSendMsg
   mapRandIdx_spqrSendSt mapRandIdx_sym mapRandIdx_trWire mapRandIdx_trunc mapRandIdx_var
   mapRandIdx_view?_dhPk mapRandIdx_vk noOpaqueInDh_concat noOpaqueInDh_dhPk noOpaqueInDh_dh_pack
   noOpaqueInDh_kdf noOpaqueInDh_kemEncap noOpaqueInDh_kemPk noOpaqueInDh_kemRej
   noOpaqueInDh_kemSS noOpaqueInDh_sign noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit
   noOpaqueInDh_spqrRecvKey noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey
   noOpaqueInDh_spqrSendMsg noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire
   noOpaqueInDh_trunc noOpaqueInDh_var noOpaqueInDh_vk noRand11_17_concat noRand11_17_dhPk
   noRand11_17_dh_pack noRand11_17_kdf noRand11_17_kemEncap noRand11_17_kemPk noRand11_17_kemRej
   noRand11_17_kemSS noRand11_17_randTerm noRand11_17_sign noRand11_17_spqrChainKey
   noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt noRand11_17_spqrSendKey
   noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym noRand11_17_trWire
   noRand11_17_trunc noRand11_17_var noRand11_17_vk shiftGhost shiftGhost_addr_shiftTerm
   shiftGhost_sigma_shiftIdx shiftIdx shiftIdx_of_lt shiftTerm shiftSafe_concat shiftSafe_dhPk
   shiftSafe_dh_pack shiftSafe_kdf shiftSafe_kemEncap shiftSafe_kemPk shiftSafe_kemRej
   shiftSafe_kemSS shiftSafe_randTerm shiftSafe_sign shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_sym shiftSafe_trWire shiftSafe_trunc shiftSafe_var shiftSafe_vk
   transparent_dhPk transparent_dh_pack transparent_mapRandIdx)

private theorem fillFresh_11_ne_17 : fillFresh 11 64 ≠ fillFresh 17 64 := by decide

private theorem shiftGhost_11 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 11 64 = keygenSpkNonce ks.coinsB := by
  have hlt : 11 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem shiftGhost_16 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 16 64 = keygenLrKyberSeed ks.coinsB := by
  have hlt : 16 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem shiftGhost_17 (ks : KeygenSetup) {L₀ Δ : Nat} (g0 : Ghost) (hL0 : 18 ≤ L₀) :
    (shiftGhost ks L₀ Δ g0).σ 17 64 = keygenLrKyberNonce ks.coinsB := by
  have hlt : 17 < L₀ := by omega
  simp [shiftGhost, hlt, KeygenSetup.fresh]

private theorem not_dhPk {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {x : F DY.Bytes} {a : DY.Bytes} (ha : DY.BytesView.pack x = DY.DiffieHellman.dhPk a)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.DhPk.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) : False :=
  DY.BytesView.pack_ne_pack_of_proj_none (y := ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes)) ha h

/-! ## 1. 23-Constructor Unfolding Equations for `gamma'` -/

section GammaUnfold
unseal DY.Bytes

private theorem gamma'_rand (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Random.Random DY.Bytes) :
    gamma' interp S g x.pack =
      if x.size = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ x.timestamp x.size) x.pack x.pack [] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g) x]; rfl

private theorem gamma'_randTerm (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then { bytes := [], shape := litOf [], memo := [] }
      else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := gamma'_rand interp S g ⟨ts, sz⟩

private theorem gamma'_lit (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma' interp S g x.pack = node (ofByteArray x.lit) x.pack x.pack [] := by
  unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit x]; rfl

private theorem gamma'_concat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Concat.Concat.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let l := gamma' interp S g x.lhs; let r := gamma' interp S g x.rhs
      node (l.bytes ++ r.bytes) x.pack ({ x with lhs := l.shape, rhs := r.shape }).pack [l, r] := by
  unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat x]; rfl

private theorem gamma'_dhPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk
      node ((interp x25519PublicKeySymbol [clamp s.bytes]).getD []) x.pack ({ x with sk := s.shape }).pack [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp) x]; rfl

private theorem gamma'_dhPk_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (sk : DY.Bytes) :
    gamma' interp S g (DY.DiffieHellman.dhPk sk) =
      let s := gamma' interp S g sk
      node (pubBytes interp s.bytes) (DY.DiffieHellman.dhPk sk) (DY.DiffieHellman.dhPk s.shape) [s] :=
  gamma'_dhPk interp S g { sk }

private theorem gamma'_dh (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let s := gamma' interp S g x.sk
      node ((interp x25519AgreementSymbol [clamp s.bytes, p.bytes]).getD []) x.pack
        ({ x with pk := p.shape, sk := s.shape }).pack [p, s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp) x]; rfl

private theorem gamma'_kdf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.salt; let b := gamma' interp S g x.ikm
      node (ByteSpecs.hmacWith (sha256CompressFunction interp) a.bytes b.bytes) x.pack
        ({ x with salt := a.shape, ikm := b.shape }).pack [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp) x]; rfl

private theorem gamma'_sym (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key; let i := gamma' interp S g x.iv; let m := gamma' interp S g x.msg
      node ((interp aesCbcEncryptSymbol [m.bytes, k.bytes, i.bytes.take 16]).getD []) x.pack
        ({ x with key := k.shape, iv := i.shape, msg := m.shape }).pack [k, i, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp) x]; rfl

private theorem gamma'_trunc (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.input
      node (a.bytes.take 8) x.pack ({ x with input := a.shape }).pack [a] := by
  unfold gamma'; rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc x]; rfl

private theorem gamma'_var (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let k := gamma' interp S g x.key
      node (variantBytes (torsionShift interp k.bytes x.torsion) x.variation) x.pack ({ x with key := k.shape }).pack [k] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp) x]; rfl

private theorem gamma'_kemPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.Pk.SubF DY.Bytes) :
    gamma' interp S g x.pack = let s := gamma' interp S g x.sk; opaqueNode (S.kemPk s.bytes) [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemPk S) x]; rfl

private theorem gamma'_kemEncap (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [p.bytes, e.bytes]).getD []).take 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp) x]; rfl

private theorem gamma'_kemSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let p := gamma' interp S g x.pk; let e := gamma' interp S g x.entropy
      if e.bytes.length = 32 then
        node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [p.bytes, e.bytes]).getD []).drop 1568)
          x.pack ({ x with pk := p.shape, entropy := e.shape }).pack [p, e]
      else opaqueNode [] [p, e] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S) x]; rfl

private theorem gamma'_kemRej (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; let c := gamma' interp S g x.cipher
      node (S.kemDecap s.bytes c.bytes) x.pack ({ x with sk := s.shape, cipher := c.shape }).pack [s, c] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemRej S) x]; rfl

private theorem gamma'_vk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Signature.Vk.SubF DY.Bytes) :
    gamma' interp S g x.pack = let s := gamma' interp S g x.sk; opaqueNode (S.vk s.bytes) [s] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVk S) x]; rfl

private theorem gamma'_sign (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let s := gamma' interp S g x.sk; let n := gamma' interp S g x.nonce; let m := gamma' interp S g x.msg
      opaqueNode (S.sign s.bytes n.bytes m.bytes) [s, n, m] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSign S) x]; rfl

private theorem gamma'_spqrInit (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey; let p := gamma' interp S g x.params
      opaqueNode (S.init a.bytes p.bytes) [a, p] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S) x]; rfl

private theorem gamma'_spqrSendSt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      opaqueNode (S.sendState a.bytes b.bytes) [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S) x]; rfl

private theorem gamma'_spqrSendKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      spqrKeyNode (S.sendKey a.bytes b.bytes) [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S) x]; rfl

private theorem gamma'_spqrSendMsg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.coins
      opaqueNode (S.sendMsg a.bytes b.bytes) [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S) x]; rfl

private theorem gamma'_spqrRecvSt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.msg
      opaqueNode (S.recvState a.bytes b.bytes) [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S) x]; rfl

private theorem gamma'_spqrRecvKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.st; let b := gamma' interp S g x.msg
      spqrKeyNode (S.recvKey a.bytes b.bytes) [a, b] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey S) x]; rfl

private theorem gamma'_spqrChainKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma' interp S g x.pack =
      let a := gamma' interp S g x.authKey; let p := gamma' interp S g x.params; let i := gamma' interp S g x.idx
      spqrKeyNode (S.chainKey a.bytes p.bytes i.bytes) [a, p, i] := by
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S) x]; rfl

private theorem gamma'_trWire (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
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
  unfold gamma'; rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeTrWire g) x]; rfl

end GammaUnfold

/-! ## 2. Exact `gamma` (`bytes`) Preservation -/

private theorem gamma_shiftTerm_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64) (t : DY.Bytes) :
    (DhNormalized t → ShiftSafe interp ks g0 t →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t) =
        gamma interp (bridgeSem interp ks) g0 t) ∧
    (∀ a, t = DY.DiffieHellman.dhPk a → DhNormalized a → ShiftSafe interp ks g0 a →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a) =
        gamma interp (bridgeSem interp ks) g0 a) := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hspqr := bridgeSem_spqr_eq_realOpaqueSem interp ks
  refine composedBytes_ind
    (P := fun u =>
      (DhNormalized u → ShiftSafe interp ks g0 u →
        gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u) ∧
      (∀ a, u = DY.DiffieHellman.dhPk a → DhNormalized a → ShiftSafe interp ks g0 a →
        gamma interp SN gN (shiftTerm L₀ Δ a) = gamma interp S0 g0 a))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x
    refine ⟨fun _ hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change ShiftSafe interp ks g0 (randTerm x.timestamp x.size) at hs; rw [shiftSafe_randTerm] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_rand]; unfold gamma; rw [gamma'_randTerm, gamma'_rand]
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, node]; exact shiftGhost_sigma_shiftIdx ks g0 (hs.resolve_left h0)
  -- 2. Literal
  · intro x
    refine ⟨fun _ _ => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_lit]; unfold gamma; rw [gamma'_lit, gamma'_lit]
  -- 3. Concat
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.Concat.concat x.lhs x.rhs) at hd; rw [dhNormalized_concat] at hd
    change ShiftSafe interp ks g0 (DY.Concat.concat x.lhs x.rhs) at hs; rw [shiftSafe_concat] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat x.lhs x.rhs)) = _
    rw [mapRandIdx_concat]
    change (gamma' interp SN gN ({ lhs := shiftTerm L₀ Δ x.lhs, rhs := shiftTerm L₀ Δ x.rhs } : DY.Concat.Concat.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_concat, gamma'_concat]; dsimp only [node]
    exact congrArg₂ (· ++ ·) (ih1.1 hd.1 hs.1) (ih2.1 hd.2 hs.2)
  -- 4. DhPk
  · intro x ih
    refine ⟨fun hd hs => ?_, fun a ha hda hsa => ?_⟩
    · change DhNormalized (DY.DiffieHellman.dhPk x.sk) at hd; rw [dhNormalized_dhPk] at hd
      change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk x.sk) at hs; rw [shiftSafe_dhPk] at hs
      change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk x.sk)) = _
      rw [mapRandIdx_dhPk]; unfold gamma; rw [gamma'_dhPk_eq, gamma'_dhPk]; dsimp only [node, pubBytes]
      exact congrArg (fun v => (interp x25519PublicKeySymbol [clamp v]).getD []) (ih.1 hd hs)
    · have heq : x.sk = a := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp ha)
      subst heq; exact ih.1 hda hsa
  -- 5. Dh
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_dh_pack] at hd; rw [shiftSafe_dh_pack] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_dh_pack]; simp only [DY.DiffieHellman.dh, mapRandIdx_view?_dhPk]
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      dsimp only [Option.map_none]; unfold gamma; rw [gamma'_dh, gamma'_dh]; dsimp only [node]
      rw [show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pk)).bytes = _ from ih1.1 hd.2.1 hs.1,
          show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.sk)).bytes = _ from ih2.1 hd.2.2 hs.2]; rfl
    | some p =>
      have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk; rw [hv] at hp; exact hp.symm
      have hd_p : DhNormalized p.sk := by have h1 := hd.2.1; rw [hpk_eq, dhNormalized_dhPk] at h1; exact h1
      have hs_p : ShiftSafe interp ks g0 p.sk := by have h1 := hs.1; rw [hpk_eq, shiftSafe_dhPk] at h1; exact h1
      have h_a := ih1.2 p.sk hpk_eq hd_p hs_p
      have h_b := ih2.1 hd.2.2 hs.2
      simp only [Option.map_some]; split
      · unfold gamma; rw [gamma'_dh, gamma'_dh, hpk_eq, gamma'_dhPk, gamma'_dhPk_eq]; dsimp only [node, pubBytes]
        change (interp x25519AgreementSymbol [clamp (gamma interp SN gN (shiftTerm L₀ Δ x.sk)),
          (interp x25519PublicKeySymbol [clamp (gamma interp SN gN (shiftTerm L₀ Δ p.sk))]).getD []]).getD [] = _
        rw [h_a, h_b]; rfl
      · unfold gamma; rw [gamma'_dh, gamma'_dh, hpk_eq, gamma'_dhPk, gamma'_dhPk_eq]; dsimp only [node, pubBytes]
        change (interp x25519AgreementSymbol [clamp (gamma interp SN gN (shiftTerm L₀ Δ p.sk)),
          (interp x25519PublicKeySymbol [clamp (gamma interp SN gN (shiftTerm L₀ Δ x.sk))]).getD []]).getD [] = _
        rw [h_a, h_b]
        exact congrArg (·.getD []) (hLaws.x25519_agreement_commutes (clamp (gamma interp S0 g0 p.sk)) (clamp (gamma interp S0 g0 x.sk)))
  -- 6. KdfExtract
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at hd; rw [dhNormalized_kdf] at hd
    change ShiftSafe interp ks g0 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs; rw [shiftSafe_kdf] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.KdfExtract.kdfExtract x.salt x.ikm)) = _
    rw [mapRandIdx_kdf]
    change (gamma' interp SN gN ({ salt := shiftTerm L₀ Δ x.salt, ikm := shiftTerm L₀ Δ x.ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_kdf, gamma'_kdf]; dsimp only [node]
    exact congrArg₂ (ByteSpecs.hmacWith (sha256CompressFunction interp)) (ih1.1 hd.1 hs.1) (ih2.1 hd.2 hs.2)
  -- 7. SymEnc
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hd; rw [dhNormalized_sym] at hd
    change ShiftSafe interp ks g0 (DY.SymEnc.symEnc x.key x.iv x.msg) at hs; rw [shiftSafe_sym] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.SymEnc.symEnc x.key x.iv x.msg)) = _
    rw [mapRandIdx_sym]
    change (gamma' interp SN gN ({ key := shiftTerm L₀ Δ x.key, iv := shiftTerm L₀ Δ x.iv, msg := shiftTerm L₀ Δ x.msg } : DY.SymEnc.Enc.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_sym, gamma'_sym]; dsimp only [node]
    rw [show (gamma' interp SN gN (shiftTerm L₀ Δ x.key)).bytes = _ from ih1.1 hd.1 hs.1,
        show (gamma' interp SN gN (shiftTerm L₀ Δ x.iv)).bytes = _ from ih2.1 hd.2.1 hs.2.1,
        show (gamma' interp SN gN (shiftTerm L₀ Δ x.msg)).bytes = _ from ih3.1 hd.2.2 hs.2.2]; rfl
  -- 8. Trunc8
  · intro x ih
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.Trunc.trunc8 x.input) at hd; rw [dhNormalized_trunc] at hd
    change ShiftSafe interp ks g0 (DY.Trunc.trunc8 x.input) at hs; rw [shiftSafe_trunc] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Trunc.trunc8 x.input)) = _
    rw [mapRandIdx_trunc]
    change (gamma' interp SN gN ({ input := shiftTerm L₀ Δ x.input } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_trunc, gamma'_trunc]; dsimp only [node]
    exact congrArg (List.take 8) (ih.1 hd hs)
  -- 9. X25519 Variant
  · intro x ih
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_var] at hd; rw [shiftSafe_var] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_var]; unfold gamma; rw [gamma'_var, gamma'_var]; dsimp only [node]
    rw [show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.key)).bytes = _ from ih.1 hd hs]; rfl
  -- 10. PQKem Pk
  · intro x ih
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.PQKem.kemPk x.sk) at hd; rw [dhNormalized_kemPk] at hd
    change ShiftSafe interp ks g0 (DY.PQKem.kemPk x.sk) at hs; rw [shiftSafe_kemPk] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.PQKem.kemPk x.sk)) = _
    rw [mapRandIdx_kemPk]
    change (gamma' interp SN gN ({ sk := shiftTerm L₀ Δ x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_kemPk, gamma'_kemPk]; dsimp only [opaqueNode]
    change realKemPk (gamma interp SN gN (shiftTerm L₀ Δ x.sk)) =
      realKemPk (if gamma interp (bridgeSem interp ks) g0 x.sk = fillFresh 16 64 then
        keygenLrKyberSeed ks.coinsB else gamma interp (bridgeSem interp ks) g0 x.sk)
    rcases hs with hxsk | ⟨hs_sk, hne16⟩
    · rw [hxsk]
      change realKemPk (gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (randTerm 16 64))) = _
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
      unfold gamma; rw [gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, gN, shiftGhost_16 ks g0 hL0, h16]
    · rw [ih.1 hd hs_sk]; simp only [S0, hne16, ↓reduceIte]
  -- 11-12. PQKem Encap / SharedSecret
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_kemEncap] at hd; rw [shiftSafe_kemEncap] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_kemEncap]; unfold gamma; rw [gamma'_kemEncap, gamma'_kemEncap]; dsimp only
    rw [show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pk)).bytes = (gamma' interp S0 g0 x.pk).bytes from ih1.1 hd.1 hs.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes from ih2.1 hd.2 hs.2]
    by_cases hlen : (gamma' interp S0 g0 x.entropy).bytes.length = 32 <;> simp only [hlen, ↓reduceIte, node, opaqueNode]
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_kemSS] at hd; rw [shiftSafe_kemSS] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_kemSS]; unfold gamma; rw [gamma'_kemSS, gamma'_kemSS]; dsimp only
    rw [show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pk)).bytes = (gamma' interp S0 g0 x.pk).bytes from ih1.1 hd.1 hs.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes from ih2.1 hd.2 hs.2]
    by_cases hlen : (gamma' interp S0 g0 x.entropy).bytes.length = 32 <;> simp only [hlen, ↓reduceIte, node, opaqueNode]
  -- 13. PQKem RejKey
  · intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_kemRej] at hd; rw [shiftSafe_kemRej] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_kemRej]; unfold gamma; rw [gamma'_kemRej, gamma'_kemRej]; dsimp only [node]
    change realKemDecap (gamma interp SN gN (shiftTerm L₀ Δ x.sk)) (gamma interp SN gN (shiftTerm L₀ Δ x.cipher)) =
      realKemDecap (if gamma interp (bridgeSem interp ks) g0 x.sk = fillFresh 16 64 then
        keygenLrKyberSeed ks.coinsB else gamma interp (bridgeSem interp ks) g0 x.sk) (gamma interp S0 g0 x.cipher)
    rw [ih2.1 hd.2 hs.2]
    rcases hs.1 with hxsk | ⟨hs_sk, hne16⟩
    · rw [hxsk]
      change realKemDecap (gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (randTerm 16 64))) _ = _
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
      unfold gamma; rw [gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, gN, shiftGhost_16 ks g0 hL0, h16]
    · rw [ih1.1 hd.1 hs_sk]; simp only [S0, hne16, ↓reduceIte]
  -- 14. Signature Vk
  · intro x ih
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.Signature.vk x.sk) at hd; rw [dhNormalized_vk] at hd
    change ShiftSafe interp ks g0 (DY.Signature.vk x.sk) at hs; rw [shiftSafe_vk] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Signature.vk x.sk)) = _
    rw [mapRandIdx_vk]
    change (gamma' interp SN gN ({ sk := shiftTerm L₀ Δ x.sk } : DY.Signature.Vk.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_vk, gamma'_vk]; dsimp only [opaqueNode, SN, S0, realOpaqueSem, bridgeSem]
    exact congrArg (pubBytes interp) (ih.1 hd hs)
  -- 15. Signature Sign
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_sign] at hd; rw [shiftSafe_sign] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_sign]
    change (gamma' interp SN gN
      ({ sk := mapRandIdx (shiftIdx L₀ Δ) x.sk, nonce := mapRandIdx (shiftIdx L₀ Δ) x.nonce,
         msg := mapRandIdx (shiftIdx L₀ Δ) x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack).bytes = _
    unfold gamma; rw [gamma'_sign, gamma'_sign]; dsimp only [opaqueNode]
    change realXeddsaSignSym (gamma interp SN gN (shiftTerm L₀ Δ x.sk))
        (gamma interp SN gN (shiftTerm L₀ Δ x.nonce)) (gamma interp SN gN (shiftTerm L₀ Δ x.msg)) =
      realXeddsaSignSym (gamma interp S0 g0 x.sk)
        (if gamma interp (bridgeSem interp ks) g0 x.nonce = fillFresh 11 64 then keygenSpkNonce ks.coinsB
         else if gamma interp (bridgeSem interp ks) g0 x.nonce = fillFresh 17 64 then keygenLrKyberNonce ks.coinsB
         else gamma interp (bridgeSem interp ks) g0 x.nonce) (gamma interp S0 g0 x.msg)
    rw [ih1.1 hd.1 hs.1, ih3.1 hd.2.2 hs.2.2]
    rcases hs.2.1 with h11x | h17x | ⟨hs_n, hne11, hne17⟩
    · rw [h11x]
      change realXeddsaSignSym _ (gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (randTerm 11 64))) _ = _
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 11 < L₀)]
      unfold gamma; rw [gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, gN, shiftGhost_11 ks g0 hL0, h11]
    · rw [h17x]
      change realXeddsaSignSym _ (gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (randTerm 17 64))) _ = _
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 17 < L₀)]
      unfold gamma; rw [gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, gN, shiftGhost_17 ks g0 hL0, h17, fillFresh_11_ne_17.symm]
    · rw [ih2.1 hd.2.1 hs_n]; simp only [S0, hne11, hne17, ↓reduceIte]
  -- 16-23: 7 SPQR constructors + TrWire
  rotate_right 1
  -- 23. TrWire
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; rw [dhNormalized_trWire] at hd; rw [shiftSafe_trWire] at hs
    have haddr := shiftGhost_addr_shiftTerm ks L₀ Δ g0 hd_all
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_trWire]; unfold gamma; rw [gamma'_trWire, gamma'_trWire]; dsimp only [node]
    have hpack_eq : ({ x with
        senderRatchetKey := mapRandIdx (shiftIdx L₀ Δ) x.senderRatchetKey,
        ciphertext := mapRandIdx (shiftIdx L₀ Δ) x.ciphertext,
        pqRatchet := mapRandIdx (shiftIdx L₀ Δ) x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack = shiftTerm L₀ Δ x.pack := (mapRandIdx_trWire (shiftIdx L₀ Δ) x).symm
    rw [hpack_eq, haddr,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.senderRatchetKey)).bytes = _ from ih1.1 hd.1 hs.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.ciphertext)).bytes = _ from ih2.1 hd.2.1 hs.2.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pqRatchet)).bytes = _ from ih3.1 hd.2.2 hs.2.2]; rfl
  -- 22. Spqr ChainKey
  rotate_right 1
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_spqrChainKey] at hd; rw [shiftSafe_spqrChainKey] at hs
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    rw [mapRandIdx_spqrChainKey]; unfold gamma; rw [gamma'_spqrChainKey, gamma'_spqrChainKey]
    dsimp only [spqrKeyNode, opaqueNode]
    rw [hspqr.2.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.authKey)).bytes = _ from ih1.1 hd.1 hs.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.params)).bytes = _ from ih2.1 hd.2.1 hs.2.1,
        show (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.idx)).bytes = _ from ih3.1 hd.2.2 hs.2.2]; rfl
  -- 16-21. Binary SPQR constructors
  all_goals
    intro x ih1 ih2
    refine ⟨fun hd hs => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    first | rw [dhNormalized_spqrInit, shiftSafe_spqrInit] at *
          | rw [dhNormalized_spqrSendSt, shiftSafe_spqrSendSt] at *
          | rw [dhNormalized_spqrSendKey, shiftSafe_spqrSendKey] at *
          | rw [dhNormalized_spqrSendMsg, shiftSafe_spqrSendMsg] at *
          | rw [dhNormalized_spqrRecvSt, shiftSafe_spqrRecvSt] at *
          | rw [dhNormalized_spqrRecvKey, shiftSafe_spqrRecvKey] at *
    change gamma interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack) = _
    first | rw [mapRandIdx_spqrInit] | rw [mapRandIdx_spqrSendSt] | rw [mapRandIdx_spqrSendKey]
          | rw [mapRandIdx_spqrSendMsg] | rw [mapRandIdx_spqrRecvSt] | rw [mapRandIdx_spqrRecvKey]
    unfold gamma
    first | (rw [gamma'_spqrInit, gamma'_spqrInit]; dsimp only [opaqueNode]; rw [hspqr.1])
          | (rw [gamma'_spqrSendSt, gamma'_spqrSendSt]; dsimp only [opaqueNode]; rw [hspqr.2.2.1])
          | (rw [gamma'_spqrSendKey, gamma'_spqrSendKey]; dsimp only [spqrKeyNode, opaqueNode]; rw [hspqr.2.2.2.1])
          | (rw [gamma'_spqrSendMsg, gamma'_spqrSendMsg]; dsimp only [opaqueNode]; rw [hspqr.2.2.2.2.1])
          | (rw [gamma'_spqrRecvSt, gamma'_spqrRecvSt]; dsimp only [opaqueNode]; rw [hspqr.2.2.2.2.2.1])
          | (rw [gamma'_spqrRecvKey, gamma'_spqrRecvKey]; dsimp only [spqrKeyNode, opaqueNode]; rw [hspqr.2.2.2.2.2.2.1])
    have h1 := ih1.1 hd.1 hs.1; have h2 := ih2.1 hd.2 hs.2
    unfold gamma shiftTerm at h1 h2; rw [h1, h2]

/-- Exact `gamma` (`bytes`) preservation under `shiftTerm L₀ Δ` and `shiftGhost ks L₀ Δ g0`. -/
theorem gamma_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hs : ShiftSafe interp ks g0 t) :
    gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t) =
      gamma interp (bridgeSem interp ks) g0 t :=
  (gamma_shiftTerm_aux hLaws hL0 h11 h16 h17 t).1 hd hs

/-! ## 3. Exact `shape` Normalization and Commutation -/

theorem gamma'_shape_view?_dhPk_none (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (hv : t.view? DY.DiffieHellman.DhPk.SubF = none) :
    (gamma' interp S g t).shape.view? DY.DiffieHellman.DhPk.SubF = none := by
  refine composedBytes_ind
    (P := fun u => u.view? DY.DiffieHellman.DhPk.SubF = none →
      (gamma' interp S g u).shape.view? DY.DiffieHellman.DhPk.SubF = none)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hv
  rotate_left 3
  · intro x _ h; rw [DY.BytesView.view_pack] at h; cases h
  all_goals
    intros
    first | rw [gamma'_rand] | rw [gamma'_lit] | rw [gamma'_concat] | rw [gamma'_dh]
          | rw [gamma'_kdf] | rw [gamma'_sym] | rw [gamma'_trunc] | rw [gamma'_var]
          | rw [gamma'_kemPk] | rw [gamma'_kemEncap] | rw [gamma'_kemSS] | rw [gamma'_kemRej]
          | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
          | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
          | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey] | rw [gamma'_trWire]
    try dsimp only
    all_goals try split
    all_goals exact DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF _

theorem dhNormalized_gamma'_shape (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) :
    DhNormalized (gamma' interp S g t).shape := by
  refine composedBytes_ind
    (P := fun u => DhNormalized u → NoOpaqueInDh u → DhNormalized (gamma' interp S g u).shape)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd hno
  · intro x _ _; rw [gamma'_rand]; split
    · exact dhNormalized_litOf []
    · exact dhNormalized_randTerm _ _
  · intro x _ _; rw [gamma'_lit]; exact dhNormalized_lit x.lit
  · intro x ih1 ih2 hd hno
    change DhNormalized (DY.Concat.concat x.lhs x.rhs) at hd; rw [dhNormalized_concat] at hd
    change NoOpaqueInDh (DY.Concat.concat x.lhs x.rhs) at hno; rw [noOpaqueInDh_concat] at hno
    rw [gamma'_concat]; exact dhNormalized_concat.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  · intro x ih hd hno
    change DhNormalized (DY.DiffieHellman.dhPk x.sk) at hd; rw [dhNormalized_dhPk] at hd
    change NoOpaqueInDh (DY.DiffieHellman.dhPk x.sk) at hno; rw [noOpaqueInDh_dhPk] at hno
    rw [gamma'_dhPk]; exact dhNormalized_dhPk.mpr (ih hd hno)
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [gamma'_dh]; dsimp only [node]; rw [dhNormalized_dh_pack]
    refine ⟨fun s hs => ?_, ih1 hd.2.1 hno.2.1, ih2 hd.2.2 hno.2.2⟩
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone := gamma'_shape_view?_dhPk_none interp S g hv
      dsimp only at hs; rw [hs] at hnone
      change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view? DY.DiffieHellman.DhPk.SubF = none at hnone
      rw [DY.BytesView.view_pack] at hnone; cases hnone
    | some p =>
      have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk; rw [hv] at hp; exact hp.symm
      obtain ⟨hta, htsk⟩ := hno.1 p.sk hpk_eq
      have hsh_pk : (gamma' interp S g x.pk).shape = DY.DiffieHellman.dhPk p.sk := by
        rw [hpk_eq]; exact gamma'_shape_of_transparent interp S g (transparent_dhPk.mpr hta)
      have hsh_sk := gamma'_shape_of_transparent interp S g htsk
      rw [hsh_pk] at hs
      have hseq : p.sk = s := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)
      rw [hsh_sk, ← hseq]; exact hd.1 p.sk hpk_eq
  · intro x ih1 ih2 hd hno
    change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at hd; rw [dhNormalized_kdf] at hd
    change NoOpaqueInDh (DY.KdfExtract.kdfExtract x.salt x.ikm) at hno; rw [noOpaqueInDh_kdf] at hno
    rw [gamma'_kdf]; exact dhNormalized_kdf.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  · intro x ih1 ih2 ih3 hd hno
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hd; rw [dhNormalized_sym] at hd
    change NoOpaqueInDh (DY.SymEnc.symEnc x.key x.iv x.msg) at hno; rw [noOpaqueInDh_sym] at hno
    rw [gamma'_sym]; exact dhNormalized_sym.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2.1 hno.2.1, ih3 hd.2.2 hno.2.2⟩
  · intro x ih hd hno
    change DhNormalized (DY.Trunc.trunc8 x.input) at hd; rw [dhNormalized_trunc] at hd
    change NoOpaqueInDh (DY.Trunc.trunc8 x.input) at hno; rw [noOpaqueInDh_trunc] at hno
    rw [gamma'_trunc]; exact dhNormalized_trunc.mpr (ih hd hno)
  · intro x ih hd hno
    rw [dhNormalized_var] at hd; rw [noOpaqueInDh_var] at hno; rw [gamma'_var]; exact dhNormalized_var.mpr (ih hd hno)
  · intro _ _ _ _; rw [gamma'_kemPk]; exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemEncap] at hd; rw [noOpaqueInDh_kemEncap] at hno; rw [gamma'_kemEncap]; dsimp only; split
    · exact dhNormalized_kemEncap.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
    · exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemSS] at hd; rw [noOpaqueInDh_kemSS] at hno; rw [gamma'_kemSS]; dsimp only; split
    · exact dhNormalized_kemSS.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
    · exact dhNormalized_litOf _
  · intro x ih1 ih2 hd hno
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno; rw [gamma'_kemRej]
    exact dhNormalized_kemRej.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2 hno.2⟩
  rotate_right 1
  · intro x ih1 ih2 ih3 hd hno
    rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno; rw [gamma'_trWire]
    exact dhNormalized_trWire.mpr ⟨ih1 hd.1 hno.1, ih2 hd.2.1 hno.2.1, ih3 hd.2.2 hno.2.2⟩
  all_goals
    intros
    first | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
          | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
          | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey]
    exact dhNormalized_litOf _

private theorem shape_shift_of_opaque {interp : ExternInterpretation} {S0 SN : OpaqueSymbolSemantics}
    {L₀ Δ : Nat} {g0 gN : Ghost} {t : DY.Bytes}
    (h1 : (gamma' interp SN gN (shiftTerm L₀ Δ t)).shape = litOf (gamma interp SN gN (shiftTerm L₀ Δ t)))
    (h2 : (gamma' interp S0 g0 t).shape = litOf (gamma interp S0 g0 t))
    (hbyte : gamma interp SN gN (shiftTerm L₀ Δ t) = gamma interp S0 g0 t) :
    (gamma' interp SN gN (shiftTerm L₀ Δ t)).shape = shiftTerm L₀ Δ (gamma' interp S0 g0 t).shape := by
  rw [h1, h2, hbyte]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) _).symm

/-- Exact `shape` commutation under `shiftTerm L₀ Δ` (holds identically even when `dh` flips). -/
theorem gamma'_shape_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hs : ShiftSafe interp ks g0 t) :
    (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape =
      shiftTerm L₀ Δ (gamma' interp (bridgeSem interp ks) g0 t).shape := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hgam : ∀ {u}, DhNormalized u → ShiftSafe interp ks g0 u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu
  refine composedBytes_ind
    (P := fun u => DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u →
      (gamma' interp SN gN (shiftTerm L₀ Δ u)).shape =
        shiftTerm L₀ Δ (gamma' interp S0 g0 u).shape)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hd hno hs
  -- 1. Random
  · intro x _ _ _
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_rand, gamma'_randTerm, gamma'_rand]
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) []).symm
    · simp only [h0, ↓reduceIte, node]; exact (mapRandIdx_rand (shiftIdx L₀ Δ) x).symm
  -- 2. Literal
  · intro x _ _ _
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_lit, gamma'_lit, gamma'_lit]; dsimp only [node]; exact (mapRandIdx_lit (shiftIdx L₀ Δ) x).symm
  -- 3. Concat
  · intro x ih1 ih2 hd hno hs
    change DhNormalized (DY.Concat.concat x.lhs x.rhs) at hd; rw [dhNormalized_concat] at hd
    change NoOpaqueInDh (DY.Concat.concat x.lhs x.rhs) at hno; rw [noOpaqueInDh_concat] at hno
    change ShiftSafe interp ks g0 (DY.Concat.concat x.lhs x.rhs) at hs; rw [shiftSafe_concat] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat x.lhs x.rhs))).shape = _
    rw [mapRandIdx_concat]
    change (gamma' interp SN gN ({ lhs := shiftTerm L₀ Δ x.lhs, rhs := shiftTerm L₀ Δ x.rhs } : DY.Concat.Concat.SubF DY.Bytes).pack).shape = _
    rw [gamma'_concat, gamma'_concat]; dsimp only [node]
    change DY.Concat.concat _ _ = mapRandIdx (shiftIdx L₀ Δ) (DY.Concat.concat _ _)
    rw [mapRandIdx_concat, ih1 hd.1 hno.1 hs.1, ih2 hd.2 hno.2 hs.2]; rfl
  -- 4. DhPk
  · intro x ih hd hno hs
    change DhNormalized (DY.DiffieHellman.dhPk x.sk) at hd; rw [dhNormalized_dhPk] at hd
    change NoOpaqueInDh (DY.DiffieHellman.dhPk x.sk) at hno; rw [noOpaqueInDh_dhPk] at hno
    change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk x.sk) at hs; rw [shiftSafe_dhPk] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk x.sk))).shape = _
    rw [mapRandIdx_dhPk, gamma'_dhPk_eq, gamma'_dhPk]; dsimp only [node]
    change DY.DiffieHellman.dhPk (gamma' interp SN gN (shiftTerm L₀ Δ x.sk)).shape = mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk _)
    rw [mapRandIdx_dhPk, ih hd hno hs]; rfl
  -- 5. Dh
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno; rw [shiftSafe_dh_pack] at hs
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone_sh := gamma'_shape_view?_dhPk_none interp S0 g0 hv
      have hnone_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF = none := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
      have hnone_shs : (shiftTerm L₀ Δ (gamma' interp S0 g0 x.pk).shape).view? DY.DiffieHellman.DhPk.SubF = none := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hnone_sh]; rfl
      change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
      rw [mapRandIdx_dh_pack]
      change (gamma' interp SN gN (DY.DiffieHellman.dh (shiftTerm L₀ Δ x.pk) (shiftTerm L₀ Δ x.sk))).shape = _
      simp only [DY.DiffieHellman.dh, hnone_s]; rw [gamma'_dh, gamma'_dh]; dsimp only [node]
      change ({ pk := _, sk := _ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
      rw [mapRandIdx_dh_pack]
      change _ = DY.DiffieHellman.dh (shiftTerm L₀ Δ (gamma' interp S0 g0 x.pk).shape) (shiftTerm L₀ Δ (gamma' interp S0 g0 x.sk).shape)
      simp only [DY.DiffieHellman.dh, hnone_shs]; rw [ih1 hd.2.1 hno.2.1 hs.1, ih2 hd.2.2 hno.2.2 hs.2]
    | some p =>
      have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk; rw [hv] at hp; exact hp.symm
      obtain ⟨hta, htsk⟩ := hno.1 p.sk hpk_eq
      have htx : Transparent x.pack := transparent_dh_pack.mpr ⟨by rw [hpk_eq]; exact transparent_dhPk.mpr hta, htsk⟩
      have htx' : Transparent (shiftTerm L₀ Δ x.pack) := transparent_mapRandIdx (shiftIdx L₀ Δ) htx
      rw [gamma'_shape_of_transparent interp SN gN htx', gamma'_shape_of_transparent interp S0 g0 htx]
  -- 6. KdfExtract
  · intro x ih1 ih2 hd hno hs
    change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at hd; rw [dhNormalized_kdf] at hd
    change NoOpaqueInDh (DY.KdfExtract.kdfExtract x.salt x.ikm) at hno; rw [noOpaqueInDh_kdf] at hno
    change ShiftSafe interp ks g0 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs; rw [shiftSafe_kdf] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.KdfExtract.kdfExtract x.salt x.ikm))).shape = _
    rw [mapRandIdx_kdf]
    change (gamma' interp SN gN ({ salt := shiftTerm L₀ Δ x.salt, ikm := shiftTerm L₀ Δ x.ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).shape = _
    rw [gamma'_kdf, gamma'_kdf]; dsimp only [node]
    change DY.KdfExtract.kdfExtract _ _ = mapRandIdx (shiftIdx L₀ Δ) (DY.KdfExtract.kdfExtract _ _)
    rw [mapRandIdx_kdf, ih1 hd.1 hno.1 hs.1, ih2 hd.2 hno.2 hs.2]; rfl
  -- 7. SymEnc
  · intro x ih1 ih2 ih3 hd hno hs
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hd; rw [dhNormalized_sym] at hd
    change NoOpaqueInDh (DY.SymEnc.symEnc x.key x.iv x.msg) at hno; rw [noOpaqueInDh_sym] at hno
    change ShiftSafe interp ks g0 (DY.SymEnc.symEnc x.key x.iv x.msg) at hs; rw [shiftSafe_sym] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.SymEnc.symEnc x.key x.iv x.msg))).shape = _
    rw [mapRandIdx_sym]
    change (gamma' interp SN gN ({ key := shiftTerm L₀ Δ x.key, iv := shiftTerm L₀ Δ x.iv, msg := shiftTerm L₀ Δ x.msg } : DY.SymEnc.Enc.SubF DY.Bytes).pack).shape = _
    rw [gamma'_sym, gamma'_sym]; dsimp only [node]
    change DY.SymEnc.symEnc _ _ _ = mapRandIdx (shiftIdx L₀ Δ) (DY.SymEnc.symEnc _ _ _)
    rw [mapRandIdx_sym, ih1 hd.1 hno.1 hs.1, ih2 hd.2.1 hno.2.1 hs.2.1, ih3 hd.2.2 hno.2.2 hs.2.2]; rfl
  -- 8. Trunc8
  · intro x ih hd hno hs
    change DhNormalized (DY.Trunc.trunc8 x.input) at hd; rw [dhNormalized_trunc] at hd
    change NoOpaqueInDh (DY.Trunc.trunc8 x.input) at hno; rw [noOpaqueInDh_trunc] at hno
    change ShiftSafe interp ks g0 (DY.Trunc.trunc8 x.input) at hs; rw [shiftSafe_trunc] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Trunc.trunc8 x.input))).shape = _
    rw [mapRandIdx_trunc]
    change (gamma' interp SN gN ({ input := shiftTerm L₀ Δ x.input } : DY.Trunc.Trunc8.SubF DY.Bytes).pack).shape = _
    rw [gamma'_trunc, gamma'_trunc]; dsimp only [node]
    change DY.Trunc.trunc8 _ = mapRandIdx (shiftIdx L₀ Δ) (DY.Trunc.trunc8 _)
    rw [mapRandIdx_trunc, ih hd hno hs]; rfl
  -- 9. X25519 Variant
  · intro x ih hd hno hs
    rw [dhNormalized_var] at hd; rw [noOpaqueInDh_var] at hno; rw [shiftSafe_var] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_var, gamma'_var, gamma'_var]; dsimp only [node]
    change ({ x with key := (gamma' interp SN gN (shiftTerm L₀ Δ x.key)).shape } : DY.X25519.Variant.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
    rw [mapRandIdx_var, ih hd hno hs]; rfl
  -- 10. PQKem Pk
  · intro x _ hd _ hs
    refine shape_shift_of_opaque ?_ (by unfold gamma; rw [gamma'_kemPk]; rfl) (hgam hd hs)
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.PQKem.kemPk x.sk))).shape =
      litOf (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.PQKem.kemPk x.sk))).bytes
    rw [mapRandIdx_kemPk]
    change (gamma' interp SN gN ({ sk := mapRandIdx (shiftIdx L₀ Δ) x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).shape =
      litOf (gamma' interp SN gN ({ sk := mapRandIdx (shiftIdx L₀ Δ) x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).bytes
    rw [gamma'_kemPk]; rfl
  -- 11. PQKem Encap
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_kemEncap] at hd; rw [noOpaqueInDh_kemEncap] at hno; rw [shiftSafe_kemEncap] at hs
    have he : (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_kemEncap, gamma'_kemEncap, gamma'_kemEncap]; dsimp only; rw [he]; split
    · dsimp only [node]; unfold shiftTerm at ih1 ih2
      change ({ pk := _, entropy := _ } : DY.PQKem.Encap.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
      rw [mapRandIdx_kemEncap, ih1 hd.1 hno.1 hs.1, ih2 hd.2 hno.2 hs.2]
    · dsimp only [opaqueNode]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) []).symm
  -- 12. PQKem SharedSecret
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_kemSS] at hd; rw [noOpaqueInDh_kemSS] at hno; rw [shiftSafe_kemSS] at hs
    have he : (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_kemSS, gamma'_kemSS, gamma'_kemSS]; dsimp only; rw [he]; split
    · dsimp only [node]; unfold shiftTerm at ih1 ih2
      change ({ pk := _, entropy := _ } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
      rw [mapRandIdx_kemSS, ih1 hd.1 hno.1 hs.1, ih2 hd.2 hno.2 hs.2]
    · dsimp only [opaqueNode]; exact (mapRandIdx_litOf (shiftIdx L₀ Δ) []).symm
  -- 13. PQKem RejKey
  · intro x ih1 ih2 hd hno hs
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno; rw [shiftSafe_kemRej] at hs
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_kemRej, gamma'_kemRej, gamma'_kemRej]; dsimp only [node]; unfold shiftTerm at ih1 ih2
    change ({ sk := _, cipher := _ } : DY.PQKem.RejKey.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
    rw [mapRandIdx_kemRej, ih2 hd.2 hno.2 hs.2]
    rcases hs.1 with hxsk | ⟨hs_sk, _⟩
    · rw [hxsk]
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀), gamma'_randTerm, gamma'_randTerm]
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node]
      rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
    · rw [ih1 hd.1 hno.1 hs_sk]
  -- 14-23: Opaque (vk, sign, 7 spqr*) + TrWire
  rotate_right 1
  -- 23. TrWire
  · intro x ih1 ih2 ih3 hd hno hs
    have hd_all := hd; rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno; rw [shiftSafe_trWire] at hs
    have haddr := shiftGhost_addr_shiftTerm ks L₀ Δ g0 hd_all
    change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) x.pack)).shape = _
    rw [mapRandIdx_trWire, gamma'_trWire, gamma'_trWire]; dsimp only [node]
    have hpack_eq : ({ x with
        senderRatchetKey := mapRandIdx (shiftIdx L₀ Δ) x.senderRatchetKey,
        ciphertext := mapRandIdx (shiftIdx L₀ Δ) x.ciphertext,
        pqRatchet := mapRandIdx (shiftIdx L₀ Δ) x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack = shiftTerm L₀ Δ x.pack := (mapRandIdx_trWire (shiftIdx L₀ Δ) x).symm
    rw [hpack_eq, haddr]
    change ({ x with
        senderRatchetKey := (gamma' interp SN gN (shiftTerm L₀ Δ x.senderRatchetKey)).shape,
        ciphertext := (gamma' interp SN gN (shiftTerm L₀ Δ x.ciphertext)).shape,
        pqRatchet := (gamma' interp SN gN (shiftTerm L₀ Δ x.pqRatchet)).shape,
        encodingVariation := _ } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack = mapRandIdx (shiftIdx L₀ Δ) _
    rw [mapRandIdx_trWire, ih1 hd.1 hno.1 hs.1, ih2 hd.2.1 hno.2.1 hs.2.1, ih3 hd.2.2 hno.2.2 hs.2.2]; rfl
  -- 14-22: All remaining 9 opaque constructors (vk, sign, 7 spqr*)
  all_goals
    intro x; intros
    rename_i hd _ hs
    refine shape_shift_of_opaque ?_ ?_ (hgam hd hs)
    · unfold shiftTerm gamma
      first | (change (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Signature.vk x.sk))).shape =
                 litOf (gamma' interp SN gN (mapRandIdx (shiftIdx L₀ Δ) (DY.Signature.vk x.sk))).bytes
               rw [mapRandIdx_vk]
               change (gamma' interp SN gN ({ sk := mapRandIdx (shiftIdx L₀ Δ) x.sk } : DY.Signature.Vk.SubF DY.Bytes).pack).shape =
                 litOf (gamma' interp SN gN ({ sk := mapRandIdx (shiftIdx L₀ Δ) x.sk } : DY.Signature.Vk.SubF DY.Bytes).pack).bytes
               rw [gamma'_vk]; rfl)
            | (rw [mapRandIdx_sign]
               change (gamma' interp SN gN ({ sk := _, nonce := _, msg := _ } : DY.Signature.Sign.SubF DY.Bytes).pack).shape =
                 litOf (gamma' interp SN gN ({ sk := _, nonce := _, msg := _ } : DY.Signature.Sign.SubF DY.Bytes).pack).bytes
               rw [gamma'_sign]; rfl)
            | (rw [mapRandIdx_spqrInit, gamma'_spqrInit]; rfl)
            | (rw [mapRandIdx_spqrSendSt, gamma'_spqrSendSt]; rfl)
            | (rw [mapRandIdx_spqrSendKey, gamma'_spqrSendKey]; rfl)
            | (rw [mapRandIdx_spqrSendMsg, gamma'_spqrSendMsg]; rfl)
            | (rw [mapRandIdx_spqrRecvSt, gamma'_spqrRecvSt]; rfl)
            | (rw [mapRandIdx_spqrRecvKey, gamma'_spqrRecvKey]; rfl)
            | (rw [mapRandIdx_spqrChainKey, gamma'_spqrChainKey]; rfl)
    · unfold gamma
      first | rw [gamma'_vk] | rw [gamma'_sign] | rw [gamma'_spqrInit] | rw [gamma'_spqrSendSt]
            | rw [gamma'_spqrSendKey] | rw [gamma'_spqrSendMsg] | rw [gamma'_spqrRecvSt]
            | rw [gamma'_spqrRecvKey] | rw [gamma'_spqrChainKey]
      rfl

/-! ## 4. Exact `memo` Decomposition Under `+Δ` Shift -/

/-- The 3-way decomposition predicate for a shifted memo entry `z` of `t`. -/
@[expose] def MemoShiftMem (interp : ExternInterpretation) (ks : KeygenSetup) (L₀ Δ : Nat) (g0 : Ghost)
    (t : DY.Bytes) (z : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
    z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
    DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
  z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
  (∃ b ∈ dhSkSubterms t,
    z = (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ b),
         DY.DiffieHellman.dhPk (shiftTerm L₀ Δ b),
         pubBytes interp (gamma interp (bridgeSem interp ks) g0 b)) ∧
    DhNormalized b ∧ Transparent b ∧ ShiftSafe interp ks g0 b)

private theorem memoShiftMem_mono {interp : ExternInterpretation} {ks : KeygenSetup}
    {L₀ Δ : Nat} {g0 : Ghost} {u t : DY.Bytes} {z : DY.Bytes × DY.Bytes × HwBytes}
    (hm : ∀ y ∈ (gamma' interp (bridgeSem interp ks) g0 u).memo,
      y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo)
    (hd : ∀ b ∈ dhSkSubterms u, b ∈ dhSkSubterms t)
    (h : MemoShiftMem interp ks L₀ Δ g0 u z) :
    MemoShiftMem interp ks L₀ Δ g0 t z := by
  rcases h with ⟨y, hy, hzy, h1, h2⟩ | h16 | ⟨b, hb, h3⟩
  · exact Or.inl ⟨y, hm y hy, hzy, h1, h2⟩
  · exact Or.inr (Or.inl h16)
  · exact Or.inr (Or.inr ⟨b, hd b hb, h3⟩)

private theorem memoShiftMem_head {interp : ExternInterpretation} {ks : KeygenSetup}
    {L₀ Δ : Nat} {g0 : Ghost} {u : DY.Bytes}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64) (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hdu : DhNormalized u) (hnou : NoOpaqueInDh u) (hsu : ShiftSafe interp ks g0 u)
    (hmem : (u, (gamma' interp (bridgeSem interp ks) g0 u).shape,
      (gamma' interp (bridgeSem interp ks) g0 u).bytes) ∈
      (gamma' interp (bridgeSem interp ks) g0 u).memo) :
    MemoShiftMem interp ks L₀ Δ g0 u
      (shiftTerm L₀ Δ u,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u)).shape,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u)).bytes) := by
  refine Or.inl ⟨(u, (gamma' interp (bridgeSem interp ks) g0 u).shape,
    (gamma' interp (bridgeSem interp ks) g0 u).bytes), hmem, ?_,
    hdu, dhNormalized_gamma'_shape interp (bridgeSem interp ks) g0 hdu hnou⟩
  rw [gamma'_shape_shiftTerm hLaws hL0 h11 h16 h17 hdu hnou hsu]
  exact Prod.ext rfl (Prod.ext rfl (gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu))

private theorem memoShiftMem_op2 {interp : ExternInterpretation} {ks : KeygenSetup}
    {L₀ Δ : Nat} {g0 : Ghost} {t a b : DY.Bytes} {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo)
    (hm0 : ∀ y, y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo ↔
      y ∈ (gamma' interp (bridgeSem interp ks) g0 a).memo ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 b).memo)
    (hdsk : dhSkSubterms t = dhSkSubterms a ++ dhSkSubterms b)
    (ha : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo →
      MemoShiftMem interp ks L₀ Δ g0 a z)
    (hb : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo →
      MemoShiftMem interp ks L₀ Δ g0 b z) :
    MemoShiftMem interp ks L₀ Δ g0 t z := by
  rcases hz with hz1 | hz2
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inl hy)) (fun c hc => by rw [hdsk]; exact List.mem_append_left _ hc) (ha hz1)
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr hy)) (fun c hc => by rw [hdsk]; exact List.mem_append_right _ hc) (hb hz2)

private theorem memoShiftMem_node2 {interp : ExternInterpretation} {ks : KeygenSetup}
    {L₀ Δ : Nat} {g0 : Ghost} {t a b : DY.Bytes} {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z = (shiftTerm L₀ Δ t,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes) ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo)
    (hm0 : ∀ y, y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo ↔
      y = (t, (gamma' interp (bridgeSem interp ks) g0 t).shape, (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 a).memo ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 b).memo)
    (hdsk : dhSkSubterms t = dhSkSubterms a ++ dhSkSubterms b)
    (hh : (t, (gamma' interp (bridgeSem interp ks) g0 t).shape, (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∈
        (gamma' interp (bridgeSem interp ks) g0 t).memo →
      MemoShiftMem interp ks L₀ Δ g0 t (shiftTerm L₀ Δ t,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes))
    (ha : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo →
      MemoShiftMem interp ks L₀ Δ g0 a z)
    (hb : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo →
      MemoShiftMem interp ks L₀ Δ g0 b z) :
    MemoShiftMem interp ks L₀ Δ g0 t z := by
  rcases hz with rfl | hz1 | hz2
  · exact hh ((hm0 _).mpr (Or.inl rfl))
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr (Or.inl hy))) (fun c hc => by rw [hdsk]; exact List.mem_append_left _ hc) (ha hz1)
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr (Or.inr hy))) (fun c hc => by rw [hdsk]; exact List.mem_append_right _ hc) (hb hz2)

private theorem memoShiftMem_node3 {interp : ExternInterpretation} {ks : KeygenSetup}
    {L₀ Δ : Nat} {g0 : Ghost} {t a b c : DY.Bytes} {z : DY.Bytes × DY.Bytes × HwBytes}
    (hz : z = (shiftTerm L₀ Δ t,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
               (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes) ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo ∨
          z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ c)).memo)
    (hm0 : ∀ y, y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo ↔
      y = (t, (gamma' interp (bridgeSem interp ks) g0 t).shape, (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 a).memo ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 b).memo ∨
      y ∈ (gamma' interp (bridgeSem interp ks) g0 c).memo)
    (hdsk : dhSkSubterms t = dhSkSubterms a ++ dhSkSubterms b ++ dhSkSubterms c)
    (hh : (t, (gamma' interp (bridgeSem interp ks) g0 t).shape, (gamma' interp (bridgeSem interp ks) g0 t).bytes) ∈
        (gamma' interp (bridgeSem interp ks) g0 t).memo →
      MemoShiftMem interp ks L₀ Δ g0 t (shiftTerm L₀ Δ t,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).shape,
        (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).bytes))
    (ha : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo →
      MemoShiftMem interp ks L₀ Δ g0 a z)
    (hb : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ b)).memo →
      MemoShiftMem interp ks L₀ Δ g0 b z)
    (hc : z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ c)).memo →
      MemoShiftMem interp ks L₀ Δ g0 c z) :
    MemoShiftMem interp ks L₀ Δ g0 t z := by
  rcases hz with rfl | hz1 | hz2 | hz3
  · exact hh ((hm0 _).mpr (Or.inl rfl))
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr (Or.inl hy))) (fun d hd => by rw [hdsk]; simp [hd]) (ha hz1)
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr (Or.inr (Or.inl hy)))) (fun d hd => by rw [hdsk]; simp [hd]) (hb hz2)
  · exact memoShiftMem_mono (fun y hy => (hm0 y).mpr (Or.inr (Or.inr (Or.inr hy)))) (fun d hd => by rw [hdsk]; simp [hd]) (hc hz3)

private theorem gamma'_memo_shiftTerm_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64) (t : DY.Bytes) :
    (DhNormalized t → NoOpaqueInDh t → ShiftSafe interp ks g0 t → NoRand11_17 t →
      ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
        MemoShiftMem interp ks L₀ Δ g0 t z) ∧
    (∀ a, t = DY.DiffieHellman.dhPk a →
      DhNormalized a → NoOpaqueInDh a → ShiftSafe interp ks g0 a → NoRand11_17 a →
      ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ a)).memo,
        MemoShiftMem interp ks L₀ Δ g0 a z) := by
  let SN := realOpaqueSem interp
  let S0 := bridgeSem interp ks
  let gN := shiftGhost ks L₀ Δ g0
  have hgam : ∀ {u}, DhNormalized u → ShiftSafe interp ks g0 u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u :=
    fun hdu hsu => gamma_shiftTerm hLaws hL0 h11 h16 h17 hdu hsu
  have hhead := fun {u} hdu hnou hsu hmem =>
    memoShiftMem_head (ks := ks) (Δ := Δ) (u := u) hLaws hL0 h11 h16 h17 hdu hnou hsu hmem
  refine composedBytes_ind
    (P := fun u =>
      (DhNormalized u → NoOpaqueInDh u → ShiftSafe interp ks g0 u → NoRand11_17 u →
        ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ u)).memo, MemoShiftMem interp ks L₀ Δ g0 u z) ∧
      (∀ a, u = DY.DiffieHellman.dhPk a →
        DhNormalized a → NoOpaqueInDh a → ShiftSafe interp ks g0 a → NoRand11_17 a →
        ∀ z ∈ (gamma' interp SN gN (shiftTerm L₀ Δ a)).memo, MemoShiftMem interp ks L₀ Δ g0 a z))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  -- 1. Random
  · intro x
    refine ⟨fun hd hno hs _ z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hpack : shiftTerm L₀ Δ x.pack = randTerm (shiftIdx L₀ Δ x.timestamp) x.size := mapRandIdx_rand (shiftIdx L₀ Δ) x
    rw [hpack, gamma'_randTerm] at hz
    by_cases h0 : x.size = 0
    · simp only [h0, ↓reduceIte, List.not_mem_nil] at hz
    · simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hz; subst hz
      have h1 := hhead hd hno hs (by rw [gamma'_rand]; simp only [h0, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton])
      rw [hpack, gamma'_randTerm] at h1; simp only [h0, ↓reduceIte, node] at h1; exact h1
  -- 2. Literal
  · intro x
    refine ⟨fun hd hno hs _ z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hpack : shiftTerm L₀ Δ x.pack = x.pack := mapRandIdx_lit (shiftIdx L₀ Δ) x
    rw [hpack, gamma'_lit] at hz; simp only [node, List.flatMap_nil, List.mem_singleton] at hz; subst hz
    have h1 := hhead hd hno hs (by rw [gamma'_lit]; simp only [node, List.flatMap_nil, List.mem_singleton])
    rw [hpack, gamma'_lit] at h1; exact h1
  -- 3. Concat
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.Concat.concat x.lhs x.rhs) at hd; rw [dhNormalized_concat] at hd
    change NoOpaqueInDh (DY.Concat.concat x.lhs x.rhs) at hno; rw [noOpaqueInDh_concat] at hno
    change ShiftSafe interp ks g0 (DY.Concat.concat x.lhs x.rhs) at hs; rw [shiftSafe_concat] at hs
    change NoRand11_17 (DY.Concat.concat x.lhs x.rhs) at hn11; rw [noRand11_17_concat] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ lhs := shiftTerm L₀ Δ x.lhs, rhs := shiftTerm L₀ Δ x.rhs } : DY.Concat.Concat.SubF DY.Bytes).pack :=
      mapRandIdx_concat (shiftIdx L₀ Δ) x.lhs x.rhs
    refine memoShiftMem_node2 (a := x.lhs) (b := x.rhs)
      (by rw [hpack, gamma'_concat] at hz ⊢; simpa [node] using hz)
      (fun y => by rw [gamma'_concat]; simp [node]) (dhSkSubterms_concat x.lhs x.rhs)
      (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
  -- 4. DhPk
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun a ha hda hnoa hsa hn11a z hz => ?_⟩
    · have hd_all := hd; have hno_all := hno; have hs_all := hs
      change DhNormalized (DY.DiffieHellman.dhPk x.sk) at hd; rw [dhNormalized_dhPk] at hd
      change NoOpaqueInDh (DY.DiffieHellman.dhPk x.sk) at hno; rw [noOpaqueInDh_dhPk] at hno
      change ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk x.sk) at hs; rw [shiftSafe_dhPk] at hs
      change NoRand11_17 (DY.DiffieHellman.dhPk x.sk) at hn11; rw [noRand11_17_dhPk] at hn11
      have hpack : shiftTerm L₀ Δ x.pack = ({ sk := shiftTerm L₀ Δ x.sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack :=
        mapRandIdx_dhPk (shiftIdx L₀ Δ) x.sk
      have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
          y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
          y ∈ (gamma' interp S0 g0 x.sk).memo := fun y => by rw [gamma'_dhPk]; simp [node]
      rw [hpack, gamma'_dhPk] at hz
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
      rcases hz with rfl | hz1
      · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack, gamma'_dhPk] at h1; exact h1
      · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr hy))
          (fun b hb => by change b ∈ dhSkSubterms (DY.DiffieHellman.dhPk x.sk); rw [dhSkSubterms_dhPk]; exact hb)
          (ih.1 hd hno hs hn11 z hz1)
    · have heq : x.sk = a := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp ha)
      subst heq; exact ih.1 hda hnoa hsa hn11a z hz
  -- 5. Dh
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_dh_pack] at hd; rw [noOpaqueInDh_dh_pack] at hno
    rw [shiftSafe_dh_pack] at hs; rw [noRand11_17_dh_pack] at hn11
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.pk).memo ∨ y ∈ (gamma' interp S0 g0 x.sk).memo :=
      fun y => by rw [gamma'_dh]; simp [node]
    have hpack : shiftTerm L₀ Δ x.pack = DY.DiffieHellman.dh (shiftTerm L₀ Δ x.pk) (shiftTerm L₀ Δ x.sk) :=
      mapRandIdx_dh_pack (shiftIdx L₀ Δ) x
    have hdsk_eq := dhSkSubterms_dh_pack x
    cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
    | none =>
      have hnone_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF = none := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
      have hpack' : shiftTerm L₀ Δ x.pack = ({ pk := shiftTerm L₀ Δ x.pk, sk := shiftTerm L₀ Δ x.sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
        rw [hpack]; simp only [DY.DiffieHellman.dh, hnone_s]
      rw [hpack', gamma'_dh] at hz
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz1 | hz2
      · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack', gamma'_dh] at h1; exact h1
      · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy))) (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) (ih1.1 hd.2.1 hno.2.1 hs.1 hn11.1 z hz1)
      · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy))) (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) (ih2.1 hd.2.2 hno.2.2 hs.2 hn11.2 z hz2)
    | some p =>
      have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
        have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk; rw [hv] at hp; exact hp.symm
      have hview_s : (shiftTerm L₀ Δ x.pk).view? DY.DiffieHellman.DhPk.SubF = some { sk := shiftTerm L₀ Δ p.sk } := by
        unfold shiftTerm; rw [mapRandIdx_view?_dhPk, hv]; rfl
      have hd_p : DhNormalized p.sk := by have h1 := hd.2.1; rw [hpk_eq, dhNormalized_dhPk] at h1; exact h1
      have hno_p : NoOpaqueInDh p.sk := by have h1 := hno.2.1; rw [hpk_eq, noOpaqueInDh_dhPk] at h1; exact h1
      have hs_p : ShiftSafe interp ks g0 p.sk := by have h1 := hs.1; rw [hpk_eq, shiftSafe_dhPk] at h1; exact h1
      have hn11_p : NoRand11_17 p.sk := by have h1 := hn11.1; rw [hpk_eq, noRand11_17_dhPk] at h1; exact h1
      obtain ⟨_, htsk⟩ := hno.1 p.sk hpk_eq
      by_cases hle : shiftTerm L₀ Δ x.sk ≤ shiftTerm L₀ Δ p.sk
      · have hpack' : shiftTerm L₀ Δ x.pack = ({ pk := shiftTerm L₀ Δ x.pk, sk := shiftTerm L₀ Δ x.sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
          rw [hpack]; simp only [DY.DiffieHellman.dh, hview_s, hle, ↓reduceIte]
          rw [hpk_eq]; change _ = ({ pk := mapRandIdx (shiftIdx L₀ Δ) (DY.DiffieHellman.dhPk p.sk), sk := _ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
          rw [mapRandIdx_dhPk]; rfl
        rw [hpack', gamma'_dh] at hz
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz1 | hz2
        · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack', gamma'_dh] at h1; exact h1
        · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy))) (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) (ih1.1 hd.2.1 hno.2.1 hs.1 hn11.1 z hz1)
        · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy))) (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) (ih2.1 hd.2.2 hno.2.2 hs.2 hn11.2 z hz2)
      · have hpack' : shiftTerm L₀ Δ x.pack = ({ pk := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ x.sk), sk := shiftTerm L₀ Δ p.sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
          rw [hpack]; simp only [DY.DiffieHellman.dh, hview_s, hle, ↓reduceIte]; rfl
        rw [hpack', gamma'_dh, gamma'_dhPk_eq] at hz
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | (rfl | hz_sk) | hz_p
        · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack', gamma'_dh, gamma'_dhPk_eq] at h1; exact h1
        · refine Or.inr (Or.inr ⟨x.sk, by rw [hdsk_eq, hv]; simp, ?_, hd.2.2, htsk, hs.2⟩)
          have hsh_sk : (gamma' interp SN gN (shiftTerm L₀ Δ x.sk)).shape = shiftTerm L₀ Δ x.sk :=
            gamma'_shape_of_transparent interp SN gN (transparent_mapRandIdx (shiftIdx L₀ Δ) htsk)
          rw [hsh_sk, show (gamma' interp SN gN (shiftTerm L₀ Δ x.sk)).bytes = gamma interp S0 g0 x.sk from hgam hd.2.2 hs.2]
        · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy))) (fun b hb => by rw [hdsk_eq, hv]; simp [hb]) (ih2.1 hd.2.2 hno.2.2 hs.2 hn11.2 z hz_sk)
        · exact memoShiftMem_mono
            (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl (by
              have : y ∈ (gamma' interp S0 g0 (DY.DiffieHellman.dhPk p.sk)).memo := by
                rw [gamma'_dhPk_eq]; simp [S0, node, hy]
              rwa [hpk_eq]))))
            (fun b hb => by rw [hdsk_eq, hv, hpk_eq, dhSkSubterms_dhPk]; simp [hb])
            (ih1.2 p.sk hpk_eq hd_p hno_p hs_p hn11_p z hz_p)
  -- 6. KdfExtract
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.KdfExtract.kdfExtract x.salt x.ikm) at hd; rw [dhNormalized_kdf] at hd
    change NoOpaqueInDh (DY.KdfExtract.kdfExtract x.salt x.ikm) at hno; rw [noOpaqueInDh_kdf] at hno
    change ShiftSafe interp ks g0 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs; rw [shiftSafe_kdf] at hs
    change NoRand11_17 (DY.KdfExtract.kdfExtract x.salt x.ikm) at hn11; rw [noRand11_17_kdf] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ salt := shiftTerm L₀ Δ x.salt, ikm := shiftTerm L₀ Δ x.ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack :=
      mapRandIdx_kdf (shiftIdx L₀ Δ) x.salt x.ikm
    refine memoShiftMem_node2 (a := x.salt) (b := x.ikm)
      (by rw [hpack, gamma'_kdf] at hz ⊢; simpa [node] using hz)
      (fun y => by rw [gamma'_kdf]; simp [node]) (dhSkSubterms_kdf x.salt x.ikm)
      (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
  -- 7. SymEnc
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hd; rw [dhNormalized_sym] at hd
    change NoOpaqueInDh (DY.SymEnc.symEnc x.key x.iv x.msg) at hno; rw [noOpaqueInDh_sym] at hno
    change ShiftSafe interp ks g0 (DY.SymEnc.symEnc x.key x.iv x.msg) at hs; rw [shiftSafe_sym] at hs
    change NoRand11_17 (DY.SymEnc.symEnc x.key x.iv x.msg) at hn11; rw [noRand11_17_sym] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ key := shiftTerm L₀ Δ x.key, iv := shiftTerm L₀ Δ x.iv, msg := shiftTerm L₀ Δ x.msg } : DY.SymEnc.Enc.SubF DY.Bytes).pack :=
      mapRandIdx_sym (shiftIdx L₀ Δ) x.key x.iv x.msg
    refine memoShiftMem_node3 (a := x.key) (b := x.iv) (c := x.msg)
      (by rw [hpack, gamma'_sym] at hz ⊢; simpa [node] using hz)
      (fun y => by rw [gamma'_sym]; simp [node]) (dhSkSubterms_sym x.key x.iv x.msg)
      (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2.1 hno.2.1 hs.2.1 hn11.2.1 z) (ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z)
  -- 8. Trunc8
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    change DhNormalized (DY.Trunc.trunc8 x.input) at hd; rw [dhNormalized_trunc] at hd
    change NoOpaqueInDh (DY.Trunc.trunc8 x.input) at hno; rw [noOpaqueInDh_trunc] at hno
    change ShiftSafe interp ks g0 (DY.Trunc.trunc8 x.input) at hs; rw [shiftSafe_trunc] at hs
    change NoRand11_17 (DY.Trunc.trunc8 x.input) at hn11; rw [noRand11_17_trunc] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ input := shiftTerm L₀ Δ x.input } : DY.Trunc.Trunc8.SubF DY.Bytes).pack :=
      mapRandIdx_trunc (shiftIdx L₀ Δ) x.input
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.input).memo := fun y => by rw [gamma'_trunc]; simp [node]
    rw [hpack, gamma'_trunc] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | hz1
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack, gamma'_trunc] at h1; exact h1
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr hy))
        (fun b hb => by change b ∈ dhSkSubterms (DY.Trunc.trunc8 x.input); rw [dhSkSubterms_trunc]; exact hb) (ih.1 hd hno hs hn11 z hz1)
  -- 9. X25519 Variant
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_var] at hd; rw [noOpaqueInDh_var] at hno; rw [shiftSafe_var] at hs; rw [noRand11_17_var] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ x with key := shiftTerm L₀ Δ x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
      mapRandIdx_var (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.key).memo := fun y => by rw [gamma'_var]; simp [node]
    rw [hpack, gamma'_var] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hz
    rcases hz with rfl | hz1
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack, gamma'_var] at h1; exact h1
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr hy)) (fun b hb => by rw [dhSkSubterms_var x]; exact hb) (ih.1 hd hno hs hn11 z hz1)
  -- 10. PQKem Pk
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.PQKem.kemPk x.sk) at hd; rw [dhNormalized_kemPk] at hd
    change NoOpaqueInDh (DY.PQKem.kemPk x.sk) at hno; rw [noOpaqueInDh_kemPk] at hno
    change ShiftSafe interp ks g0 (DY.PQKem.kemPk x.sk) at hs; rw [shiftSafe_kemPk] at hs
    change NoRand11_17 (DY.PQKem.kemPk x.sk) at hn11; rw [noRand11_17_kemPk] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ sk := shiftTerm L₀ Δ x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack :=
      mapRandIdx_kemPk (shiftIdx L₀ Δ) x.sk
    rw [hpack, gamma'_kemPk] at hz; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    rcases hs with hxsk | ⟨hs_sk, _⟩
    · rw [hxsk, show shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 by
        unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)], gamma'_randTerm] at hz
      simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hz
      subst hz; right; left; rw [shiftGhost_16 ks g0 hL0]
    · exact memoShiftMem_mono (fun y hy => by rw [gamma'_kemPk]; simp [opaqueNode, hy])
        (fun b hb => by change b ∈ dhSkSubterms (DY.PQKem.kemPk x.sk); rw [dhSkSubterms_kemPk]; exact hb) (ih.1 hd hno hs_sk hn11 z hz)
  -- 11. PQKem Encap
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemEncap] at hd; rw [noOpaqueInDh_kemEncap] at hno; rw [shiftSafe_kemEncap] at hs; rw [noRand11_17_kemEncap] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ pk := shiftTerm L₀ Δ x.pk, entropy := shiftTerm L₀ Δ x.entropy } : DY.PQKem.Encap.SubF DY.Bytes).pack :=
      mapRandIdx_kemEncap (shiftIdx L₀ Δ) x
    have he : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    by_cases hlen : (gamma' interp S0 g0 x.entropy).bytes.length = 32
    · refine memoShiftMem_node2 (a := x.pk) (b := x.entropy)
        (by rw [hpack, gamma'_kemEncap] at hz ⊢; dsimp only at hz ⊢; rw [he] at hz ⊢; simpa [hlen, node] using hz)
        (fun y => by rw [gamma'_kemEncap]; dsimp only; simp [show (gamma' interp (bridgeSem interp ks) g0 x.entropy).bytes.length = 32 from hlen, node]) (dhSkSubterms_kemEncap x)
        (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
    · refine memoShiftMem_op2 (a := x.pk) (b := x.entropy)
        (by rw [hpack, gamma'_kemEncap] at hz; dsimp only at hz; rw [he] at hz; simpa [hlen, opaqueNode] using hz)
        (fun y => by rw [gamma'_kemEncap]; dsimp only; simp [show (gamma' interp (bridgeSem interp ks) g0 x.entropy).bytes.length ≠ 32 from hlen, opaqueNode]) (dhSkSubterms_kemEncap x)
        (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
  -- 12. PQKem SharedSecret
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemSS] at hd; rw [noOpaqueInDh_kemSS] at hno; rw [shiftSafe_kemSS] at hs; rw [noRand11_17_kemSS] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ pk := shiftTerm L₀ Δ x.pk, entropy := shiftTerm L₀ Δ x.entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack :=
      mapRandIdx_kemSS (shiftIdx L₀ Δ) x
    have he : (gamma' interp SN gN (shiftTerm L₀ Δ x.entropy)).bytes = (gamma' interp S0 g0 x.entropy).bytes := hgam hd.2 hs.2
    by_cases hlen : (gamma' interp S0 g0 x.entropy).bytes.length = 32
    · refine memoShiftMem_node2 (a := x.pk) (b := x.entropy)
        (by rw [hpack, gamma'_kemSS] at hz ⊢; dsimp only at hz ⊢; rw [he] at hz ⊢; simpa [hlen, node] using hz)
        (fun y => by rw [gamma'_kemSS]; dsimp only; simp [show (gamma' interp (bridgeSem interp ks) g0 x.entropy).bytes.length = 32 from hlen, node]) (dhSkSubterms_kemSS x)
        (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
    · refine memoShiftMem_op2 (a := x.pk) (b := x.entropy)
        (by rw [hpack, gamma'_kemSS] at hz; dsimp only at hz; rw [he] at hz; simpa [hlen, opaqueNode] using hz)
        (fun y => by rw [gamma'_kemSS]; dsimp only; simp [show (gamma' interp (bridgeSem interp ks) g0 x.entropy).bytes.length ≠ 32 from hlen, opaqueNode]) (dhSkSubterms_kemSS x)
        (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z)
  -- 13. PQKem RejKey
  · intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_kemRej] at hd; rw [noOpaqueInDh_kemRej] at hno; rw [shiftSafe_kemRej] at hs; rw [noRand11_17_kemRej] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ sk := shiftTerm L₀ Δ x.sk, cipher := shiftTerm L₀ Δ x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack :=
      mapRandIdx_kemRej (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y = (x.pack, (gamma' interp S0 g0 x.pack).shape, (gamma' interp S0 g0 x.pack).bytes) ∨
        y ∈ (gamma' interp S0 g0 x.sk).memo ∨ y ∈ (gamma' interp S0 g0 x.cipher).memo :=
      fun y => by rw [gamma'_kemRej]; simp [node]
    rw [hpack, gamma'_kemRej] at hz
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz1 | hz2
    · have h1 := hhead hd_all hno_all hs_all ((hmem0 _).mpr (Or.inl rfl)); rw [hpack, gamma'_kemRej] at h1; exact h1
    · rcases hs.1 with hxsk | ⟨hs_sk, _⟩
      · rw [hxsk, show shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 by
          unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)], gamma'_randTerm] at hz1
        simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hz1
        subst hz1; right; left; rw [shiftGhost_16 ks g0 hL0]
      · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy)))
          (fun b hb => by rw [dhSkSubterms_kemRej x]; exact List.mem_append_left _ hb) (ih1.1 hd.1 hno.1 hs_sk hn11.1 z hz1)
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy)))
        (fun b hb => by rw [dhSkSubterms_kemRej x]; exact List.mem_append_right _ hb) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z hz2)
  -- 14. Signature Vk
  · intro x ih
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    change DhNormalized (DY.Signature.vk x.sk) at hd; rw [dhNormalized_vk] at hd
    change NoOpaqueInDh (DY.Signature.vk x.sk) at hno; rw [noOpaqueInDh_vk] at hno
    change ShiftSafe interp ks g0 (DY.Signature.vk x.sk) at hs; rw [shiftSafe_vk] at hs
    change NoRand11_17 (DY.Signature.vk x.sk) at hn11; rw [noRand11_17_vk] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ sk := shiftTerm L₀ Δ x.sk } : DY.Signature.Vk.SubF DY.Bytes).pack :=
      mapRandIdx_vk (shiftIdx L₀ Δ) x.sk
    rw [hpack, gamma'_vk] at hz; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
    exact memoShiftMem_mono (fun y hy => by rw [gamma'_vk]; simp [opaqueNode, hy])
      (fun b hb => by change b ∈ dhSkSubterms (DY.Signature.vk x.sk); rw [dhSkSubterms_vk]; exact hb)
      (ih.1 hd hno hs hn11 z hz)
  -- 15. Signature Sign
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_sign] at hd; rw [noOpaqueInDh_sign] at hno; rw [shiftSafe_sign] at hs; rw [noRand11_17_sign] at hn11
    have hs_n : ShiftSafe interp ks g0 x.nonce := by
      rcases hs.2.1 with h11x | h17x | ⟨hsn, _, _⟩
      · exfalso; rw [h11x, noRand11_17_randTerm] at hn11; exact hn11.2.1 ⟨Or.inl rfl, rfl⟩
      · exfalso; rw [h17x, noRand11_17_randTerm] at hn11; exact hn11.2.1 ⟨Or.inr rfl, rfl⟩
      · exact hsn
    have hpack : shiftTerm L₀ Δ x.pack = ({ sk := shiftTerm L₀ Δ x.sk, nonce := shiftTerm L₀ Δ x.nonce, msg := shiftTerm L₀ Δ x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack :=
      mapRandIdx_sign (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y ∈ (gamma' interp S0 g0 x.sk).memo ∨ y ∈ (gamma' interp S0 g0 x.nonce).memo ∨ y ∈ (gamma' interp S0 g0 x.msg).memo :=
      fun y => by rw [gamma'_sign]; simp [opaqueNode]
    rw [hpack, gamma'_sign] at hz
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2 | hz3
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inl hy)) (fun b hb => by rw [dhSkSubterms_sign x]; simp [hb]) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z hz1)
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy))) (fun b hb => by rw [dhSkSubterms_sign x]; simp [hb]) (ih2.1 hd.2.1 hno.2.1 hs_n hn11.2.1 z hz2)
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy))) (fun b hb => by rw [dhSkSubterms_sign x]; simp [hb]) (ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z hz3)
  -- 16-23: 6 binary SPQR + ChainKey + TrWire
  rotate_right 2
  -- 22. Spqr ChainKey
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    rw [dhNormalized_spqrChainKey] at hd; rw [noOpaqueInDh_spqrChainKey] at hno; rw [shiftSafe_spqrChainKey] at hs; rw [noRand11_17_spqrChainKey] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ authKey := shiftTerm L₀ Δ x.authKey, params := shiftTerm L₀ Δ x.params, idx := shiftTerm L₀ Δ x.idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
      mapRandIdx_spqrChainKey (shiftIdx L₀ Δ) x
    have hmem0 : ∀ y, y ∈ (gamma' interp S0 g0 x.pack).memo ↔
        y ∈ (gamma' interp S0 g0 x.authKey).memo ∨ y ∈ (gamma' interp S0 g0 x.params).memo ∨ y ∈ (gamma' interp S0 g0 x.idx).memo :=
      fun y => by rw [gamma'_spqrChainKey]; simp [spqrKeyNode, opaqueNode]
    rw [hpack, gamma'_spqrChainKey] at hz
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hz
    rcases hz with hz1 | hz2 | hz3
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inl hy)) (fun b hb => by rw [dhSkSubterms_spqrChainKey x]; simp [hb]) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z hz1)
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inl hy))) (fun b hb => by rw [dhSkSubterms_spqrChainKey x]; simp [hb]) (ih2.1 hd.2.1 hno.2.1 hs.2.1 hn11.2.1 z hz2)
    · exact memoShiftMem_mono (fun y hy => (hmem0 y).mpr (Or.inr (Or.inr hy))) (fun b hb => by rw [dhSkSubterms_spqrChainKey x]; simp [hb]) (ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z hz3)
  -- 23. TrWire
  · intro x ih1 ih2 ih3
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    have hd_all := hd; have hno_all := hno; have hs_all := hs
    rw [dhNormalized_trWire] at hd; rw [noOpaqueInDh_trWire] at hno; rw [shiftSafe_trWire] at hs; rw [noRand11_17_trWire] at hn11
    have hpack : shiftTerm L₀ Δ x.pack = ({ x with senderRatchetKey := shiftTerm L₀ Δ x.senderRatchetKey, ciphertext := shiftTerm L₀ Δ x.ciphertext, pqRatchet := shiftTerm L₀ Δ x.pqRatchet } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
      mapRandIdx_trWire (shiftIdx L₀ Δ) x
    refine memoShiftMem_node3 (a := x.senderRatchetKey) (b := x.ciphertext) (c := x.pqRatchet)
      (by rw [hpack, gamma'_trWire] at hz ⊢; simpa [node] using hz)
      (fun y => by rw [gamma'_trWire]; simp [node]) (dhSkSubterms_trWire x)
      (hhead hd_all hno_all hs_all) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2.1 hno.2.1 hs.2.1 hn11.2.1 z) (ih3.1 hd.2.2 hno.2.2 hs.2.2 hn11.2.2 z)
  -- 16-21: All 6 binary SPQR constructors
  all_goals
    intro x ih1 ih2
    refine ⟨fun hd hno hs hn11 z hz => ?_, fun _ ha => False.elim (not_dhPk ha)⟩
    first | (rw [dhNormalized_spqrInit] at hd; rw [noOpaqueInDh_spqrInit] at hno; rw [shiftSafe_spqrInit] at hs; rw [noRand11_17_spqrInit] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrInit (shiftIdx L₀ Δ) x, gamma'_spqrInit] at hz; unfold shiftTerm; simpa [opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrInit]; simp [opaqueNode]) (dhSkSubterms_spqrInit x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))
          | (rw [dhNormalized_spqrSendSt] at hd; rw [noOpaqueInDh_spqrSendSt] at hno; rw [shiftSafe_spqrSendSt] at hs; rw [noRand11_17_spqrSendSt] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrSendSt (shiftIdx L₀ Δ) x, gamma'_spqrSendSt] at hz; unfold shiftTerm; simpa [opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrSendSt]; simp [opaqueNode]) (dhSkSubterms_spqrSendSt x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))
          | (rw [dhNormalized_spqrSendKey] at hd; rw [noOpaqueInDh_spqrSendKey] at hno; rw [shiftSafe_spqrSendKey] at hs; rw [noRand11_17_spqrSendKey] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrSendKey (shiftIdx L₀ Δ) x, gamma'_spqrSendKey] at hz; unfold shiftTerm; simpa [spqrKeyNode, opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrSendKey]; simp [spqrKeyNode, opaqueNode]) (dhSkSubterms_spqrSendKey x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))
          | (rw [dhNormalized_spqrSendMsg] at hd; rw [noOpaqueInDh_spqrSendMsg] at hno; rw [shiftSafe_spqrSendMsg] at hs; rw [noRand11_17_spqrSendMsg] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrSendMsg (shiftIdx L₀ Δ) x, gamma'_spqrSendMsg] at hz; unfold shiftTerm; simpa [opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrSendMsg]; simp [opaqueNode]) (dhSkSubterms_spqrSendMsg x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))
          | (rw [dhNormalized_spqrRecvSt] at hd; rw [noOpaqueInDh_spqrRecvSt] at hno; rw [shiftSafe_spqrRecvSt] at hs; rw [noRand11_17_spqrRecvSt] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrRecvSt (shiftIdx L₀ Δ) x, gamma'_spqrRecvSt] at hz; unfold shiftTerm; simpa [opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrRecvSt]; simp [opaqueNode]) (dhSkSubterms_spqrRecvSt x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))
          | (rw [dhNormalized_spqrRecvKey] at hd; rw [noOpaqueInDh_spqrRecvKey] at hno; rw [shiftSafe_spqrRecvKey] at hs; rw [noRand11_17_spqrRecvKey] at hn11
             exact memoShiftMem_op2 (by rw [show shiftTerm L₀ Δ x.pack = _ from mapRandIdx_spqrRecvKey (shiftIdx L₀ Δ) x, gamma'_spqrRecvKey] at hz; unfold shiftTerm; simpa [spqrKeyNode, opaqueNode] using hz)
               (fun y => by rw [gamma'_spqrRecvKey]; simp [spqrKeyNode, opaqueNode]) (dhSkSubterms_spqrRecvKey x) (ih1.1 hd.1 hno.1 hs.1 hn11.1 z) (ih2.1 hd.2 hno.2 hs.2 hn11.2 z))

/-- Exact 3-way `memo` decomposition under `shiftTerm L₀ Δ` and `shiftGhost ks L₀ Δ g0`. -/
theorem gamma'_memo_shiftTerm
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {t : DY.Bytes} (hd : DhNormalized t) (hno : NoOpaqueInDh t) (hs : ShiftSafe interp ks g0 t)
    (hn11 : NoRand11_17 t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      MemoShiftMem interp ks L₀ Δ g0 t z :=
  (gamma'_memo_shiftTerm_aux hLaws hL0 h11 h16 h17 t).1 hd hno hs hn11

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
