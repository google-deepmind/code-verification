/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import DY.Bytes.Basic
import Symbolic.Specifications.Model.EquationalTheory.Kem
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import Init.Data.String
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc

/-!
# Composed Term Algebra

Re-exports `Swarm.COMPOSED.CompTermAlgebra` and adds the extra F3 injectivity, SPQR, wire-message,
and key-equivalence lemmas on `DY.Libsignal.Composed.Bytes`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra

open DY DY.Comparse DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed

/-! ## Re-exports from `CompTermAlgebra` -/

abbrev concat_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.concat_inj
abbrev litByte_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.litByte_inj
abbrev encodeEC_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.encodeEC_inj
abbrev encodeKEM_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.encodeKEM_inj
abbrev encodeEC_ne_encodeKEM := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.encodeEC_ne_encodeKEM
abbrev kdfExtract_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfExtract_inj
abbrev hmac_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hmac_inj
abbrev hkdfBlock1_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock1_inj
abbrev hkdfBlock2_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock2_inj
abbrev hkdfBlock3_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock3_inj
abbrev hkdfBlock1_ne_hkdfBlock2 := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock1_ne_hkdfBlock2
abbrev hkdfBlock1_ne_hkdfBlock3 := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock1_ne_hkdfBlock3
abbrev hkdfBlock2_ne_hkdfBlock3 := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock2_ne_hkdfBlock3
abbrev pqxdhKdf_rk_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_rk_inj
abbrev pqxdhKdf_ck_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_ck_inj
abbrev pqxdhKdf_pqr_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_pqr_inj
abbrev pqxdhLabel_ne_whisperRatchet := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhLabel_ne_whisperRatchet
abbrev pqxdhLabel_ne_whisperMessageKeys := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys
abbrev lit_whisperRatchet_ne_whisperMessageKeys := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.lit_whisperRatchet_ne_whisperMessageKeys
abbrev kdfRk_fst_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfRk_fst_inj
abbrev kdfRk_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfRk_snd_inj
abbrev createChain_fst_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.createChain_fst_inj
abbrev createChain_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.createChain_snd_inj
abbrev pqxdhKdf_rk_ne_createChain_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_rk_ne_createChain_fst
abbrev pqxdhKdf_ck_ne_createChain_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_ck_ne_createChain_snd
abbrev kdfCk_fst_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_fst_inj
abbrev kdfCk_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_snd_inj
abbrev kdfCk_fst_ne_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_fst_ne_snd
abbrev hkdfBlock1_ne_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock1_ne_kdfCk_fst
abbrev hkdfBlock1_ne_kdfCk_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock1_ne_kdfCk_snd
abbrev hkdfBlock2_ne_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock2_ne_kdfCk_fst
abbrev hkdfBlock2_ne_kdfCk_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock2_ne_kdfCk_snd
abbrev hkdfBlock3_ne_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock3_ne_kdfCk_fst
abbrev hkdfBlock3_ne_kdfCk_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.hkdfBlock3_ne_kdfCk_snd
abbrev createChain_snd_ne_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.createChain_snd_ne_kdfCk_fst
abbrev pqxdhKdf_ck_ne_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_ck_ne_kdfCk_fst
abbrev chainKeyAt_add := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_add
abbrev chainKeyAt_succ_eq_kdfCk_fst := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst
abbrev chainKeyAt_createChain_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_createChain_snd_inj
abbrev chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck
abbrev trMsgKeys_macKey_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.trMsgKeys_macKey_inj
abbrev kemPk_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemPk_inj
abbrev kemRejKey_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_inj
abbrev kemEncap_snd_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemEncap_snd_inj
abbrev kemDecap_kemEncap := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_kemEncap
abbrev kemDecap_eq_some_iff := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff
abbrev kemPkInvert_kemPk := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemPkInvert_kemPk
abbrev kemPkInvert_eq_some_iff := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemPkInvert_eq_some_iff
abbrev view_concat_kemEncap_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_kemEncap_snd
abbrev view_concat_kemRejKey := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_kemRejKey
abbrev kemRejKey_ne_sharedSecret_pack := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_sharedSecret_pack
abbrev kemRejKey_ne_kemEncap_snd := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd
abbrev view_concat_bobKemShare := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_bobKemShare
abbrev pqxdhIkm_inj_parts := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj_parts
abbrev pqxdhIkm_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj
abbrev pqxdhIkm_inj_kem := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj_kem
abbrev dhPk_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj
abbrev view_variant_dhPk := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_variant_dhPk
@[simp] theorem x25519Key_dhPk (sk : Bytes) : X25519.normalizeX25519Key (dhPk sk) = dhPk sk :=
  Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_dhPk sk
abbrev x25519Key_of_isCanonicalKey := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_of_isCanonicalKey
abbrev agree_of_sameDHKey := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.agree_of_sameDHKey
abbrev agree_comm := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.agree_comm
@[simp] theorem sameOPK_some_some {a b : Bytes} : SameOPK (some a) (some b) ↔ SameDHKey a b :=
  Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameOPK_some_some
abbrev dh_eq_dh_dhPk_cases := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_dh_dhPk_cases
abbrev dh_eq_of_sk_ne := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_of_sk_ne
abbrev agree_eq_agree_dhPk_cases := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.agree_eq_agree_dhPk_cases
abbrev agree_eq_of_sk_ne := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.agree_eq_of_sk_ne
abbrev sameDHKey_of_agree_eq := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameDHKey_of_agree_eq
abbrev sameDHKey_of_agree_right_eq := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameDHKey_of_agree_right_eq
abbrev sameOPK_of_map_agree_eq := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameOPK_of_map_agree_eq
abbrev sameDHKey_of_agree_eq_uncond := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameDHKey_of_agree_eq_uncond
abbrev sameOPK_of_map_agree_eq_uncond := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sameOPK_of_map_agree_eq_uncond
abbrev consumeMessageKey_seed_eq := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.consumeMessageKey_seed_eq
abbrev vk_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.vk_inj
abbrev sign_inj := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.sign_inj
abbrev verify_eq_true_iff := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.verify_eq_true_iff
abbrev bobAgreement_eq_some := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.bobAgreement_eq_some
abbrev bobAgreement_eq_some_iff := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.bobAgreement_eq_some_iff
abbrev bobAgreement_rk_eq_aliceAgreement_rk := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.bobAgreement_rk_eq_aliceAgreement_rk
abbrev bobAgreement_pqr_eq_aliceAgreement_pqr := @Symbolic.Swarm.COMPOSED.CompTermAlgebra.bobAgreement_pqr_eq_aliceAgreement_pqr

/-! ## Additional F3-specific Term-Algebra Lemmas -/

theorem serializedIk_inj {ik₁ ik₂ : Bytes} (h : serializedIk ik₁ = serializedIk ik₂) : ik₁ = ik₂ := encodeEC_inj h
theorem pqxdhKdf_inj {ikm₁ ikm₂ : Bytes} (h : pqxdhKdf ikm₁ = pqxdhKdf ikm₂) : ikm₁ = ikm₂ := pqxdhKdf_rk_inj (congrArg HandshakeKeys.rk h)

theorem chainKeyAt_pqxdhKdf_ck_inj {ikm₁ ikm₂ : Bytes} :
    ∀ {n₁ n₂ : Nat}, chainKeyAt (pqxdhKdf ikm₁).ck n₁ = chainKeyAt (pqxdhKdf ikm₂).ck n₂ →
      (pqxdhKdf ikm₁).ck = (pqxdhKdf ikm₂).ck ∧ n₁ = n₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, _ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact False.elim (pqxdhKdf_ck_ne_kdfCk_fst _ _ h)
  | _ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact False.elim (pqxdhKdf_ck_ne_kdfCk_fst _ _ h.symm)
  | _ + 1, _ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨hck, rfl⟩ := chainKeyAt_pqxdhKdf_ck_inj (kdfCk_fst_inj h); exact ⟨hck, rfl⟩

theorem trMsgKeys_cipherKey_inj {s₁ k₁ s₂ k₂ : Bytes} (h : (trMsgKeys s₁ k₁).cipherKey = (trMsgKeys s₂ k₂).cipherKey) : s₁ = s₂ ∧ k₁ = k₂ := hmac_inj (hkdfBlock1_inj h).1
theorem trMsgKeys_iv_inj {s₁ k₁ s₂ k₂ : Bytes} (h : (trMsgKeys s₁ k₁).iv = (trMsgKeys s₂ k₂).iv) : s₁ = s₂ ∧ k₁ = k₂ := hmac_inj (hkdfBlock3_inj h).1
theorem trMsgKeys_inj {s₁ k₁ s₂ k₂ : Bytes} (h : trMsgKeys s₁ k₁ = trMsgKeys s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ := trMsgKeys_macKey_inj (congrArg MessageKeys.macKey h)

theorem computeMac_inj {mk₁ ikS₁ ikR₁ w₁ mk₂ ikS₂ ikR₂ w₂ : Bytes}
    (h : computeMac mk₁ ikS₁ ikR₁ w₁ = computeMac mk₂ ikS₂ ikR₂ w₂) : mk₁ = mk₂ ∧ ikS₁ = ikS₂ ∧ ikR₁ = ikR₂ ∧ w₁ = w₂ := by
  obtain ⟨hmk, hmsg⟩ := hmac_inj (Trunc.trunc8_inj _ _ h)
  obtain ⟨hikS, hrest⟩ := concat_inj hmsg; obtain ⟨hikR, hw⟩ := concat_inj hrest; exact ⟨hmk, hikS, hikR, hw⟩

theorem spqrInit_inj {k₁ p₁ k₂ p₂ : Bytes} (h : Spqr.spqrInit k₁ p₁ = Spqr.spqrInit k₂ p₂) : k₁ = k₂ ∧ p₁ = p₂ := by
  have hv := congrArg (fun b : Bytes => b.view? Spqr.InitState.SubF) h
  simpa only [Spqr.spqrInit, BytesView.view_pack, Option.some.injEq, Spqr.InitState.SubF.mk.injEq] using hv

theorem spqrChainKey_inj {k₁ p₁ i₁ k₂ p₂ i₂ : Bytes}
    (h : Spqr.spqrChainKey k₁ p₁ i₁ = Spqr.spqrChainKey k₂ p₂ i₂) : k₁ = k₂ ∧ p₁ = p₂ ∧ i₁ = i₂ := by
  have hv := congrArg (fun b : Bytes => b.view? Spqr.ChainKey.SubF) h
  simpa only [Spqr.spqrChainKey, BytesView.view_pack, Option.some.injEq, Spqr.ChainKey.SubF.mk.injEq] using hv

theorem spqrRecv_init_snd_cases {k msg : Bytes} {d : Spqr.Direction} {idx : UInt32} {st' salt : Bytes}
    (h : Spqr.spqrRecv (Spqr.spqrInit k (Spqr.encodeSpqrDirectionParams d)) msg idx = some (st', salt)) :
    (idx = 0 ∧ salt = Spqr.zeroKey) ∨
      (idx ≠ 0 ∧ salt = Spqr.spqrChainKey k (Spqr.encodeSpqrDirectionParams d.flip) (Spqr.encodeSpqrIndexTerm idx)) := by
  unfold Spqr.spqrRecv at h; split at h; · cases h
  · simp only [Spqr.spqrInit, BytesView.view_pack, Spqr.spqrParamsDir?_spqrParams, Option.some.injEq, Prod.mk.injEq] at h
    by_cases hidx : idx = 0 <;> simp only [hidx, ↓reduceIte] at h
    · exact .inl ⟨hidx, h.2.symm⟩
    · exact .inr ⟨hidx, h.2.symm⟩

theorem trWireMsg_inj {v₁ v₂ : UInt8} {rk₁ ct₁ pq₁ rk₂ ct₂ pq₂ : Bytes} {c₁ pc₁ c₂ pc₂ : UInt32} {ev₁ ev₂ : TrWire.EncodingVariation}
    (h : TrWire.trWireMsg v₁ rk₁ c₁ pc₁ ct₁ pq₁ ev₁ = TrWire.trWireMsg v₂ rk₂ c₂ pc₂ ct₂ pq₂ ev₂) :
    v₁ = v₂ ∧ rk₁ = rk₂ ∧ c₁ = c₂ ∧ pc₁ = pc₂ ∧ ct₁ = ct₂ ∧ pq₁ = pq₂ ∧ ev₁ = ev₂ := by
  have hv := congrArg TrWire.trWireMsgFields? h
  simpa only [TrWire.trWireMsgFields?_trWireMsg, Option.some.injEq, TrWire.TrWireMsg.SubF.mk.injEq] using hv

theorem kemEncap_fst_inj {pk₁ e₁ pk₂ e₂ : Bytes} (h : (kemEncap pk₁ e₁).1 = (kemEncap pk₂ e₂).1) : pk₁ = pk₂ ∧ e₁ = e₂ := by
  have hv := congrArg (fun b : Bytes => b.view? PQKem.Encap.SubF) h
  simpa only [kemEncap, CanPQKem.kemEncap, BytesView.view_pack, Option.some.injEq, PQKem.Encap.SubF.mk.injEq] using hv

theorem kemEncap_inj {pk₁ e₁ pk₂ e₂ : Bytes} (h : kemEncap pk₁ e₁ = kemEncap pk₂ e₂) : pk₁ = pk₂ ∧ e₁ = e₂ :=
  kemEncap_fst_inj (congrArg Prod.fst h)

theorem view_concat_of_kemDecap {sk ct ss : Bytes} (h : kemDecap sk ct = some ss) : ss.view? Concat.Concat.SubF = none := by
  obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp h; exact view_concat_kemEncap_snd (kemPk sk) e

theorem dhSkOf_dhPk (sk : Bytes) : extractDhSecretKey (dhPk sk) = some sk := by
  simp only [extractDhSecretKey, dhPk, CanDH.dhPk, BytesView.view_pack]

theorem dhSkOf_eq_some_iff {pk sk : Bytes} : extractDhSecretKey pk = some sk ↔ pk = dhPk sk := by
  constructor
  · intro h; dsimp only [extractDhSecretKey] at h
    have hpack := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
    rcases hpk : pk.view? DiffieHellman.DhPk.SubF with _ | ⟨sk'⟩ <;> rw [hpk] at h hpack
    · cases h
    · injection h with hsk; subst hsk; exact hpack.symm
  · rintro rfl; exact dhSkOf_dhPk sk

theorem x25519Key_idem_of_view_none {pk : Bytes} (h : (X25519.normalizeX25519Key pk).view? X25519.Variant.SubF = none) :
    X25519.normalizeX25519Key (X25519.normalizeX25519Key pk) = X25519.normalizeX25519Key pk := by
  unfold X25519.normalizeX25519Key at h ⊢; rw [h]

theorem agree_x25519Key_of_view_none {pk : Bytes} (h : (X25519.normalizeX25519Key pk).view? X25519.Variant.SubF = none) (sk : Bytes) :
    agree (X25519.normalizeX25519Key pk) sk = agree pk sk := by simp only [agree, x25519Key_idem_of_view_none h]

theorem agree_eq_dh_of_sameDHKey_dhPk {pk a sk : Bytes} (h : SameDHKey pk (dhPk a)) : agree pk sk = dh (dhPk a) sk := by
  unfold SameDHKey at h; rw [x25519Key_dhPk] at h; simp only [agree, h]

theorem agree_dhPk_comm {pk a b : Bytes} (h : SameDHKey pk (dhPk a)) : agree pk b = agree (dhPk b) a := by
  rw [agree_of_sameDHKey h b, agree_comm]

theorem SameDHKey.refl (pk : Bytes) : SameDHKey pk pk := rfl
theorem SameDHKey.symm {pk₁ pk₂ : Bytes} (h : SameDHKey pk₁ pk₂) : SameDHKey pk₂ pk₁ := h.symm
theorem SameDHKey.trans {pk₁ pk₂ pk₃ : Bytes} (h₁ : SameDHKey pk₁ pk₂) (h₂ : SameDHKey pk₂ pk₃) : SameDHKey pk₁ pk₃ := h₁.trans h₂
theorem SameOPK.refl (o : Option Bytes) : SameOPK o o := rfl
theorem SameOPK.symm {o₁ o₂ : Option Bytes} (h : SameOPK o₁ o₂) : SameOPK o₂ o₁ := h.symm
theorem SameOPK.trans {o₁ o₂ o₃ : Option Bytes} (h₁ : SameOPK o₁ o₂) (h₂ : SameOPK o₂ o₃) : SameOPK o₁ o₃ := h₁.trans h₂
@[simp] theorem sameOPK_none_left {o : Option Bytes} : SameOPK none o ↔ o = none := by cases o <;> simp [SameOPK]
@[simp] theorem sameOPK_none_right {o : Option Bytes} : SameOPK o none ↔ o = none := by cases o <;> simp [SameOPK]

end Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
