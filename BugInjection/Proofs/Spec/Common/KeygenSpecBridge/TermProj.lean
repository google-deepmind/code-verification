/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Core Properties of `projTerm`, `unprojTerm`, `projGhost`, and `gamma_projTerm`

Proves the fundamental properties of the `keygen → legacy` term projection:
1. Payload / tag-term length, `gamma`, and disjointness (`projTerm_ne_zeroPad`,
   `projTerm_concat_ne_tagTerm`);
2. Length preservation (`projTerm_length`);
3. Left-inverse recovery (`unprojTerm_projTerm` under `FillAllowed`) and global injectivity on safe
   depth-bounded terms (`projTerm_inj`);
4. Projected ghost address recovery (`projGhost_addr_projTerm`) and `GhostAndSemMatchSetup`;
5. Exact concretization preservation (`gamma_projTerm`) across all 23 constructors of the 12-theory
   composed term algebra.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup OpaqueSymbolSemantics ProtocolSetup clamp clampByte ecKey gamma
   gamma' kyberKey litOf ofByteArray pubBytes randTerm)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup keygenCoinsLen keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenSpkNonce keygenSpkSec
   realKemDecap realKemPk realOpaqueSem realXeddsaSignSym setupRandomsAtN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (ExtractedBobPub KeygenCompatLegacy bridgeSem bridgeSem_spqr_eq_realOpaqueSem
   gamma'_patchInterpForKeygen kyber1024SkFromPkFast patchInterpForKeygen
   patchInterpForKeygen_pubBytes realKemPk_length setupRandomsAtN_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (attackerKnows_concat attackerKnows_litOf composedBytes_ind concat_inj gamma_concat gamma_litOf
   length_litOf litOf_ne_concat rec_eq_concretizeAll tagTerm tagTerm_attackerKnows tagTerm_gamma
   tagTerm_length termDepth termDepth_concat termDepth_dhPk termDepth_dh_pack termDepth_kdf
   termDepth_kemEncap termDepth_kemPk termDepth_kemRej termDepth_kemSS termDepth_lit termDepth_pos
   termDepth_rand termDepth_sign termDepth_spqrChainKey termDepth_spqrInit termDepth_spqrRecvKey
   termDepth_spqrRecvSt termDepth_spqrSendKey termDepth_spqrSendMsg termDepth_spqrSendSt
   termDepth_sym termDepth_trWire termDepth_trunc termDepth_var termDepth_vk zeroPad
   zeroPad_attackerKnows zeroPad_gamma zeroPad_inj zeroPad_length zeroTree zeroTree_attackerKnows
   zeroTree_gamma zeroTree_inj zeroTree_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign isFillTerm projGhost projTerm projTerm_concat
   projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap projTerm_kemPk projTerm_kemRej
   projTerm_kemSS projTerm_lit projTerm_rand projTerm_sign projTerm_spqrChainKey projTerm_spqrInit
   projTerm_spqrRecvKey projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg
   projTerm_spqrSendSt projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
   realXeddsaSignSym_length safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf
   safeTerm_kemEncap safeTerm_kemPk safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand
   safeTerm_sign safeTerm_spqrChainKey safeTerm_spqrInit safeTerm_spqrRecvKey safeTerm_spqrRecvSt
   safeTerm_spqrSendKey safeTerm_spqrSendMsg safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire
   safeTerm_trunc safeTerm_var safeTerm_vk unprojTerm unprojTerm_concat unprojTerm_dhPk
   unprojTerm_dh_pack unprojTerm_kdf unprojTerm_kemEncap unprojTerm_kemPk unprojTerm_kemRej
   unprojTerm_kemSS unprojTerm_lit unprojTerm_rand unprojTerm_sign unprojTerm_spqrChainKey
   unprojTerm_spqrInit unprojTerm_spqrRecvKey unprojTerm_spqrRecvSt unprojTerm_spqrSendKey
   unprojTerm_spqrSendMsg unprojTerm_spqrSendSt unprojTerm_sym unprojTerm_trWire unprojTerm_trunc
   unprojTerm_var unprojTerm_vk)

open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.ProjCfg

/-! ## 1. Payload, Tag-Term, and Disjointness Lemmas -/

theorem setupPayload_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k : Nat) : gamma interp S g (setupPayload k) = [] := by
  simp [setupPayload, gamma_concat, zeroPad_gamma]

theorem setupPayload_length (k : Nat) : (setupPayload k).length = 0 := by
  simp [setupPayload, DY.Concat.length_concat, length_litOf, zeroPad_length]

theorem setupPayload_attackerKnows (tr : ExecTrace) (k : Nat) :
    (setupPayload k).AttackerKnows tr :=
  attackerKnows_concat (attackerKnows_litOf tr []) (zeroPad_attackerKnows tr k)

theorem fillPayload_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : gamma interp S g (fillPayload t) = [] := by
  simp [fillPayload, gamma_concat, zeroPad_gamma, zeroTree_gamma]

theorem fillPayload_length (t : DY.Bytes) : (fillPayload t).length = 0 := by
  simp [fillPayload, DY.Concat.length_concat, zeroPad_length, zeroTree_length]

theorem fillPayload_attackerKnows (tr : ExecTrace) (t : DY.Bytes) :
    (fillPayload t).AttackerKnows tr :=
  attackerKnows_concat (zeroPad_attackerKnows tr 1) (zeroTree_attackerKnows tr t)

theorem setupPayload_ne_fillPayload (k : Nat) (t : DY.Bytes) :
    setupPayload k ≠ fillPayload t := by
  intro h
  obtain ⟨hl, _⟩ := concat_inj h
  exact litOf_ne_concat [] (zeroPad 0) (litOf []) hl

theorem setupPayload_inj {k₁ k₂ : Nat} (h : setupPayload k₁ = setupPayload k₂) : k₁ = k₂ := by
  obtain ⟨_, hr⟩ := concat_inj h
  exact zeroPad_inj hr

theorem tagTerm_inj {M : Nat} {p₁ p₂ : DY.Bytes} {v₁ v₂ : HwBytes}
    (h : tagTerm M p₁ v₁ = tagTerm M p₂ v₂) : p₁ = p₂ ∧ v₁ = v₂ := by
  obtain ⟨hl, hr⟩ := concat_inj h
  obtain ⟨_, hp⟩ := concat_inj hr
  have hv : v₁ = v₂ := by
    have hpack : ({ lit := ⟨(v₁.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack =
        ({ lit := ⟨(v₂.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack := hl
    rw [DY.BytesView.pack_inj] at hpack
    have harr : (v₁.map UInt8.ofBitVec).toArray = (v₂.map UInt8.ofBitVec).toArray :=
      congrArg (fun x : DY.Literal.Literal.SubF DY.Bytes => x.lit.data) hpack
    have hlist : v₁.map UInt8.ofBitVec = v₂.map UInt8.ofBitVec := by
      have hl := congrArg Array.toList harr
      simpa using hl
    have hmap := congrArg (List.map UInt8.toBitVec) hlist
    simp only [List.map_map] at hmap
    have hfn : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext UInt8.toBitVec_ofBitVec
    simpa [hfn] using hmap
  exact ⟨hp, hv⟩

theorem tagTerm_ne_setup (M : Nat) {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (v₁ v₂ : HwBytes) :
    tagTerm M (setupPayload k₁) v₁ ≠ tagTerm M (setupPayload k₂) v₂ := by
  intro h
  exact hne (setupPayload_inj (tagTerm_inj h).1)

theorem tagTerm_setup_ne_fill (M k : Nat) (t : DY.Bytes) (v₁ v₂ : HwBytes) :
    tagTerm M (setupPayload k) v₁ ≠ tagTerm M (fillPayload t) v₂ := by
  intro h
  exact setupPayload_ne_fillPayload k t (tagTerm_inj h).1

private theorem pack_ne_tagTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (M : Nat) (p : DY.Bytes) (v : HwBytes)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Concat.Concat.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    DY.BytesView.pack x ≠ tagTerm M p v := by
  intro heq
  exact DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := F) (F2 := DY.Concat.Concat.SubF) heq h

private theorem pack_ne_concat {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (l r : DY.Bytes)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Concat.Concat.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    DY.BytesView.pack x ≠ DY.Concat.concat l r := by
  intro heq
  exact DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := F) (F2 := DY.Concat.Concat.SubF) heq h

private theorem pack_ne_concat_false {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (l r : DY.Bytes) (heq : DY.BytesView.pack x = DY.Concat.concat l r)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Concat.Concat.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) : False :=
  pack_ne_concat x l r h heq

private theorem dh_ne_concat (a b l r : DY.Bytes) :
    DY.DiffieHellman.dh a b ≠ DY.Concat.concat l r := by
  simp only [DY.DiffieHellman.dh]
  split
  · split <;> exact pack_ne_concat _ l r
  · exact pack_ne_concat _ l r

private theorem tagTerm_ne_zeroPad_succ (M j : Nat) (p : DY.Bytes) (v : HwBytes) :
    tagTerm M p v ≠ zeroPad (j + 1) := by
  intro h
  obtain ⟨_, hr⟩ := concat_inj h
  exact litOf_ne_concat [] (zeroPad M) p hr.symm

/-- `projTerm` can only produce `zeroPad k` (`k ≤ cfg.M`) from a term of depth at least `k + 1`. -/
theorem projTerm_ne_zeroPad (cfg : ProjCfg) (t : DY.Bytes) :
    ∀ k, k ≤ cfg.M → projTerm cfg t = zeroPad k → k + 1 ≤ termDepth t := by
  refine composedBytes_ind
    (P := fun t => ∀ k, k ≤ cfg.M → projTerm cfg t = zeroPad k → k + 1 ≤ termDepth t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x k _ heq
    cases k with
    | zero => rw [termDepth_rand]
    | succ j => rw [projTerm_rand] at heq; exact absurd heq (pack_ne_concat x _ _)
  · intro x k _ heq
    cases k with
    | zero => rw [termDepth_lit]
    | succ j => rw [projTerm_lit] at heq; exact absurd heq (pack_ne_concat x _ _)
  · intro x ihl _ k hk heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.Concat.concat x.lhs x.rhs) = zeroPad (j + 1) at heq
      rw [projTerm_concat] at heq
      obtain ⟨hl, _⟩ := concat_inj heq
      have hjl := ihl j (by omega) hl
      change j + 1 + 1 ≤ termDepth (DY.Concat.concat x.lhs x.rhs)
      rw [termDepth_concat]; omega
  · intro x _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.DiffieHellman.dhPk x.sk) = zeroPad (j + 1) at heq
      rw [projTerm_dhPk] at heq
      split at heq
      · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
      · exact absurd heq (pack_ne_concat ({ sk := projTerm cfg x.sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes) _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      rw [projTerm_dh_pack] at heq
      split at heq
      · split at heq <;> exact absurd heq (dh_ne_concat _ _ _ _)
      · exact absurd heq (dh_ne_concat _ _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm) = zeroPad (j + 1) at heq
      rw [projTerm_kdf] at heq
      exact absurd heq (pack_ne_concat ({ salt := projTerm cfg x.salt, ikm := projTerm cfg x.ikm } :
        DY.KdfExtract.KdfExtract.SubF DY.Bytes) _ _)
  · intro x _ _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) = zeroPad (j + 1) at heq
      rw [projTerm_sym] at heq
      exact absurd heq (pack_ne_concat
        ({ key := projTerm cfg x.key, iv := projTerm cfg x.iv, msg := projTerm cfg x.msg } :
          DY.SymEnc.Enc.SubF DY.Bytes) _ _)
  · intro x _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.Trunc.trunc8 x.input) = zeroPad (j + 1) at heq
      rw [projTerm_trunc] at heq
      exact absurd heq (pack_ne_concat ({ input := projTerm cfg x.input } : DY.Trunc.Trunc8.SubF DY.Bytes) _ _)
  · intro x _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      rw [projTerm_var] at heq
      exact absurd heq (pack_ne_concat ({ x with key := projTerm cfg x.key } : DY.X25519.Variant.SubF DY.Bytes) _ _)
  · intro x _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.PQKem.kemPk x.sk) = zeroPad (j + 1) at heq
      rw [projTerm_kemPk] at heq
      split at heq
      · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
      · split at heq
        · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
        · split at heq
          · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
          · exact absurd heq (pack_ne_concat ({ sk := projTerm cfg x.sk } : DY.PQKem.Pk.SubF DY.Bytes) _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_kemEncap] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_kemSS] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      rw [projTerm_kemRej] at heq
      split at heq
      · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
      · exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      change projTerm cfg (DY.Signature.vk x.sk) = zeroPad (j + 1) at heq
      rw [projTerm_vk] at heq
      exact absurd heq (pack_ne_concat ({ sk := projTerm cfg x.sk } : DY.Signature.Vk.SubF DY.Bytes) _ _)
  · intro x _ _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j =>
      rw [projTerm_sign] at heq
      split at heq
      · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
      · split at heq
        · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
        · split at heq
          · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
          · split at heq
            · exact absurd heq (tagTerm_ne_zeroPad_succ cfg.M j _ _)
            · exact absurd heq (pack_ne_concat
                ({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce,
                   msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes) _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrInit] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrSendSt] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrSendKey] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrSendMsg] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrRecvSt] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrRecvKey] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_spqrChainKey] at heq; exact absurd heq (pack_ne_concat _ _ _)
  · intro x _ _ _ k _ heq
    cases k with
    | zero => exact termDepth_pos _
    | succ j => rw [projTerm_trWire] at heq; exact absurd heq (pack_ne_concat _ _ _)

private theorem tagTerm_ne_concat_zeroPad_succ (M : Nat) (hM : 1 ≤ M) (p q : DY.Bytes) (v : HwBytes) :
    tagTerm M p v ≠ DY.Concat.concat (zeroPad M) q := by
  intro h
  obtain ⟨hl, _⟩ := concat_inj h
  rcases M with _ | m
  · omega
  · exact litOf_ne_concat v (zeroPad m) (litOf []) hl

/-- No `Concat` term of depth `≤ cfg.M` projects to a `tagTerm cfg.M _ _`. -/
theorem projTerm_concat_ne_tagTerm (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {l r : DY.Bytes}
    (hd : termDepth (DY.Concat.concat l r) ≤ cfg.M) (pay : DY.Bytes) (v : HwBytes) :
    projTerm cfg (DY.Concat.concat l r) ≠ tagTerm cfg.M pay v := by
  intro h
  rw [projTerm_concat] at h
  obtain ⟨_, hr⟩ := concat_inj h
  have hdr : termDepth r < cfg.M := by rw [termDepth_concat] at hd; omega
  have hcontra : ∀ t, termDepth t < cfg.M → projTerm cfg t ≠ DY.Concat.concat (zeroPad cfg.M) pay := by
    intro t
    refine composedBytes_ind
      (P := fun t => termDepth t < cfg.M → projTerm cfg t ≠ DY.Concat.concat (zeroPad cfg.M) pay)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro x _ heq; rw [projTerm_rand] at heq; exact pack_ne_concat_false x _ _ heq
    · intro x _ heq; rw [projTerm_lit] at heq; exact pack_ne_concat_false x _ _ heq
    · intro x _ _ hdt heq
      change projTerm cfg (DY.Concat.concat x.lhs x.rhs) = _ at heq
      rw [projTerm_concat] at heq
      obtain ⟨hl1, _⟩ := concat_inj heq
      have hge := projTerm_ne_zeroPad cfg x.lhs cfg.M (Nat.le_refl _) hl1
      change termDepth (DY.Concat.concat x.lhs x.rhs) < cfg.M at hdt
      rw [termDepth_concat] at hdt; omega
    · intro x _ _ heq
      change projTerm cfg (DY.DiffieHellman.dhPk x.sk) = _ at heq
      rw [projTerm_dhPk] at heq
      split at heq
      · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
      · exact pack_ne_concat_false ({ sk := projTerm cfg x.sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes) _ _ heq
    · intro x _ _ _ heq
      rw [projTerm_dh_pack] at heq
      split at heq
      · split at heq <;> exact dh_ne_concat _ _ _ _ heq
      · exact dh_ne_concat _ _ _ _ heq
    · intro x _ _ _ heq
      change projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm) = _ at heq
      rw [projTerm_kdf] at heq; exact pack_ne_concat_false ({ salt := _, ikm := _ } : DY.KdfExtract.KdfExtract.SubF DY.Bytes) _ _ heq
    · intro x _ _ _ _ heq
      change projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) = _ at heq
      rw [projTerm_sym] at heq; exact pack_ne_concat_false ({ key := _, iv := _, msg := _ } : DY.SymEnc.Enc.SubF DY.Bytes) _ _ heq
    · intro x _ _ heq
      change projTerm cfg (DY.Trunc.trunc8 x.input) = _ at heq
      rw [projTerm_trunc] at heq; exact pack_ne_concat_false ({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes) _ _ heq
    · intro x _ _ heq
      rw [projTerm_var] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ heq
      change projTerm cfg (DY.PQKem.kemPk x.sk) = _ at heq
      rw [projTerm_kemPk] at heq
      split at heq
      · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
      · split at heq
        · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
        · split at heq
          · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
          · exact pack_ne_concat_false ({ sk := projTerm cfg x.sk } : DY.PQKem.Pk.SubF DY.Bytes) _ _ heq
    · intro x _ _ _ heq; rw [projTerm_kemEncap] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_kemSS] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq
      rw [projTerm_kemRej] at heq
      split at heq
      · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
      · exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ heq
      change projTerm cfg (DY.Signature.vk x.sk) = _ at heq
      rw [projTerm_vk] at heq; exact pack_ne_concat_false ({ sk := projTerm cfg x.sk } : DY.Signature.Vk.SubF DY.Bytes) _ _ heq
    · intro x _ _ _ _ heq
      rw [projTerm_sign] at heq
      split at heq
      · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
      · split at heq
        · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
        · split at heq
          · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
          · split at heq
            · exact tagTerm_ne_concat_zeroPad_succ cfg.M hM _ _ _ heq
            · exact pack_ne_concat_false ({ sk := _, nonce := _, msg := _ } : DY.Signature.Sign.SubF DY.Bytes) _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrInit] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrSendSt] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrSendKey] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrSendMsg] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrRecvSt] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ heq; rw [projTerm_spqrRecvKey] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ _ heq; rw [projTerm_spqrChainKey] at heq; exact pack_ne_concat_false _ _ _ heq
    · intro x _ _ _ _ heq; rw [projTerm_trWire] at heq; exact pack_ne_concat_false _ _ _ heq
  exact hcontra r hdr hr

/-! ## 2. `FillAllowed`, Left Inverse `unprojTerm_projTerm`, and Injectivity `projTerm_inj` -/

private def faRand : DY.Bytes.PartialFunction DY.Random.Random Prop := fun _ _ => True
private def faLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Prop := fun _ _ => True
private def faConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x rec => rec x.lhs ∧ rec x.rhs
private def faDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Prop :=
  fun x rec => rec x.sk
private def faDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Prop :=
  fun x rec => rec x.pk ∧ rec x.sk
private def faKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Prop :=
  fun x rec => rec x.salt ∧ rec x.ikm
private def faSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x rec => rec x.key ∧ rec x.iv ∧ rec x.msg
private def faTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Prop :=
  fun x rec => rec x.input
private def faVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x rec => rec x.key
private noncomputable def faKemPk (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Prop :=
  fun x rec => (isFillKemPk cfg x.sk → af x.pack) ∧ rec x.sk
private def faKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x rec => rec x.pk ∧ rec x.entropy
private def faKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Prop :=
  fun x rec => rec x.pk ∧ rec x.entropy
private noncomputable def faKemRej (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Prop :=
  fun x rec => (isFillKemRej cfg x.sk → af x.pack) ∧ rec x.sk ∧ rec x.cipher
private def faVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Prop :=
  fun x rec => rec x.sk
private noncomputable def faSign (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    DY.Bytes.PartialFunction DY.Signature.Sign.SubF Prop :=
  fun x rec => (isFillSign cfg x.nonce → af x.pack) ∧ rec x.sk ∧ rec x.nonce ∧ rec x.msg
private def faSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params
private def faSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def faSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def faSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def faSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def faSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def faSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params ∧ rec x.idx
private def faTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x rec => rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private abbrev faLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop
  | 0 => faLit
private abbrev faConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop
  | 0 => faConcat
private abbrev faDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop
  | 0 => faDhPk
  | 1 => faDh
private abbrev faKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop
  | 0 => faKdf
private abbrev faSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop
  | 0 => faSym
private abbrev faTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop
  | 0 => faTrunc
private abbrev faVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop
  | 0 => faVar
private noncomputable abbrev faKemFuns (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => faKemPk cfg af
  | 1 => faKemEncap
  | 2 => faKemSS
  | 3 => faKemRej cfg af
private noncomputable abbrev faSigFuns (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop
  | 0 => faVk
  | 1 => faSign cfg af
private abbrev faSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => faSpqrInit
  | 1 => faSpqrSendSt
  | 2 => faSpqrSendKey
  | 3 => faSpqrSendMsg
  | 4 => faSpqrRecvSt
  | 5 => faSpqrRecvKey
  | 6 => faSpqrChainKey
private abbrev faTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop
  | 0 => faTrWire

private noncomputable abbrev faAllFuns (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => faRand
  | 1 => DY.Bytes.PartialFunction.combine faLitFuns
  | 2 => DY.Bytes.PartialFunction.combine faConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine faDhFuns
  | 4 => DY.Bytes.PartialFunction.combine faKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine faSymFuns
  | 6 => DY.Bytes.PartialFunction.combine faTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine faVarFuns
  | 8 => DY.Bytes.PartialFunction.combine (faKemFuns cfg af)
  | 9 => DY.Bytes.PartialFunction.combine (faSigFuns cfg af)
  | 10 => DY.Bytes.PartialFunction.combine faSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine faTrWireFuns

private noncomputable abbrev fillAllowedFn (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (faAllFuns cfg af)

/-- Every `isFillKemPk` / `isFillSign` subterm of `t` satisfies `af`. -/
noncomputable def FillAllowed (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) : Prop :=
  t.rec (fillAllowedFn cfg af)

section FillAllowedUnfold
unseal DY.Bytes

private theorem rec_eq_fillAllowedFn (cfg : ProjCfg) (af : DY.Bytes → Prop)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (fillAllowedFn cfg af) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [fillAllowedFn, faAllFuns, faLitFuns, faConcatFuns, faDhFuns,
        faKdfFuns, faSymFuns, faTruncFuns, faVarFuns, faKemFuns, faSigFuns, faSpqrFuns,
        faTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    FillAllowed cfg af (DY.BytesView.pack x) = pf x (fun y _ => FillAllowed cfg af y) := by
  unfold FillAllowed
  rw [@DY.Bytes.rec_eq _ F _ _ Prop pf (fillAllowedFn cfg af) hsub x]

theorem fillAllowed_rand (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Random.Random DY.Bytes) :
    FillAllowed cfg af x.pack ↔ True := by rw [rec_eq_fillAllowedFn cfg af faRand]; rfl
theorem fillAllowed_lit (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Literal.Literal.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ True := by rw [rec_eq_fillAllowedFn cfg af faLit]; rfl
theorem fillAllowed_concat (cfg : ProjCfg) (af : DY.Bytes → Prop) (l r : DY.Bytes) :
    FillAllowed cfg af (DY.Concat.concat l r) ↔ FillAllowed cfg af l ∧ FillAllowed cfg af r := by
  change FillAllowed cfg af ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faConcat]; rfl
theorem fillAllowed_dhPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    FillAllowed cfg af (DY.DiffieHellman.dhPk s) ↔ FillAllowed cfg af s := by
  change FillAllowed cfg af ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faDhPk]; rfl
theorem fillAllowed_dh_pack (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.pk ∧ FillAllowed cfg af x.sk := by
  rw [rec_eq_fillAllowedFn cfg af faDh]; rfl
theorem fillAllowed_kdf (cfg : ProjCfg) (af : DY.Bytes → Prop) (s i : DY.Bytes) :
    FillAllowed cfg af (DY.KdfExtract.kdfExtract s i) ↔ FillAllowed cfg af s ∧ FillAllowed cfg af i := by
  change FillAllowed cfg af ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faKdf]; rfl
theorem fillAllowed_sym (cfg : ProjCfg) (af : DY.Bytes → Prop) (k i m : DY.Bytes) :
    FillAllowed cfg af (DY.SymEnc.symEnc k i m) ↔
      FillAllowed cfg af k ∧ FillAllowed cfg af i ∧ FillAllowed cfg af m := by
  change FillAllowed cfg af ({ key := k, iv := i, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faSym]; rfl
theorem fillAllowed_trunc (cfg : ProjCfg) (af : DY.Bytes → Prop) (a : DY.Bytes) :
    FillAllowed cfg af (DY.Trunc.trunc8 a) ↔ FillAllowed cfg af a := by
  change FillAllowed cfg af ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faTrunc]; rfl
theorem fillAllowed_var (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.X25519.Variant.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.key := by
  rw [rec_eq_fillAllowedFn cfg af faVar]; rfl
theorem fillAllowed_kemPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    FillAllowed cfg af (DY.PQKem.kemPk s) ↔
      (isFillKemPk cfg s → af (DY.PQKem.kemPk s)) ∧ FillAllowed cfg af s := by
  change FillAllowed cfg af ({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af (faKemPk cfg af)]; rfl
theorem fillAllowed_kemEncap (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.pk ∧ FillAllowed cfg af x.entropy := by
  rw [rec_eq_fillAllowedFn cfg af faKemEncap]; rfl
theorem fillAllowed_kemSS (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.pk ∧ FillAllowed cfg af x.entropy := by
  rw [rec_eq_fillAllowedFn cfg af faKemSS]; rfl
theorem fillAllowed_kemRej (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      (isFillKemRej cfg x.sk → af x.pack) ∧ FillAllowed cfg af x.sk ∧ FillAllowed cfg af x.cipher := by
  rw [rec_eq_fillAllowedFn cfg af (faKemRej cfg af)]; rfl
theorem fillAllowed_vk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    FillAllowed cfg af (DY.Signature.vk s) ↔ FillAllowed cfg af s := by
  change FillAllowed cfg af ({ sk := s } : DY.Signature.Vk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_fillAllowedFn cfg af faVk]; rfl
theorem fillAllowed_sign (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Signature.Sign.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      (isFillSign cfg x.nonce → af x.pack) ∧
      FillAllowed cfg af x.sk ∧ FillAllowed cfg af x.nonce ∧ FillAllowed cfg af x.msg := by
  rw [rec_eq_fillAllowedFn cfg af (faSign cfg af)]; rfl
theorem fillAllowed_spqrInit (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.authKey ∧ FillAllowed cfg af x.params := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrInit]; rfl
theorem fillAllowed_spqrSendSt (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.st ∧ FillAllowed cfg af x.coins := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrSendSt]; rfl
theorem fillAllowed_spqrSendKey (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.st ∧ FillAllowed cfg af x.coins := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrSendKey]; rfl
theorem fillAllowed_spqrSendMsg (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.st ∧ FillAllowed cfg af x.coins := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrSendMsg]; rfl
theorem fillAllowed_spqrRecvSt (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.st ∧ FillAllowed cfg af x.msg := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrRecvSt]; rfl
theorem fillAllowed_spqrRecvKey (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔ FillAllowed cfg af x.st ∧ FillAllowed cfg af x.msg := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrRecvKey]; rfl
theorem fillAllowed_spqrChainKey (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      FillAllowed cfg af x.authKey ∧ FillAllowed cfg af x.params ∧ FillAllowed cfg af x.idx := by
  rw [rec_eq_fillAllowedFn cfg af faSpqrChainKey]; rfl
theorem fillAllowed_trWire (cfg : ProjCfg) (af : DY.Bytes → Prop) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    FillAllowed cfg af x.pack ↔
      FillAllowed cfg af x.senderRatchetKey ∧ FillAllowed cfg af x.ciphertext ∧
      FillAllowed cfg af x.pqRatchet := by
  rw [rec_eq_fillAllowedFn cfg af faTrWire]; rfl

end FillAllowedUnfold

theorem fillAllowed_true (cfg : ProjCfg) (t : DY.Bytes) : FillAllowed cfg (fun _ => True) t := by
  refine composedBytes_ind (P := fun t => FillAllowed cfg (fun _ => True) t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; rw [fillAllowed_rand]; trivial
  · intro x; rw [fillAllowed_lit]; trivial
  · intro x h1 h2; change FillAllowed cfg _ (DY.Concat.concat x.lhs x.rhs); rw [fillAllowed_concat]; exact ⟨h1, h2⟩
  · intro x h1; change FillAllowed cfg _ (DY.DiffieHellman.dhPk x.sk); rw [fillAllowed_dhPk]; exact h1
  · intro x h1 h2; rw [fillAllowed_dh_pack]; exact ⟨h1, h2⟩
  · intro x h1 h2; change FillAllowed cfg _ (DY.KdfExtract.kdfExtract x.salt x.ikm); rw [fillAllowed_kdf]; exact ⟨h1, h2⟩
  · intro x h1 h2 h3; change FillAllowed cfg _ (DY.SymEnc.symEnc x.key x.iv x.msg); rw [fillAllowed_sym]; exact ⟨h1, h2, h3⟩
  · intro x h1; change FillAllowed cfg _ (DY.Trunc.trunc8 x.input); rw [fillAllowed_trunc]; exact h1
  · intro x h1; rw [fillAllowed_var]; exact h1
  · intro x h1; change FillAllowed cfg _ (DY.PQKem.kemPk x.sk); rw [fillAllowed_kemPk]; exact ⟨fun _ => trivial, h1⟩
  · intro x h1 h2; rw [fillAllowed_kemEncap]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_kemSS]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_kemRej]; exact ⟨fun _ => trivial, h1, h2⟩
  · intro x h1; change FillAllowed cfg _ (DY.Signature.vk x.sk); rw [fillAllowed_vk]; exact h1
  · intro x h1 h2 h3; rw [fillAllowed_sign]; exact ⟨fun _ => trivial, h1, h2, h3⟩
  · intro x h1 h2; rw [fillAllowed_spqrInit]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_spqrSendSt]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_spqrSendKey]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_spqrSendMsg]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_spqrRecvSt]; exact ⟨h1, h2⟩
  · intro x h1 h2; rw [fillAllowed_spqrRecvKey]; exact ⟨h1, h2⟩
  · intro x h1 h2 h3; rw [fillAllowed_spqrChainKey]; exact ⟨h1, h2, h3⟩
  · intro x h1 h2 h3; rw [fillAllowed_trWire]; exact ⟨h1, h2, h3⟩

theorem projTerm_randTerm (cfg : ProjCfg) (i n : Nat) :
    projTerm cfg (randTerm i n) = randTerm i n :=
  projTerm_rand cfg ⟨i, n⟩

theorem unprojTerm_randTerm (cfg : ProjCfg) (af : DY.Bytes → Prop) (i n : Nat) :
    unprojTerm cfg af (randTerm i n) = randTerm i n :=
  unprojTerm_rand cfg af ⟨i, n⟩

theorem projTerm_literalToBytes (cfg : ProjCfg) (b : ByteArray) :
    projTerm cfg (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  projTerm_lit cfg { lit := b }

theorem unprojTerm_literalToBytes (cfg : ProjCfg) (af : DY.Bytes → Prop) (b : ByteArray) :
    unprojTerm cfg af (DY.Literal.literalToBytes b) = DY.Literal.literalToBytes b :=
  unprojTerm_lit cfg af { lit := b }

theorem safeTerm_randTerm (cfg : ProjCfg) (i n : Nat) :
    SafeTerm cfg (randTerm i n) ↔
      randTerm i n ≠ randTerm 11 64 ∧ randTerm i n ≠ randTerm 16 64 ∧
      randTerm i n ≠ randTerm 17 64 ∧ randTerm i n ≠ randTerm cfg.baseA 32 ∧
      randTerm i n ≠ randTerm (cfg.baseA + 1) 64 ∧ randTerm i n ≠ randTerm (cfg.baseA + 6) 64 ∧
      randTerm i n ≠ randTerm (cfg.baseA + 7) 64 ∧
      (cfg.w.withOpk = true → randTerm i n ≠ randTerm 26 64 ∧ randTerm i n ≠ randTerm 27 64) :=
  safeTerm_rand cfg ⟨i, n⟩

theorem unprojTerm_tSpkA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSpkA = cfg.extraPubSpkA := by
  have heq : DY.Concat.concat (litOf cfg.vSpkA) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 0)) =
      cfg.tSpkA := rfl
  rw [← heq, unprojTerm_concat]
  simp only [heq, ↓reduceIte]

theorem unprojTerm_tSigSpkA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSigSpkA = cfg.extraSigSpkA := by
  have heq : DY.Concat.concat (litOf cfg.vSigSpkA) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 1)) =
      cfg.tSigSpkA := rfl
  have h01 : cfg.tSigSpkA ≠ cfg.tSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  rw [← heq, unprojTerm_concat]
  simp only [heq, h01, ↓reduceIte]

theorem unprojTerm_tPqA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tPqA = cfg.extraPubPqA := by
  have heq : DY.Concat.concat (litOf cfg.vPqA) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 2)) =
      cfg.tPqA := rfl
  have h20 : cfg.tPqA ≠ cfg.tSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h21 : cfg.tPqA ≠ cfg.tSigSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  rw [← heq, unprojTerm_concat]
  simp only [heq, h20, h21, ↓reduceIte]

theorem unprojTerm_tSigPqA (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    unprojTerm cfg af cfg.tSigPqA = cfg.extraSigPqA := by
  have heq : DY.Concat.concat (litOf cfg.vSigPqA) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 3)) =
      cfg.tSigPqA := rfl
  have h30 : cfg.tSigPqA ≠ cfg.tSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h31 : cfg.tSigPqA ≠ cfg.tSigSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h32 : cfg.tSigPqA ≠ cfg.tPqA := tagTerm_ne_setup cfg.M (by decide) _ _
  rw [← heq, unprojTerm_concat]
  simp only [heq, h30, h31, h32, ↓reduceIte]

theorem unprojTerm_tOtB (cfg : ProjCfg) (af : DY.Bytes → Prop) (hw : cfg.w.withOpk = true) :
    unprojTerm cfg af cfg.tOtB = extraPubOtB := by
  have heq : DY.Concat.concat (litOf cfg.vOtB) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 4)) =
      cfg.tOtB := rfl
  have h40 : cfg.tOtB ≠ cfg.tSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h41 : cfg.tOtB ≠ cfg.tSigSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h42 : cfg.tOtB ≠ cfg.tPqA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h43 : cfg.tOtB ≠ cfg.tSigPqA := tagTerm_ne_setup cfg.M (by decide) _ _
  rw [← heq, unprojTerm_concat]
  simp only [heq, hw, h40, h41, h42, h43, and_self, ↓reduceIte]

theorem unprojTerm_tSigOtB (cfg : ProjCfg) (af : DY.Bytes → Prop) (hw : cfg.w.withOpk = true) :
    unprojTerm cfg af cfg.tSigOtB = extraSigOtB := by
  have heq : DY.Concat.concat (litOf cfg.vSigOtB) (DY.Concat.concat (zeroPad cfg.M) (setupPayload 5)) =
      cfg.tSigOtB := rfl
  have h50 : cfg.tSigOtB ≠ cfg.tSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h51 : cfg.tSigOtB ≠ cfg.tSigSpkA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h52 : cfg.tSigOtB ≠ cfg.tPqA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h53 : cfg.tSigOtB ≠ cfg.tSigPqA := tagTerm_ne_setup cfg.M (by decide) _ _
  have h54 : cfg.tSigOtB ≠ cfg.tOtB := tagTerm_ne_setup cfg.M (by decide) _ _
  rw [← heq, unprojTerm_concat]
  simp only [heq, hw, h50, h51, h52, h53, h54, and_false, and_self, ↓reduceIte]

theorem unprojTerm_fillTag (cfg : ProjCfg) (af : DY.Bytes → Prop) (u : DY.Bytes) (v : HwBytes)
    (hft : isFillTerm u) (haf : af u) :
    unprojTerm cfg af (tagTerm cfg.M (fillPayload u) v) = u := by
  unfold tagTerm
  rw [unprojTerm_concat]
  have hne0 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tSpkA := (tagTerm_setup_ne_fill cfg.M 0 u _ v).symm
  have hne1 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tSigSpkA := (tagTerm_setup_ne_fill cfg.M 1 u _ v).symm
  have hne2 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tPqA := (tagTerm_setup_ne_fill cfg.M 2 u _ v).symm
  have hne3 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tSigPqA := (tagTerm_setup_ne_fill cfg.M 3 u _ v).symm
  have hne4 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tOtB := (tagTerm_setup_ne_fill cfg.M 4 u _ v).symm
  have hne5 : tagTerm cfg.M (fillPayload u) v ≠ cfg.tSigOtB := (tagTerm_setup_ne_fill cfg.M 5 u _ v).symm
  simp only [tagTerm] at hne0 hne1 hne2 hne3 hne4 hne5
  simp only [hne0, hne1, hne2, hne3, hne4, hne5, and_false, ↓reduceIte]
  have hvl : (litOf v).view? DY.Literal.Literal.SubF =
      some { lit := ⟨(v.map UInt8.ofBitVec).toArray⟩ } := DY.BytesView.view_pack _
  have hvr : (DY.Concat.concat (zeroPad cfg.M) (fillPayload u)).view? DY.Concat.Concat.SubF =
      some { lhs := zeroPad cfg.M, rhs := fillPayload u } := DY.BytesView.view_pack _
  have hvp : (fillPayload u).view? DY.Concat.Concat.SubF =
      some { lhs := zeroPad 1, rhs := zeroTree u } := DY.BytesView.view_pack _
  rw [hvl, hvr]
  dsimp only
  simp only [↓reduceIte]
  rw [hvp]
  dsimp only
  simp only [↓reduceIte]
  have hex : ∃ u', zeroTree u' = zeroTree u ∧ isFillTerm u' ∧ af u' := ⟨u, rfl, hft, haf⟩
  simp only [hex, ↓reduceDIte]
  exact zeroTree_inj (Classical.choose_spec hex).1

/-- `unprojTerm` is an unconditional homomorphism for `DY.DiffieHellman.dh`. -/
theorem unprojTerm_dh (cfg : ProjCfg) (af : DY.Bytes → Prop) (a b : DY.Bytes) :
    unprojTerm cfg af (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (unprojTerm cfg af a) (unprojTerm cfg af b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases ha : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [unprojTerm_dh_pack]
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [ha] at hp; exact hp.symm
    dsimp only
    split
    · rw [unprojTerm_dh_pack]
      change DY.DiffieHellman.dh (unprojTerm cfg af (DY.DiffieHellman.dhPk s.sk)) _ = _
      rw [← ha_eq]
    · rw [unprojTerm_dh_pack]
      change DY.DiffieHellman.dh (unprojTerm cfg af (DY.DiffieHellman.dhPk b))
        (unprojTerm cfg af s.sk) = _
      rw [unprojTerm_dhPk, DY.DiffieHellman.dh_commutes, ← unprojTerm_dhPk, ← ha_eq]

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

open Classical in
/-- `unprojTerm` is an unconditional left inverse of `projTerm` on all safe depth-bounded terms
satisfying `FillAllowed`. -/
theorem unprojTerm_projTerm (cfg : ProjCfg) (af : DY.Bytes → Prop) (hM : 1 ≤ cfg.M) (t : DY.Bytes) :
    SafeTerm cfg t → termDepth t ≤ cfg.M → FillAllowed cfg af t →
    unprojTerm cfg af (projTerm cfg t) = t := by
  refine composedBytes_ind
    (P := fun t => SafeTerm cfg t → termDepth t ≤ cfg.M → FillAllowed cfg af t →
      unprojTerm cfg af (projTerm cfg t) = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x _ _ _; rw [projTerm_rand, unprojTerm_rand]
  · intro x _ _ _; rw [projTerm_lit, unprojTerm_lit]
  · intro x ihl ihr hs hd hf
    change SafeTerm cfg (DY.Concat.concat x.lhs x.rhs) at hs
    change termDepth (DY.Concat.concat x.lhs x.rhs) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.Concat.concat x.lhs x.rhs) at hf
    rw [safeTerm_concat] at hs
    rw [fillAllowed_concat] at hf
    have hdl : termDepth x.lhs ≤ cfg.M := by rw [termDepth_concat] at hd; omega
    have hdr : termDepth x.rhs ≤ cfg.M := by rw [termDepth_concat] at hd; omega
    have hne : ∀ pay v, projTerm cfg (DY.Concat.concat x.lhs x.rhs) ≠ tagTerm cfg.M pay v :=
      projTerm_concat_ne_tagTerm cfg hM hd
    change unprojTerm cfg af (projTerm cfg (DY.Concat.concat x.lhs x.rhs)) = DY.Concat.concat x.lhs x.rhs
    rw [projTerm_concat, unprojTerm_concat]
    have hne0 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tSpkA := by
      rw [← projTerm_concat]; exact hne _ _
    have hne1 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tSigSpkA := by
      rw [← projTerm_concat]; exact hne _ _
    have hne2 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tPqA := by
      rw [← projTerm_concat]; exact hne _ _
    have hne3 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tSigPqA := by
      rw [← projTerm_concat]; exact hne _ _
    have hne4 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tOtB := by
      rw [← projTerm_concat]; exact hne _ _
    have hne5 : DY.Concat.concat (projTerm cfg x.lhs) (projTerm cfg x.rhs) ≠ cfg.tSigOtB := by
      rw [← projTerm_concat]; exact hne _ _
    simp only [hne0, hne1, hne2, hne3, hne4, hne5, and_false, ↓reduceIte]
    cases h1 : (projTerm cfg x.lhs).view? DY.Literal.Literal.SubF with
    | none =>
      dsimp only
      rw [ihl hs.1 hdl hf.1, ihr hs.2 hdr hf.2]
    | some bl =>
      cases h2 : (projTerm cfg x.rhs).view? DY.Concat.Concat.SubF with
      | none =>
        dsimp only
        rw [ihl hs.1 hdl hf.1, ihr hs.2 hdr hf.2]
      | some cr =>
        dsimp only
        by_cases hzp : cr.lhs = zeroPad cfg.M
        · exfalso
          have hl_eq : projTerm cfg x.lhs = litOf (ofByteArray bl.lit) := by
            have hp := DY.Bytes.pack_view? DY.Literal.Literal.SubF (projTerm cfg x.lhs)
            rw [h1] at hp
            have hlit_eq : (⟨((ofByteArray bl.lit).map UInt8.ofBitVec).toArray⟩ : ByteArray) = bl.lit := by
              cases bl with | mk b =>
              cases b with | mk arr =>
              simp only [ofByteArray, List.map_map]
              have hfn : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := funext UInt8.ofBitVec_toBitVec
              simp [hfn]
            unfold litOf; rw [hlit_eq]; exact hp.symm
          have hr_eq : projTerm cfg x.rhs = DY.Concat.concat (zeroPad cfg.M) cr.rhs := by
            have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF (projTerm cfg x.rhs)
            rw [h2] at hp; rw [← hzp]; exact hp.symm
          have htag : projTerm cfg (DY.Concat.concat x.lhs x.rhs) =
              tagTerm cfg.M cr.rhs (ofByteArray bl.lit) := by
            rw [projTerm_concat, hl_eq, hr_eq]; rfl
          exact hne cr.rhs (ofByteArray bl.lit) htag
        · simp only [hzp, ↓reduceIte]
          rw [ihl hs.1 hdl hf.1, ihr hs.2 hdr hf.2]
  · intro x ihs hs hd hf
    change SafeTerm cfg (DY.DiffieHellman.dhPk x.sk) at hs
    change termDepth (DY.DiffieHellman.dhPk x.sk) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.DiffieHellman.dhPk x.sk) at hf
    rw [safeTerm_dhPk] at hs; rw [fillAllowed_dhPk] at hf
    change unprojTerm cfg af (projTerm cfg (DY.DiffieHellman.dhPk x.sk)) = DY.DiffieHellman.dhPk x.sk
    rw [projTerm_dhPk]
    by_cases hbase : x.sk = randTerm cfg.baseA 32
    · simp only [hbase, ↓reduceIte, unprojTerm_tSpkA, extraPubSpkA]
    · simp only [hbase, ↓reduceIte, unprojTerm_dhPk]
      have hss : SafeTerm cfg x.sk := hs.resolve_left hbase
      have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_dhPk] at hd; omega
      rw [ihs hss hds hf]
  · intro x ihp ihs hs hd hf
    rw [safeTerm_dh_pack] at hs
    rw [fillAllowed_dh_pack] at hf
    have hdp : termDepth x.pk ≤ cfg.M := by rw [termDepth_dh_pack] at hd; omega
    have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_dh_pack] at hd; omega
    obtain ⟨hord, hbase | hboth⟩ := hs
    · obtain ⟨hsk, s, hpk, hsp, hsne⟩ := hbase
      have hvp : x.pk.view? DY.DiffieHellman.DhPk.SubF = some { sk := s } := by
        rw [hpk]; exact DY.BytesView.view_pack _
      have hunp_pk : unprojTerm cfg af (projTerm cfg (DY.DiffieHellman.dhPk s)) =
          DY.DiffieHellman.dhPk s := by
        rw [← hpk]; exact ihp hsp hdp hf.1
      rw [projTerm_dhPk] at hunp_pk
      simp only [hsne, ↓reduceIte, unprojTerm_dhPk] at hunp_pk
      have hunp_s : unprojTerm cfg af (projTerm cfg s) = s := by
        have hinj : ({ sk := unprojTerm cfg af (projTerm cfg s) } :
            DY.DiffieHellman.DhPk.SubF DY.Bytes) = { sk := s } :=
          DY.BytesView.pack_inj.mp hunp_pk
        exact congrArg DY.DiffieHellman.DhPk.SubF.sk hinj
      rw [projTerm_dh_pack]
      simp only [hsk, ↓reduceIte, hvp, unprojTerm_dh, unprojTerm_tSpkA, hunp_s, extraPubSpkA]
      rw [DY.DiffieHellman.dh_commutes, ← hpk, ← hsk]
      exact dh_pack_of_ord x hord
    · have hne : x.sk ≠ randTerm cfg.baseA 32 := by
        intro heq
        have hsr := hboth.2
        rw [heq, safeTerm_randTerm] at hsr
        exact hsr.2.2.2.1 rfl
      rw [projTerm_dh_pack]
      simp only [hne, ↓reduceIte, unprojTerm_dh]
      rw [ihp hboth.1 hdp hf.1, ihs hboth.2 hds hf.2]
      exact dh_pack_of_ord x hord
  · intro x ih1 ih2 hs hd hf
    change SafeTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs
    change termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.KdfExtract.kdfExtract x.salt x.ikm) at hf
    rw [safeTerm_kdf] at hs; rw [fillAllowed_kdf] at hf
    have hd1 : termDepth x.salt ≤ cfg.M := by rw [termDepth_kdf] at hd; omega
    have hd2 : termDepth x.ikm ≤ cfg.M := by rw [termDepth_kdf] at hd; omega
    change unprojTerm cfg af (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm)) =
      DY.KdfExtract.kdfExtract x.salt x.ikm
    rw [projTerm_kdf, unprojTerm_kdf, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 ih3 hs hd hf
    change SafeTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) at hs
    change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.SymEnc.symEnc x.key x.iv x.msg) at hf
    rw [safeTerm_sym] at hs; rw [fillAllowed_sym] at hf
    have hd1 : termDepth x.key ≤ cfg.M := by rw [termDepth_sym] at hd; omega
    have hd2 : termDepth x.iv ≤ cfg.M := by rw [termDepth_sym] at hd; omega
    have hd3 : termDepth x.msg ≤ cfg.M := by rw [termDepth_sym] at hd; omega
    change unprojTerm cfg af (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) =
      DY.SymEnc.symEnc x.key x.iv x.msg
    rw [projTerm_sym, unprojTerm_sym, ih1 hs.1 hd1 hf.1, ih2 hs.2.1 hd2 hf.2.1, ih3 hs.2.2 hd3 hf.2.2]
  · intro x ih1 hs hd hf
    change SafeTerm cfg (DY.Trunc.trunc8 x.input) at hs
    change termDepth (DY.Trunc.trunc8 x.input) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.Trunc.trunc8 x.input) at hf
    rw [safeTerm_trunc] at hs; rw [fillAllowed_trunc] at hf
    have hd1 : termDepth x.input ≤ cfg.M := by rw [termDepth_trunc] at hd; omega
    change unprojTerm cfg af (projTerm cfg (DY.Trunc.trunc8 x.input)) = DY.Trunc.trunc8 x.input
    rw [projTerm_trunc, unprojTerm_trunc, ih1 hs hd1 hf]
  · intro x ih1 hs hd hf
    rw [safeTerm_var] at hs; rw [fillAllowed_var] at hf
    have hd1 : termDepth x.key ≤ cfg.M := by rw [termDepth_var] at hd; omega
    rw [projTerm_var, unprojTerm_var, ih1 hs hd1 hf]
  · intro x ih1 hs hd hf
    change SafeTerm cfg (DY.PQKem.kemPk x.sk) at hs
    change termDepth (DY.PQKem.kemPk x.sk) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.PQKem.kemPk x.sk) at hf
    rw [safeTerm_kemPk] at hs; rw [fillAllowed_kemPk] at hf
    change unprojTerm cfg af (projTerm cfg (DY.PQKem.kemPk x.sk)) = DY.PQKem.kemPk x.sk
    rw [projTerm_kemPk]
    by_cases h1 : x.sk = randTerm (cfg.baseA + 6) 64
    · simp only [h1, ↓reduceIte, unprojTerm_tPqA, extraPubPqA]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
      · simp only [h2, and_self, ↓reduceIte, unprojTerm_tOtB cfg af h2.1, extraPubOtB]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : isFillKemPk cfg x.sk
        · simp only [h3, ↓reduceIte]
          apply unprojTerm_fillTag
          · left; exact by
              change ((({ sk := x.sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).view? DY.PQKem.Pk.SubF).isSome
              rw [DY.BytesView.view_pack]; rfl
          · exact hf.1 h3
        · simp only [h3, ↓reduceIte]
          rw [unprojTerm_kemPk]
          by_cases h16 : x.sk = randTerm 16 64
          · rw [h16, projTerm_randTerm, unprojTerm_randTerm]
          · have hss : SafeTerm cfg x.sk := by
              rcases hs with h16' | h1' | ⟨hw, h2'⟩ | hss
              · exact absurd h16' h16
              · exact absurd h1' h1
              · exact absurd ⟨hw, h2'⟩ h2
              · exact hss
            have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_kemPk] at hd; omega
            rw [ih1 hss hds hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_kemEncap] at hs; rw [fillAllowed_kemEncap] at hf
    have hd1 : termDepth x.pk ≤ cfg.M := by rw [termDepth_kemEncap] at hd; omega
    have hd2 : termDepth x.entropy ≤ cfg.M := by rw [termDepth_kemEncap] at hd; omega
    rw [projTerm_kemEncap, unprojTerm_kemEncap, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_kemSS] at hs; rw [fillAllowed_kemSS] at hf
    have hd1 : termDepth x.pk ≤ cfg.M := by rw [termDepth_kemSS] at hd; omega
    have hd2 : termDepth x.entropy ≤ cfg.M := by rw [termDepth_kemSS] at hd; omega
    rw [projTerm_kemSS, unprojTerm_kemSS, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_kemRej] at hs; rw [fillAllowed_kemRej] at hf
    have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_kemRej] at hd; omega
    have hd2 : termDepth x.cipher ≤ cfg.M := by rw [termDepth_kemRej] at hd; omega
    rw [projTerm_kemRej]
    by_cases hfill : isFillKemRej cfg x.sk
    · simp only [hfill, ↓reduceIte]
      apply unprojTerm_fillTag
      · right; right; rw [DY.BytesView.view_pack]; rfl
      · exact hf.1 hfill
    · simp only [hfill, ↓reduceIte]
      rw [unprojTerm_kemRej, ih2 hs.2 hd2 hf.2.2]
      rcases x with ⟨sk, ci⟩; dsimp only at hs hd1 hf ih1 ⊢
      rcases hs.1 with h16 | hsk
      · rw [h16, projTerm_randTerm, unprojTerm_randTerm]
      · rw [ih1 hsk hd1 hf.2.1]
  · intro x ih1 hs hd hf
    change SafeTerm cfg (DY.Signature.vk x.sk) at hs
    change termDepth (DY.Signature.vk x.sk) ≤ cfg.M at hd
    change FillAllowed cfg af (DY.Signature.vk x.sk) at hf
    rw [safeTerm_vk] at hs; rw [fillAllowed_vk] at hf
    have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_vk] at hd; omega
    change unprojTerm cfg af (projTerm cfg (DY.Signature.vk x.sk)) = DY.Signature.vk x.sk
    rw [projTerm_vk, unprojTerm_vk, ih1 hs hd1 hf]
  · intro x ih1 ih2 ih3 hs hd hf
    rw [safeTerm_sign] at hs; rw [fillAllowed_sign] at hf
    rw [projTerm_sign]
    by_cases h1 : x.pack = cfg.extraSigSpkA
    · simp only [h1, ↓reduceIte, unprojTerm_tSigSpkA]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.pack = cfg.extraSigPqA
      · simp only [h2, ↓reduceIte, unprojTerm_tSigPqA]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : cfg.w.withOpk = true ∧ x.pack = extraSigOtB
        · simp only [h3, and_self, ↓reduceIte, unprojTerm_tSigOtB cfg af h3.1]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : isFillSign cfg x.nonce
          · simp only [h4, ↓reduceIte]
            apply unprojTerm_fillTag
            · right; left; rw [DY.BytesView.view_pack]; rfl
            · exact hf.1 h4
          · simp only [h4, ↓reduceIte]
            change unprojTerm cfg af
              (({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce,
                  msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack) = x.pack
            rw [unprojTerm_sign]
            rcases hs with heq | heq | ⟨hw, heq⟩ | heq | heq | ⟨_, hs1, hs2, hs3⟩
            · exact absurd heq h1
            · exact absurd heq h2
            · exact absurd ⟨hw, heq⟩ h3
            · rw [heq]; unfold bobSpkSigTerm DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
              have hbase5 : randTerm 10 32 ≠ randTerm cfg.baseA 32 := by
                intro he
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                dsimp only at hts; unfold baseA at hts; split at hts <;> omega
              have hx_eq : x = {
                  sk := randTerm 5 32, nonce := randTerm 11 64,
                  msg := DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) } :=
                DY.BytesView.pack_inj.mp heq
              subst hx_eq; dsimp only [DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.TripleRatchet.litByte]
              rw [projTerm_randTerm, unprojTerm_randTerm, projTerm_randTerm, unprojTerm_randTerm,
                  projTerm_concat, projTerm_literalToBytes, projTerm_dhPk]
              simp only [hbase5, ↓reduceIte, projTerm_randTerm]
              have hne : ∀ pay v,
                  DY.Concat.concat (DY.Literal.literalToBytes ⟨#[DY.Libsignal.PQXDH.ecKeyType]⟩)
                    (DY.DiffieHellman.dhPk (randTerm 10 32)) ≠ tagTerm cfg.M pay v := by
                intro pay v h; obtain ⟨_, hr⟩ := concat_inj h
                exact pack_ne_concat_false ({ sk := randTerm 10 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes) _ _ hr
              rw [unprojTerm_concat]
              simp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, hne, and_false, ↓reduceIte]
              have hvl : (DY.Literal.literalToBytes ⟨#[DY.Libsignal.PQXDH.ecKeyType]⟩ : DY.Bytes).view?
                  DY.Literal.Literal.SubF = some { lit := ⟨#[DY.Libsignal.PQXDH.ecKeyType]⟩ } :=
                DY.BytesView.view_pack _
              have hvr : (DY.DiffieHellman.dhPk (randTerm 10 32)).view? DY.Concat.Concat.SubF = none :=
                DY.BytesView.view?_pack_eq_none DY.Concat.Concat.SubF
                  ({ sk := randTerm 10 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
              rw [hvl, hvr]
              dsimp only
              rw [unprojTerm_literalToBytes, unprojTerm_dhPk, unprojTerm_randTerm]
            · rw [heq]; unfold bobLrPqSigTerm DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
              have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := by
                intro he
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                dsimp only at hts; unfold baseA at hts; split at hts <;> omega
              have hne26 : randTerm 16 64 ≠ randTerm 26 64 := by
                intro he
                have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                dsimp only at hts; omega
              have hnf16 : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
              have hx_eq : x = {
                  sk := randTerm 5 32, nonce := randTerm 17 64,
                  msg := DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) } :=
                DY.BytesView.pack_inj.mp heq
              subst hx_eq; dsimp only [DY.Libsignal.PQXDH.encodeKEM, DY.Libsignal.TripleRatchet.litByte]
              rw [projTerm_randTerm, unprojTerm_randTerm, projTerm_randTerm, unprojTerm_randTerm,
                  projTerm_concat, projTerm_literalToBytes, projTerm_kemPk]
              simp only [hneA, hne26, hnf16, and_false, ↓reduceIte, projTerm_randTerm]
              have hne : ∀ pay v,
                  DY.Concat.concat (DY.Literal.literalToBytes ⟨#[DY.Libsignal.PQXDH.kemKeyType]⟩)
                    (DY.PQKem.kemPk (randTerm 16 64)) ≠ tagTerm cfg.M pay v := by
                intro pay v h; obtain ⟨_, hr⟩ := concat_inj h
                exact pack_ne_concat_false ({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes) _ _ hr
              rw [unprojTerm_concat]
              simp only [tSpkA, tSigSpkA, tPqA, tSigPqA, tOtB, tSigOtB, hne, and_false, ↓reduceIte]
              have hvl : (DY.Literal.literalToBytes ⟨#[DY.Libsignal.PQXDH.kemKeyType]⟩ : DY.Bytes).view?
                  DY.Literal.Literal.SubF = some { lit := ⟨#[DY.Libsignal.PQXDH.kemKeyType]⟩ } :=
                DY.BytesView.view_pack _
              have hvr : (DY.PQKem.kemPk (randTerm 16 64)).view? DY.Concat.Concat.SubF = none :=
                DY.BytesView.view?_pack_eq_none DY.Concat.Concat.SubF
                  ({ sk := randTerm 16 64 } : DY.PQKem.Pk.SubF DY.Bytes)
              rw [hvl, hvr]
              dsimp only
              rw [unprojTerm_literalToBytes, unprojTerm_kemPk, unprojTerm_randTerm]
            · have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_sign] at hd; omega
              have hd2 : termDepth x.nonce ≤ cfg.M := by rw [termDepth_sign] at hd; omega
              have hd3 : termDepth x.msg ≤ cfg.M := by rw [termDepth_sign] at hd; omega
              rw [ih1 hs1 hd1 hf.2.1, ih2 hs2 hd2 hf.2.2.1, ih3 hs3 hd3 hf.2.2.2]; rfl
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrInit] at hs; rw [fillAllowed_spqrInit] at hf
    have hd1 : termDepth x.authKey ≤ cfg.M := by rw [termDepth_spqrInit] at hd; omega
    have hd2 : termDepth x.params ≤ cfg.M := by rw [termDepth_spqrInit] at hd; omega
    rw [projTerm_spqrInit, unprojTerm_spqrInit, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrSendSt] at hs; rw [fillAllowed_spqrSendSt] at hf
    have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendSt] at hd; omega
    have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendSt] at hd; omega
    rw [projTerm_spqrSendSt, unprojTerm_spqrSendSt, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrSendKey] at hs; rw [fillAllowed_spqrSendKey] at hf
    have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendKey] at hd; omega
    have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendKey] at hd; omega
    rw [projTerm_spqrSendKey, unprojTerm_spqrSendKey, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrSendMsg] at hs; rw [fillAllowed_spqrSendMsg] at hf
    have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendMsg] at hd; omega
    have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendMsg] at hd; omega
    rw [projTerm_spqrSendMsg, unprojTerm_spqrSendMsg, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrRecvSt] at hs; rw [fillAllowed_spqrRecvSt] at hf
    have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrRecvSt] at hd; omega
    have hd2 : termDepth x.msg ≤ cfg.M := by rw [termDepth_spqrRecvSt] at hd; omega
    rw [projTerm_spqrRecvSt, unprojTerm_spqrRecvSt, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 hs hd hf
    rw [safeTerm_spqrRecvKey] at hs; rw [fillAllowed_spqrRecvKey] at hf
    have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrRecvKey] at hd; omega
    have hd2 : termDepth x.msg ≤ cfg.M := by rw [termDepth_spqrRecvKey] at hd; omega
    rw [projTerm_spqrRecvKey, unprojTerm_spqrRecvKey, ih1 hs.1 hd1 hf.1, ih2 hs.2 hd2 hf.2]
  · intro x ih1 ih2 ih3 hs hd hf
    rw [safeTerm_spqrChainKey] at hs; rw [fillAllowed_spqrChainKey] at hf
    have hd1 : termDepth x.authKey ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
    have hd2 : termDepth x.params ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
    have hd3 : termDepth x.idx ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
    rw [projTerm_spqrChainKey, unprojTerm_spqrChainKey,
        ih1 hs.1 hd1 hf.1, ih2 hs.2.1 hd2 hf.2.1, ih3 hs.2.2 hd3 hf.2.2]
  · intro x ih1 ih2 ih3 hs hd hf
    rw [safeTerm_trWire] at hs; rw [fillAllowed_trWire] at hf
    have hd1 : termDepth x.senderRatchetKey ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
    have hd2 : termDepth x.ciphertext ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
    have hd3 : termDepth x.pqRatchet ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
    rw [projTerm_trWire, unprojTerm_trWire,
        ih1 hs.1 hd1 hf.1, ih2 hs.2.1 hd2 hf.2.1, ih3 hs.2.2 hd3 hf.2.2]

/-- `projTerm` is globally injective on safe terms of depth `≤ cfg.M`. -/
theorem projTerm_inj (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {t₁ t₂ : DY.Bytes}
    (hs₁ : SafeTerm cfg t₁) (hd₁ : termDepth t₁ ≤ cfg.M)
    (hs₂ : SafeTerm cfg t₂) (hd₂ : termDepth t₂ ≤ cfg.M)
    (heq : projTerm cfg t₁ = projTerm cfg t₂) : t₁ = t₂ := by
  have h1 := unprojTerm_projTerm cfg (fun _ => True) hM t₁ hs₁ hd₁ (fillAllowed_true cfg t₁)
  have h2 := unprojTerm_projTerm cfg (fun _ => True) hM t₂ hs₂ hd₂ (fillAllowed_true cfg t₂)
  rw [← h1, heq, h2]

/-! ## 4. Projected Ghost Address Recovery & Concretization Preservation (`gamma_projTerm`) -/

theorem projGhost_addr_projTerm (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {w : DY.Bytes}
    (hs : SafeTerm cfg w) (hd : termDepth w ≤ cfg.M) :
    (projGhost cfg).addr (projTerm cfg w) = cfg.gN.addr w := by
  unfold projGhost
  dsimp only
  have hex : ∃ w₀, SafeTerm cfg w₀ ∧ termDepth w₀ ≤ cfg.M ∧ projTerm cfg w₀ = projTerm cfg w :=
    ⟨w, hs, hd, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hweq : Classical.choose hex = w :=
    projTerm_inj cfg hM hspec.1 hspec.2.1 hs hd hspec.2.2
  rw [hweq]

theorem clamp_idempotent (k : HwBytes) : clamp (clamp k) = clamp k := by
  have hbyte0 : ∀ b : BitVec 8, (b &&& 0xF8#8) &&& 0xF8#8 = b &&& 0xF8#8 := by decide
  have hbyte31 : ∀ b : BitVec 8,
      (((b &&& 0x7F#8) ||| 0x40#8) &&& 0x7F#8) ||| 0x40#8 = (b &&& 0x7F#8) ||| 0x40#8 := by decide
  unfold clamp
  split
  · rename_i hlen
    have hlen' : (k.mapIdx clampByte).length = 32 := by simp [hlen]
    simp only [hlen', ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_mapIdx]
    unfold clampByte
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte]; exact hbyte0 _
    · simp only [h0, ↓reduceIte]
      by_cases h31 : i = 31
      · subst h31; simp only [↓reduceIte]; exact hbyte31 _
      · simp only [h31, ↓reduceIte]
  · rfl

/-- Hypotheses needed for `gamma_projTerm` and `GhostAndSemMatchSetup`. -/
structure ProjHyps (cfg : ProjCfg) : Prop where
  hc : ExternContractsHoldKeygen cfg.interp
  hM : 1 ≤ cfg.M
  hNe : cfg.ks.alice ≠ cfg.ks.bob
  hnA : cfg.ks.nA = 0
  hnB : cfg.ks.nB = if cfg.w.withOpk then 1 else 0
  hcoinsA : cfg.ks.coinsA.length = keygenCoinsLen cfg.ks.nA
  hcoinsB : cfg.ks.coinsB.length = keygenCoinsLen cfg.ks.nB
  hikA : keygenIkSec cfg.ks.coinsA = cfg.w.aliceId
  hikB : keygenIkSec cfg.ks.coinsB = cfg.w.bobId
  hspkB : keygenSpkSec cfg.ks.coinsB = cfg.w.spk
  hopkB : cfg.w.withOpk = true → keygenOpkSec cfg.ks.coinsB 0 = cfg.w.opk
  hplaus : cfg.w.Plausible
  hbobPub : ExtractedBobPub cfg.interp cfg.ks cfg.w
  hgσ : ∀ p ∈ setupRandomsAtN cfg.ks, cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2

theorem projHyps_of_compat {cfg : ProjCfg} {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hc : ExternContractsHoldKeygen cfg.interp) (hM : 1 ≤ cfg.M)
    (hcompat : KeygenCompatLegacy cfg.ks cfg.w rawDirA rawDirB)
    (hbobPub : ExtractedBobPub cfg.interp cfg.ks cfg.w)
    (hgσ : ∀ p ∈ setupRandomsAtN cfg.ks, cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2) :
    ProjHyps cfg := by
  obtain ⟨hA, hB, _, _, hnA, hnB, hcoinsA, hcoinsB, hikA, _, hikB, _, hspkB, hopkB, hplaus, _⟩ := hcompat
  have hNe : cfg.ks.alice ≠ cfg.ks.bob := by rw [hA, hB]; decide
  exact ⟨hc, hM, hNe, hnA, hnB, hcoinsA, hcoinsB, hikA, hikB, hspkB, hopkB, hplaus, hbobPub, hgσ⟩

section GammaHelpers
unseal DY.Bytes

private theorem gamma_rand (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Random.Random DY.Bytes) :
    gamma interp S g x.pack = if x.size = 0 then [] else g.σ x.timestamp x.size := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeRandom g) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeRandom]
  split <;> rfl

private theorem gamma_lit (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma interp S g x.pack = ofByteArray x.lit := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit x]
  rfl

private theorem gamma_dhPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s : DY.Bytes) :
    gamma interp S g (DY.DiffieHellman.dhPk s) =
      (interp x25519PublicKeySymbol [clamp (gamma interp S g s)]).getD [] := by
  unfold gamma gamma'
  change (({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
  rfl

private theorem gamma_dh_pack (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma interp S g x.pack =
      (interp x25519AgreementSymbol
        [clamp (gamma interp S g x.sk), gamma interp S g x.pk]).getD [] := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeDh interp) x]
  rfl

private theorem gamma_dh (interp : ExternInterpretation) (hc : ExternCryptoLawsHold interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a b : DY.Bytes) :
    gamma interp S g (DY.DiffieHellman.dh a b) =
      (interp x25519AgreementSymbol [clamp (gamma interp S g b), gamma interp S g a]).getD [] := by
  simp only [DY.DiffieHellman.dh]
  cases ha : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact gamma_dh_pack interp S g { pk := a, sk := b }
  | some s =>
    have ha_eq : a = DY.DiffieHellman.dhPk s.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [ha] at hp; exact hp.symm
    dsimp only
    split
    · rw [gamma_dh_pack]; dsimp only
      change (interp x25519AgreementSymbol [clamp (gamma interp S g b),
        gamma interp S g (DY.DiffieHellman.dhPk s.sk)]).getD [] = _
      rw [← ha_eq]
    · rw [gamma_dh_pack]; dsimp only
      change (interp x25519AgreementSymbol [clamp (gamma interp S g s.sk),
        gamma interp S g (DY.DiffieHellman.dhPk b)]).getD [] = _
      rw [gamma_dhPk, hc.x25519_agreement_commutes, ← gamma_dhPk, ← ha_eq]

private theorem gamma_kdf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s i : DY.Bytes) :
    gamma interp S g (DY.KdfExtract.kdfExtract s i) =
      ByteSpecs.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction interp)
        (gamma interp S g s) (gamma interp S g i) := by
  unfold gamma gamma'
  change (({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKdf interp)]
  rfl

private theorem gamma_sym (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (k i m : DY.Bytes) :
    gamma interp S g (DY.SymEnc.symEnc k i m) =
      (interp DY.Libsignal.Refinement.aesCbcEncryptSymbol
        [gamma interp S g m, gamma interp S g k, (gamma interp S g i).take 16]).getD [] := by
  unfold gamma gamma'
  change (({ key := k, iv := i, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSym interp)]
  rfl

private theorem gamma_trunc (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (a : DY.Bytes) :
    gamma interp S g (DY.Trunc.trunc8 a) = (gamma interp S g a).take 8 := by
  unfold gamma gamma'
  change (({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeTrunc]
  rfl

private theorem gamma_var (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.variantBytes
        (DY.Libsignal.Refinement.torsionShift interp (gamma interp S g x.key) x.torsion)
        x.variation := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVariant interp) x]
  rfl

private theorem gamma_kemPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s : DY.Bytes) :
    gamma interp S g (DY.PQKem.kemPk s) = S.kemPk (gamma interp S g s) := by
  unfold gamma gamma'
  change (({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemPk S)]
  rfl

private theorem gamma_kemEncap (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma interp S g x.pack =
      if (gamma interp S g x.entropy).length = 32 then
        ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [gamma interp S g x.pk, gamma interp S g x.entropy]).getD []).take 1568
      else [] := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]
  split <;> rfl

private theorem gamma_kemSS (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma interp S g x.pack =
      if (gamma interp S g x.entropy).length = 32 then
        ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
          [gamma interp S g x.pk, gamma interp S g x.entropy]).getD []).drop 1568
      else [] := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S) x]
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]
  split <;> rfl

private theorem gamma_kemRej (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      S.kemDecap (gamma interp S g x.sk) (gamma interp S g x.cipher) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeKemRej S) x]
  rfl

private theorem gamma_vk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (s : DY.Bytes) :
    gamma interp S g (DY.Signature.vk s) = S.vk (gamma interp S g s) := by
  unfold gamma gamma'
  change (({ sk := s } : DY.Signature.Vk.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeVk S)]
  rfl

private theorem gamma_sign (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma interp S g x.pack =
      S.sign (gamma interp S g x.sk) (gamma interp S g x.nonce) (gamma interp S g x.msg) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSign S) x]
  rfl

private theorem gamma_spqrInit (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.init (gamma interp S g x.authKey) (gamma interp S g x.params) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrInit S) x]; rfl

private theorem gamma_spqrSendSt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.sendState (gamma interp S g x.st) (gamma interp S g x.coins) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendState S) x]; rfl

private theorem gamma_spqrSendKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (S.sendKey (gamma interp S g x.st) (gamma interp S g x.coins)) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S) x]; rfl

private theorem gamma_spqrSendMsg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma interp S g x.pack = S.sendMsg (gamma interp S g x.st) (gamma interp S g x.coins) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S) x]; rfl

private theorem gamma_spqrRecvSt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma interp S g x.pack = S.recvState (gamma interp S g x.st) (gamma interp S g x.msg) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvState S) x]; rfl

private theorem gamma_spqrRecvKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (S.recvKey (gamma interp S g x.st) (gamma interp S g x.msg)) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrRecvKey S) x]; rfl

private theorem gamma_spqrChainKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (S.chainKey (gamma interp S g x.authKey) (gamma interp S g x.params)
          (gamma interp S g x.idx)) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S) x]; rfl

private theorem gamma_trWire (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma interp S g x.pack =
      DY.Libsignal.Composed.Refinement.trWireBytes (g.addr x.pack) x.encodingVariation
        { version := x.version.toNat, ratchetKey := gamma interp S g x.senderRatchetKey,
          counter := x.counter.toNat, previousCounter := x.previousCounter.toNat,
          ciphertext := gamma interp S g x.ciphertext }
        (gamma interp S g x.pqRatchet) := by
  unfold gamma gamma'
  rw [rec_eq_concretizeAll (DY.Libsignal.Composed.Refinement.concretizeTrWire g) x]; rfl

private theorem gamma_randTerm (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (i n : Nat) :
    gamma interp S g (randTerm i n) = if n = 0 then [] else g.σ i n :=
  gamma_rand interp S g ⟨i, n⟩

private theorem gamma_literalToBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes b) = ofByteArray b :=
  gamma_lit interp S g ⟨b⟩

private theorem gamma_sign_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk nonce msg : DY.Bytes) :
    gamma interp S g (DY.Signature.sign sk nonce msg) =
      S.sign (gamma interp S g sk) (gamma interp S g nonce) (gamma interp S g msg) :=
  gamma_sign interp S g { sk, nonce, msg }

end GammaHelpers

private theorem setupRandom_sigma (cfg : ProjCfg) (h : ProjHyps cfg)
    {ts sz : Nat} (hmem : (ts, sz) ∈ setupRandomsAtN cfg.ks) :
    cfg.gN.σ ts sz = cfg.ks.fresh ts sz :=
  h.hgσ (ts, sz) hmem

private theorem projHyps_sigma_base (cfg : ProjCfg) (h : ProjHyps cfg) :
    cfg.gN.σ 0 32 = keygenIkSec cfg.ks.coinsA ∧
    cfg.gN.σ 5 32 = keygenIkSec cfg.ks.coinsB ∧
    cfg.gN.σ 10 32 = keygenSpkSec cfg.ks.coinsB ∧
    cfg.gN.σ 11 64 = keygenSpkNonce cfg.ks.coinsB ∧
    cfg.gN.σ 16 64 = keygenLrKyberSeed cfg.ks.coinsB ∧
    cfg.gN.σ 17 64 = keygenLrKyberNonce cfg.ks.coinsB ∧
    cfg.gN.σ cfg.baseA 32 = keygenSpkSec cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 1) 64 = keygenSpkNonce cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 6) 64 = keygenLrKyberSeed cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 7) 64 = keygenLrKyberNonce cfg.ks.coinsA ∧
    (cfg.w.withOpk = true →
      cfg.gN.σ 22 32 = keygenOpkSec cfg.ks.coinsB 0 ∧
      cfg.gN.σ 26 64 = keygenOtKyberSeed cfg.ks.coinsB 0 ∧
      cfg.gN.σ 27 64 = keygenOtKyberNonce cfg.ks.coinsB 0) := by
  have hr := setupRandomsAtN_eq cfg.ks h.hNe h.hnA h.hnB
  cases hw : cfg.w.withOpk <;> simp [hw, baseA] at hr ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (23, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (28, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (29, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (32, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (33, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (38, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (39, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (26, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (27, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]

/-- `projTerm` preserves `gamma` identically on every safe depth-bounded term! -/
theorem gamma_projTerm (cfg : ProjCfg) (h : ProjHyps cfg) (t : DY.Bytes) :
    SafeTerm cfg t → termDepth t ≤ cfg.M →
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg t) =
      gamma cfg.interp cfg.SN cfg.gN t := by
  have hsig := projHyps_sigma_base cfg h
  have hstep : ∀ t, SafeTerm cfg t → termDepth t ≤ cfg.M →
      gamma cfg.interp cfg.S0 (projGhost cfg) (projTerm cfg t) =
        gamma cfg.interp cfg.SN cfg.gN t := by
    intro t
    refine composedBytes_ind
      (P := fun t => SafeTerm cfg t → termDepth t ≤ cfg.M →
        gamma cfg.interp cfg.S0 (projGhost cfg) (projTerm cfg t) =
          gamma cfg.interp cfg.SN cfg.gN t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro x hs _
      rw [safeTerm_rand] at hs
      rw [projTerm_rand, gamma_rand, gamma_rand]
      split
      · rfl
      · unfold projGhost; dsimp only
        have h11 : (x.timestamp, x.size) ≠ (11, 64) := by
          intro heq; rcases x with ⟨ts, sz⟩; simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact hs.1 rfl
        have h16 : (x.timestamp, x.size) ≠ (16, 64) := by
          intro heq; rcases x with ⟨ts, sz⟩; simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact hs.2.1 rfl
        have h17 : (x.timestamp, x.size) ≠ (17, 64) := by
          intro heq; rcases x with ⟨ts, sz⟩; simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq; exact hs.2.2.1 rfl
        simp [h11, h16, h17]
    · intro x _ _; rw [projTerm_lit, gamma_lit, gamma_lit]
    · intro x ihl ihr hs hd
      change SafeTerm cfg (DY.Concat.concat x.lhs x.rhs) at hs
      change termDepth (DY.Concat.concat x.lhs x.rhs) ≤ cfg.M at hd
      rw [safeTerm_concat] at hs
      have hdl : termDepth x.lhs ≤ cfg.M := by rw [termDepth_concat] at hd; omega
      have hdr : termDepth x.rhs ≤ cfg.M := by rw [termDepth_concat] at hd; omega
      change gamma _ _ _ (projTerm cfg (DY.Concat.concat x.lhs x.rhs)) =
        gamma _ _ _ (DY.Concat.concat x.lhs x.rhs)
      rw [projTerm_concat, gamma_concat, gamma_concat, ihl hs.1 hdl, ihr hs.2 hdr]
    · intro x ihs hs hd
      change SafeTerm cfg (DY.DiffieHellman.dhPk x.sk) at hs
      change termDepth (DY.DiffieHellman.dhPk x.sk) ≤ cfg.M at hd
      rw [safeTerm_dhPk] at hs
      change gamma _ _ _ (projTerm cfg (DY.DiffieHellman.dhPk x.sk)) =
        gamma _ _ _ (DY.DiffieHellman.dhPk x.sk)
      rw [projTerm_dhPk]
      by_cases hbase : x.sk = randTerm cfg.baseA 32
      · simp only [hbase, ↓reduceIte, tSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        rw [gamma_dhPk, gamma_randTerm]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.1]
        unfold vSpkA pubBytes keygenSpkSec
        rw [clamp_idempotent]
      · simp only [hbase, ↓reduceIte]
        rw [gamma_dhPk, gamma_dhPk]
        have hss : SafeTerm cfg x.sk := hs.resolve_left hbase
        have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_dhPk] at hd; omega
        rw [ihs hss hds]
    · intro x ihp ihs hs hd
      rw [safeTerm_dh_pack] at hs
      have hdp : termDepth x.pk ≤ cfg.M := by rw [termDepth_dh_pack] at hd; omega
      have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_dh_pack] at hd; omega
      obtain ⟨_, hbase | hboth⟩ := hs
      · obtain ⟨hsk, s, hpk, hsp, hsne⟩ := hbase
        have hvp : x.pk.view? DY.DiffieHellman.DhPk.SubF = some { sk := s } := by
          rw [hpk]; exact DY.BytesView.view_pack _
        have ih_pk := ihp hsp hdp
        rw [hpk, projTerm_dhPk] at ih_pk
        simp only [hsne, ↓reduceIte] at ih_pk
        rw [gamma_dhPk, gamma_dhPk] at ih_pk
        rw [projTerm_dh_pack]
        simp only [hsk, ↓reduceIte, hvp]
        rw [gamma_dh cfg.interp h.hc.1,
            tSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _), vSpkA, pubBytes,
            h.hc.1.x25519_agreement_commutes, ih_pk]
        rw [gamma_dh_pack, hsk, hpk, gamma_randTerm, gamma_dhPk]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.1]
      · have hne : x.sk ≠ randTerm cfg.baseA 32 := by
          intro heq; have := hboth.2; rw [heq, safeTerm_randTerm] at this; exact this.2.2.2.1 rfl
        rw [projTerm_dh_pack]
        simp only [hne, ↓reduceIte]
        rw [gamma_dh cfg.interp h.hc.1, gamma_dh_pack, ihp hboth.1 hdp, ihs hboth.2 hds]
    · intro x ih1 ih2 hs hd
      change SafeTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm) at hs
      change termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm) ≤ cfg.M at hd
      rw [safeTerm_kdf] at hs
      have hd1 : termDepth x.salt ≤ cfg.M := by rw [termDepth_kdf] at hd; omega
      have hd2 : termDepth x.ikm ≤ cfg.M := by rw [termDepth_kdf] at hd; omega
      change gamma _ _ _ (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm)) =
        gamma _ _ _ (DY.KdfExtract.kdfExtract x.salt x.ikm)
      rw [projTerm_kdf, gamma_kdf, gamma_kdf, ih1 hs.1 hd1, ih2 hs.2 hd2]
    · intro x ih1 ih2 ih3 hs hd
      change SafeTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) at hs
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hd
      rw [safeTerm_sym] at hs
      have hd1 : termDepth x.key ≤ cfg.M := by rw [termDepth_sym] at hd; omega
      have hd2 : termDepth x.iv ≤ cfg.M := by rw [termDepth_sym] at hd; omega
      have hd3 : termDepth x.msg ≤ cfg.M := by rw [termDepth_sym] at hd; omega
      change gamma _ _ _ (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) =
        gamma _ _ _ (DY.SymEnc.symEnc x.key x.iv x.msg)
      rw [projTerm_sym, gamma_sym, gamma_sym, ih1 hs.1 hd1, ih2 hs.2.1 hd2, ih3 hs.2.2 hd3]
    · intro x ih1 hs hd
      change SafeTerm cfg (DY.Trunc.trunc8 x.input) at hs
      change termDepth (DY.Trunc.trunc8 x.input) ≤ cfg.M at hd
      rw [safeTerm_trunc] at hs
      have hd1 : termDepth x.input ≤ cfg.M := by rw [termDepth_trunc] at hd; omega
      change gamma _ _ _ (projTerm cfg (DY.Trunc.trunc8 x.input)) =
        gamma _ _ _ (DY.Trunc.trunc8 x.input)
      rw [projTerm_trunc, gamma_trunc, gamma_trunc, ih1 hs hd1]
    · intro x ih1 hs hd
      rw [safeTerm_var] at hs
      have hd1 : termDepth x.key ≤ cfg.M := by rw [termDepth_var] at hd; omega
      rw [projTerm_var, gamma_var, gamma_var, ih1 hs hd1]
    · intro x ih1 hs hd
      change SafeTerm cfg (DY.PQKem.kemPk x.sk) at hs
      change termDepth (DY.PQKem.kemPk x.sk) ≤ cfg.M at hd
      rw [safeTerm_kemPk] at hs
      change gamma _ _ _ (projTerm cfg (DY.PQKem.kemPk x.sk)) =
        gamma _ _ _ (DY.PQKem.kemPk x.sk)
      rw [projTerm_kemPk]
      by_cases h1 : x.sk = randTerm (cfg.baseA + 6) 64
      · simp only [h1, ↓reduceIte, tPqA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        rw [gamma_kemPk, gamma_randTerm]
        dsimp only [SN, realOpaqueSem]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.2.2.2.2.2.2.2.1]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
        · simp only [h2, and_self, ↓reduceIte, tOtB, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
          rw [gamma_kemPk, gamma_randTerm]
          dsimp only [SN, realOpaqueSem]
          simp only [Nat.reduceEqDiff, ↓reduceIte, (hsig.2.2.2.2.2.2.2.2.2.2 h2.1).2.1]; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : isFillKemPk cfg x.sk
          · simp only [h3, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _)]
            rw [gamma_kemPk]
            have h3eq := h3.2.1
            dsimp only [SN, realOpaqueSem] at h3eq ⊢
            rw [h3eq]
          · simp only [h3, ↓reduceIte]
            rw [gamma_kemPk, gamma_kemPk]
            by_cases h16 : x.sk = randTerm 16 64
            · rw [h16, projTerm_randTerm, gamma_randTerm, gamma_randTerm]
              dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
              simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, hsig.2.2.2.2.1]
            · have hss : SafeTerm cfg x.sk := by
                rcases hs with h16' | h1' | ⟨hw, h2'⟩ | hss
                · exact absurd h16' h16
                · exact absurd h1' h1
                · exact absurd ⟨hw, h2'⟩ h2
                · exact hss
              have hds : termDepth x.sk ≤ cfg.M := by rw [termDepth_kemPk] at hd; omega
              rw [ih1 hss hds]
              by_cases hff : gamma cfg.interp cfg.SN cfg.gN x.sk = fillFresh 16 64
              · dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hff ⊢
                simp only [hff, ↓reduceIte]
                have heq : realKemPk (fillFresh 16 64) = cfg.w.kyberPk := by
                  by_contra hne
                  exact h3 ⟨h16, hff, hne⟩
                rw [heq, h.hbobPub.hkemPk]
              · dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hff ⊢
                simp only [hff, ↓reduceIte]
    · intro x ih1 ih2 hs hd
      rw [safeTerm_kemEncap] at hs
      have hd1 : termDepth x.pk ≤ cfg.M := by rw [termDepth_kemEncap] at hd; omega
      have hd2 : termDepth x.entropy ≤ cfg.M := by rw [termDepth_kemEncap] at hd; omega
      rw [projTerm_kemEncap, gamma_kemEncap, gamma_kemEncap, ih1 hs.1 hd1, ih2 hs.2 hd2]
    · intro x ih1 ih2 hs hd
      rw [safeTerm_kemSS] at hs
      have hd1 : termDepth x.pk ≤ cfg.M := by rw [termDepth_kemSS] at hd; omega
      have hd2 : termDepth x.entropy ≤ cfg.M := by rw [termDepth_kemSS] at hd; omega
      rw [projTerm_kemSS, gamma_kemSS, gamma_kemSS, ih1 hs.1 hd1, ih2 hs.2 hd2]
    · intro x ih1 ih2 hs hd
      rw [safeTerm_kemRej] at hs
      have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_kemRej] at hd; omega
      have hd2 : termDepth x.cipher ≤ cfg.M := by rw [termDepth_kemRej] at hd; omega
      rw [projTerm_kemRej]
      by_cases hfill : isFillKemRej cfg x.sk
      · simp only [hfill, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _), gamma_kemRej]
      · simp only [hfill, ↓reduceIte, gamma_kemRej, ih2 hs.2 hd2]
        rcases hs.1 with h16 | hsk
        · rw [h16, projTerm_randTerm, gamma_randTerm, gamma_randTerm]
          dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
          simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte, hsig.2.2.2.2.1]
        · have hne16 : x.sk ≠ randTerm 16 64 := by
            intro heq; rw [heq, safeTerm_randTerm] at hsk; exact hsk.2.1 rfl
          have hneff : gamma cfg.interp cfg.SN cfg.gN x.sk ≠ fillFresh 16 64 :=
            fun hff => hfill ⟨hne16, hff⟩
          rw [ih1 hsk hd1]
          dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hneff ⊢
          simp only [hneff, ↓reduceIte]
    · intro x ih1 hs hd
      change SafeTerm cfg (DY.Signature.vk x.sk) at hs
      change termDepth (DY.Signature.vk x.sk) ≤ cfg.M at hd
      rw [safeTerm_vk] at hs
      have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_vk] at hd; omega
      change gamma _ _ _ (projTerm cfg (DY.Signature.vk x.sk)) =
        gamma _ _ _ (DY.Signature.vk x.sk)
      rw [projTerm_vk, gamma_vk, gamma_vk, ih1 hs hd1]; rfl
    · intro x ih1 ih2 ih3 hs hd
      rw [safeTerm_sign] at hs
      rw [projTerm_sign]
      by_cases h1 : x.pack = cfg.extraSigSpkA
      · simp only [h1, ↓reduceIte, tSigSpkA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
        unfold extraSigSpkA extraPubSpkA DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
        rw [gamma_sign_eq]
        dsimp only [SN, realOpaqueSem]
        rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_dhPk, gamma_randTerm]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.1, hsig.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.1]
        unfold vSigSpkA vSpkA ecKey pubBytes keygenSpkSec
        rw [clamp_idempotent]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : x.pack = cfg.extraSigPqA
        · simp only [h2, ↓reduceIte, tSigPqA, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
          unfold extraSigPqA extraPubPqA DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
          rw [gamma_sign_eq]
          dsimp only [SN, realOpaqueSem]
          rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_kemPk, gamma_randTerm]
          simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.1, hsig.2.2.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.2.1]
          rfl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : cfg.w.withOpk = true ∧ x.pack = extraSigOtB
          · simp only [h3, and_self, ↓reduceIte, tSigOtB, tagTerm_gamma _ _ _ _ (setupPayload_gamma _ _ _ _)]
            unfold extraSigOtB extraPubOtB DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
            rw [gamma_sign_eq]
            dsimp only [SN, realOpaqueSem]
            rw [gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes, gamma_kemPk, gamma_randTerm]
            simp only [Nat.reduceEqDiff, ↓reduceIte, hsig.2.1,
              (hsig.2.2.2.2.2.2.2.2.2.2 h3.1).2.2, (hsig.2.2.2.2.2.2.2.2.2.2 h3.1).2.1]
            rfl
          · simp only [h3, ↓reduceIte]
            by_cases h4 : isFillSign cfg x.nonce
            · simp only [h4, ↓reduceIte, tagTerm_gamma _ _ _ _ (fillPayload_gamma _ _ _ _), gamma_sign]
            · simp only [h4, ↓reduceIte]
              change gamma _ _ _
                (({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce,
                    msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack) = _
              rw [gamma_sign, gamma_sign]
              rcases hs with heq | heq | ⟨hw, heq⟩ | heq | heq | ⟨_, hs1, hs2, hs3⟩
              · exact absurd heq h1
              · exact absurd heq h2
              · exact absurd ⟨hw, heq⟩ h3
              · have hx_eq : x = {
                    sk := randTerm 5 32, nonce := randTerm 11 64,
                    msg := DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) } :=
                  DY.BytesView.pack_inj.mp heq
                subst hx_eq
                have hbase10 : randTerm 10 32 ≠ randTerm cfg.baseA 32 := by
                  intro he
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                  dsimp only at hts; unfold baseA at hts; split at hts <;> omega
                dsimp only [DY.Libsignal.PQXDH.encodeEC, DY.Libsignal.TripleRatchet.litByte]
                rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes, projTerm_dhPk]
                simp only [hbase10, ↓reduceIte, projTerm_randTerm]
                rw [gamma_randTerm, gamma_randTerm, gamma_randTerm, gamma_randTerm,
                    gamma_concat, gamma_concat, gamma_literalToBytes, gamma_literalToBytes,
                    gamma_dhPk, gamma_dhPk, gamma_randTerm, gamma_randTerm]
                dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
                simp only [Nat.reduceEqDiff, Prod.mk.injEq,
                  ↓reduceIte, and_self, hsig.2.1, hsig.2.2.1, hsig.2.2.2.1]
              · have hx_eq : x = {
                    sk := randTerm 5 32, nonce := randTerm 17 64,
                    msg := DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) } :=
                  DY.BytesView.pack_inj.mp heq
                subst hx_eq
                have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := by
                  intro he
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                  dsimp only at hts; unfold baseA at hts; split at hts <;> omega
                have hne26 : randTerm 16 64 ≠ randTerm 26 64 := by
                  intro he
                  have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
                  dsimp only at hts; omega
                have hnf16 : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
                dsimp only [DY.Libsignal.PQXDH.encodeKEM, DY.Libsignal.TripleRatchet.litByte]
                rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes, projTerm_kemPk]
                simp only [hneA, hne26, hnf16, and_false, ↓reduceIte, projTerm_randTerm]
                rw [gamma_randTerm, gamma_randTerm, gamma_randTerm, gamma_randTerm,
                    gamma_concat, gamma_concat, gamma_literalToBytes, gamma_literalToBytes,
                    gamma_kemPk, gamma_kemPk, gamma_randTerm, gamma_randTerm]
                dsimp only [S0, SN, bridgeSem, realOpaqueSem, projGhost]
                have h17ne11 : fillFresh 17 64 ≠ fillFresh 11 64 := by decide
                simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and,
                  ↓reduceIte, and_self, hsig.2.1, hsig.2.2.2.2.1, hsig.2.2.2.2.2.1, h17ne11]
              · have hd1 : termDepth x.sk ≤ cfg.M := by rw [termDepth_sign] at hd; omega
                have hd2 : termDepth x.nonce ≤ cfg.M := by rw [termDepth_sign] at hd; omega
                have hd3 : termDepth x.msg ≤ cfg.M := by rw [termDepth_sign] at hd; omega
                rw [ih1 hs1 hd1, ih2 hs2 hd2, ih3 hs3 hd3]
                have hne11 : x.nonce ≠ randTerm 11 64 := by
                  intro heq; rw [heq, safeTerm_randTerm] at hs2; exact hs2.1 rfl
                have hne17 : x.nonce ≠ randTerm 17 64 := by
                  intro heq; rw [heq, safeTerm_randTerm] at hs2; exact hs2.2.2.1 rfl
                have hgn11 : gamma cfg.interp cfg.SN cfg.gN x.nonce ≠ fillFresh 11 64 :=
                  fun h11 => h4 ⟨hne11, hne17, Or.inl h11⟩
                have hgn17 : gamma cfg.interp cfg.SN cfg.gN x.nonce ≠ fillFresh 17 64 :=
                  fun h17 => h4 ⟨hne11, hne17, Or.inr h17⟩
                dsimp only [S0, SN, bridgeSem, realOpaqueSem] at hgn11 hgn17 ⊢
                simp only [hgn11, hgn17, ↓reduceIte]
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrInit] at hs
      have hd1 : termDepth x.authKey ≤ cfg.M := by rw [termDepth_spqrInit] at hd; omega
      have hd2 : termDepth x.params ≤ cfg.M := by rw [termDepth_spqrInit] at hd; omega
      rw [projTerm_spqrInit, gamma_spqrInit, gamma_spqrInit, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrSendSt] at hs
      have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendSt] at hd; omega
      have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendSt] at hd; omega
      rw [projTerm_spqrSendSt, gamma_spqrSendSt, gamma_spqrSendSt, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrSendKey] at hs
      have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendKey] at hd; omega
      have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendKey] at hd; omega
      rw [projTerm_spqrSendKey, gamma_spqrSendKey, gamma_spqrSendKey, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrSendMsg] at hs
      have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrSendMsg] at hd; omega
      have hd2 : termDepth x.coins ≤ cfg.M := by rw [termDepth_spqrSendMsg] at hd; omega
      rw [projTerm_spqrSendMsg, gamma_spqrSendMsg, gamma_spqrSendMsg, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrRecvSt] at hs
      have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrRecvSt] at hd; omega
      have hd2 : termDepth x.msg ≤ cfg.M := by rw [termDepth_spqrRecvSt] at hd; omega
      rw [projTerm_spqrRecvSt, gamma_spqrRecvSt, gamma_spqrRecvSt, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 hs hd
      rw [safeTerm_spqrRecvKey] at hs
      have hd1 : termDepth x.st ≤ cfg.M := by rw [termDepth_spqrRecvKey] at hd; omega
      have hd2 : termDepth x.msg ≤ cfg.M := by rw [termDepth_spqrRecvKey] at hd; omega
      rw [projTerm_spqrRecvKey, gamma_spqrRecvKey, gamma_spqrRecvKey, ih1 hs.1 hd1, ih2 hs.2 hd2]; rfl
    · intro x ih1 ih2 ih3 hs hd
      rw [safeTerm_spqrChainKey] at hs
      have hd1 : termDepth x.authKey ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
      have hd2 : termDepth x.params ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
      have hd3 : termDepth x.idx ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
      rw [projTerm_spqrChainKey, gamma_spqrChainKey, gamma_spqrChainKey,
          ih1 hs.1 hd1, ih2 hs.2.1 hd2, ih3 hs.2.2 hd3]; rfl
    · intro x ih1 ih2 ih3 hs hd
      rw [safeTerm_trWire] at hs
      have hd1 : termDepth x.senderRatchetKey ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
      have hd2 : termDepth x.ciphertext ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
      have hd3 : termDepth x.pqRatchet ≤ cfg.M := by rw [termDepth_trWire] at hd; omega
      have haddr : (projGhost cfg).addr (projTerm cfg x.pack) = cfg.gN.addr x.pack :=
        projGhost_addr_projTerm cfg h.hM (by rw [safeTerm_trWire]; exact hs) hd
      rw [projTerm_trWire] at haddr ⊢
      rw [gamma_trWire, gamma_trWire, haddr, ih1 hs.1 hd1, ih2 hs.2.1 hd2, ih3 hs.2.2 hd3]
  intro hs hd
  unfold gamma interp'
  rw [gamma'_patchInterpForKeygen]
  exact hstep t hs hd

/-- `(cfg.S0, projGhost cfg)` satisfies legacy `GhostAndSemMatchSetup` for `compRecordsReal cfg.interp' cfg.w`. -/
theorem ghostAndSemMatchSetup_projGhost (cfg : ProjCfg) (h : ProjHyps cfg)
    (hreal : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg cfg.interp) :
    GhostAndSemMatchSetup cfg.interp'
      (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal cfg.interp' cfg.w)
      cfg.S0 (projGhost cfg) := by
  have hsig := projHyps_sigma_base cfg h
  have hdecap := SetupBridge.bridgeSem_kemDecap_eq_kyberDecapsBytes hreal h.hbobPub.hkyberSk
  have hR := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_randomsAt
    cfg.interp' cfg.w
  have hPub := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_public
    cfg.interp' cfg.w
  have hOp := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_opaque
    cfg.interp' cfg.w
  have h17ne11 : fillFresh 17 64 ≠ fillFresh 11 64 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [hR] at hp
    cases hw : cfg.w.withOpk
    · rw [hw] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [projGhost, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal,
          PQXDHSpqrSetup.fresh, hsig.1, hsig.2.1, hsig.2.2.1, h.hikA, h.hikB, h.hspkB]
    · rw [hw] at hp
      simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
        simp [projGhost, Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal,
          PQXDHSpqrSetup.fresh, hsig.1, hsig.2.1, hsig.2.2.1, h.hikA, h.hikB, h.hspkB,
          (hsig.2.2.2.2.2.2.2.2.2.2 hw).1, h.hopkB hw]
  · intro t ht
    have hgp : ∀ u, gamma cfg.interp' cfg.S0 (projGhost cfg) u =
        gamma cfg.interp cfg.S0 (projGhost cfg) u := fun u => by
      unfold gamma interp'; rw [gamma'_patchInterpForKeygen]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    unfold ProtocolSetup.spkSigTerm ProtocolSetup.pqpkPubTerm ProtocolSetup.pqpkSigTerm at ht
    rcases ht with rfl | rfl | rfl
    · rw [hOp.1, hPub.1, hgp]
      unfold DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_eq, gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes,
          gamma_dhPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, ↓reduceIte,
        and_self, hsig.2.1, hsig.2.2.1, h.hikB, h.hspkB]
      have hcl : clamp cfg.w.spk = cfg.w.spk := by
        rw [← h.hspkB]; unfold keygenSpkSec; exact clamp_idempotent _
      rw [hcl]
      have hmsg : ofByteArray ⟨#[DY.Libsignal.PQXDH.ecKeyType]⟩ ++
            (cfg.interp x25519PublicKeySymbol [cfg.w.spk]).getD [] =
          ecKey (pubBytes cfg.interp cfg.w.spk) := by
        simp [ecKey, pubBytes, hcl, ofByteArray, DY.Libsignal.PQXDH.ecKeyType]
      rw [hmsg]
      exact h.hbobPub.hspkSig
    · rw [hOp.2.1, hPub.2.1, hgp]
      rw [gamma_kemPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte]
      exact h.hbobPub.hkemPk
    · rw [hOp.2.2, hPub.2.2, hgp]
      unfold DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [gamma_sign_eq, gamma_randTerm, gamma_randTerm, gamma_concat, gamma_literalToBytes,
          gamma_kemPk, gamma_randTerm]
      dsimp only [S0, bridgeSem, projGhost]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, false_and, ↓reduceIte,
        and_self, hsig.2.1, h.hikB, h17ne11, h.hbobPub.hkemPk]
      have hmsg : ofByteArray ⟨#[DY.Libsignal.PQXDH.kemKeyType]⟩ ++ cfg.w.kyberPk =
          kyberKey cfg.w.kyberPk := rfl
      rw [hmsg]
      exact h.hbobPub.hkpkSig
  · intro ct
    have hsec4 : DY.Libsignal.Composed.Refinement.secretBytes
        (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal cfg.interp' cfg.w) 4 =
        fillFresh 16 64 := by
      rw [DY.Libsignal.Composed.Refinement.secretBytes, hR]
      cases cfg.w.withOpk <;>
        simp [Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal,
          PQXDHSpqrSetup.fresh]
    rw [hsec4]
    exact hdecap ct

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
