/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Generic `MemoAll` Structural Combinators & Shared Shift Utilities (`NodesMemoCommon.lean`)

Factors the structural `∀ y ∈ (gamma' interp S g t).memo, P y` combinators duplicated across
`N39/NodesHelper.lean` (`MemoDisj39`), `N20/NodesHelper.lean` (`NoDhsBPk`),
`RecvChainPrivRetained/NodesHelper.lean`, and `DhRatchetNoSendStep/NodesHelper.lean`, together with
small shared helpers (`dhFlipKeysOk_createChain_dhPk`, `eq_false_of_not_eq_true`,
`forceExtraLeaves`, `suffix_0100_of_stateAnchorPair`).
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Binary.NodesMemoCommon

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac
   lit litByte trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics TrialCtx concretizeAll concretizeKemEncap concretizeKemSS
   concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvState concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym gamma gamma' litOf node
   ofByteArray opaqueNode randTerm spqrKeyNode trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemPk gamma'_litOf gamma'_literalToBytes gamma'_randTerm_nz gamma'_symEnc_real
   gamma'_trWireMsg gamma'_trunc8 gamma_concat gamma_dhPk_real gamma_hmac_real hmacSha256Fast
   interp_x25519Dh_real interp_x25519Pub_real x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq uint32_serialize_singleton x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (Transparent transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (ShiftTermOk DhFlipKeysOk
   shiftTermOk_randTerm_of_ok shiftTermOk_randTerm_of_ge18 shiftTermOk_lit shiftTermOk_litOf
   shiftTermOk_lit_str shiftTermOk_litByte shiftTermOk_concat shiftTermOk_dhPk
   shiftTermOk_normalizeX25519Key shiftTermOk_agree_of_transparent shiftTermOk_kdf
   shiftTermOk_sym shiftTermOk_trunc shiftTermOk_kemPk_16 shiftTermOk_kemEncap shiftTermOk_kemSS
   shiftTermOk_spqrInit shiftTermOk_spqrChainKey shiftTermOk_spqrSend shiftTermOk_spqrRecv
   shiftTermOk_spqrRecvSt shiftTermOk_spqrRecvKey shiftTermOk_serializedIk shiftTermOk_hmac
   shiftTermOk_hkdfBlock1 shiftTermOk_hkdfBlock2 shiftTermOk_hkdfBlock3 shiftTermOk_pqxdhIkm
   shiftTermOk_pqxdhKdf shiftTermOk_kdfCk shiftTermOk_chainKeyAt shiftTermOk_createChain_of_transparent
   shiftTermOk_trMsgKeys shiftTermOk_computeMac shiftTermOk_trHonestWireMsg shiftTermOk_trialTerms
   shiftTermOk_parseTrSignalMsg shiftTermOk_trStateProxyRoots
   dhFlipKeysOk_mono dhFlipKeysOk_randTerm dhFlipKeysOk_lit dhFlipKeysOk_litOf
   dhFlipKeysOk_lit_str dhFlipKeysOk_litByte dhFlipKeysOk_concat dhFlipKeysOk_dhPk
   dhFlipKeysOk_normalizeX25519Key dhFlipKeysOk_agree_dhPk dhFlipKeysOk_kdf dhFlipKeysOk_sym
   dhFlipKeysOk_trunc dhFlipKeysOk_kemPk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemSS
   dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrChainKey dhFlipKeysOk_spqrSend dhFlipKeysOk_spqrRecv
   dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrRecvKey dhFlipKeysOk_serializedIk dhFlipKeysOk_hmac
   dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hkdfBlock3 dhFlipKeysOk_pqxdhIkm
   dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_kdfCk dhFlipKeysOk_chainKeyAt dhFlipKeysOk_trMsgKeys
   dhFlipKeysOk_computeMac dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trialTerms
   dhFlipKeysOk_parseTrSignalMsg dhFlipKeysOk_trStateProxyRoots)

/-! ## 1. Shared Misc Helpers -/

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

theorem dhFlipKeysOk_createChain_dhPk {P : Bytes → Prop} {rk k sk : Bytes}
    (hrk : DhFlipKeysOk P rk) (hk : DhFlipKeysOk P k) (hsk : DhFlipKeysOk P sk)
    (hk_in : P k) (hsk_in : P sk) :
    DhFlipKeysOk P (createChain rk (dhPk k) sk).1 ∧
    DhFlipKeysOk P (createChain rk (dhPk k) sk).2 :=
  let hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk hk hsk hk_in hsk_in)
  ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
   dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

@[expose] def forceExtraLeaves :
    List (Nat × Nat × HwBytes) → (List (Nat × Nat × HwBytes) → Bool) → Bool
  | [], k => k []
  | (a, b, bs) :: rest, k =>
    forceListBV8 bs fun bs' =>
      forceExtraLeaves rest fun rest' => k ((a, b, bs') :: rest')

theorem forceExtraLeaves_eq :
    ∀ (xs : List (Nat × Nat × HwBytes)) (k : List (Nat × Nat × HwBytes) → Bool),
      forceExtraLeaves xs k = k xs
  | [], _ => rfl
  | (_, _, bs) :: rest, k => by
    simp only [forceExtraLeaves, forceListBV8_eq, forceExtraLeaves_eq]

/-! ## 2. Generic `MemoAll` Structural Combinators -/

/-- Universal memo predicate `∀ y ∈ (gamma' interp S g t).memo, P y`. -/
@[expose] def MemoAll (P : Bytes × Bytes × HwBytes → Prop)
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (t : Bytes) : Prop :=
  ∀ y ∈ (gamma' interp S g t).memo, P y

theorem memoAll_mono {P Q : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {t : Bytes}
    (himp : ∀ y, P y → Q y) (ht : MemoAll P interp S g t) : MemoAll Q interp S g t :=
  fun y hy => himp y (ht y hy)

theorem memoAll_lit {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (ba : ByteArray)
    (hroot : P (DY.Literal.literalToBytes ba, DY.Literal.literalToBytes ba, ofByteArray ba)) :
    MemoAll P interp S g (DY.Literal.literalToBytes ba) := by
  intro y hy; rw [gamma'_literalToBytes] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy; exact hroot

theorem memoAll_litOf {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (bs : HwBytes) (hroot : P (litOf bs, litOf bs, bs)) :
    MemoAll P interp S g (litOf bs) := by
  intro y hy; rw [gamma'_litOf] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy; exact hroot

theorem memoAll_rand {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts sz : Nat} (hsz : sz ≠ 0)
    (hroot : P (randTerm ts sz, randTerm ts sz, g.σ ts sz)) :
    MemoAll P interp S g (randTerm ts sz) := by
  intro y hy; rw [gamma'_randTerm_nz interp S g hsz] at hy
  simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy; exact hroot

theorem memoAll_concat {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {a b : Bytes}
    (ha : MemoAll P interp S g a) (hb : MemoAll P interp S g b)
    (hroot : P (DY.Concat.concat a b,
      DY.Concat.concat (gamma' interp S g a).shape (gamma' interp S g b).shape,
      gamma interp S g a ++ gamma interp S g b)) :
    MemoAll P interp S g (DY.Concat.concat a b) := by
  intro y hy; rw [gamma'_concat] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hroot
  · exact ha y h1
  · exact hb y h2

theorem memoAll_dhPk {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {sk : Bytes}
    (hlen : (gamma interp S g sk).length = 32)
    (hsk : MemoAll P interp S g sk)
    (hroot : P (dhPk sk, dhPk (gamma' interp S g sk).shape,
      x25519PubBytesFast (gamma interp S g sk))) :
    MemoAll P interp S g (dhPk sk) := by
  intro y hy; rw [gamma'_dhPk_real S g hReal hlen] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact hroot
  · exact hsk y h1

theorem memoAll_dh_pack {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {pk sk : Bytes}
    (hpk_len : (gamma interp S g pk).length = 32)
    (hsk_len : (gamma interp S g sk).length = 32)
    (hpk : MemoAll P interp S g pk) (hsk : MemoAll P interp S g sk)
    (hroot : P (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF Bytes).pack,
      ({ pk := (gamma' interp S g pk).shape, sk := (gamma' interp S g sk).shape } :
        DY.DiffieHellman.Dh.SubF Bytes).pack,
      x25519DhBytesFast (gamma interp S g sk) (gamma interp S g pk))) :
    MemoAll P interp S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF Bytes).pack) := by
  intro y hy; rw [gamma'_dh_pack_real S g hReal hpk_len hsk_len] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hroot
  · exact hpk y h1
  · exact hsk y h2

theorem memoAll_agree_dhPk {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {sk1 sk2 : Bytes}
    (hl1 : (gamma interp S g sk1).length = 32)
    (hl2 : (gamma interp S g sk2).length = 32)
    (hsk1 : MemoAll P interp S g sk1) (hsk2 : MemoAll P interp S g sk2)
    (hpk1 : MemoAll P interp S g (dhPk sk1)) (hpk2 : MemoAll P interp S g (dhPk sk2))
    (hroot : ∀ t sh, P (t, sh, x25519DhBytesFast (gamma interp S g sk1)
      (x25519PubBytesFast (gamma interp S g sk2)))) :
    MemoAll P interp S g (DY.X25519.agree (dhPk sk2) sk1) := by
  have hdh_comm : x25519DhBytesFast (gamma interp S g sk2)
        (x25519PubBytesFast (gamma interp S g sk1)) =
      x25519DhBytesFast (gamma interp S g sk1)
        (x25519PubBytesFast (gamma interp S g sk2)) := by
    have hcomm := hc.1.x25519_agreement_commutes
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp S g sk2))
      (DY.Libsignal.Composed.Refinement.clamp (gamma interp S g sk1))
    rw [← interp_x25519Dh_real hReal hl2 (x25519PubBytesFast_length _),
        ← interp_x25519Pub_real hReal hl1, hcomm,
        interp_x25519Pub_real hReal hl2,
        interp_x25519Dh_real hReal hl1 (x25519PubBytesFast_length _)]
  have hpk1_len : (gamma interp S g (dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hl1]; exact x25519PubBytesFast_length _
  have hpk2_len : (gamma interp S g (dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hl2]; exact x25519PubBytesFast_length _
  unfold MemoAll DY.X25519.agree
  rw [x25519Key_dhPk_eq sk2]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
  have hv : (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ := DY.BytesView.view_pack _
  rw [hv]; dsimp only
  split
  · exact memoAll_dh_pack hReal hpk2_len hl1 hpk2 hsk1
      (by change P (_, _, x25519DhBytesFast (gamma interp S g sk1) (gamma interp S g (dhPk sk2)))
          rw [gamma_dhPk_real S g hReal hl2]; exact hroot _ _)
  · exact memoAll_dh_pack hReal hpk1_len hl2 hpk1 hsk2
      (by change P (_, _, x25519DhBytesFast (gamma interp S g sk2) (gamma interp S g (dhPk sk1)))
          rw [gamma_dhPk_real S g hReal hl1, hdh_comm]; exact hroot _ _)

theorem memoAll_kdf {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {salt ikm : Bytes}
    (hs : MemoAll P interp S g salt) (hi : MemoAll P interp S g ikm)
    (hroot : P (DY.KdfExtract.kdfExtract salt ikm,
      DY.KdfExtract.kdfExtract (gamma' interp S g salt).shape (gamma' interp S g ikm).shape,
      hmacSha256Fast (gamma interp S g salt) (gamma interp S g ikm))) :
    MemoAll P interp S g (DY.KdfExtract.kdfExtract salt ikm) := by
  intro y hy; rw [gamma'_kdfExtract_real S g hReal] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2
  · exact hroot
  · exact hs y h1
  · exact hi y h2

theorem memoAll_kemPk {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {sk : Bytes} (hsk : MemoAll P interp S g sk) :
    MemoAll P interp S g (DY.PQKem.kemPk sk) := by
  intro y hy; rw [gamma'_kemPk] at hy
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  exact hsk y hy

theorem memoAll_kemEncap_fst {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pk ent : Bytes} {bs : HwBytes}
    (he32 : (gamma interp S g ent).length = 32)
    (hpk : MemoAll P interp S g pk) (hent : MemoAll P interp S g ent)
    (hbytes : gamma interp S g (DY.PQKem.kemEncap pk ent).1 = bs)
    (hroot : ∀ t sh, P (t, sh, bs)) :
    MemoAll P interp S g (DY.PQKem.kemEncap pk ent).1 := by
  intro y hy
  change y ∈ (gamma' interp S g ({ pk := pk, entropy := ent } : DY.PQKem.Encap.SubF Bytes).pack).memo at hy
  have hb : (gamma' interp S g ({ pk := pk, entropy := ent } : DY.PQKem.Encap.SubF Bytes).pack).bytes = bs := hbytes
  unfold gamma' at hy hb
  rw [DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)] at hy hb
  dsimp only [concretizeKemEncap] at hy hb
  have he32' : (ent.rec (concretizeAll interp S g)).bytes.length = 32 := he32
  simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hb
  rcases hy with rfl | h1 | h2
  · exact hb ▸ hroot _ _
  · exact hpk y h1
  · exact hent y h2

theorem memoAll_kemEncap_snd {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pk ent : Bytes} {bs : HwBytes}
    (he32 : (gamma interp S g ent).length = 32)
    (hpk : MemoAll P interp S g pk) (hent : MemoAll P interp S g ent)
    (hbytes : gamma interp S g (DY.PQKem.kemEncap pk ent).2 = bs)
    (hroot : ∀ t sh, P (t, sh, bs)) :
    MemoAll P interp S g (DY.PQKem.kemEncap pk ent).2 := by
  intro y hy
  change y ∈ (gamma' interp S g ({ pk := pk, entropy := ent } : DY.PQKem.SharedSecret.SubF Bytes).pack).memo at hy
  have hb : (gamma' interp S g ({ pk := pk, entropy := ent } : DY.PQKem.SharedSecret.SubF Bytes).pack).bytes = bs := hbytes
  unfold gamma' at hy hb
  rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)] at hy hb
  dsimp only [concretizeKemSS] at hy hb
  have he32' : (ent.rec (concretizeAll interp S g)).bytes.length = 32 := he32
  simp only [he32', ↓reduceIte, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hb
  rcases hy with rfl | h1 | h2
  · exact hb ▸ hroot _ _
  · exact hpk y h1
  · exact hent y h2

theorem memoAll_spqrInit {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {a p : Bytes}
    (ha : MemoAll P interp S g a) (hp : MemoAll P interp S g p) :
    MemoAll P interp S g (DY.Spqr.spqrInit a p) := by
  intro y hy; unfold DY.Spqr.spqrInit gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hy
  exact hy.elim (ha y) (hp y)

theorem memoAll_spqrChainKey {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {a p i : Bytes}
    (ha : MemoAll P interp S g a) (hp : MemoAll P interp S g p) (hi : MemoAll P interp S g i) :
    MemoAll P interp S g (DY.Spqr.spqrChainKey a p i) := by
  intro y hy; unfold DY.Spqr.spqrChainKey gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  rcases hy with h1 | h2 | h3
  · exact ha y h1
  · exact hp y h2
  · exact hi y h3

theorem memoAll_spqrSendState {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {st c : Bytes}
    (hs : MemoAll P interp S g st) (hc : MemoAll P interp S g c) :
    MemoAll P interp S g (({ st := st, coins := c } : DY.Spqr.SendState.SubF Bytes).pack) := by
  intro y hy; unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  exact hy.elim (hs y) (hc y)

theorem memoAll_spqrSendMsg {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {st c : Bytes}
    (hs : MemoAll P interp S g st) (hc : MemoAll P interp S g c) :
    MemoAll P interp S g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF Bytes).pack) := by
  intro y hy; unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  exact hy.elim (hs y) (hc y)

theorem memoAll_spqrSendKey {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {st c : Bytes}
    (hs : MemoAll P interp S g st) (hc : MemoAll P interp S g c) :
    MemoAll P interp S g (({ st := st, coins := c } : DY.Spqr.SendKey.SubF Bytes).pack) := by
  intro y hy; unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  exact hy.elim (hs y) (hc y)

theorem memoAll_spqrSend_key {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {st c : Bytes}
    (hs : MemoAll P interp S g st) (hc : MemoAll P interp S g c)
    (hidx1 : MemoAll P interp S g (DY.Spqr.encodeSpqrIndexTerm 1)) :
    MemoAll P interp S g (DY.Spqr.spqrSend st c).2.1 := by
  simp only [DY.Spqr.spqrSend]
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact memoAll_spqrSendKey hs hc
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at hs
    have hsub : ∀ {y}, (y ∈ (gamma' interp S g x.authKey).memo ∨ y ∈ (gamma' interp S g x.params).memo) →
        y ∈ (gamma' interp S g x.pack).memo := by
      intro y hy; unfold gamma'
      rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)]
      simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]
      exact hy
    exact memoAll_spqrChainKey (fun y hy => hs y (hsub (Or.inl hy)))
      (fun y hy => hs y (hsub (Or.inr hy))) hidx1

theorem memoAll_spqrRecvState {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {st m : Bytes}
    (hs : MemoAll P interp S g st) (hm : MemoAll P interp S g m) :
    MemoAll P interp S g (({ st := st, msg := m } : DY.Spqr.RecvState.SubF Bytes).pack) := by
  intro y hy; unfold gamma' at hy
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interp S g)] at hy
  simp only [concretizeSpqrRecvState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hy
  exact hy.elim (hs y) (hm y)

theorem memoAll_trunc8 {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {x : Bytes}
    (hx : MemoAll P interp S g x)
    (hroot : P (DY.Trunc.trunc8 x, DY.Trunc.trunc8 (gamma' interp S g x).shape,
      (gamma' interp S g x).bytes.take 8)) :
    MemoAll P interp S g (DY.Trunc.trunc8 x) := by
  intro y hy; rw [gamma'_trunc8] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hy
  rcases hy with rfl | h1
  · exact hroot
  · exact hx y h1

theorem memoAll_trWireMsg {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (ver : UInt8) (rk : Bytes) (cnt pcnt : UInt32) (ct pq : Bytes)
    (ev : DY.TrWire.EncodingVariation)
    (hrk : MemoAll P interp S g rk) (hct : MemoAll P interp S g ct) (hpq : MemoAll P interp S g pq)
    (hroot : ∀ t sh, P (t, sh, gamma interp S g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev))) :
    MemoAll P interp S g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := by
  intro y hy
  have h1 := gamma'_trWireMsg interp S g ver rk cnt pcnt ct pq ev
  have hb : (gamma' interp S g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev)).bytes =
      gamma interp S g (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) := rfl
  rw [h1] at hy hb
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy hb
  rcases hy with rfl | h1' | h2' | h3'
  · exact hb ▸ hroot _ _
  · exact hrk y h1'
  · exact hct y h2'
  · exact hpq y h3'

theorem memoAll_symEnc {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {k iv m : Bytes}
    (hk32 : (gamma interp S g k).length = 32) (hiv16 : 16 ≤ (gamma interp S g iv).length)
    (hk : MemoAll P interp S g k) (hiv : MemoAll P interp S g iv) (hm : MemoAll P interp S g m)
    (hroot : ∀ t sh, P (t, sh, aesCbcEncryptFast (gamma interp S g k) (gamma interp S g iv) (gamma interp S g m))) :
    MemoAll P interp S g (DY.SymEnc.symEnc k iv m) := by
  intro y hy; rw [gamma'_symEnc_real S g hReal hk32 hiv16] at hy
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | h1 | h2 | h3
  · exact hroot _ _
  · exact hk y h1
  · exact hiv y h2
  · exact hm y h3

theorem memoAll_symDec {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {k iv ct pt : Bytes} (hdec : DY.SymEnc.symDec k iv ct = some pt)
    (hct : MemoAll P interp S g ct) : MemoAll P interp S g pt := by
  rw [DY.SymEnc.symDec_eq_some k iv ct pt hdec] at hct
  intro y hy; apply hct y; unfold gamma' at hy ⊢
  rw [show DY.SymEnc.symEnc k iv pt = ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)]
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hy))

theorem memoAll_trialTerms {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hExtra : ∀ u ∈ ctx.extra, MemoAll P interp S g u)
    (hCt : MemoAll P interp S g msg.ciphertext)
    (hSeed : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      MemoAll P interp S g (trMsgKeys salt seed).cipherKey ∧
      MemoAll P interp S g (trMsgKeys salt seed).macKey ∧
      MemoAll P interp S g (trMsgKeys salt seed).iv ∧
      MemoAll P interp S g (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, MemoAll P interp S g t := by
  intro t ht; unfold trialTerms at ht
  rcases List.mem_append.mp ht with hex | hsd
  · exact hExtra t hex
  · cases hs : ctx.seed? with
    | none => rw [hs] at hsd; cases hsd
    | some seed =>
      rw [hs] at hsd
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hsd
      obtain ⟨hck, hmk, hiv, hmac⟩ := hSeed seed hs salt hsalt
      rcases List.mem_append.mp ht_s with ht_main | ht_dec
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_main
        rcases ht_main with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht_dec; cases ht_dec
        | some pt =>
          rw [hdec] at ht_dec; simp only [Option.toList, List.mem_singleton] at ht_dec; subst ht_dec
          exact memoAll_symDec hdec hCt

/-! ## 3. Compound HKDF / Comparse Combinators for `MemoAll` -/

theorem memoAll_hkdfBlock1 {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {prk lbl : Bytes}
    (mPrk : MemoAll P interp S g prk) (mLbl : MemoAll P interp S g lbl)
    (mLb1 : MemoAll P interp S g (litByte 1))
    (hcat1 : ∀ t sh, P (t, sh, gamma interp S g lbl ++ [0x01#8]))
    (hres : ∀ t sh, P (t, sh, hmacSha256Fast (gamma interp S g prk) (gamma interp S g lbl ++ [0x01#8]))) :
    MemoAll P interp S g (hkdfBlock1 prk lbl) := by
  unfold hkdfBlock1 hmac
  refine memoAll_kdf hReal mPrk
    (memoAll_concat mLbl mLb1 (by rw [gamma_litByte_eq]; exact hcat1 _ _)) ?_
  rw [gamma_concat, gamma_litByte_eq]; exact hres _ _

theorem memoAll_hkdfBlock2 {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {prk lbl : Bytes}
    (mPrk : MemoAll P interp S g prk) (mPrev : MemoAll P interp S g (hkdfBlock1 prk lbl))
    (mLbl : MemoAll P interp S g lbl) (mLb2 : MemoAll P interp S g (litByte 2))
    (hcat1 : ∀ t sh, P (t, sh, gamma interp S g lbl ++ [0x02#8]))
    (hcat2 : ∀ t sh, P (t, sh, gamma interp S g (hkdfBlock1 prk lbl) ++ (gamma interp S g lbl ++ [0x02#8])))
    (hres : ∀ t sh, P (t, sh, hmacSha256Fast (gamma interp S g prk)
      (gamma interp S g (hkdfBlock1 prk lbl) ++ (gamma interp S g lbl ++ [0x02#8])))) :
    MemoAll P interp S g (hkdfBlock2 prk lbl) := by
  unfold hkdfBlock2 hmac
  refine memoAll_kdf hReal mPrk
    (memoAll_concat mPrev
      (memoAll_concat mLbl mLb2 (by rw [gamma_litByte_eq]; exact hcat1 _ _))
      (by rw [gamma_concat, gamma_litByte_eq]; exact hcat2 _ _)) ?_
  rw [gamma_concat, gamma_concat, gamma_litByte_eq]; exact hres _ _

theorem memoAll_hkdfBlock3 {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {prk lbl : Bytes}
    (mPrk : MemoAll P interp S g prk) (mPrev : MemoAll P interp S g (hkdfBlock2 prk lbl))
    (mLbl : MemoAll P interp S g lbl) (mLb3 : MemoAll P interp S g (litByte 3))
    (hcat1 : ∀ t sh, P (t, sh, gamma interp S g lbl ++ [0x03#8]))
    (hcat2 : ∀ t sh, P (t, sh, gamma interp S g (hkdfBlock2 prk lbl) ++ (gamma interp S g lbl ++ [0x03#8])))
    (hres : ∀ t sh, P (t, sh, hmacSha256Fast (gamma interp S g prk)
      (gamma interp S g (hkdfBlock2 prk lbl) ++ (gamma interp S g lbl ++ [0x03#8])))) :
    MemoAll P interp S g (hkdfBlock3 prk lbl) := by
  unfold hkdfBlock3 hmac
  refine memoAll_kdf hReal mPrk
    (memoAll_concat mPrev
      (memoAll_concat mLbl mLb3 (by rw [gamma_litByte_eq]; exact hcat1 _ _))
      (by rw [gamma_concat, gamma_litByte_eq]; exact hcat2 _ _)) ?_
  rw [gamma_concat, gamma_concat, gamma_litByte_eq]; exact hres _ _

theorem memoAll_bool_serialize {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs)) (b : Bool) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b) :
    MemoAll P interp S g p ∧ (gamma interp S g p).length = 1 := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 1 := by unfold ofByteArray; simp [hsz]
  exact ⟨memoAll_lit ba (hP_short _ _ _ (by omega)), by rw [gamma_literalToBytes_eq]; exact hlen⟩

theorem memoAll_uint32_serialize {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs)) (x : UInt32) {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x) :
    MemoAll P interp S g p ∧ (gamma interp S g p).length = 4 := by
  obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton x
  rw [hser, List.mem_singleton] at hp; subst hp
  have hlen : (ofByteArray ba).length = 4 := by unfold ofByteArray; simp [hsz]
  exact ⟨memoAll_lit ba (hP_short _ _ _ (by omega)), by rw [gamma_literalToBytes_eq]; exact hlen⟩

theorem memoAll_slowNat_serialize {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs)) :
    ∀ (n : Nat) {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      MemoAll P interp S g p ∧ (gamma interp S g p).length = 1
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact memoAll_bool_serialize hP_short false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact memoAll_bool_serialize hP_short true h1
    · exact memoAll_slowNat_serialize hP_short n h2

theorem slowNat_serialize_gamma_len
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (n : Nat),
      (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n).map
        fun p => (gamma interp S g p).length).sum = n + 1
  | 0 => by
    rw [slowNat_serialize_zero]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton false
    rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
  | n + 1 => by
    rw [slowNat_serialize_succ, List.map_append, List.sum_append]
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton true
    rw [hser, slowNat_serialize_gamma_len n]
    simp [gamma_literalToBytes_eq, ofByteArray, hsz]; omega

theorem memoAll_slowString_serialize {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs)) (s : String)
    (hs : P (DY.Literal.literalToBytes s.toUTF8, DY.Literal.literalToBytes s.toUTF8, ofByteArray s.toUTF8))
    {p : Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize s) :
    MemoAll P interp S g p := by
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hnat | rfl
  · exact (memoAll_slowNat_serialize hP_short _ hnat).1
  · exact memoAll_lit _ hs

theorem memoAll_concatPrefixes_short {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs)) :
    ∀ {ps : List Bytes} {tail : Bytes},
      (∀ p ∈ ps, MemoAll P interp S g p) →
      MemoAll P interp S g tail →
      (ps.map fun p => (gamma interp S g p).length).sum + (gamma interp S g tail).length < 32 →
      MemoAll P interp S g (_root_.Comparse.concatPrefixes ps tail) ∧
      (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length =
        (ps.map fun p => (gamma interp S g p).length).sum + (gamma interp S g tail).length
  | [], tail, _, ht, _ => by rw [concatPrefixes_nil]; simp [ht]
  | p :: ps, tail, hps, ht, hlt => by
    rw [concatPrefixes_cons]
    simp only [List.map_cons, List.sum_cons] at hlt ⊢
    have hrest := memoAll_concatPrefixes_short hP_short
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht (by omega)
    have hlen : (gamma interp S g p ++
        gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length =
        (gamma interp S g p).length +
        ((ps.map fun q => (gamma interp S g q).length).sum + (gamma interp S g tail).length) := by
      rw [List.length_append, hrest.2]
    refine ⟨memoAll_concat (hps p List.mem_cons_self) hrest.1 (hP_short _ _ _ (by omega)), ?_⟩
    rw [gamma_concat, hlen]; omega

theorem memoAll_recvTailTerm {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs))
    (c : RecvChain) (hc : c.rIdx < 20) :
    MemoAll P interp S g (recvTailTerm c) := by
  unfold recvTailTerm
  have hemp_l : (gamma interp S g Comparse.BytesLike.empty).length = 0 := by
    change (gamma interp S g (DY.Literal.literalToBytes .empty)).length = 0
    rw [gamma_literalToBytes_eq]; rfl
  have hemp_m : MemoAll P interp S g Comparse.BytesLike.empty :=
    memoAll_lit .empty (hP_short _ _ _ (by simp [ofByteArray]))
  have hu_sum : (((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize
      c.index).map fun p => (gamma interp S g p).length).sum = 4 := by
    obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton c.index
    rw [hser]; simp [gamma_literalToBytes_eq, ofByteArray, hsz]
  refine (memoAll_concatPrefixes_short hP_short (fun p hp => ?_) hemp_m ?_).1
  · rcases List.mem_append.mp hp with h1 | h2
    · exact (memoAll_uint32_serialize hP_short c.index h1).1
    · exact (memoAll_slowNat_serialize hP_short c.rIdx h2).1
  · rw [List.map_append, List.sum_append, hu_sum, slowNat_serialize_gamma_len c.rIdx, hemp_l]
    omega

theorem memoAll_serialize_pqxdh {P : Bytes × Bytes × HwBytes → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hP_short : ∀ t sh (bs : HwBytes), bs.length < 32 → P (t, sh, bs))
    (hpart : P (DY.Literal.literalToBytes ls.participant.toUTF8,
      DY.Literal.literalToBytes ls.participant.toUTF8, ofByteArray ls.participant.toUTF8))
    (hsk : MemoAll P interp S g ls.state.sk)
    (hanchor : ∀ t sh (bs : HwBytes), List.IsSuffix (gamma interp S g ls.state.sk) bs → P (t, sh, bs)) :
    MemoAll P interp S g (DY.Comparse.serialize ls) := by
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      MemoAll P interp S g p := by
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with h1 | h2 | h3
    · exact memoAll_slowString_serialize hP_short ls.participant hpart h1
    · exact (memoAll_bool_serialize hP_short _ h2).1
    · exact (memoAll_bool_serialize hP_short _ h3).1
  have hcp : ∀ (ps : List Bytes), (∀ p ∈ ps, MemoAll P interp S g p) →
      MemoAll P interp S g (_root_.Comparse.concatPrefixes ps ls.state.sk) ∧
      List.IsSuffix (gamma interp S g ls.state.sk)
        (gamma interp S g (_root_.Comparse.concatPrefixes ps ls.state.sk)) := by
    intro ps; induction ps with
    | nil => intro _; rw [concatPrefixes_nil]; exact ⟨hsk, List.suffix_rfl⟩
    | cons p rest ih =>
      intro hmem; rw [concatPrefixes_cons]
      have ⟨hmr, hsuf⟩ := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      have hsuf' : List.IsSuffix (gamma interp S g ls.state.sk)
          (gamma interp S g p ++ gamma interp S g (_root_.Comparse.concatPrefixes rest ls.state.sk)) := by
        obtain ⟨pre, hpre⟩ := hsuf
        exact ⟨gamma interp S g p ++ pre, by rw [List.append_assoc, hpre]⟩
      refine ⟨memoAll_concat (hmem p List.mem_cons_self) hmr (hanchor _ _ _ hsuf'), ?_⟩
      rw [gamma_concat]; exact hsuf'
  rw [serialize_local_pqxdh_eq_bridge]
  exact (hcp _ hps).1

/-! ## 3. Combined `ShiftBothOk` (`ShiftTermOk ∧ DhFlipKeysOk`) Combinators -/

/-- Joint `ShiftTermOk t ∧ DhFlipKeysOk P t` predicate, avoiding duplicated term-DAG walks. -/
@[expose] def ShiftBothOk (P : Bytes → Prop) (t : Bytes) : Prop :=
  ShiftTermOk t ∧ DhFlipKeysOk P t

theorem shiftBothOk_mono {P Q : Bytes → Prop} (h : ∀ x, P x → Q x) {t : Bytes}
    (ht : ShiftBothOk P t) : ShiftBothOk Q t :=
  ⟨ht.1, dhFlipKeysOk_mono h ht.2⟩

theorem shiftBothOk_rand {P : Bytes → Prop} {ts sz : Nat}
    (h : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) : ShiftBothOk P (randTerm ts sz) :=
  ⟨shiftTermOk_randTerm_of_ok h, dhFlipKeysOk_randTerm P ts sz⟩

theorem shiftBothOk_rand_ge18 {P : Bytes → Prop} {ts sz : Nat} (h : 18 ≤ ts) :
    ShiftBothOk P (randTerm ts sz) :=
  ⟨shiftTermOk_randTerm_of_ge18 h, dhFlipKeysOk_randTerm P ts sz⟩

theorem shiftBothOk_lit {P : Bytes → Prop} (b : ByteArray) :
    ShiftBothOk P (DY.Literal.literalToBytes b) :=
  ⟨shiftTermOk_lit b, dhFlipKeysOk_lit P b⟩

theorem shiftBothOk_litOf {P : Bytes → Prop} (v : HwBytes) : ShiftBothOk P (litOf v) :=
  ⟨shiftTermOk_litOf v, dhFlipKeysOk_litOf P v⟩

theorem shiftBothOk_lit_str {P : Bytes → Prop} (s : String) : ShiftBothOk P (lit s) :=
  ⟨shiftTermOk_lit_str s, dhFlipKeysOk_lit_str P s⟩

theorem shiftBothOk_litByte {P : Bytes → Prop} (b : UInt8) : ShiftBothOk P (litByte b) :=
  ⟨shiftTermOk_litByte b, dhFlipKeysOk_litByte P b⟩

theorem shiftBothOk_concat {P : Bytes → Prop} {l r : Bytes}
    (hl : ShiftBothOk P l) (hr : ShiftBothOk P r) : ShiftBothOk P (DY.Concat.concat l r) :=
  ⟨shiftTermOk_concat hl.1 hr.1, dhFlipKeysOk_concat.mpr ⟨hl.2, hr.2⟩⟩

theorem shiftBothOk_dhPk {P : Bytes → Prop} {s : Bytes} (hs : ShiftBothOk P s) :
    ShiftBothOk P (dhPk s) :=
  ⟨shiftTermOk_dhPk hs.1, dhFlipKeysOk_dhPk.mpr hs.2⟩

theorem shiftBothOk_normalizeX25519Key {P : Bytes → Prop} {t : Bytes} (ht : ShiftBothOk P t) :
    ShiftBothOk P (DY.X25519.normalizeX25519Key t) :=
  ⟨shiftTermOk_normalizeX25519Key ht.1, dhFlipKeysOk_normalizeX25519Key ht.2⟩

theorem shiftBothOk_agree_dhPk {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftBothOk P a) (hb : ShiftBothOk P b)
    (hta : Transparent a) (htb : Transparent b) (hPa : P a) (hPb : P b) :
    ShiftBothOk P (DY.Libsignal.PQXDH.agree (dhPk a) b) :=
  ⟨shiftTermOk_agree_of_transparent (shiftTermOk_dhPk ha.1) hb.1 (transparent_dhPk.mpr hta) htb,
   dhFlipKeysOk_agree_dhPk ha.2 hb.2 hPa hPb⟩

theorem shiftBothOk_agree_rand {P : Bytes → Prop} {ts₁ ts₂ : Nat}
    (h1 : ShiftBothOk P (randTerm ts₁ 32)) (h2 : ShiftBothOk P (randTerm ts₂ 32))
    (hP1 : P (randTerm ts₁ 32)) (hP2 : P (randTerm ts₂ 32)) :
    ShiftBothOk P (DY.Libsignal.PQXDH.agree (dhPk (randTerm ts₁ 32)) (randTerm ts₂ 32)) :=
  shiftBothOk_agree_dhPk h1 h2
    ((transparent_randTerm ts₁ 32).mpr (by decide))
    ((transparent_randTerm ts₂ 32).mpr (by decide)) hP1 hP2

theorem shiftBothOk_kdf {P : Bytes → Prop} {a b : Bytes}
    (ha : ShiftBothOk P a) (hb : ShiftBothOk P b) :
    ShiftBothOk P (DY.KdfExtract.kdfExtract a b) :=
  ⟨shiftTermOk_kdf ha.1 hb.1, dhFlipKeysOk_kdf.mpr ⟨ha.2, hb.2⟩⟩

theorem shiftBothOk_sym {P : Bytes → Prop} {k iv m : Bytes}
    (hk : ShiftBothOk P k) (hiv : ShiftBothOk P iv) (hm : ShiftBothOk P m) :
    ShiftBothOk P (DY.SymEnc.symEnc k iv m) :=
  ⟨shiftTermOk_sym hk.1 hiv.1 hm.1, dhFlipKeysOk_sym.mpr ⟨hk.2, hiv.2, hm.2⟩⟩

theorem shiftBothOk_trunc {P : Bytes → Prop} {a : Bytes} (ha : ShiftBothOk P a) :
    ShiftBothOk P (DY.Trunc.trunc8 a) :=
  ⟨shiftTermOk_trunc ha.1, dhFlipKeysOk_trunc.mpr ha.2⟩

theorem shiftBothOk_kemPk_16 {P : Bytes → Prop} :
    ShiftBothOk P (DY.PQKem.kemPk (randTerm 16 64)) :=
  ⟨shiftTermOk_kemPk_16, dhFlipKeysOk_kemPk.mpr (dhFlipKeysOk_randTerm P 16 64)⟩

theorem shiftBothOk_kemEncap {P : Bytes → Prop} {pk e : Bytes}
    (hpk : ShiftBothOk P pk) (he : ShiftBothOk P e) :
    ShiftBothOk P (DY.PQKem.kemEncap pk e).1 ∧ ShiftBothOk P (DY.PQKem.kemEncap pk e).2 :=
  ⟨⟨shiftTermOk_kemEncap hpk.1 he.1,
    (dhFlipKeysOk_kemEncap (x := { pk := pk, entropy := e })).mpr ⟨hpk.2, he.2⟩⟩,
   ⟨shiftTermOk_kemSS hpk.1 he.1,
    (dhFlipKeysOk_kemSS (x := { pk := pk, entropy := e })).mpr ⟨hpk.2, he.2⟩⟩⟩

theorem shiftBothOk_spqrInit {P : Bytes → Prop} {a p : Bytes}
    (ha : ShiftBothOk P a) (hp : ShiftBothOk P p) :
    ShiftBothOk P (DY.Spqr.spqrInit a p) :=
  ⟨shiftTermOk_spqrInit ha.1 hp.1,
   (dhFlipKeysOk_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.2, hp.2⟩⟩

theorem shiftBothOk_spqrChainKey {P : Bytes → Prop} {a p i : Bytes}
    (ha : ShiftBothOk P a) (hp : ShiftBothOk P p) (hi : ShiftBothOk P i) :
    ShiftBothOk P (DY.Spqr.spqrChainKey a p i) :=
  ⟨shiftTermOk_spqrChainKey ha.1 hp.1 hi.1,
   (dhFlipKeysOk_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr ⟨ha.2, hp.2, hi.2⟩⟩

theorem shiftBothOk_spqrSend {P : Bytes → Prop} {st coins : Bytes}
    (h1 : ShiftBothOk P st) (h2 : ShiftBothOk P coins) :
    ShiftBothOk P (DY.Spqr.spqrSend st coins).1 ∧
    ShiftBothOk P (DY.Spqr.spqrSend st coins).2.1 ∧
    ShiftBothOk P (DY.Spqr.spqrSend st coins).2.2 :=
  let a := shiftTermOk_spqrSend h1.1 h2.1
  let b := dhFlipKeysOk_spqrSend h1.2 h2.2
  ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, ⟨a.2.2, b.2.2⟩⟩

theorem shiftBothOk_spqrRecvSt {P : Bytes → Prop} {st msg : Bytes}
    (h1 : ShiftBothOk P st) (h2 : ShiftBothOk P msg) :
    ShiftBothOk P (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF Bytes).pack) :=
  ⟨shiftTermOk_spqrRecvSt h1.1 h2.1, dhFlipKeysOk_spqrRecvSt.mpr ⟨h1.2, h2.2⟩⟩

theorem shiftBothOk_spqrRecvKey {P : Bytes → Prop} {st msg : Bytes}
    (h1 : ShiftBothOk P st) (h2 : ShiftBothOk P msg) :
    ShiftBothOk P (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF Bytes).pack) :=
  ⟨shiftTermOk_spqrRecvKey h1.1 h2.1, dhFlipKeysOk_spqrRecvKey.mpr ⟨h1.2, h2.2⟩⟩

theorem shiftBothOk_spqrRecv {P : Bytes → Prop} {st msg : Bytes} {idx : UInt32}
    {r : Bytes × Bytes} (h1 : ShiftBothOk P st) (h2 : ShiftBothOk P msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    ShiftBothOk P r.1 ∧ ShiftBothOk P r.2 :=
  let a := shiftTermOk_spqrRecv h1.1 h2.1 hr
  let b := dhFlipKeysOk_spqrRecv h1.2 h2.2 hr
  ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩

theorem shiftBothOk_serializedIk {P : Bytes → Prop} {k : Bytes} (hk : ShiftBothOk P k) :
    ShiftBothOk P (DY.Libsignal.PQXDH.serializedIk k) :=
  ⟨shiftTermOk_serializedIk hk.1, dhFlipKeysOk_serializedIk hk.2⟩

theorem shiftBothOk_hmac {P : Bytes → Prop} {k d : Bytes}
    (hk : ShiftBothOk P k) (hd : ShiftBothOk P d) : ShiftBothOk P (hmac k d) :=
  ⟨shiftTermOk_hmac hk.1 hd.1, dhFlipKeysOk_hmac hk.2 hd.2⟩

theorem shiftBothOk_pqxdhIkm {P : Bytes → Prop} {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes}
    (h1 : ShiftBothOk P d1) (h2 : ShiftBothOk P d2) (h3 : ShiftBothOk P d3)
    (h4 : ∀ x, d4 = some x → ShiftBothOk P x) (hss : ShiftBothOk P ss) :
    ShiftBothOk P (DY.Libsignal.PQXDH.pqxdhIkm d1 d2 d3 d4 ss) :=
  ⟨shiftTermOk_pqxdhIkm h1.1 h2.1 h3.1 (fun x hx => (h4 x hx).1) hss.1,
   dhFlipKeysOk_pqxdhIkm h1.2 h2.2 h3.2 (fun x hx => (h4 x hx).2) hss.2⟩

theorem shiftBothOk_pqxdhKdf {P : Bytes → Prop} {ikm : Bytes} (h : ShiftBothOk P ikm) :
    ShiftBothOk P (DY.Libsignal.PQXDH.pqxdhKdf ikm).rk ∧
    ShiftBothOk P (DY.Libsignal.PQXDH.pqxdhKdf ikm).ck ∧
    ShiftBothOk P (DY.Libsignal.PQXDH.pqxdhKdf ikm).pqr :=
  let a := shiftTermOk_pqxdhKdf h.1
  let b := dhFlipKeysOk_pqxdhKdf h.2
  ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, ⟨a.2.2, b.2.2⟩⟩

theorem shiftBothOk_kdfCk {P : Bytes → Prop} {ck : Bytes} (h : ShiftBothOk P ck) :
    ShiftBothOk P (DY.Libsignal.TripleRatchet.kdfCk ck).1 ∧
    ShiftBothOk P (DY.Libsignal.TripleRatchet.kdfCk ck).2 :=
  let a := shiftTermOk_kdfCk h.1
  let b := dhFlipKeysOk_kdfCk h.2
  ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩

theorem shiftBothOk_chainKeyAt {P : Bytes → Prop} {ck : Bytes} (h : ShiftBothOk P ck) (n : Nat) :
    ShiftBothOk P (DY.Libsignal.TripleRatchet.chainKeyAt ck n) :=
  ⟨shiftTermOk_chainKeyAt h.1 n, dhFlipKeysOk_chainKeyAt h.2 n⟩

theorem shiftBothOk_createChain_dhPk {P : Bytes → Prop} {rk k sk : Bytes}
    (hrk : ShiftBothOk P rk) (hk : ShiftBothOk P k) (hsk : ShiftBothOk P sk)
    (htk : Transparent k) (htsk : Transparent sk) (hPk : P k) (hPsk : P sk) :
    ShiftBothOk P (createChain rk (dhPk k) sk).1 ∧
    ShiftBothOk P (createChain rk (dhPk k) sk).2 :=
  let a := shiftTermOk_createChain_of_transparent hrk.1 (shiftTermOk_dhPk hk.1) hsk.1
    (transparent_dhPk.mpr htk) htsk
  let b := dhFlipKeysOk_createChain_dhPk hrk.2 hk.2 hsk.2 hPk hPsk
  ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩

theorem shiftBothOk_createChain_rand {P : Bytes → Prop} {rk : Bytes} {ts₁ ts₂ : Nat}
    (hrk : ShiftBothOk P rk) (h1 : ShiftBothOk P (randTerm ts₁ 32))
    (h2 : ShiftBothOk P (randTerm ts₂ 32))
    (hP1 : P (randTerm ts₁ 32)) (hP2 : P (randTerm ts₂ 32)) :
    ShiftBothOk P (createChain rk (dhPk (randTerm ts₁ 32)) (randTerm ts₂ 32)).1 ∧
    ShiftBothOk P (createChain rk (dhPk (randTerm ts₁ 32)) (randTerm ts₂ 32)).2 :=
  shiftBothOk_createChain_dhPk hrk h1 h2
    ((transparent_randTerm ts₁ 32).mpr (by decide))
    ((transparent_randTerm ts₂ 32).mpr (by decide)) hP1 hP2

theorem shiftBothOk_trMsgKeys {P : Bytes → Prop} {pqSalt seed : Bytes}
    (h1 : ShiftBothOk P pqSalt) (h2 : ShiftBothOk P seed) :
    ShiftBothOk P (trMsgKeys pqSalt seed).cipherKey ∧
    ShiftBothOk P (trMsgKeys pqSalt seed).macKey ∧
    ShiftBothOk P (trMsgKeys pqSalt seed).iv :=
  let a := shiftTermOk_trMsgKeys h1.1 h2.1
  let b := dhFlipKeysOk_trMsgKeys h1.2 h2.2
  ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, ⟨a.2.2, b.2.2⟩⟩

theorem shiftBothOk_computeMac {P : Bytes → Prop} {mk sIk rIk w : Bytes}
    (h1 : ShiftBothOk P mk) (h2 : ShiftBothOk P sIk)
    (h3 : ShiftBothOk P rIk) (h4 : ShiftBothOk P w) :
    ShiftBothOk P (computeMac mk sIk rIk w) :=
  ⟨shiftTermOk_computeMac h1.1 h2.1 h3.1 h4.1, dhFlipKeysOk_computeMac h1.2 h2.2 h3.2 h4.2⟩

theorem shiftBothOk_trHonestWireMsg {P : Bytes → Prop} {rk ct pq : Bytes} (c pc : UInt32)
    (h1 : ShiftBothOk P rk) (h2 : ShiftBothOk P ct) (h3 : ShiftBothOk P pq) :
    ShiftBothOk P (DY.Libsignal.TripleRatchet.trHonestWireMsg rk c pc ct pq) :=
  ⟨shiftTermOk_trHonestWireMsg c pc h1.1 h2.1 h3.1,
   dhFlipKeysOk_trHonestWireMsg c pc h1.2 h2.2 h3.2⟩

theorem shiftBothOk_trialTerms {P : Bytes → Prop} {salts : List Bytes}
    {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, ShiftBothOk P s)
    (hwire : ShiftBothOk P msg.wire) (hct : ShiftBothOk P msg.ciphertext)
    (hpeer : ShiftBothOk P ctx.peerIk) (hmy : ShiftBothOk P ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, ShiftBothOk P e)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftBothOk P sd) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftBothOk P t := fun t ht =>
  ⟨shiftTermOk_trialTerms (fun s hs => (hsalts s hs).1) hwire.1 hct.1 hpeer.1 hmy.1
     (fun e he => (hextra e he).1) (fun sd hsd => (hseed sd hsd).1) t ht,
   dhFlipKeysOk_trialTerms (fun s hs => (hsalts s hs).2) hwire.2 hct.2 hpeer.2 hmy.2
     (fun e he => (hextra e he).2) (fun sd hsd => (hseed sd hsd).2) t ht⟩

theorem shiftBothOk_parseTrSignalMsg {P : Bytes → Prop} {t : Bytes} {msg : TRSignalMsg}
    (ht : ShiftBothOk P t) (hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg) :
    ShiftBothOk P msg.wire ∧ ShiftBothOk P msg.mac ∧ ShiftBothOk P msg.ratchetKey ∧
    ShiftBothOk P msg.ciphertext ∧ ShiftBothOk P msg.pqRatchet :=
  let a := shiftTermOk_parseTrSignalMsg ht.1 hp
  let b := dhFlipKeysOk_parseTrSignalMsg ht.2 hp
  ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, ⟨a.2.2.1, b.2.2.1⟩, ⟨a.2.2.2.1, b.2.2.2.1⟩, ⟨a.2.2.2.2, b.2.2.2.2⟩⟩

theorem shiftBothOk_trStateProxyRoots {P : Bytes → Prop}
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : ShiftBothOk P ls.state.myIk) (hpeerIk : ShiftBothOk P ls.state.peerIk)
    (hrk : ShiftBothOk P ls.state.rk) (hdhs : ShiftBothOk P ls.state.dhs)
    (hcks : ShiftBothOk P ls.state.cks) (hsid : ShiftBothOk P ls.state.sid)
    (hspqr : ShiftBothOk P ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, ShiftBothOk P c.ratchetKey ∧ ShiftBothOk P c.chainKey) :
    ∀ r ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.trStateProxyRoots ls, ShiftBothOk P r := fun r hr =>
  ⟨shiftTermOk_trStateProxyRoots ls hmyIk.1 hpeerIk.1 hrk.1 hdhs.1 hcks.1 hsid.1 hspqr.1
     (fun c hc => ⟨(hrecv c hc).1.1, (hrecv c hc).2.1⟩) r hr,
   dhFlipKeysOk_trStateProxyRoots ls hmyIk.2 hpeerIk.2 hrk.2 hdhs.2 hcks.2 hsid.2 hspqr.2
     (fun c hc => ⟨(hrecv c hc).1.2, (hrecv c hc).2.2⟩) r hr⟩

end BugInjection.Proofs.Binary.NodesMemoCommon
