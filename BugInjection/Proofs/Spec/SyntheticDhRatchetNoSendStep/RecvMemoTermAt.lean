/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Comparse
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

/-!
# Per-Constructor `TermAtFor` and Opaque-Symbol `SafeMemoFor` Lemmas (`RecvMemoTermAt.lean`)

Provides compositional `TermAtFor` rules for all 11 `DagOp` constructors under any
`RealPrimsMatch interp` (`real = true`), opaque-node wrappers valid for all
`S : OpaqueSymbolSemantics`, `eq_of_fast`, and `safeMemoFor_trState_of_noAiSuffix`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt

open scoped DY.Libsignal.Composed
open ByteSpecs (hmacWith)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.Refinement
  (x25519PublicKeySymbol x25519AgreementSymbol aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost clamp ofByteArray litOf spqrKeyBytes trWireBytes
   node opaqueNode spqrKeyNode
   concretizeRandom concretizeLit concretizeConcat concretizeDhPk concretizeDh
   concretizeKdf concretizeSym concretizeTrunc concretizeKemPk concretizeKemEncap
   concretizeKemSS concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendMsg
   concretizeSpqrChainKey concretizeTrWire concretizeAll
   gamma' gamma assumedInjective)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tKemEnc tKemSS tSSendSt tSSendM tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (beqBareOptFast beqBareOptFast_true)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots serialize_localTR_memo)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_pack_eq ai_concat_eq ai_trWire_pack_eq
   concatPrefixes_nil concatPrefixes_cons slowNat_serialize_zero slowNat_serialize_succ
   slowString_serialize_eq serialize_local_pqxdh_eq_bridge)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
  (bool_serialize_singleton_head uint32_serialize_singleton_head)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast hmacSha256Fast_eq_real interp_aesEnc_real interp_x25519Dh_real
   interp_x25519Pub_real x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs
  (DagOp trWireShapeVar dagShape)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
  (dagSize opOf bytesOf shapeOf
   zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
  (realZPrk realZCkey realZMkey realZIv realZFmac realZMac
   bytesOfReal bOfFor bOfFor_eq_bytesOf InterpMode
   dagOpRealBytesOk dagRealNodeOk dagRealNodeOkWith dagRealNodeOk_of_id
   notAnyAiNodeBytes noAiSuffix noStrictAiSuffix
   notAnyAiNodeBytesFor noAiSuffixFor noStrictAiSuffixFor
   notAnyAiNodeBytesFor_of_noAiSuffixFor notAnyAiNodeBytesFor_of_noStrictAiSuffixFor
   SafeMemoFor TermAtFor)

section Unsealed
unseal DY.Bytes

theorem eq_of_fast {a b : DY.Bytes} (h : beqBareOptFast 256 a.val b.val = some true) : a = b :=
  Subtype.ext (beqBareOptFast_true 256 a.val b.val h)

private theorem ofByteArray_litOf_eq (bs : HwBytes) :
    ofByteArray ⟨(bs.map UInt8.ofBitVec).toArray⟩ = bs := by
  simp only [ofByteArray, List.map_map]
  induction bs with | nil => rfl | cons b rest ih => simp [Function.comp, ih]

theorem literalToBytes_eq_tLit (ba : ByteArray) :
    DY.Literal.literalToBytes ba = tLit (ofByteArray ba) := by
  rcases ba with ⟨⟨lst⟩⟩
  have hl : (lst.map UInt8.toBitVec).map UInt8.ofBitVec = lst := by
    induction lst with | nil => rfl | cons _ _ ih => simp [ih]
  dsimp only [DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes, tLit, litOf, ofByteArray]
  rw [hl]

private theorem dagRealOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpRealBytesOk bytesOfReal id (opOf id) (bytesOfReal id) = true := by
  have h := dagRealNodeOk_of_id hid; unfold dagRealNodeOk dagRealNodeOkWith at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem hmacSha256Fast_length (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast; simp only [forceListBV8_eq, id_eq]; exact length_hmacWith_32 _ k m

private theorem bytesOfReal_tail_ai_length {id : Nat}
    (hge : zPrkId ≤ id) (hlt : id < dagSize) (hai : (opOf id).isAI = true) :
    8 ≤ (bytesOfReal id).length ∧ (bytesOfReal id).length ≤ 32 := by
  unfold zPrkId at hge; unfold dagSize at hlt
  have hcases : id = 173 ∨ id = 174 ∨ id = 175 ∨ id = 176 ∨ id = 177 ∨ id = 178 ∨ id = 179 ∨ id = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show bytesOfReal 173 = realZPrk by unfold bytesOfReal zPrkId; simp, show realZPrk.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 174 = realZCkey by unfold bytesOfReal zPrkId zCkeyId; simp, show realZCkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show (opOf 175).isAI = false by decide] at hai; cases hai
  · rw [show bytesOfReal 176 = realZMkey by unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId; simp, show realZMkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show (opOf 177).isAI = false by decide] at hai; cases hai
  · rw [show bytesOfReal 178 = realZIv by unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId; simp, show realZIv.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 179 = realZFmac by unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId; simp, show realZFmac.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 180 = realZMac by unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId; simp]
    rw [show realZMac.length = 8 by unfold realZMac; rw [List.length_take, show realZFmac.length = 32 from hmacSha256Fast_length _ _]; decide]; omega

theorem notAnyAiNodeBytesFor_of_lt8 (real : Bool) {bs : HwBytes}
    (h0 : notAnyAiNodeBytes bs = true) (hlen : bs.length < 8) :
    notAnyAiNodeBytesFor real bs = true := by
  rw [notAnyAiNodeBytesFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq; have ⟨hge8, _⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hl := congrArg List.length heq; unfold bOfFor at hl; omega

theorem noStrictAiSuffixFor_of_ge32 (real : Bool) {sfx : HwBytes}
    (h0 : noStrictAiSuffix sfx = true) (hlen : 32 ≤ sfx.length) :
    noStrictAiSuffixFor real sfx = true := by
  rw [noStrictAiSuffixFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hnotlt : ¬ (sfx.length < (bOfFor real id).length) := by unfold bOfFor; omega
      simp [hnotlt]

theorem noAiSuffixFor_of_gt32 (real : Bool) {sfx : HwBytes}
    (h0 : noAiSuffix sfx = true) (hlen : 32 < sfx.length) :
    noAiSuffixFor real sfx = true := by
  rw [noAiSuffixFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hnotle : ¬ (sfx.length ≤ (bOfFor real id).length) := by unfold bOfFor; omega
      simp [hnotle]

private theorem interp_kyberEncaps_row0_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyberPk, compKyberE0] = some (compKyberCt0 ++ compKyberSs0) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, by decide⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hrow := compKyberRow0_encaps_decaps.1
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hrow
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hrow
  rw [h1, h2] at henc; exact henc

/-- Generic helper building `TermAtFor` from a `gamma' = node ...` equation. -/
private theorem termAtFor_node {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {t sh : DY.Bytes} {bs : HwBytes}
    {cs : List DY.Libsignal.Composed.Refinement.ConcretizedTerm}
    (hid : id < dagSize) (hg' : gamma' interp S g t = node bs t sh cs)
    (hbs : bs = bOfFor real id) (hsh : sh = shapeOf id)
    (hai : assumedInjective t = true → (opOf id).isAI = true)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo,
      (x.1 ∈ pts ∧ x.2.2 = dhAesPt0) ∨
      (assumedInjective x.1 = false ∧ notAnyAiNodeBytesFor real x.2.2 = true) ∨
      ∃ j < dagSize, x.2.1 = shapeOf j ∧ x.2.2 = bOfFor real j ∧
        (assumedInjective x.1 = true → (opOf j).isAI = true)) :
    TermAtFor real interp S g pts t id := by
  refine ⟨hid, by rw [hg', hbs]; rfl, by rw [hg', hsh]; rfl, fun x hx => ?_⟩
  rw [hg'] at hx; dsimp only [node] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · exact Or.inr (Or.inr ⟨id, hid, hsh, hbs, hai⟩)
  · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hsub; exact hcs c hc x hxc

private theorem hcs_1 {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ c ∈ [a], P c := by
  intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ha

private theorem hcs_2 {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ c ∈ [a, b], P c := by
  intro c hc; rcases List.mem_cons.mp hc with rfl | hc
  · exact ha
  · rcases List.mem_singleton.mp hc with rfl; exact hb

private theorem hcs_3 {α : Type} {P : α → Prop} {a b d : α} (ha : P a) (hb : P b) (hd : P d) :
    ∀ c ∈ [a, b, d], P c := by
  intro c hc; rcases List.mem_cons.mp hc with rfl | hc
  · exact ha
  · exact hcs_2 hb hd c hc

theorem safeMemoFor_randTerm_zero {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (ts : Nat) :
    SafeMemoFor real interp S g pts (tRnd ts 0) := by
  intro x hx; unfold gamma' at hx
  change x ∈ ((({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack).rec
    (concretizeAll interp S g)).memo at hx
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hx
  simp [concretizeRandom] at hx

theorem gamma'_plaintext_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    gamma' interp S g (tRnd ts 32) =
      { bytes := dhAesPt0, shape := tRnd ts 32, memo := [(tRnd ts 32, tRnd ts 32, dhAesPt0)] } := by
  unfold gamma'
  change (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack).rec
    (concretizeAll interp S g) = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom, node, hg, tRnd]

theorem safeMemoFor_plaintext {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ts : Nat} (hmem : tRnd ts 32 ∈ pts) (hg : g.σ ts 32 = dhAesPt0) :
    SafeMemoFor real interp S g pts (tRnd ts 32) := fun _ hx => by
  rw [gamma'_plaintext_eq_for hg] at hx; rcases List.mem_singleton.mp hx with rfl; exact Or.inl ⟨hmem, rfl⟩

theorem gamma'_tLit_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (bs : HwBytes) :
    gamma' interp S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } := by
  unfold gamma'
  change (({ lit := ⟨(bs.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g) = _
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)]
  simp [concretizeLit, node, ofByteArray_litOf_eq, tLit, litOf]

theorem termAtFor_lit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (tLit bs) id := by
  have hok : bs = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  have hsh : shapeOf id = tLit bs := by unfold shapeOf; rw [dagShape]; simp [hop]
  exact termAtFor_node hid (show gamma' interp S g (tLit bs) = node bs (tLit bs) (tLit bs) [] from gamma'_tLit_eq_for bs) hok hsh.symm
    (fun hai => by have hf : assumedInjective (tLit bs) = false := ai_lit_pack_eq _; rw [hf] at hai; cases hai) (fun _ h => nomatch h)

theorem termAtFor_litByteArray {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ba : ByteArray} {bs : HwBytes} (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (DY.Literal.literalToBytes ba) id := by
  rw [literalToBytes_eq_tLit, hba]; exact termAtFor_lit hop hid

theorem termAtFor_rand {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hg : g.σ ts sz = bOfFor real id) : TermAtFor real interp S g pts (tRnd ts sz) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, decide_eq_true_eq] at hok
  have hg' : gamma' interp S g (tRnd ts sz) = node (bOfFor real id) (tRnd ts sz) (tRnd ts sz) [] := by
    unfold gamma'
    change (({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack).rec (concretizeAll interp S g) = _
    rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
    simp [concretizeRandom, Nat.ne_of_gt hok, node, hg, tRnd]
  exact termAtFor_node hid hg' rfl (by unfold shapeOf; rw [dagShape]; simp [hop])
    (fun _ => by rw [hop]; rfl) (fun _ h => nomatch h)

theorem termAtFor_concat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : TermAtFor real interp S g pts tl l) (hr : TermAtFor real interp S g pts tr r) :
    TermAtFor real interp S g pts (tCat tl tr) id := by
  obtain ⟨⟨hlt, hrt⟩, hb_eq⟩ : (l < id ∧ r < id) ∧ bOfFor real l ++ bOfFor real r = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  have hg' : gamma' interp S g (tCat tl tr) =
      node ((gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes) (tCat tl tr)
        (tCat (gamma' interp S g tl).shape (gamma' interp S g tr).shape)
        [gamma' interp S g tl, gamma' interp S g tr] :=
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g) ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  exact termAtFor_node hid hg' (by rw [hl.2.1, hr.2.1, hb_eq])
    (by rw [hl.2.2.1, hr.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hlt, hrt]); rfl)
    (fun hai => by have hf : assumedInjective (tCat tl tr) = false := ai_concat_eq tl tr; rw [hf] at hai; cases hai) (hcs_2 hl.2.2.2 hr.2.2.2)

theorem termAtFor_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id sk : Nat} {tsk : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsk : TermAtFor real interp S g pts tsk sk) : TermAtFor real interp S g pts (tDhPk tsk) id := by
  have ⟨hsk_lt, hi_eval⟩ : sk < id ∧ (interp x25519PublicKeySymbol [clamp (bOfFor real sk)]).getD [] = bOfFor real id := by
    cases real
    · cases hI
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      exact ⟨hok.1.1, by unfold bOfFor; rw [interp_x25519Pub_real hI (Nat.beq_eq.mp hok.1.2), hok.2]⟩
  have hg' : gamma' interp S g (tDhPk tsk) =
      node ((interp x25519PublicKeySymbol [clamp (gamma' interp S g tsk).bytes]).getD [])
        (tDhPk tsk) (tDhPk (gamma' interp S g tsk).shape) [gamma' interp S g tsk] :=
    DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g) ({ sk := tsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  exact termAtFor_node hid hg' (by rw [hsk.2.1, hi_eval])
    (by rw [hsk.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hsk_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_1 hsk.2.2.2)

theorem shapeOf_rand {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) :
    tRnd ts sz = shapeOf id := by unfold shapeOf; rw [dagShape]; simp [hop]

theorem termAtFor_dh_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm_real : real = true →
      (bytesOfReal sk1).length = 32 ∧ (bytesOfReal pk2).length = 32 ∧
      x25519DhBytesFast (bytesOfReal sk1) (bytesOfReal pk2) = bytesOfReal id)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hsk1 : TermAtFor real interp S g pts tsk1 sk1)
    (hpk1 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : TermAtFor real interp S g pts tsk2 sk2)
    (hpk2 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk2) pk2) :
    TermAtFor real interp S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id := by
  have hok0 := dagRealOpBytesOk_of_id hid; rw [hop] at hok0
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok0
  obtain ⟨⟨⟨⟨hpk1_lt, hsk2_lt⟩, hsk2_len⟩, hpk1_len⟩, hb_eq1⟩ := hok0
  have hg'_raw : ∀ (tpk tsk : DY.Bytes),
      gamma' interp S g (tDh tpk tsk) =
        node ((interp x25519AgreementSymbol [clamp (gamma' interp S g tsk).bytes, (gamma' interp S g tpk).bytes]).getD [])
          (tDh tpk tsk) (tDh (gamma' interp S g tpk).shape (gamma' interp S g tsk).shape)
          [gamma' interp S g tpk, gamma' interp S g tsk] := fun tpk tsk =>
    DY.Bytes.rec_eq (concretizeDh interp) (concretizeAll interp S g) ({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes)
  have hg_pk : ∀ (tsk : DY.Bytes) (sk : Nat), tsk = shapeOf sk → TermAtFor real interp S g pts tsk sk →
      (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = DY.DiffieHellman.dhPk tsk := fun tsk sk hsh hsk => by
    have hr : gamma' interp S g (DY.DiffieHellman.dhPk tsk) =
        node ((interp x25519PublicKeySymbol [clamp (gamma' interp S g tsk).bytes]).getD [])
          (tDhPk tsk) (tDhPk (gamma' interp S g tsk).shape) [gamma' interp S g tsk] :=
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g) ({ sk := tsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    rw [hr]; dsimp only [node]; rw [hsk.2.2.1, ← hsh]; rfl
  have hg_pk1 := hg_pk tsk1 sk1 hsh1 hsk1
  have hg_pk2 := hg_pk tsk2 sk2 hsh2 hsk2
  have hsh_id : shapeOf id = DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 := by
    have hraw : shapeOf id = DY.DiffieHellman.dh (shapeOf pk1) (shapeOf sk2) := by
      unfold shapeOf; rw [dagShape]; simp [hop, hpk1_lt, hsk2_lt]
    rw [hraw, hpk1.2.2.1.symm.trans hg_pk1, ← hsh2]
  have hdh_unfold : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
      (if tsk2 ≤ tsk1 then tDh (DY.DiffieHellman.dhPk tsk1) tsk2 else tDh (DY.DiffieHellman.dhPk tsk2) tsk1) := by
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.dhPk,
      DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack]; rfl
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    by_cases hle : tsk2 ≤ tsk1
    · have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 = tDh (DY.DiffieHellman.dhPk tsk1) tsk2 := by
        rw [hdh_unfold]; simp only [hle, ↓reduceIte]
      rw [hterm]
      exact termAtFor_node hid (hg'_raw _ _)
        (by rw [hsk2.2.1, hpk1.2.1]; unfold bOfFor; rw [interp_x25519Dh_real hI (Nat.beq_eq.mp hsk2_len) (Nat.beq_eq.mp hpk1_len), hb_eq1])
        (by rw [hg_pk1, hsk2.2.2.1, ← hsh2, ← hterm, ← hsh_id])
        (fun _ => by rw [hop]; rfl) (hcs_2 hpk1.2.2.2 hsk2.2.2.2)
    · have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 = tDh (DY.DiffieHellman.dhPk tsk2) tsk1 := by
        rw [hdh_unfold]; simp only [hle, ↓reduceIte]
      obtain ⟨hsk_len, hpk_len, heq1⟩ := hcomm_real rfl
      rw [hterm]
      exact termAtFor_node hid (hg'_raw _ _)
        (by rw [hsk1.2.1, hpk2.2.1]; unfold bOfFor; rw [interp_x25519Dh_real hI hsk_len hpk_len, heq1])
        (by rw [hg_pk2, hsk1.2.2.1, ← hsh1, ← hterm, ← hsh_id])
        (fun _ => by rw [hop]; rfl) (hcs_2 hpk2.2.2.2 hsk1.2.2.2)

theorem termAtFor_kdf {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id salt ikm : Nat} {tsalt tikm : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : TermAtFor real interp S g pts tsalt salt) (hikm : TermAtFor real interp S g pts tikm ikm) :
    TermAtFor real interp S g pts (tKdf tsalt tikm) id := by
  have ⟨⟨hs_lt, hi_lt⟩, hb_eq⟩ : (salt < id ∧ ikm < id) ∧
      hmacWith (sha256CompressFunction interp) (bOfFor real salt) (bOfFor real ikm) = bOfFor real id := by
    cases real
    · cases hI
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      exact ⟨hok.1, by unfold bOfFor; rw [hmacSha256Fast_eq_real hI, hok.2]⟩
  have hg' : gamma' interp S g (tKdf tsalt tikm) =
      node (hmacWith (sha256CompressFunction interp) (gamma' interp S g tsalt).bytes (gamma' interp S g tikm).bytes)
        (tKdf tsalt tikm) (tKdf (gamma' interp S g tsalt).shape (gamma' interp S g tikm).shape)
        [gamma' interp S g tsalt, gamma' interp S g tikm] :=
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g) ({ salt := tsalt, ikm := tikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)
  exact termAtFor_node hid hg' (by rw [hsalt.2.1, hikm.2.1, hb_eq])
    (by rw [hsalt.2.2.1, hikm.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hs_lt, hi_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_2 hsalt.2.2.2 hikm.2.2.2)

theorem termAtFor_trunc8 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : TermAtFor real interp S g pts tinp inp) : TermAtFor real interp S g pts (tTr8 tinp) id := by
  have ⟨hi_lt, hb_eq⟩ : inp < id ∧ (bOfFor real inp).take 8 = bOfFor real id := by
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok; simpa [dagOpRealBytesOk, bOfFor] using hok
  have hg' : gamma' interp S g (tTr8 tinp) =
      node ((gamma' interp S g tinp).bytes.take 8) (tTr8 tinp) (tTr8 (gamma' interp S g tinp).shape) [gamma' interp S g tinp] :=
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll interp S g) ({ input := tinp } : DY.Trunc.Trunc8.SubF DY.Bytes)
  exact termAtFor_node hid hg' (by rw [hinp.2.1, hb_eq])
    (by rw [hinp.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hi_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_1 hinp.2.2.2)

theorem termAtFor_symEncPt {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id key iv ts : Nat} {tkey tiv : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : TermAtFor real interp S g pts tkey key) (hiv : TermAtFor real interp S g pts tiv iv)
    (hpt_mem : tRnd ts 32 ∈ pts) (hg_pt : g.σ ts 32 = dhAesPt0) :
    TermAtFor real interp S g pts (tSym tkey tiv (tRnd ts 32)) id := by
  have ⟨⟨hk_lt, hiv_lt⟩, hi_eval⟩ : (key < id ∧ iv < id) ∧
      (interp aesCbcEncryptSymbol [dhAesPt0, bOfFor real key, (bOfFor real iv).take 16]).getD [] = bOfFor real id := by
    cases real
    · cases hI
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      exact ⟨hok.1.1.1, by unfold bOfFor; rw [interp_aesEnc_real hI (Nat.beq_eq.mp hok.1.1.2) hok.1.2, hok.2]⟩
  have hg' : gamma' interp S g (tSym tkey tiv (tRnd ts 32)) =
      node ((interp aesCbcEncryptSymbol [(gamma' interp S g (tRnd ts 32)).bytes,
          (gamma' interp S g tkey).bytes, (gamma' interp S g tiv).bytes.take 16]).getD [])
        (tSym tkey tiv (tRnd ts 32))
        (tSym (gamma' interp S g tkey).shape (gamma' interp S g tiv).shape (gamma' interp S g (tRnd ts 32)).shape)
        [gamma' interp S g tkey, gamma' interp S g tiv, gamma' interp S g (tRnd ts 32)] :=
    DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g) ({ key := tkey, iv := tiv, msg := tRnd ts 32 } : DY.SymEnc.Enc.SubF DY.Bytes)
  have hpt_g := gamma'_plaintext_eq_for (interp := interp) (S := S) hg_pt
  exact termAtFor_node hid hg' (by rw [hpt_g, hkey.2.1, hiv.2.1, hi_eval])
    (by rw [hpt_g, hkey.2.2.1, hiv.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hk_lt, hiv_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_3 hkey.2.2.2 hiv.2.2.2 (safeMemoFor_plaintext hpt_mem hg_pt))

theorem termAtFor_trWire {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32} {ct pq : Nat} {addr : HwBytes}
    {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide) (hid : id < dagSize := by decide)
    (hrk : TermAtFor real interp S g pts trk rk) (hct : TermAtFor real interp S g pts tct ct)
    (hpq : TermAtFor real interp S g pts tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    TermAtFor real interp S g pts (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id := by
  have ⟨⟨⟨hrk_lt, hct_lt⟩, hpq_lt⟩, hb_eq⟩ : ((rk < id ∧ ct < id) ∧ pq < id) ∧
      trWireBytes addr DY.TrWire.canonicalVariation
        { version := ver.toNat, ratchetKey := bOfFor real rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bOfFor real ct }
        (bOfFor real pq) = bOfFor real id := by
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok; simpa [dagOpRealBytesOk, bOfFor] using hok
  let tw := tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation
  have hg' : gamma' interp S g tw =
      node (trWireBytes (g.addr tw) DY.TrWire.canonicalVariation
          { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
            counter := cnt.toNat, previousCounter := prev.toNat, ciphertext := (gamma' interp S g tct).bytes }
          (gamma' interp S g tpq).bytes)
        tw (tTrW ver (gamma' interp S g trk).shape cnt prev (gamma' interp S g tct).shape
          (gamma' interp S g tpq).shape (trWireShapeVar (g.addr tw)))
        [gamma' interp S g trk, gamma' interp S g tct, gamma' interp S g tpq] :=
    DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)
      ({ version := ver, senderRatchetKey := trk, counter := cnt, previousCounter := prev,
         ciphertext := tct, pqRatchet := tpq, encodingVariation := DY.TrWire.canonicalVariation } : DY.TrWire.TrWireMsg.SubF DY.Bytes)
  exact termAtFor_node hid hg' (by rw [haddr, hrk.2.1, hct.2.1, hpq.2.1, hb_eq])
    (by rw [haddr, hrk.2.2.1, hct.2.2.1, hpq.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hrk_lt, hct_lt, hpq_lt]); rfl)
    (fun hai => by have hf : assumedInjective tw = false := ai_trWire_pack_eq _; rw [hf] at hai; cases hai)
    (hcs_3 hrk.2.2.2 hct.2.2.2 hpq.2.2.2)

theorem termAtFor_kemEncap {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk) (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemEnc tpk tent) id := by
  have ⟨hpk_lt, hent_lt, hlen32, hi_eval⟩ : pk < id ∧ ent < id ∧ (bOfFor real ent).length = 32 ∧
      ((interp kyberEncapsSymbol [bOfFor real pk, bOfFor real ent]).getD []).take 1568 = bOfFor real id := by
    cases real
    · cases hI
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, by unfold bOfFor; rw [hent_eq]; decide, ?_⟩
      unfold bOfFor; rw [hpk_eq, hent_eq, interp_kyberEncaps_row0_real hI, Option.getD_some,
        List.take_left' compKyberCt0_length, hv_eq]
  have hg' : gamma' interp S g (tKemEnc tpk tent) =
      node (((interp kyberEncapsSymbol [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).take 1568)
        (tKemEnc tpk tent) (tKemEnc (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
        [gamma' interp S g tpk, gamma' interp S g tent] := by
    have h0 : gamma' interp S g (tKemEnc tpk tent) =
        if (gamma' interp S g tent).bytes.length = 32 then
          node (((interp kyberEncapsSymbol [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).take 1568)
            (tKemEnc tpk tent) (tKemEnc (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
            [gamma' interp S g tpk, gamma' interp S g tent]
        else opaqueNode [] [gamma' interp S g tpk, gamma' interp S g tent] :=
      DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g) ({ pk := tpk, entropy := tent } : DY.PQKem.Encap.SubF DY.Bytes)
    rw [h0]; simp only [hent.2.1, hlen32, ↓reduceIte]
  exact termAtFor_node hid hg' (by rw [hpk.2.1, hent.2.1, hi_eval])
    (by rw [hpk.2.2.1, hent.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_2 hpk.2.2.2 hent.2.2.2)

theorem termAtFor_kemSS {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk) (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemSS tpk tent) id := by
  have ⟨hpk_lt, hent_lt, hlen32, hi_eval⟩ : pk < id ∧ ent < id ∧ (bOfFor real ent).length = 32 ∧
      ((interp kyberEncapsSymbol [bOfFor real pk, bOfFor real ent]).getD []).drop 1568 = bOfFor real id := by
    cases real
    · cases hI
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, by unfold bOfFor; rw [hent_eq]; decide, ?_⟩
      unfold bOfFor; rw [hpk_eq, hent_eq, interp_kyberEncaps_row0_real hI, Option.getD_some,
        ← compKyberCt0_length, List.drop_left, hv_eq]
  have hg' : gamma' interp S g (tKemSS tpk tent) =
      node (((interp kyberEncapsSymbol [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).drop 1568)
        (tKemSS tpk tent) (tKemSS (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
        [gamma' interp S g tpk, gamma' interp S g tent] := by
    have h0 : gamma' interp S g (tKemSS tpk tent) =
        if (gamma' interp S g tent).bytes.length = 32 then
          node (((interp kyberEncapsSymbol [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).drop 1568)
            (tKemSS tpk tent) (tKemSS (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
            [gamma' interp S g tpk, gamma' interp S g tent]
        else opaqueNode [] [gamma' interp S g tpk, gamma' interp S g tent] :=
      DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g) ({ pk := tpk, entropy := tent } : DY.PQKem.SharedSecret.SubF DY.Bytes)
    rw [h0]; simp only [hent.2.1, hlen32, ↓reduceIte]
  exact termAtFor_node hid hg' (by rw [hpk.2.1, hent.2.1, hi_eval])
    (by rw [hpk.2.2.1, hent.2.2.1]; (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
    (fun _ => by rw [hop]; rfl) (hcs_2 hpk.2.2.2 hent.2.2.2)

/-! ## Opaque-Node `TermAtFor` & `SafeMemoFor` Wrappers -/

theorem termAtFor_of_opaque_pinned {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide)
    (hsh_lit : (gamma' interp S g t).shape = tLit (gamma interp S g t))
    (hgam : gamma interp S g t = bOfFor real id)
    (hmemo : SafeMemoFor real interp S g pts t) : TermAtFor real interp S g pts t id := by
  have hok : bs = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  exact ⟨hid, hgam, by rw [hsh_lit, hgam, ← hok]; unfold shapeOf; rw [dagShape]; simp [hop], hmemo⟩

theorem opaqueFor_kemPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {sk : DY.Bytes} (hsk : SafeMemoFor real interp S g pts sk) :
    (gamma' interp S g (DY.PQKem.kemPk sk)).shape = tLit (gamma interp S g (DY.PQKem.kemPk sk)) ∧
    SafeMemoFor real interp S g pts (DY.PQKem.kemPk sk) := by
  have hg' : gamma' interp S g (DY.PQKem.kemPk sk) =
      opaqueNode (S.kemPk (gamma' interp S g sk).bytes) [gamma' interp S g sk] :=
    DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g) ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes)
  exact ⟨by unfold gamma; rw [hg']; rfl, fun x hx => by rw [hg'] at hx; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx; exact hsk x hx⟩

theorem safeMemoFor_spqrInit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p : DY.Bytes} (ha : SafeMemoFor real interp S g pts a) (hp : SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Spqr.spqrInit a p) := fun x hx => by
  have hg' : gamma' interp S g (DY.Spqr.spqrInit a p) =
      opaqueNode (S.init (gamma' interp S g a).bytes (gamma' interp S g p).bytes) [gamma' interp S g a, gamma' interp S g p] :=
    DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g) ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes)
  rw [hg'] at hx; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with h | h; exact ha x h; exact hp x h

theorem safeMemoFor_spqrSendState {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    SafeMemoFor real interp S g pts (tSSendSt st c) := fun x hx => by
  have hg' : gamma' interp S g (tSSendSt st c) =
      opaqueNode (S.sendState (gamma' interp S g st).bytes (gamma' interp S g c).bytes) [gamma' interp S g st, gamma' interp S g c] :=
    DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g) ({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes)
  rw [hg'] at hx; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with h | h; exact hst x h; exact hc x h

theorem opaqueFor_spqrSendMsg {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    (gamma' interp S g (tSSendM st c)).shape = tLit (gamma interp S g (tSSendM st c)) ∧
    SafeMemoFor real interp S g pts (tSSendM st c) := by
  have hg' : gamma' interp S g (tSSendM st c) =
      opaqueNode (S.sendMsg (gamma' interp S g st).bytes (gamma' interp S g c).bytes) [gamma' interp S g st, gamma' interp S g c] :=
    DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g) ({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes)
  refine ⟨by unfold gamma; rw [hg']; rfl, fun x hx => ?_⟩
  rw [hg'] at hx; simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with h | h; exact hst x h; exact hc x h

theorem opaqueFor_spqrChainKey {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p idx : DY.Bytes} (ha : SafeMemoFor real interp S g pts a)
    (hp : SafeMemoFor real interp S g pts p) (hidx : SafeMemoFor real interp S g pts idx) :
    (gamma' interp S g (DY.Spqr.spqrChainKey a p idx)).shape = tLit (gamma interp S g (DY.Spqr.spqrChainKey a p idx)) ∧
    SafeMemoFor real interp S g pts (DY.Spqr.spqrChainKey a p idx) ∧
    (gamma interp S g (DY.Spqr.spqrChainKey a p idx)).length = 32 := by
  have hg' : gamma' interp S g (DY.Spqr.spqrChainKey a p idx) =
      spqrKeyNode (S.chainKey (gamma' interp S g a).bytes (gamma' interp S g p).bytes (gamma' interp S g idx).bytes)
        [gamma' interp S g a, gamma' interp S g p, gamma' interp S g idx] :=
    DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g) ({ authKey := a, params := p, idx := idx } : DY.Spqr.ChainKey.SubF DY.Bytes)
  refine ⟨by unfold gamma; rw [hg']; rfl, fun x hx => ?_, by unfold gamma; rw [hg']; simp [spqrKeyNode, opaqueNode, spqrKeyBytes]⟩
  rw [hg'] at hx; simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with h | h; exact ha x h
  rcases List.mem_append.mp h with h | h; exact hp x h; exact hidx x h

/-! ## Non-AI Literal, Concat, and `Comparse` `SafeMemoFor` Helpers -/

theorem gamma_literalToBytes_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (ba : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes ba) = ofByteArray ba := by
  rw [literalToBytes_eq_tLit]; unfold gamma; rw [gamma'_tLit_eq_for]

theorem safeMemoFor_lit_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ba : ByteArray} (hno : notAnyAiNodeBytesFor real (ofByteArray ba) = true) :
    SafeMemoFor real interp S g pts (DY.Literal.literalToBytes ba) := by
  rw [literalToBytes_eq_tLit]; intro x hx; rw [gamma'_tLit_eq_for] at hx
  rcases List.mem_singleton.mp hx with rfl; exact Or.inr (Or.inl ⟨ai_lit_pack_eq _, hno⟩)

theorem gamma_concat_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (tl tr : DY.Bytes) :
    gamma interp S g (tCat tl tr) = gamma interp S g tl ++ gamma interp S g tr := by
  unfold gamma
  rw [show gamma' interp S g (tCat tl tr) = _ from
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g) ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)]; rfl

theorem safeMemoFor_concat_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {tl tr : DY.Bytes}
    (hl : SafeMemoFor real interp S g pts tl) (hr : SafeMemoFor real interp S g pts tr)
    (hno : notAnyAiNodeBytesFor real (gamma interp S g tl ++ gamma interp S g tr) = true) :
    SafeMemoFor real interp S g pts (tCat tl tr) := fun x hx => by
  have hg' : gamma' interp S g (tCat tl tr) =
      node ((gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes) (tCat tl tr)
        (tCat (gamma' interp S g tl).shape (gamma' interp S g tr).shape) [gamma' interp S g tl, gamma' interp S g tr] :=
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g) ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · exact Or.inr (Or.inl ⟨ai_concat_eq tl tr, hno⟩)
  · rcases List.mem_append.mp hsub with h | h; exact hl x h; exact hr x h

theorem safeMemoFor_bytesLike_empty {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    SafeMemoFor real interp S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) ∧
    gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
  change SafeMemoFor real interp S g pts (DY.Literal.literalToBytes .empty) ∧
    gamma interp S g (DY.Literal.literalToBytes .empty) = []
  exact ⟨safeMemoFor_lit_nonAI (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
    by rw [gamma_literalToBytes_for]; rfl⟩

theorem safeMemoFor_mem_bool {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    SafeMemoFor real interp S g pts p ∧ gamma interp S g p = (if b then [1#8] else [0#8]) ∧
    0 < (gamma interp S g p).length := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b; rw [hser] at hp
  rcases List.mem_singleton.mp hp with rfl
  cases b <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at hba ⊢; subst hba
    exact ⟨safeMemoFor_lit_nonAI (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      by rw [gamma_literalToBytes_for]; rfl, by rw [gamma_literalToBytes_for]; decide⟩

theorem safeMemoFor_mem_slowNat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length
  | 0, _, hp => by
    rw [slowNat_serialize_zero] at hp
    have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) false hp
    exact ⟨h.1, h.2.2⟩
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) true h1
      exact ⟨h.1, h.2.2⟩
    · exact safeMemoFor_mem_slowNat n h2

theorem safeMemoFor_mem_slowString {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {str : String}
    (hno : notAnyAiNodeBytesFor real (ofByteArray str.toUTF8) = true)
    (hne : 0 < (ofByteArray str.toUTF8).length) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length := by
  rw [slowString_serialize_eq] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact safeMemoFor_mem_slowNat _ h1
  · rcases List.mem_singleton.mp h2 with rfl
    exact ⟨safeMemoFor_lit_nonAI hno, by rw [gamma_literalToBytes_for]; exact hne⟩

def IsU32SmallBytes (u : HwBytes) : Prop :=
  u = [0#8, 0#8, 0#8, 0#8] ∨ u = [0#8, 0#8, 0#8, 1#8] ∨ u = [1#8, 0#8, 0#8, 0#8] ∨
  u = [0#8, 0#8, 0#8, 2#8] ∨ u = [2#8, 0#8, 0#8, 0#8]

theorem safeMemoFor_mem_uint32_small {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    SafeMemoFor real interp S g pts p ∧ ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g p = u := by
  obtain ⟨ba, _, hba, hser⟩ := uint32_serialize_singleton_head x hx; rw [hser] at hp
  rcases List.mem_singleton.mp hp with rfl
  rcases hba with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨safeMemoFor_lit_nonAI (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      _, ?_, gamma_literalToBytes_for _⟩
    unfold IsU32SmallBytes; decide

theorem safeMemoFor_recvTailTerm_0_1 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (rk ck : DY.Bytes) :
    let c : DY.Libsignal.TripleRatchet.RecvChain := { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    SafeMemoFor real interp S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] := by
  dsimp only [recvTailTerm]
  obtain ⟨ba0, _, _, hu0⟩ := uint32_serialize_singleton_head 0 (Or.inl rfl)
  obtain ⟨bat, _, _, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨baf, _, _, hbf⟩ := bool_serialize_singleton_head false
  have hsn1 : (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 1 =
      [DY.Literal.literalToBytes bat, DY.Literal.literalToBytes baf] := by
    rw [slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]; rfl
  rw [hu0, hsn1]; simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  obtain ⟨hs0, u, hu, hg0⟩ := safeMemoFor_mem_uint32_small (real := real) (interp := interp) (S := S) (g := g) (pts := pts) (x := 0) (Or.inl rfl) (by rw [hu0]; exact List.mem_singleton.mpr rfl)
  have hpt := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) true (by rw [hbt]; exact List.mem_singleton.mpr rfl)
  have hpf := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) false (by rw [hbf]; exact List.mem_singleton.mpr rfl)
  have hemp := safeMemoFor_bytesLike_empty (real := real) (interp := interp) (S := S) (g := g) (pts := pts)
  let t1 := tCat (DY.Literal.literalToBytes baf) _root_.Comparse.BytesLike.empty
  have hg1 : gamma interp S g t1 = [0#8] := by dsimp only [t1]; rw [gamma_concat_for, hpf.2.1, hemp.2]; rfl
  have hs1 : SafeMemoFor real interp S g pts t1 :=
    safeMemoFor_concat_nonAI hpf.1 hemp.1 (by rw [hpf.2.1, hemp.2]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
  let t2 := tCat (DY.Literal.literalToBytes bat) t1
  have hg2 : gamma interp S g t2 = [1#8, 0#8] := by dsimp only [t2]; rw [gamma_concat_for, hpt.2.1, hg1]; rfl
  have hs2 : SafeMemoFor real interp S g pts t2 :=
    safeMemoFor_concat_nonAI hpt.1 hs1 (by rw [hpt.2.1, hg1]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
  exact ⟨safeMemoFor_concat_nonAI (tr := t2) hs0 hs2 (by rw [hg0, hg2]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
    u, hu, by change gamma interp S g (tCat _ t2) = _; rw [gamma_concat_for, hg0, hg2]⟩

theorem safeMemoFor_concatPrefixes_strict {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length)
    (hs : SafeMemoFor real interp S g pts s)
    (hstrict : noStrictAiSuffixFor real (gamma interp S g s) = true) :
    SafeMemoFor real interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
    gamma interp S g s <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s) := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ⟨hs, List.suffix_rfl⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨hrest, hsuf⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    obtain ⟨hp_safe, hp_pos⟩ := hps p List.mem_cons_self
    have hsuf' := hsuf.trans (List.suffix_append (gamma interp S g p) _)
    have hlt : (gamma interp S g s).length < (gamma interp S g p ++ gamma interp S g (_root_.Comparse.concatPrefixes ps s)).length := by
      have := hsuf.length_le; rw [List.length_append]; omega
    exact ⟨safeMemoFor_concat_nonAI hp_safe hrest (notAnyAiNodeBytesFor_of_noStrictAiSuffixFor hstrict hlt hsuf'),
      by change gamma interp S g s <:+ gamma interp S g (tCat p _); rw [gamma_concat_for]; exact hsuf'⟩

theorem safeMemoFor_serialize_local_pqxdh {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
    (hpart : notAnyAiNodeBytesFor real (ofByteArray ls.participant.toUTF8) = true)
    (hpne : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hsk : SafeMemoFor real interp S g pts ls.state.sk)
    (hstrict : noStrictAiSuffixFor real (gamma interp S g ls.state.sk) = true) :
    SafeMemoFor real interp S g pts (DY.Comparse.serialize ls) := by
  rw [serialize_local_pqxdh_eq_bridge ls]
  refine (safeMemoFor_concatPrefixes_strict _ (fun p hp => ?_) hsk hstrict).1
  rcases List.mem_append.mp hp with hs | hb
  · exact safeMemoFor_mem_slowString hpart hpne hs
  · rcases List.mem_append.mp hb with hb1 | hb2
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) ls.state.kind.toBits.1 hb1; exact ⟨h.1, h.2.2⟩
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g) (pts := pts) ls.state.kind.toBits.2 hb2; exact ⟨h.1, h.2.2⟩

theorem safeMemoFor_trState_of_noAiSuffix {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : noAiSuffixFor real (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) = true)
    (hroots : ∀ p ∈ trStateProxyRoots ls, SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Comparse.serialize ls) := fun x hx => by
  rcases serialize_localTR_memo interp S g ls hx with ⟨p, hp, hxp⟩ | ⟨hinj, hsfx⟩
  · exact hroots p hp x hxp
  · exact Or.inr (Or.inl ⟨hinj, notAnyAiNodeBytesFor_of_noAiSuffixFor hanc hsfx⟩)

end Unsealed

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
