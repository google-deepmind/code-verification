/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.I0Laws
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Comparse
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

/-!
# Per-Constructor `TermAtFor` and Opaque-Symbol `SafeMemoFor` Lemmas (`RecvMemoTermAt.lean`)

Provides compositional `TermAtFor` rules for all 11 `DagOp` constructors (valid for both
`dhRatchetI0` at `real = false` and any `RealPrimsMatch interp` at `real = true`), opaque-node
wrappers (`kemPk`, `spqrInit`, `spqrSendState`, `spqrSendMsg`, `spqrChainKey`) valid for all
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
  (OpaqueSymbolSemantics Ghost
   clamp ofByteArray litOf spqrKeyBytes trWireBytes
   node opaqueNode spqrKeyNode
   concretizeRandom concretizeLit concretizeConcat concretizeDhPk concretizeDh
   concretizeKdf concretizeSym concretizeTrunc concretizeKemPk concretizeKemEncap
   concretizeKemSS concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendMsg
   concretizeSpqrChainKey concretizeTrWire concretizeAll
   gamma' gamma assumedInjective)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tKemEnc tKemSS tSInit tSSendSt tSSendM tSChain tTrW)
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
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compLookupDh)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhRatchetI0 dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs
  (DagOp trWireShapeVar dagShape dagOpBytesOk dagNodeOk dagNodeOk_of_all)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
  (dagSize opOf bytesOf shapeOf dagAllNodesOk
   zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
  (realZPrk realZCkey realZMkey realZIv realZFmac realZMac
   bytesOfReal bOfFor bOfFor_eq_bytesOf InterpMode
   dagOpRealBytesOk dagRealNodeOk dagRealNodeOkWith dagRealNodeOk_of_id
   notAnyAiNodeBytesFor noAiSuffixFor noStrictAiSuffixFor
   notAnyAiNodeBytes noAiSuffix noStrictAiSuffix
   notAnyAiNodeBytesFor_of_noAiSuffixFor notAnyAiNodeBytesFor_of_noStrictAiSuffixFor
   notAnyAiNodeBytes_of_noAiSuffix notAnyAiNodeBytes_of_noStrictAiSuffix
   SafeEntryFor SafeMemoFor TermAtFor SafeMemo TermAt)

section Unsealed
unseal DY.Bytes

theorem eq_of_fast {a b : DY.Bytes} (h : beqBareOptFast 256 a.val b.val = some true) : a = b :=
  Subtype.ext (beqBareOptFast_true 256 a.val b.val h)

private theorem ofByteArray_litOf_eq (bs : HwBytes) :
    ofByteArray ⟨(bs.map UInt8.ofBitVec).toArray⟩ = bs := by
  simp only [ofByteArray, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [Function.comp, ih]

theorem literalToBytes_eq_tLit (ba : ByteArray) :
    DY.Literal.literalToBytes ba = tLit (ofByteArray ba) := by
  rcases ba with ⟨⟨lst⟩⟩
  have hl : (lst.map UInt8.toBitVec).map UInt8.ofBitVec = lst := by
    induction lst with
    | nil => rfl
    | cons u rest ih => simp [ih]
  dsimp only [DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes,
    tLit, litOf, ofByteArray]
  rw [hl]

private theorem dagOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpBytesOk bytesOf id (opOf id) (bytesOf id) = true := by
  have h := dagNodeOk_of_all dagAllNodesOk hid
  unfold dagNodeOk at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem dagRealOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpRealBytesOk bytesOfReal id (opOf id) (bytesOfReal id) = true := by
  have h := dagRealNodeOk_of_id hid
  unfold dagRealNodeOk dagRealNodeOkWith at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact length_hmacWith_32 _ k m

private theorem bytesOfReal_tail_ai_length {id : Nat}
    (hge : zPrkId ≤ id) (hlt : id < dagSize) (hai : (opOf id).isAI = true) :
    8 ≤ (bytesOfReal id).length ∧ (bytesOfReal id).length ≤ 32 := by
  unfold zPrkId at hge
  unfold dagSize at hlt
  have hcases :
      id = 173 ∨ id = 174 ∨ id = 175 ∨ id = 176 ∨ id = 177 ∨ id = 178 ∨ id = 179 ∨ id = 180 := by
    omega
  have hb173 : bytesOfReal 173 = realZPrk := by
    unfold bytesOfReal zPrkId; simp
  have hb174 : bytesOfReal 174 = realZCkey := by
    unfold bytesOfReal zPrkId zCkeyId; simp
  have hb176 : bytesOfReal 176 = realZMkey := by
    unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId; simp
  have hb178 : bytesOfReal 178 = realZIv := by
    unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId; simp
  have hb179 : bytesOfReal 179 = realZFmac := by
    unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId; simp
  have hb180 : bytesOfReal 180 = realZMac := by
    unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId; simp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hb173, show realZPrk.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [hb174, show realZCkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · have hf : (opOf 175).isAI = false := by decide
    rw [hf] at hai; cases hai
  · rw [hb176, show realZMkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · have hf : (opOf 177).isAI = false := by decide
    rw [hf] at hai; cases hai
  · rw [hb178, show realZIv.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [hb179, show realZFmac.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [hb180]
    have hlen : realZMac.length = 8 := by
      unfold realZMac
      rw [List.length_take, show realZFmac.length = 32 from hmacSha256Fast_length _ _]
      decide
    rw [hlen]; omega

theorem notAnyAiNodeBytesFor_of_lt8 (real : Bool) {bs : HwBytes}
    (h0 : notAnyAiNodeBytes bs = true) (hlen : bs.length < 8) :
    notAnyAiNodeBytesFor real bs = true := by
  cases real
  · exact h0
  · rw [notAnyAiNodeBytesFor, List.all_eq_true]
    intro id hid
    have hid_lt := List.mem_range.mp hid
    by_cases hlt : id < zPrkId
    · rw [bOfFor_eq_bytesOf true hlt]
      exact List.all_eq_true.mp h0 id hid
    · cases hai : (opOf id).isAI
      · simp
      · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq
        have ⟨hge8, _⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
        have hl := congrArg List.length heq
        simp only [bOfFor, ↓reduceIte] at hl
        omega

theorem noStrictAiSuffixFor_of_ge32 (real : Bool) {sfx : HwBytes}
    (h0 : noStrictAiSuffix sfx = true) (hlen : 32 ≤ sfx.length) :
    noStrictAiSuffixFor real sfx = true := by
  cases real
  · exact h0
  · rw [noStrictAiSuffixFor, List.all_eq_true]
    intro id hid
    have hid_lt := List.mem_range.mp hid
    by_cases hlt : id < zPrkId
    · rw [bOfFor_eq_bytesOf true hlt]
      exact List.all_eq_true.mp h0 id hid
    · cases hai : (opOf id).isAI
      · simp
      · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
        have hnotlt : ¬ (sfx.length < (bOfFor true id).length) := by
          simp only [bOfFor, ↓reduceIte]; omega
        simp [hnotlt]

theorem noAiSuffixFor_of_gt32 (real : Bool) {sfx : HwBytes}
    (h0 : noAiSuffix sfx = true) (hlen : 32 < sfx.length) :
    noAiSuffixFor real sfx = true := by
  cases real
  · exact h0
  · rw [noAiSuffixFor, List.all_eq_true]
    intro id hid
    have hid_lt := List.mem_range.mp hid
    by_cases hlt : id < zPrkId
    · rw [bOfFor_eq_bytesOf true hlt]
      exact List.all_eq_true.mp h0 id hid
    · cases hai : (opOf id).isAI
      · simp
      · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
        have hnotle : ¬ (sfx.length ≤ (bOfFor true id).length) := by
          simp only [bOfFor, ↓reduceIte]; omega
        simp [hnotle]

private theorem interp_kyberEncaps_row0_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
      some (compKyberCt0 ++ compKyberSs0) := by
  have he0_len : compKyberE0.length = 32 := by decide
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he0_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hrow := compKyberRow0_encaps_decaps.1
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.fst hrow
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.snd hrow
  rw [h1, h2] at henc
  exact henc

theorem safeMemoFor_randTerm_zero {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ts : Nat) : SafeMemoFor real interp S g pts (tRnd ts 0) := by
  intro x hx
  unfold gamma' at hx
  change x ∈ ((({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack).rec
    (concretizeAll interp S g)).memo at hx
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)
    ({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes)] at hx
  simp [concretizeRandom] at hx

theorem safeMemo_randTerm_zero {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ts : Nat) : SafeMemo S g pts (tRnd ts 0) :=
  safeMemoFor_randTerm_zero (real := false) (interp := dhRatchetI0) ts

theorem gamma'_plaintext_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    gamma' interp S g (tRnd ts 32) =
      { bytes := dhAesPt0, shape := tRnd ts 32, memo := [(tRnd ts 32, tRnd ts 32, dhAesPt0)] } := by
  unfold gamma'
  change (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack).rec
    (concretizeAll interp S g) = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)
    ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes)]
  simp [concretizeRandom, node, hg, tRnd]

theorem gamma'_plaintext_eq {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    gamma' dhRatchetI0 S g (tRnd ts 32) =
      { bytes := dhAesPt0, shape := tRnd ts 32, memo := [(tRnd ts 32, tRnd ts 32, dhAesPt0)] } :=
  gamma'_plaintext_eq_for hg

theorem safeMemoFor_plaintext {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ts : Nat} (hmem : tRnd ts 32 ∈ pts) (hg : g.σ ts 32 = dhAesPt0) :
    SafeMemoFor real interp S g pts (tRnd ts 32) := by
  intro x hx
  rw [gamma'_plaintext_eq_for hg] at hx
  rcases List.mem_singleton.mp hx with rfl
  exact Or.inl ⟨hmem, rfl⟩

theorem safeMemo_plaintext {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ts : Nat} (hmem : tRnd ts 32 ∈ pts) (hg : g.σ ts 32 = dhAesPt0) :
    SafeMemo S g pts (tRnd ts 32) :=
  safeMemoFor_plaintext (real := false) (interp := dhRatchetI0) hmem hg

theorem termAtFor_lit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (tLit bs) id := by
  have hok : bs = bOfFor real id := by
    cases real
    · have h := dagOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpBytesOk, bOfFor] using h
    · have h := dagRealOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpRealBytesOk, bOfFor] using h
  have hg' : gamma' interp S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } := by
    unfold gamma'
    change (({ lit := ⟨(bs.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g) = _
    rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)
      ({ lit := ⟨(bs.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes)]
    simp [concretizeLit, node, ofByteArray_litOf_eq, tLit, litOf]
  have hsh : shapeOf id = tLit bs := by
    unfold shapeOf; rw [dagShape]; simp [hop]
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [hg', hok]
  · rw [hg', hsh]
  · intro x hx
    rw [hg'] at hx
    rcases List.mem_singleton.mp hx with rfl
    refine Or.inr (Or.inr ⟨id, hid, hsh.symm, hok, fun hai => ?_⟩)
    have hfalse : assumedInjective (tLit bs) = false := ai_lit_pack_eq _
    rw [hfalse] at hai; cases hai

theorem termAt_lit {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAt S g pts (tLit bs) id :=
  termAtFor_lit (real := false) (interp := dhRatchetI0) hop hid

theorem termAtFor_litByteArray {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ba : ByteArray} {bs : HwBytes}
    (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (DY.Literal.literalToBytes ba) id := by
  rw [literalToBytes_eq_tLit, hba]
  exact termAtFor_lit hop hid

theorem termAt_litByteArray {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ba : ByteArray} {bs : HwBytes}
    (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAt S g pts (DY.Literal.literalToBytes ba) id :=
  termAtFor_litByteArray (real := false) (interp := dhRatchetI0) hba hop hid

theorem termAtFor_rand {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id ts sz : Nat}
    (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hg : g.σ ts sz = bOfFor real id) :
    TermAtFor real interp S g pts (tRnd ts sz) id := by
  have hok := dagOpBytesOk_of_id hid
  rw [hop] at hok
  simp only [dagOpBytesOk, decide_eq_true_eq] at hok
  have hnz : sz ≠ 0 := Nat.ne_of_gt hok
  have hg' : gamma' interp S g (tRnd ts sz) =
      { bytes := bOfFor real id, shape := tRnd ts sz,
        memo := [(tRnd ts sz, tRnd ts sz, bOfFor real id)] } := by
    unfold gamma'
    change (({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack).rec
      (concretizeAll interp S g) = _
    rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)
      ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)]
    simp [concretizeRandom, hnz, node, hg, tRnd]
  have hsh : shapeOf id = tRnd ts sz := by
    unfold shapeOf; rw [dagShape]; simp [hop]
  refine ⟨hid, by rw [hg'], by rw [hg', hsh], fun x hx => ?_⟩
  rw [hg'] at hx
  rcases List.mem_singleton.mp hx with rfl
  exact Or.inr (Or.inr ⟨id, hid, hsh.symm, rfl, fun _ => by rw [hop]; rfl⟩)

theorem termAt_rand {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id ts sz : Nat}
    (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hg : g.σ ts sz = bytesOf id) :
    TermAt S g pts (tRnd ts sz) id :=
  termAtFor_rand (real := false) (interp := dhRatchetI0) hop hid hg

theorem termAtFor_concat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : TermAtFor real interp S g pts tl l) (hr : TermAtFor real interp S g pts tr r) :
    TermAtFor real interp S g pts (tCat tl tr) id := by
  have hok : (l < id ∧ r < id) ∧ bOfFor real l ++ bOfFor real r = bOfFor real id := by
    cases real
    · have h := dagOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpBytesOk, bOfFor] using h
    · have h := dagRealOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpRealBytesOk, bOfFor] using h
  obtain ⟨⟨hlt, hrt⟩, hb_eq⟩ := hok
  have hg' : gamma' interp S g (tCat tl tr) =
      node ((gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes)
        (tCat tl tr)
        (tCat (gamma' interp S g tl).shape (gamma' interp S g tr).shape)
        [gamma' interp S g tl, gamma' interp S g tr] :=
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  have hsh : shapeOf id = tCat (shapeOf l) (shapeOf r) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hlt, hrt]
  have hbytes : (gamma' interp S g (tCat tl tr)).bytes = bOfFor real id := by
    rw [hg']; dsimp only [node]; rw [hl.2.1, hr.2.1, hb_eq]
  have hshape : (gamma' interp S g (tCat tl tr)).shape = shapeOf id := by
    rw [hg']; dsimp only [node]; rw [hl.2.2.1, hr.2.2.1, hsh]
  refine ⟨hid, hbytes, hshape, fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · refine Or.inr (Or.inr ⟨id, hid, ?_, ?_, fun hai => ?_⟩)
    · rw [hl.2.2.1, hr.2.2.1, hsh]
    · rw [hl.2.1, hr.2.1, hb_eq]
    · have hfalse : assumedInjective (tCat tl tr) = false := ai_concat_eq tl tr
      rw [hfalse] at hai; cases hai
  · rcases List.mem_append.mp hsub with hxl | hxr
    · exact hl.2.2.2 x hxl
    · exact hr.2.2.2 x hxr

theorem termAt_concat {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : TermAt S g pts tl l) (hr : TermAt S g pts tr r) :
    TermAt S g pts (tCat tl tr) id :=
  termAtFor_concat (real := false) (interp := dhRatchetI0) hop hid hl hr

theorem termAtFor_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id sk : Nat} {tsk : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsk : TermAtFor real interp S g pts tsk sk) :
    TermAtFor real interp S g pts (tDhPk tsk) id := by
  have ⟨hsk_lt, hi_eval⟩ :
      sk < id ∧ (interp x25519PublicKeySymbol [clamp (bOfFor real sk)]).getD [] = bOfFor real id := by
    cases real
    · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
      have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      refine ⟨hok.1, ?_⟩
      unfold dhRatchetI0; simp [x25519PublicKeySymbol, bOfFor, hok.2]
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨hsk_lt, hlen⟩, hb_eq⟩ := hok
      refine ⟨hsk_lt, ?_⟩
      simp only [bOfFor, ↓reduceIte]
      rw [interp_x25519Pub_real hI (Nat.beq_eq.mp hlen), hb_eq]
  have hg' : gamma' interp S g (tDhPk tsk) =
      node ((interp x25519PublicKeySymbol [clamp (gamma' interp S g tsk).bytes]).getD [])
        (tDhPk tsk) (tDhPk (gamma' interp S g tsk).shape)
        [gamma' interp S g tsk] :=
    DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)
      ({ sk := tsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hsh : shapeOf id = tDhPk (shapeOf sk) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hsk_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; dsimp only [node]; rw [hsk.2.1, hi_eval]
  · rw [hg']; dsimp only [node]; rw [hsk.2.2.1, hsh]
  · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · exact Or.inr (Or.inr ⟨id, hid, by rw [hsk.2.2.1, hsh], by rw [hsk.2.1, hi_eval],
        fun _ => by rw [hop]; rfl⟩)
    · exact hsk.2.2.2 x hsub

theorem termAt_dhPk {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id sk : Nat} {tsk : DY.Bytes}
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsk : TermAt S g pts tsk sk) :
    TermAt S g pts (tDhPk tsk) id :=
  termAtFor_dhPk (real := false) (interp := dhRatchetI0) rfl hop hid hsk

theorem shapeOf_rand {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) :
    tRnd ts sz = shapeOf id := by
  unfold shapeOf; rw [dagShape]; simp [hop]

theorem termAtFor_dh_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm : compLookupDh (clamp (bytesOf sk1)) (bytesOf pk2) = bytesOf id := by decide)
    (hcomm_real : real = true →
      (bytesOfReal sk1).length = 32 ∧ (bytesOfReal pk2).length = 32 ∧
      x25519DhBytesFast (bytesOfReal sk1) (bytesOfReal pk2) = bytesOfReal id)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hsk1 : TermAtFor real interp S g pts tsk1 sk1)
    (hpk1 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : TermAtFor real interp S g pts tsk2 sk2)
    (hpk2 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk2) pk2) :
    TermAtFor real interp S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id := by
  have hok0 := dagOpBytesOk_of_id hid
  rw [hop] at hok0
  simp only [dagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok0
  obtain ⟨⟨hpk1_lt, hsk2_lt⟩, hb_eq0⟩ := hok0
  have hg'_raw : ∀ (tpk tsk : DY.Bytes),
      gamma' interp S g (tDh tpk tsk) =
        node ((interp x25519AgreementSymbol
            [clamp (gamma' interp S g tsk).bytes, (gamma' interp S g tpk).bytes]).getD [])
          (tDh tpk tsk)
          (tDh (gamma' interp S g tpk).shape (gamma' interp S g tsk).shape)
          [gamma' interp S g tpk, gamma' interp S g tsk] :=
    fun tpk tsk =>
      DY.Bytes.rec_eq (concretizeDh interp) (concretizeAll interp S g)
        ({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes)
  have hg_pk : ∀ (tsk : DY.Bytes) (sk : Nat), tsk = shapeOf sk →
      TermAtFor real interp S g pts tsk sk →
      (gamma' interp S g (DY.DiffieHellman.dhPk tsk)).shape = DY.DiffieHellman.dhPk tsk := by
    intro tsk sk hsh hsk
    have hr : gamma' interp S g (DY.DiffieHellman.dhPk tsk) =
        node ((interp x25519PublicKeySymbol [clamp (gamma' interp S g tsk).bytes]).getD [])
          (tDhPk tsk) (tDhPk (gamma' interp S g tsk).shape)
          [gamma' interp S g tsk] :=
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)
        ({ sk := tsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    rw [hr]; dsimp only [node]; rw [hsk.2.2.1, ← hsh]; rfl
  have hg_pk1 := hg_pk tsk1 sk1 hsh1 hsk1
  have hg_pk2 := hg_pk tsk2 sk2 hsh2 hsk2
  have hsh_pk1 : shapeOf pk1 = DY.DiffieHellman.dhPk tsk1 := hpk1.2.2.1.symm.trans hg_pk1
  have hsh_raw : shapeOf id = DY.DiffieHellman.dh (shapeOf pk1) (shapeOf sk2) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hpk1_lt, hsk2_lt]
  have hsh_id : shapeOf id = DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 := by
    rw [hsh_raw, hsh_pk1, ← hsh2]
  have hdh_unfold : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
      (if tsk2 ≤ tsk1 then tDh (DY.DiffieHellman.dhPk tsk1) tsk2
       else tDh (DY.DiffieHellman.dhPk tsk2) tsk1) := by
    simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
      DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack]
    rfl
  have hne : x25519AgreementSymbol ≠ x25519PublicKeySymbol := by decide
  by_cases hle : tsk2 ≤ tsk1
  · have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
        tDh (DY.DiffieHellman.dhPk tsk1) tsk2 := by
      rw [hdh_unfold]; simp only [hle, ↓reduceIte]
    have hsh_eq : shapeOf id = tDh (DY.DiffieHellman.dhPk tsk1) tsk2 := hsh_id.trans hterm
    have hi_eval : (interp x25519AgreementSymbol [clamp (bOfFor real sk2), bOfFor real pk1]).getD [] =
        bOfFor real id := by
      cases real
      · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
        unfold dhRatchetI0; simp [hne, bOfFor, hb_eq0]
      · simp only [InterpMode, ↓reduceIte] at hI
        have hok1 := dagRealOpBytesOk_of_id hid; rw [hop] at hok1
        simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok1
        obtain ⟨⟨⟨_, hsk_len⟩, hpk_len⟩, hb_eq1⟩ := hok1
        simp only [bOfFor, ↓reduceIte]
        rw [interp_x25519Dh_real hI (Nat.beq_eq.mp hsk_len) (Nat.beq_eq.mp hpk_len), hb_eq1]
    rw [hterm]
    have hg' := hg'_raw (DY.DiffieHellman.dhPk tsk1) tsk2
    refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
    · rw [hg']; dsimp only [node]; rw [hsk2.2.1, hpk1.2.1, hi_eval]
    · rw [hg']; dsimp only [node]; rw [hg_pk1, hsk2.2.2.1, ← hsh2, hsh_eq]
    · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      rcases List.mem_cons.mp hx with rfl | hsub
      · exact Or.inr (Or.inr ⟨id, hid, by rw [hg_pk1, hsk2.2.2.1, ← hsh2, hsh_eq],
          by rw [hsk2.2.1, hpk1.2.1, hi_eval], fun _ => by rw [hop]; rfl⟩)
      · rcases List.mem_append.mp hsub with hxp | hxs
        · exact hpk1.2.2.2 x hxp
        · exact hsk2.2.2.2 x hxs
  · have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
        tDh (DY.DiffieHellman.dhPk tsk2) tsk1 := by
      rw [hdh_unfold]; simp only [hle, ↓reduceIte]
    have hsh_eq : shapeOf id = tDh (DY.DiffieHellman.dhPk tsk2) tsk1 := hsh_id.trans hterm
    have hi_eval : (interp x25519AgreementSymbol [clamp (bOfFor real sk1), bOfFor real pk2]).getD [] =
        bOfFor real id := by
      cases real
      · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
        unfold dhRatchetI0; simp [hne, bOfFor, hcomm]
      · simp only [InterpMode, ↓reduceIte] at hI
        obtain ⟨hsk_len, hpk_len, heq1⟩ := hcomm_real rfl
        simp only [bOfFor, ↓reduceIte]
        rw [interp_x25519Dh_real hI hsk_len hpk_len, heq1]
    rw [hterm]
    have hg' := hg'_raw (DY.DiffieHellman.dhPk tsk2) tsk1
    refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
    · rw [hg']; dsimp only [node]; rw [hsk1.2.1, hpk2.2.1, hi_eval]
    · rw [hg']; dsimp only [node]; rw [hg_pk2, hsk1.2.2.1, ← hsh1, hsh_eq]
    · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      rcases List.mem_cons.mp hx with rfl | hsub
      · exact Or.inr (Or.inr ⟨id, hid, by rw [hg_pk2, hsk1.2.2.1, ← hsh1, hsh_eq],
          by rw [hsk1.2.1, hpk2.2.1, hi_eval], fun _ => by rw [hop]; rfl⟩)
      · rcases List.mem_append.mp hsub with hxp | hxs
        · exact hpk2.2.2.2 x hxp
        · exact hsk1.2.2.2 x hxs

theorem termAt_dh_dhPk {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes}
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm : compLookupDh (clamp (bytesOf sk1)) (bytesOf pk2) = bytesOf id := by decide)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hsk1 : TermAt S g pts tsk1 sk1) (hpk1 : TermAt S g pts (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : TermAt S g pts tsk2 sk2) (hpk2 : TermAt S g pts (DY.DiffieHellman.dhPk tsk2) pk2) :
    TermAt S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id :=
  termAtFor_dh_dhPk (real := false) (interp := dhRatchetI0) rfl hop hid hcomm
    (fun h => nomatch h) hsh1 hsh2 hsk1 hpk1 hsk2 hpk2

theorem termAtFor_kdf {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id salt ikm : Nat} {tsalt tikm : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : TermAtFor real interp S g pts tsalt salt)
    (hikm : TermAtFor real interp S g pts tikm ikm) :
    TermAtFor real interp S g pts (tKdf tsalt tikm) id := by
  have ⟨⟨hs_lt, hi_lt⟩, hb_eq⟩ :
      (salt < id ∧ ikm < id) ∧
      hmacWith (sha256CompressFunction interp) (bOfFor real salt) (bOfFor real ikm) =
        bOfFor real id := by
    cases real
    · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
      have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simpa [dagOpBytesOk, bOfFor] using hok
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      refine ⟨hok.1, ?_⟩
      simp only [bOfFor, ↓reduceIte]
      rw [hmacSha256Fast_eq_real hI, hok.2]
  have hg' : gamma' interp S g (tKdf tsalt tikm) =
      node (hmacWith (sha256CompressFunction interp)
          (gamma' interp S g tsalt).bytes (gamma' interp S g tikm).bytes)
        (tKdf tsalt tikm)
        (tKdf (gamma' interp S g tsalt).shape (gamma' interp S g tikm).shape)
        [gamma' interp S g tsalt, gamma' interp S g tikm] :=
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)
      ({ salt := tsalt, ikm := tikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)
  have hsh : shapeOf id = tKdf (shapeOf salt) (shapeOf ikm) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hs_lt, hi_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; dsimp only [node]; rw [hsalt.2.1, hikm.2.1, hb_eq]
  · rw [hg']; dsimp only [node]; rw [hsalt.2.2.1, hikm.2.2.1, hsh]
  · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · exact Or.inr (Or.inr ⟨id, hid, by rw [hsalt.2.2.1, hikm.2.2.1, hsh],
        by rw [hsalt.2.1, hikm.2.1, hb_eq], fun _ => by rw [hop]; rfl⟩)
    · rcases List.mem_append.mp hsub with hxs | hxi
      · exact hsalt.2.2.2 x hxs
      · exact hikm.2.2.2 x hxi

theorem termAt_kdf {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id salt ikm : Nat} {tsalt tikm : DY.Bytes}
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : TermAt S g pts tsalt salt) (hikm : TermAt S g pts tikm ikm) :
    TermAt S g pts (tKdf tsalt tikm) id :=
  termAtFor_kdf (real := false) (interp := dhRatchetI0) rfl hop hid hsalt hikm

theorem termAtFor_trunc8 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : TermAtFor real interp S g pts tinp inp) :
    TermAtFor real interp S g pts (tTr8 tinp) id := by
  have ⟨hi_lt, hb_eq⟩ : inp < id ∧ (bOfFor real inp).take 8 = bOfFor real id := by
    cases real
    · have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simpa [dagOpBytesOk, bOfFor] using hok
    · have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simpa [dagOpRealBytesOk, bOfFor] using hok
  have hg' : gamma' interp S g (tTr8 tinp) =
      node ((gamma' interp S g tinp).bytes.take 8)
        (tTr8 tinp) (tTr8 (gamma' interp S g tinp).shape)
        [gamma' interp S g tinp] :=
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll interp S g)
      ({ input := tinp } : DY.Trunc.Trunc8.SubF DY.Bytes)
  have hsh : shapeOf id = tTr8 (shapeOf inp) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hi_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; dsimp only [node]; rw [hinp.2.1, hb_eq]
  · rw [hg']; dsimp only [node]; rw [hinp.2.2.1, hsh]
  · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · exact Or.inr (Or.inr ⟨id, hid, by rw [hinp.2.2.1, hsh], by rw [hinp.2.1, hb_eq],
        fun _ => by rw [hop]; rfl⟩)
    · exact hinp.2.2.2 x hsub

theorem termAt_trunc8 {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : TermAt S g pts tinp inp) :
    TermAt S g pts (tTr8 tinp) id :=
  termAtFor_trunc8 (real := false) (interp := dhRatchetI0) hop hid hinp

theorem termAtFor_symEncPt {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id key iv ts : Nat} {tkey tiv : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : TermAtFor real interp S g pts tkey key)
    (hiv : TermAtFor real interp S g pts tiv iv)
    (hpt_mem : tRnd ts 32 ∈ pts) (hg_pt : g.σ ts 32 = dhAesPt0) :
    TermAtFor real interp S g pts (tSym tkey tiv (tRnd ts 32)) id := by
  have ⟨⟨hk_lt, hiv_lt⟩, hi_eval⟩ :
      (key < id ∧ iv < id) ∧
      (interp aesCbcEncryptSymbol [dhAesPt0, bOfFor real key, (bOfFor real iv).take 16]).getD [] =
        bOfFor real id := by
    cases real
    · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
      have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨h_lt, hb_eq⟩ := hok
      rw [Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws.dhRatchetAesPermFast_eq]
        at hb_eq
      refine ⟨h_lt, ?_⟩
      unfold dhRatchetI0
      have h1 : aesCbcEncryptSymbol ≠ x25519PublicKeySymbol := by decide
      have h2 : aesCbcEncryptSymbol ≠ x25519AgreementSymbol := by decide
      have h3 : aesCbcEncryptSymbol ≠ DY.Libsignal.Refinement.x25519TorsionSymbol := by decide
      simp [h1, h2, h3, bOfFor, hb_eq]
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨h_lt, hk_len⟩, hiv_len⟩, hb_eq⟩ := hok
      refine ⟨h_lt, ?_⟩
      simp only [bOfFor, ↓reduceIte]
      rw [interp_aesEnc_real hI (Nat.beq_eq.mp hk_len) hiv_len, hb_eq]
  have hg' : gamma' interp S g (tSym tkey tiv (tRnd ts 32)) =
      node ((interp aesCbcEncryptSymbol
          [(gamma' interp S g (tRnd ts 32)).bytes,
           (gamma' interp S g tkey).bytes,
           (gamma' interp S g tiv).bytes.take 16]).getD [])
        (tSym tkey tiv (tRnd ts 32))
        (tSym (gamma' interp S g tkey).shape (gamma' interp S g tiv).shape
          (gamma' interp S g (tRnd ts 32)).shape)
        [gamma' interp S g tkey, gamma' interp S g tiv,
         gamma' interp S g (tRnd ts 32)] :=
    DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)
      ({ key := tkey, iv := tiv, msg := tRnd ts 32 } : DY.SymEnc.Enc.SubF DY.Bytes)
  have hpt_g := gamma'_plaintext_eq_for (interp := interp) (S := S) hg_pt
  have hsh : shapeOf id = tSym (shapeOf key) (shapeOf iv) (tRnd ts 32) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hk_lt, hiv_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg', hpt_g]; dsimp only [node]; rw [hkey.2.1, hiv.2.1, hi_eval]
  · rw [hg', hpt_g]; dsimp only [node]; rw [hkey.2.2.1, hiv.2.2.1, hsh]
  · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · rw [hpt_g]
      exact Or.inr (Or.inr ⟨id, hid, by rw [hkey.2.2.1, hiv.2.2.1, hsh],
        by rw [hkey.2.1, hiv.2.1, hi_eval], fun _ => by rw [hop]; rfl⟩)
    · rcases List.mem_append.mp hsub with hxk | rest
      · exact hkey.2.2.2 x hxk
      · rcases List.mem_append.mp rest with hxi | hxp
        · exact hiv.2.2.2 x hxi
        · exact safeMemoFor_plaintext hpt_mem hg_pt x hxp

theorem termAt_symEncPt {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id key iv ts : Nat} {tkey tiv : DY.Bytes}
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : TermAt S g pts tkey key) (hiv : TermAt S g pts tiv iv)
    (hpt_mem : tRnd ts 32 ∈ pts) (hg_pt : g.σ ts 32 = dhAesPt0) :
    TermAt S g pts (tSym tkey tiv (tRnd ts 32)) id :=
  termAtFor_symEncPt (real := false) (interp := dhRatchetI0) rfl hop hid hkey hiv hpt_mem hg_pt

theorem termAtFor_trWire {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32} {ct pq : Nat} {addr : HwBytes}
    {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide)
    (hid : id < dagSize := by decide)
    (hrk : TermAtFor real interp S g pts trk rk)
    (hct : TermAtFor real interp S g pts tct ct)
    (hpq : TermAtFor real interp S g pts tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    TermAtFor real interp S g pts
      (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id := by
  have ⟨⟨⟨hrk_lt, hct_lt⟩, hpq_lt⟩, hb_eq⟩ :
      ((rk < id ∧ ct < id) ∧ pq < id) ∧
      trWireBytes addr DY.TrWire.canonicalVariation
        { version := ver.toNat, ratchetKey := bOfFor real rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bOfFor real ct }
        (bOfFor real pq) = bOfFor real id := by
    cases real
    · have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simpa [dagOpBytesOk, bOfFor] using hok
    · have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simpa [dagOpRealBytesOk, bOfFor] using hok
  let tw := tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation
  have hg' : gamma' interp S g tw =
      node (trWireBytes (g.addr tw) DY.TrWire.canonicalVariation
          { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
            counter := cnt.toNat, previousCounter := prev.toNat,
            ciphertext := (gamma' interp S g tct).bytes }
          (gamma' interp S g tpq).bytes)
        tw
        (tTrW ver (gamma' interp S g trk).shape cnt prev
          (gamma' interp S g tct).shape (gamma' interp S g tpq).shape
          (trWireShapeVar (g.addr tw)))
        [gamma' interp S g trk, gamma' interp S g tct, gamma' interp S g tpq] :=
    DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)
      ({ version := ver, senderRatchetKey := trk, counter := cnt, previousCounter := prev,
         ciphertext := tct, pqRatchet := tpq,
         encodingVariation := DY.TrWire.canonicalVariation } : DY.TrWire.TrWireMsg.SubF DY.Bytes)
  have hsh : shapeOf id =
      tTrW ver (shapeOf rk) cnt prev (shapeOf ct) (shapeOf pq) (trWireShapeVar addr) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hrk_lt, hct_lt, hpq_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; dsimp only [node]; rw [haddr, hrk.2.1, hct.2.1, hpq.2.1, hb_eq]
  · rw [hg']; dsimp only [node]; rw [haddr, hrk.2.2.1, hct.2.2.1, hpq.2.2.1, hsh]
  · rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine Or.inr (Or.inr ⟨id, hid, ?_, ?_, fun hai => ?_⟩)
      · rw [haddr, hrk.2.2.1, hct.2.2.1, hpq.2.2.1, hsh]
      · rw [haddr, hrk.2.1, hct.2.1, hpq.2.1, hb_eq]
      · have hfalse : assumedInjective tw = false := ai_trWire_pack_eq _
        rw [hfalse] at hai; cases hai
    · rcases List.mem_append.mp hsub with hxr | rest
      · exact hrk.2.2.2 x hxr
      · rcases List.mem_append.mp rest with hxc | hxp
        · exact hct.2.2.2 x hxc
        · exact hpq.2.2.2 x hxp

theorem termAt_trWire {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32} {ct pq : Nat} {addr : HwBytes}
    {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide)
    (hid : id < dagSize := by decide)
    (hrk : TermAt S g pts trk rk) (hct : TermAt S g pts tct ct) (hpq : TermAt S g pts tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    TermAt S g pts (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id :=
  termAtFor_trWire (real := false) (interp := dhRatchetI0) hop hid hrk hct hpq haddr

theorem termAtFor_kemEncap {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk)
    (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemEnc tpk tent) id := by
  have ⟨hpk_lt, hent_lt, hlen32, hi_eval⟩ :
      pk < id ∧ ent < id ∧ (bOfFor real ent).length = 32 ∧
      ((interp kyberEncapsSymbol [bOfFor real pk, bOfFor real ent]).getD []).take 1568 =
        bOfFor real id := by
    cases real
    · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
      have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨hpk_lt, hent_lt⟩, hlen_beq⟩, hb_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, Nat.beq_eq.mp hlen_beq, ?_⟩
      unfold dhRatchetI0
      have h1 : kyberEncapsSymbol ≠ x25519PublicKeySymbol := by decide
      have h2 : kyberEncapsSymbol ≠ x25519AgreementSymbol := by decide
      have h3 : kyberEncapsSymbol ≠ DY.Libsignal.Refinement.x25519TorsionSymbol := by decide
      have h4 : kyberEncapsSymbol ≠ aesCbcEncryptSymbol := by decide
      have h5 : kyberEncapsSymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
      simp [h1, h2, h3, h4, h5, bOfFor, hb_eq]
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, by simp only [bOfFor, ↓reduceIte]; rw [hent_eq]; decide, ?_⟩
      simp only [bOfFor, ↓reduceIte]
      rw [hpk_eq, hent_eq, interp_kyberEncaps_row0_real hI, Option.getD_some,
          List.take_left' compKyberCt0_length, hv_eq]
  have hg' : gamma' interp S g (tKemEnc tpk tent) =
      if (gamma' interp S g tent).bytes.length = 32 then
        node (((interp kyberEncapsSymbol
            [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).take 1568)
          (tKemEnc tpk tent)
          (tKemEnc (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
          [gamma' interp S g tpk, gamma' interp S g tent]
      else opaqueNode [] [gamma' interp S g tpk, gamma' interp S g tent] :=
    DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)
      ({ pk := tpk, entropy := tent } : DY.PQKem.Encap.SubF DY.Bytes)
  have hsh : shapeOf id = tKemEnc (shapeOf pk) (shapeOf ent) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; simp [hent.2.1, hlen32, node, hpk.2.1, hi_eval]
  · rw [hg']; simp [hent.2.1, hlen32, node, hpk.2.2.1, hent.2.2.1, hsh]
  · rw [hg'] at hx; simp only [hent.2.1, hlen32, ↓reduceIte, node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · exact Or.inr (Or.inr ⟨id, hid, by rw [hpk.2.2.1, hent.2.2.1, hsh],
        by rw [hpk.2.1, hi_eval], fun _ => by rw [hop]; rfl⟩)
    · rcases List.mem_append.mp hsub with hxp | hxe
      · exact hpk.2.2.2 x hxp
      · exact hent.2.2.2 x hxe

theorem termAt_kemEncap {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAt S g pts tpk pk) (hent : TermAt S g pts tent ent) :
    TermAt S g pts (tKemEnc tpk tent) id :=
  termAtFor_kemEncap (real := false) (interp := dhRatchetI0) rfl hop hid hpk hent

theorem termAtFor_kemSS {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hI : InterpMode real interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk)
    (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemSS tpk tent) id := by
  have ⟨hpk_lt, hent_lt, hlen32, hi_eval⟩ :
      pk < id ∧ ent < id ∧ (bOfFor real ent).length = 32 ∧
      ((interp kyberEncapsSymbol [bOfFor real pk, bOfFor real ent]).getD []).drop 1568 =
        bOfFor real id := by
    cases real
    · simp only [InterpMode, Bool.false_eq_true, ↓reduceIte] at hI; subst hI
      have hok := dagOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨hpk_lt, hent_lt⟩, hlen_beq⟩, hb_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, Nat.beq_eq.mp hlen_beq, ?_⟩
      unfold dhRatchetI0
      have h1 : kyberEncapsSymbol ≠ x25519PublicKeySymbol := by decide
      have h2 : kyberEncapsSymbol ≠ x25519AgreementSymbol := by decide
      have h3 : kyberEncapsSymbol ≠ DY.Libsignal.Refinement.x25519TorsionSymbol := by decide
      have h4 : kyberEncapsSymbol ≠ aesCbcEncryptSymbol := by decide
      have h5 : kyberEncapsSymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
      simp [h1, h2, h3, h4, h5, bOfFor, hb_eq]
    · simp only [InterpMode, ↓reduceIte] at hI
      have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
      simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
      refine ⟨hpk_lt, hent_lt, by simp only [bOfFor, ↓reduceIte]; rw [hent_eq]; decide, ?_⟩
      simp only [bOfFor, ↓reduceIte]
      rw [hpk_eq, hent_eq, interp_kyberEncaps_row0_real hI, Option.getD_some,
          ← compKyberCt0_length, List.drop_left, hv_eq]
  have hg' : gamma' interp S g (tKemSS tpk tent) =
      if (gamma' interp S g tent).bytes.length = 32 then
        node (((interp kyberEncapsSymbol
            [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).drop 1568)
          (tKemSS tpk tent)
          (tKemSS (gamma' interp S g tpk).shape (gamma' interp S g tent).shape)
          [gamma' interp S g tpk, gamma' interp S g tent]
      else opaqueNode []
        [gamma' interp S g tpk, gamma' interp S g tent] :=
    DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)
      ({ pk := tpk, entropy := tent } : DY.PQKem.SharedSecret.SubF DY.Bytes)
  have hsh : shapeOf id = tKemSS (shapeOf pk) (shapeOf ent) := by
    unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]
  refine ⟨hid, ?_, ?_, fun x hx => ?_⟩
  · rw [hg']; simp [hent.2.1, hlen32, node, hpk.2.1, hi_eval]
  · rw [hg']; simp [hent.2.1, hlen32, node, hpk.2.2.1, hent.2.2.1, hsh]
  · rw [hg'] at hx; simp only [hent.2.1, hlen32, ↓reduceIte, node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · exact Or.inr (Or.inr ⟨id, hid, by rw [hpk.2.2.1, hent.2.2.1, hsh],
        by rw [hpk.2.1, hi_eval], fun _ => by rw [hop]; rfl⟩)
    · rcases List.mem_append.mp hsub with hxp | hxe
      · exact hpk.2.2.2 x hxp
      · exact hent.2.2.2 x hxe

theorem termAt_kemSS {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAt S g pts tpk pk) (hent : TermAt S g pts tent ent) :
    TermAt S g pts (tKemSS tpk tent) id :=
  termAtFor_kemSS (real := false) (interp := dhRatchetI0) rfl hop hid hpk hent

/-! ## Opaque-Node `TermAtFor` & `SafeMemoFor` Wrappers (Parametric in `∀ S`) -/

theorem termAtFor_of_opaque_pinned {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide)
    (hsh_lit : (gamma' interp S g t).shape = tLit (gamma interp S g t))
    (hgam : gamma interp S g t = bOfFor real id)
    (hmemo : SafeMemoFor real interp S g pts t) :
    TermAtFor real interp S g pts t id := by
  have hok : bs = bOfFor real id := by
    cases real
    · have h := dagOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpBytesOk, bOfFor] using h
    · have h := dagRealOpBytesOk_of_id hid; rw [hop] at h
      simpa [dagOpRealBytesOk, bOfFor] using h
  have hsh : shapeOf id = tLit bs := by
    unfold shapeOf; rw [dagShape]; simp [hop]
  refine ⟨hid, hgam, ?_, hmemo⟩
  rw [hsh_lit, hgam, ← hok, hsh]

theorem termAt_of_opaque_pinned {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide)
    (hsh_lit : (gamma' dhRatchetI0 S g t).shape = tLit (gamma dhRatchetI0 S g t))
    (hgam : gamma dhRatchetI0 S g t = bytesOf id)
    (hmemo : SafeMemo S g pts t) :
    TermAt S g pts t id :=
  termAtFor_of_opaque_pinned (real := false) (interp := dhRatchetI0) hop hid hsh_lit hgam hmemo

theorem opaqueFor_kemPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {sk : DY.Bytes} (hsk : SafeMemoFor real interp S g pts sk) :
    (gamma' interp S g (DY.PQKem.kemPk sk)).shape =
      tLit (gamma interp S g (DY.PQKem.kemPk sk)) ∧
    SafeMemoFor real interp S g pts (DY.PQKem.kemPk sk) := by
  have hg' : gamma' interp S g (DY.PQKem.kemPk sk) =
      opaqueNode (S.kemPk (gamma' interp S g sk).bytes) [gamma' interp S g sk] :=
    DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)
      ({ sk := sk } : DY.PQKem.Pk.SubF DY.Bytes)
  refine ⟨?_, fun x hx => ?_⟩
  · unfold gamma; rw [hg']; rfl
  · rw [hg'] at hx
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    exact hsk x hx

theorem opaque_kemPk {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {sk : DY.Bytes} (hsk : SafeMemo S g pts sk) :
    (gamma' dhRatchetI0 S g (DY.PQKem.kemPk sk)).shape =
      tLit (gamma dhRatchetI0 S g (DY.PQKem.kemPk sk)) ∧
    SafeMemo S g pts (DY.PQKem.kemPk sk) :=
  opaqueFor_kemPk (real := false) (interp := dhRatchetI0) hsk

theorem safeMemoFor_spqrInit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p : DY.Bytes}
    (ha : SafeMemoFor real interp S g pts a) (hp : SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Spqr.spqrInit a p) := by
  have hg' : gamma' interp S g (DY.Spqr.spqrInit a p) =
      opaqueNode (S.init (gamma' interp S g a).bytes (gamma' interp S g p).bytes)
        [gamma' interp S g a, gamma' interp S g p] :=
    DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)
      ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes)
  intro x hx
  rw [hg'] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with hxa | hxp
  · exact ha x hxa
  · exact hp x hxp

theorem safeMemo_spqrInit {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p : DY.Bytes} (ha : SafeMemo S g pts a) (hp : SafeMemo S g pts p) :
    SafeMemo S g pts (DY.Spqr.spqrInit a p) :=
  safeMemoFor_spqrInit (real := false) (interp := dhRatchetI0) ha hp

theorem safeMemoFor_spqrSendState {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes}
    (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    SafeMemoFor real interp S g pts (tSSendSt st c) := by
  have hg' : gamma' interp S g (tSSendSt st c) =
      opaqueNode (S.sendState (gamma' interp S g st).bytes (gamma' interp S g c).bytes)
        [gamma' interp S g st, gamma' interp S g c] :=
    DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)
      ({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes)
  intro x hx
  rw [hg'] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_append.mp hx with hxs | hxc
  · exact hst x hxs
  · exact hc x hxc

theorem safeMemo_spqrSendState {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemo S g pts st) (hc : SafeMemo S g pts c) :
    SafeMemo S g pts (tSSendSt st c) :=
  safeMemoFor_spqrSendState (real := false) (interp := dhRatchetI0) hst hc

theorem opaqueFor_spqrSendMsg {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes}
    (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    (gamma' interp S g (tSSendM st c)).shape =
      tLit (gamma interp S g (tSSendM st c)) ∧
    SafeMemoFor real interp S g pts (tSSendM st c) := by
  have hg' : gamma' interp S g (tSSendM st c) =
      opaqueNode (S.sendMsg (gamma' interp S g st).bytes (gamma' interp S g c).bytes)
        [gamma' interp S g st, gamma' interp S g c] :=
    DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)
      ({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes)
  refine ⟨?_, fun x hx => ?_⟩
  · unfold gamma; rw [hg']; rfl
  · rw [hg'] at hx
    simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_append.mp hx with hxs | hxc
    · exact hst x hxs
    · exact hc x hxc

theorem opaque_spqrSendMsg {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemo S g pts st) (hc : SafeMemo S g pts c) :
    (gamma' dhRatchetI0 S g (tSSendM st c)).shape =
      tLit (gamma dhRatchetI0 S g (tSSendM st c)) ∧
    SafeMemo S g pts (tSSendM st c) :=
  opaqueFor_spqrSendMsg (real := false) (interp := dhRatchetI0) hst hc

theorem opaqueFor_spqrChainKey {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p idx : DY.Bytes}
    (ha : SafeMemoFor real interp S g pts a)
    (hp : SafeMemoFor real interp S g pts p)
    (hidx : SafeMemoFor real interp S g pts idx) :
    (gamma' interp S g (DY.Spqr.spqrChainKey a p idx)).shape =
      tLit (gamma interp S g (DY.Spqr.spqrChainKey a p idx)) ∧
    SafeMemoFor real interp S g pts (DY.Spqr.spqrChainKey a p idx) ∧
    (gamma interp S g (DY.Spqr.spqrChainKey a p idx)).length = 32 := by
  have hg' : gamma' interp S g (DY.Spqr.spqrChainKey a p idx) =
      spqrKeyNode (S.chainKey (gamma' interp S g a).bytes (gamma' interp S g p).bytes
        (gamma' interp S g idx).bytes)
        [gamma' interp S g a, gamma' interp S g p, gamma' interp S g idx] :=
    DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)
      ({ authKey := a, params := p, idx := idx } : DY.Spqr.ChainKey.SubF DY.Bytes)
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · unfold gamma; rw [hg']; rfl
  · rw [hg'] at hx
    simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_append.mp hx with hxa | rest
    · exact ha x hxa
    · rcases List.mem_append.mp rest with hxp | hxi
      · exact hp x hxp
      · exact hidx x hxi
  · unfold gamma; rw [hg']
    simp [spqrKeyNode, opaqueNode, spqrKeyBytes]

theorem opaque_spqrChainKey {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p idx : DY.Bytes}
    (ha : SafeMemo S g pts a) (hp : SafeMemo S g pts p) (hidx : SafeMemo S g pts idx) :
    (gamma' dhRatchetI0 S g (DY.Spqr.spqrChainKey a p idx)).shape =
      tLit (gamma dhRatchetI0 S g (DY.Spqr.spqrChainKey a p idx)) ∧
    SafeMemo S g pts (DY.Spqr.spqrChainKey a p idx) ∧
    (gamma dhRatchetI0 S g (DY.Spqr.spqrChainKey a p idx)).length = 32 :=
  opaqueFor_spqrChainKey (real := false) (interp := dhRatchetI0) ha hp hidx

/-! ## Non-AI Literal, Concat, and `Comparse` `SafeMemoFor` Helpers -/

theorem gamma'_tLit_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (bs : HwBytes) :
    gamma' interp S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } := by
  unfold gamma'
  change (({ lit := ⟨(bs.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g) = _
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)
    ({ lit := ⟨(bs.map UInt8.ofBitVec).toArray⟩ } : DY.Literal.Literal.SubF DY.Bytes)]
  simp [concretizeLit, node, ofByteArray_litOf_eq, tLit, litOf]

theorem gamma'_tLit_eq {S : OpaqueSymbolSemantics} {g : Ghost} (bs : HwBytes) :
    gamma' dhRatchetI0 S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } :=
  gamma'_tLit_eq_for bs

theorem gamma_literalToBytes_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (ba : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes ba) = ofByteArray ba := by
  rw [literalToBytes_eq_tLit]; unfold gamma; rw [gamma'_tLit_eq_for]

theorem gamma_literalToBytes {S : OpaqueSymbolSemantics} {g : Ghost} (ba : ByteArray) :
    gamma dhRatchetI0 S g (DY.Literal.literalToBytes ba) = ofByteArray ba :=
  gamma_literalToBytes_for ba

theorem safeMemoFor_lit_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ba : ByteArray} (hno : notAnyAiNodeBytesFor real (ofByteArray ba) = true) :
    SafeMemoFor real interp S g pts (DY.Literal.literalToBytes ba) := by
  rw [literalToBytes_eq_tLit]
  intro x hx
  rw [gamma'_tLit_eq_for] at hx
  rcases List.mem_singleton.mp hx with rfl
  exact Or.inr (Or.inl ⟨ai_lit_pack_eq _, hno⟩)

theorem safeMemo_lit_nonAI {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ba : ByteArray} (hno : notAnyAiNodeBytes (ofByteArray ba) = true) :
    SafeMemo S g pts (DY.Literal.literalToBytes ba) :=
  safeMemoFor_lit_nonAI (real := false) (interp := dhRatchetI0) hno

theorem gamma_concat_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (tl tr : DY.Bytes) :
    gamma interp S g (tCat tl tr) =
      gamma interp S g tl ++ gamma interp S g tr := by
  unfold gamma
  rw [show gamma' interp S g (tCat tl tr) = _ from
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)]
  rfl

theorem gamma_concat {S : OpaqueSymbolSemantics} {g : Ghost} (tl tr : DY.Bytes) :
    gamma dhRatchetI0 S g (tCat tl tr) =
      gamma dhRatchetI0 S g tl ++ gamma dhRatchetI0 S g tr :=
  gamma_concat_for tl tr

theorem safeMemoFor_concat_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tl tr : DY.Bytes}
    (hl : SafeMemoFor real interp S g pts tl)
    (hr : SafeMemoFor real interp S g pts tr)
    (hno : notAnyAiNodeBytesFor real (gamma interp S g tl ++ gamma interp S g tr) = true) :
    SafeMemoFor real interp S g pts (tCat tl tr) := by
  have hg' : gamma' interp S g (tCat tl tr) =
      node ((gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes)
        (tCat tl tr)
        (tCat (gamma' interp S g tl).shape (gamma' interp S g tr).shape)
        [gamma' interp S g tl, gamma' interp S g tr] :=
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  intro x hx
  rw [hg'] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · exact Or.inr (Or.inl ⟨ai_concat_eq tl tr, hno⟩)
  · rcases List.mem_append.mp hsub with hxl | hxr
    · exact hl x hxl
    · exact hr x hxr

theorem safeMemo_concat_nonAI {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {tl tr : DY.Bytes}
    (hl : SafeMemo S g pts tl) (hr : SafeMemo S g pts tr)
    (hno : notAnyAiNodeBytes (gamma dhRatchetI0 S g tl ++ gamma dhRatchetI0 S g tr) = true) :
    SafeMemo S g pts (tCat tl tr) :=
  safeMemoFor_concat_nonAI (real := false) (interp := dhRatchetI0) hl hr hno

theorem safeMemoFor_bytesLike_empty {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    SafeMemoFor real interp S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) ∧
    gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
  change SafeMemoFor real interp S g pts (DY.Literal.literalToBytes .empty) ∧
    gamma interp S g (DY.Literal.literalToBytes .empty) = []
  have hempty : ofByteArray .empty = [] := rfl
  refine ⟨safeMemoFor_lit_nonAI ?_, by rw [gamma_literalToBytes_for, hempty]⟩
  rw [hempty]
  exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)

theorem safeMemo_bytesLike_empty {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    SafeMemo S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) ∧
    gamma dhRatchetI0 S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] :=
  safeMemoFor_bytesLike_empty (real := false) (interp := dhRatchetI0)

theorem safeMemoFor_mem_bool {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    SafeMemoFor real interp S g pts p ∧
    gamma interp S g p = (if b then [1#8] else [0#8]) ∧
    0 < (gamma interp S g p).length := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
  rw [hser] at hp
  rcases List.mem_singleton.mp hp with rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hba ⊢
    subst hba
    have hob : ofByteArray ⟨#[0]⟩ = [0#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      by rw [gamma_literalToBytes_for, hob],
      by rw [gamma_literalToBytes_for, hob]; decide⟩
  · simp only [↓reduceIte] at hba ⊢
    subst hba
    have hob : ofByteArray ⟨#[1]⟩ = [1#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      by rw [gamma_literalToBytes_for, hob],
      by rw [gamma_literalToBytes_for, hob]; decide⟩

theorem safeMemo_mem_bool {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    SafeMemo S g pts p ∧
    gamma dhRatchetI0 S g p = (if b then [1#8] else [0#8]) ∧
    0 < (gamma dhRatchetI0 S g p).length :=
  safeMemoFor_mem_bool (real := false) (interp := dhRatchetI0) b hp

theorem safeMemoFor_mem_slowNat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length
  | 0, _, hp => by
    rw [slowNat_serialize_zero] at hp
    have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g)
      (pts := pts) false hp
    exact ⟨h.1, h.2.2⟩
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp) (S := S) (g := g)
        (pts := pts) true h1
      exact ⟨h.1, h.2.2⟩
    · exact safeMemoFor_mem_slowNat n h2

theorem safeMemo_mem_slowNat {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (n : Nat) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n) :
    SafeMemo S g pts p ∧ 0 < (gamma dhRatchetI0 S g p).length :=
  safeMemoFor_mem_slowNat (real := false) (interp := dhRatchetI0) n hp

theorem safeMemoFor_mem_slowString {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {str : String}
    (hno : notAnyAiNodeBytesFor real (ofByteArray str.toUTF8) = true)
    (hne : 0 < (ofByteArray str.toUTF8).length)
    {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length := by
  rw [slowString_serialize_eq] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact safeMemoFor_mem_slowNat _ h1
  · rcases List.mem_singleton.mp h2 with rfl
    exact ⟨safeMemoFor_lit_nonAI hno, by rw [gamma_literalToBytes_for]; exact hne⟩

theorem safeMemo_mem_slowString {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {str : String}
    (hno : notAnyAiNodeBytes (ofByteArray str.toUTF8) = true)
    (hne : 0 < (ofByteArray str.toUTF8).length)
    {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    SafeMemo S g pts p ∧ 0 < (gamma dhRatchetI0 S g p).length :=
  safeMemoFor_mem_slowString (real := false) (interp := dhRatchetI0) hno hne hp

def IsU32SmallBytes (u : HwBytes) : Prop :=
  u = [0#8, 0#8, 0#8, 0#8] ∨ u = [0#8, 0#8, 0#8, 1#8] ∨ u = [1#8, 0#8, 0#8, 0#8] ∨
  u = [0#8, 0#8, 0#8, 2#8] ∨ u = [2#8, 0#8, 0#8, 0#8]

theorem safeMemoFor_mem_uint32_small {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    SafeMemoFor real interp S g pts p ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g p = u := by
  obtain ⟨ba, _, hba, hser⟩ := uint32_serialize_singleton_head x hx
  rw [hser] at hp
  rcases List.mem_singleton.mp hp with rfl
  rcases hba with rfl | rfl | rfl | rfl | rfl
  · have hob : ofByteArray ⟨#[0, 0, 0, 0]⟩ = [0#8, 0#8, 0#8, 0#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      [0#8, 0#8, 0#8, 0#8], Or.inl rfl, by rw [gamma_literalToBytes_for, hob]⟩
  · have hob : ofByteArray ⟨#[0, 0, 0, 1]⟩ = [0#8, 0#8, 0#8, 1#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      [0#8, 0#8, 0#8, 1#8], Or.inr (Or.inl rfl), by rw [gamma_literalToBytes_for, hob]⟩
  · have hob : ofByteArray ⟨#[1, 0, 0, 0]⟩ = [1#8, 0#8, 0#8, 0#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      [1#8, 0#8, 0#8, 0#8], Or.inr (Or.inr (Or.inl rfl)), by rw [gamma_literalToBytes_for, hob]⟩
  · have hob : ofByteArray ⟨#[0, 0, 0, 2]⟩ = [0#8, 0#8, 0#8, 2#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      [0#8, 0#8, 0#8, 2#8], Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      by rw [gamma_literalToBytes_for, hob]⟩
  · have hob : ofByteArray ⟨#[2, 0, 0, 0]⟩ = [2#8, 0#8, 0#8, 0#8] := rfl
    exact ⟨safeMemoFor_lit_nonAI (by
        rw [hob]; exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
      [2#8, 0#8, 0#8, 0#8], Or.inr (Or.inr (Or.inr (Or.inr rfl))),
      by rw [gamma_literalToBytes_for, hob]⟩

theorem safeMemo_mem_uint32_small {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    SafeMemo S g pts p ∧ ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma dhRatchetI0 S g p = u :=
  safeMemoFor_mem_uint32_small (real := false) (interp := dhRatchetI0) hx hp

theorem safeMemoFor_recvTailTerm_0_1 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (rk ck : DY.Bytes) :
    let c : DY.Libsignal.TripleRatchet.RecvChain :=
      { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    SafeMemoFor real interp S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧
      gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] := by
  dsimp only [recvTailTerm]
  obtain ⟨ba0, _, _, hu0⟩ := uint32_serialize_singleton_head 0 (Or.inl rfl)
  obtain ⟨bat, _, _, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨baf, _, _, hbf⟩ := bool_serialize_singleton_head false
  have hsn1 : (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 1 =
      [DY.Literal.literalToBytes bat, DY.Literal.literalToBytes baf] := by
    rw [slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]; rfl
  rw [hu0, hsn1]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  have hp0 := safeMemoFor_mem_uint32_small (real := real) (interp := interp)
    (S := S) (g := g) (pts := pts) (x := 0) (Or.inl rfl)
    (by rw [hu0]; exact List.mem_singleton.mpr rfl)
  obtain ⟨hs0, u, hu, hg0⟩ := hp0
  have hpt := safeMemoFor_mem_bool (real := real) (interp := interp)
    (S := S) (g := g) (pts := pts) true
    (by rw [hbt]; exact List.mem_singleton.mpr rfl)
  have hpf := safeMemoFor_mem_bool (real := real) (interp := interp)
    (S := S) (g := g) (pts := pts) false
    (by rw [hbf]; exact List.mem_singleton.mpr rfl)
  have hemp := safeMemoFor_bytesLike_empty (real := real) (interp := interp)
    (S := S) (g := g) (pts := pts)
  let t1 := tCat (DY.Literal.literalToBytes baf) _root_.Comparse.BytesLike.empty
  have hg1 : gamma interp S g t1 = [0#8] := by
    dsimp only [t1]; rw [gamma_concat_for, hpf.2.1, hemp.2]; rfl
  have hs1 : SafeMemoFor real interp S g pts t1 := by
    apply safeMemoFor_concat_nonAI hpf.1 hemp.1
    rw [hpf.2.1, hemp.2]
    exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)
  let t2 := tCat (DY.Literal.literalToBytes bat) t1
  have hg2 : gamma interp S g t2 = [1#8, 0#8] := by
    dsimp only [t2]; rw [gamma_concat_for, hpt.2.1, hg1]; rfl
  have hs2 : SafeMemoFor real interp S g pts t2 := by
    apply safeMemoFor_concat_nonAI hpt.1 hs1
    rw [hpt.2.1, hg1]
    exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)
  let t3 := tCat (DY.Literal.literalToBytes ba0) t2
  have hg3 : gamma interp S g t3 = u ++ [1#8, 0#8] := by
    dsimp only [t3]; rw [gamma_concat_for, hg0, hg2]
  have hs3 : SafeMemoFor real interp S g pts t3 := by
    apply safeMemoFor_concat_nonAI hs0 hs2
    rw [hg0, hg2]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)
  exact ⟨hs3, u, hu, hg3⟩

theorem safeMemo_recvTailTerm_0_1 {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (rk ck : DY.Bytes) :
    let c : DY.Libsignal.TripleRatchet.RecvChain :=
      { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    SafeMemo S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧
      gamma dhRatchetI0 S g (recvTailTerm c) = u ++ [1#8, 0#8] :=
  safeMemoFor_recvTailTerm_0_1 (real := false) (interp := dhRatchetI0) rk ck

theorem safeMemoFor_concatPrefixes_strict {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length)
    (hs : SafeMemoFor real interp S g pts s)
    (hstrict : noStrictAiSuffixFor real (gamma interp S g s) = true) :
    SafeMemoFor real interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
    gamma interp S g s <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s) := by
  induction ps with
  | nil =>
    rw [concatPrefixes_nil]
    exact ⟨hs, List.suffix_rfl⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨hrest, hsuf⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    obtain ⟨hp_safe, hp_pos⟩ := hps p List.mem_cons_self
    have hsuf' : gamma interp S g s <:+
        gamma interp S g p ++ gamma interp S g (_root_.Comparse.concatPrefixes ps s) :=
      hsuf.trans (List.suffix_append _ _)
    have hle : (gamma interp S g s).length ≤
        (gamma interp S g (_root_.Comparse.concatPrefixes ps s)).length := hsuf.length_le
    have hlt : (gamma interp S g s).length <
        (gamma interp S g p ++
          gamma interp S g (_root_.Comparse.concatPrefixes ps s)).length := by
      rw [List.length_append]; omega
    refine ⟨safeMemoFor_concat_nonAI hp_safe hrest
      (notAnyAiNodeBytesFor_of_noStrictAiSuffixFor hstrict hlt hsuf'), ?_⟩
    change gamma interp S g s <:+
      gamma interp S g (tCat p (_root_.Comparse.concatPrefixes ps s))
    rw [gamma_concat_for]
    exact hsuf'

theorem safeMemo_concatPrefixes_strict {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, SafeMemo S g pts p ∧ 0 < (gamma dhRatchetI0 S g p).length)
    (hs : SafeMemo S g pts s)
    (hstrict : noStrictAiSuffix (gamma dhRatchetI0 S g s) = true) :
    SafeMemo S g pts (_root_.Comparse.concatPrefixes ps s) ∧
    gamma dhRatchetI0 S g s <:+ gamma dhRatchetI0 S g (_root_.Comparse.concatPrefixes ps s) :=
  safeMemoFor_concatPrefixes_strict (real := false) (interp := dhRatchetI0) ps hps hs hstrict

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
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp)
        (S := S) (g := g) (pts := pts) ls.state.kind.toBits.1 hb1
      exact ⟨h.1, h.2.2⟩
    · have h := safeMemoFor_mem_bool (real := real) (interp := interp)
        (S := S) (g := g) (pts := pts) ls.state.kind.toBits.2 hb2
      exact ⟨h.1, h.2.2⟩

theorem safeMemo_serialize_local_pqxdh {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
    (hpart : notAnyAiNodeBytes (ofByteArray ls.participant.toUTF8) = true)
    (hpne : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hsk : SafeMemo S g pts ls.state.sk)
    (hstrict : noStrictAiSuffix (gamma dhRatchetI0 S g ls.state.sk) = true) :
    SafeMemo S g pts (DY.Comparse.serialize ls) :=
  safeMemoFor_serialize_local_pqxdh (real := false) (interp := dhRatchetI0) ls hpart hpne hsk hstrict

theorem safeMemoFor_trState_of_noAiSuffix {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : noAiSuffixFor real (gamma interp S g (stateAnchorPair ls).1 ++
                                gamma interp S g (stateAnchorPair ls).2) = true)
    (hroots : ∀ p ∈ trStateProxyRoots ls, SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Comparse.serialize ls) := by
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨p, hp, hxp⟩ | ⟨hinj, hsfx⟩
  · exact hroots p hp x hxp
  · exact Or.inr (Or.inl ⟨hinj, notAnyAiNodeBytesFor_of_noAiSuffixFor hanc hsfx⟩)

theorem safeMemo_trState_of_noAiSuffix {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : noAiSuffix (gamma dhRatchetI0 S g (stateAnchorPair ls).1 ++
                        gamma dhRatchetI0 S g (stateAnchorPair ls).2) = true)
    (hroots : ∀ p ∈ trStateProxyRoots ls, SafeMemo S g pts p) :
    SafeMemo S g pts (DY.Comparse.serialize ls) :=
  safeMemoFor_trState_of_noAiSuffix (real := false) (interp := dhRatchetI0) hanc hroots

end Unsealed

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
