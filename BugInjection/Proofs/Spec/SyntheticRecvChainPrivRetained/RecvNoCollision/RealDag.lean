/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert0
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert1
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert2
import BugInjection.Proofs.Spec.Common443.CompC2KdfInjRest
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive Certified 198-Node DAG & `SafeMemo2Real` (`RecvNoCollision/RealDag.lean`)

Assembles the sharded leaf certificates (`RealDagCert0..2`) for the 198-node DAG (`DagData.dagOp`)
under real SHA-256/HMAC, real X25519 (`Fin 7`), real AES-256-CBC, and real Kyber-1024, and provides
`TermAtReal`, `SafeMemoReal`, and `SafeMemo2Real` combinators for any `ExternInterpretation`
satisfying `RealPrimsMatch interp`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol canonicalVariation x25519PublicKeySymbol x25519AgreementSymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys computeMac)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost ConcretizedTerm VisEntry TrialCtx MemoCollisionOn
   node opaqueNode concretizeRandom concretizeDhPk concretizeDh concretizeSym
   concretizeKemEncap concretizeKemSS concretizeTrWire concretizeAll
   gRandom gDhPk gDh gSym0 gKemEncap gKemSS gTrWire0
   gamma' gamma randTerm litOf clamp trWireBytes assumedInjective
   prefixTerms plaintextTerms trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberE1 compKyberCt1 compKyberCt1_length compKyberSs1)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast gamma'_literalToBytes gamma'_concat
   gamma'_kdfExtract_real gamma'_trunc8 gamma_concat)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK bytes_rec_gAll memoOK_kemPk memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrChainKey
   memoOK_spqrSendState memoOK_spqrSendKey_pack memoOK_spqrSendMsg memoOK_spqrRecvState_pack)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_random ms_pack_dhPk ms_pack_dh ms_pack_sym ms_pack_trWire)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (assumedInjective_lit memoOK_symEnc_elim)
open Symbolic.BugInjection.Proofs.Common443.CompC2KdfInjRest
  (assumedInjective_concat assumedInjective_trWire)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (trStateProxyRoots stateAnchorPair recvTailTerm serialize_localTR_memo)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq bool_serialize_singleton slowString_serialize_eq
   slowNat_serialize_succ slowNat_serialize_zero uint32_serialize_singleton
   concatPrefixes_cons concatPrefixes_nil concatPrefixes_append_eq
   alice_utf8_sizes bob_utf8_sizes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprSecretIdx rcprPointIdx rcprPubOfIdx rcprDhByIdx
   rcprLookupPub rcprAesPerm rcprAesPermFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws
  (rcprPointIdx_rcprLookupPub rcprDhByIdx_comm rcprAesPermFast_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (ev0_coins_facts rcprKyberPk_eq ev0KyberEnt_eq_e1 interp_kyberEncaps_rcpr real_pub_of_secretIdx real_dh_of_idx)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
  (DagOp evalDagShapeAux dagShape dagShape_unfold SafeEntry packBytesKey bucketNoCollision_sound)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp dagBytes wmkInfo1Id wmkInfo2Id wmkInfo3Id)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (r0 bool_ser_false bool_ser_true isKdfOp isConcatOp isTrunc8Op isLitOp isRandOp
   isDhPkOp isKemEncapOp isKemSSOp checkDhRand lit_of_isLitOp)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes realDagBytes_eq_lt142 dagOpBytesOkReal dagNodeOkReal hmacSha256Fast_eq_realDagTabled)

export Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes realDagBytes_eq_lt142 dagOpBytesOkReal dagNodeOkReal)

theorem realDag_nodes_ok : ∀ i < dagSize, dagNodeOkReal dagOp realDagBytes i = true := by
  intro i hi
  by_cases h100 : i < 100
  · exact List.all_eq_true.mp RealDagCert0.realDag_nodes_ok_lo i (List.mem_range.mpr h100)
  · have hlt : i - 100 < dagSize - 100 := by omega
    have hhi := List.all_eq_true.mp RealDagCert1.realDag_nodes_ok_hi (i - 100) (List.mem_range.mpr hlt)
    rwa [show 100 + (i - 100) = i by omega] at hhi

theorem realDag_no_collision :
    ∀ i < dagSize, ∀ j < dagSize,
      ((dagOp i).isAI = true ∨ (dagOp j).isAI = true) →
      realDagBytes i = realDagBytes j → i = j := by
  intro i hi j hj hai hbs
  obtain ⟨heq, hnc⟩ := RealDagCert2.allRealDagEntries_ok
  have hmem_i : (i, (dagOp i).isAI, packBytesKey (realDagBytes i)) ∈ RealDagCert2.allRealDagEntries := by
    rw [heq]; exact List.mem_map_of_mem (List.mem_range.mpr hi)
  have hmem_j : (j, (dagOp j).isAI, packBytesKey (realDagBytes i)) ∈ RealDagCert2.allRealDagEntries := by
    rw [hbs, heq]; exact List.mem_map_of_mem (List.mem_range.mpr hj)
  exact bucketNoCollision_sound hnc hmem_i hmem_j hai

theorem realDag_no_ai_0100_sfx {id : Nat} (hid : id < dagSize) (hai : (dagOp id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ realDagBytes id) := by
  have hn := realDag_nodes_ok id hid
  unfold dagNodeOkReal at hn
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
    hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hn
  have hno := hn.2.2
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ (realDagBytes id).length := by
    rw [← heq, List.length_append]; simp
  have hd : (realDagBytes id).drop ((realDagBytes id).length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq]
    have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
      rw [List.length_append]; simp
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
      List.nil_append, Nat.sub_self, List.drop_zero]
  simp [h2, hd] at hno

/-! ## 2. `SafeMemoReal` & `TermAtReal` Combinators -/

def SafeMemoReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry dagSize dagOp realDagBytes pts) b

def TermAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) (id : Nat) : Prop :=
  id < dagSize ∧
  (gamma' interp S g b).bytes = realDagBytes id ∧
  (gamma' interp S g b).shape = dagShape dagOp dagSize id ∧
  SafeMemoReal interp S g pts b

theorem TermAtReal.safeMemo {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtReal interp S g pts b id) : SafeMemoReal interp S g pts b :=
  h.2.2.2

theorem TermAtReal.gamma_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtReal interp S g pts b id) : gamma interp S g b = realDagBytes id :=
  h.2.1

private theorem topo_real : ∀ i < dagSize, (dagOp i).childrenLt i = true := by
  intro i hi
  have h := realDag_nodes_ok i hi
  unfold dagNodeOkReal at h
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
    Bool.and_eq_true] at h
  exact h.1.1.1

theorem bytesOkReal_of_lt {id : Nat} (hid : id < dagSize) :
    dagOpBytesOkReal realDagBytes (dagOp id) (realDagBytes id) = true := by
  have h := realDag_nodes_ok id hid
  unfold dagNodeOkReal at h
  simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
    Bool.and_eq_true] at h
  exact h.1.2

theorem safeMemoReal_plaintext {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ts : Nat}
    (hmem : randTerm ts 32 ∈ pts) (hlen : (g.σ ts 32).length < 8) :
    SafeMemoReal interp S g pts (randTerm ts 32) := by
  intro x hx
  have hg := ms_pack_random interp S g ⟨ts, 32⟩
  change gamma' interp S g (randTerm ts 32) = _ at hg
  rw [hg] at hx
  dsimp only [gRandom, concretizeRandom, node] at hx
  simp only [Nat.reduceEqDiff, ↓reduceIte, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inl ⟨hmem, hlen⟩

theorem safeMemoReal_randTerm_zero {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (ts : Nat) :
    SafeMemoReal interp S g pts (randTerm ts 0) := by
  intro x hx
  have hg := ms_pack_random interp S g ⟨ts, 0⟩
  change gamma' interp S g (randTerm ts 0) = _ at hg
  rw [hg] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  simp at hx

theorem safeMemoReal_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ba : ByteArray}
    (hlen : ba.size < 8) :
    SafeMemoReal interp S g pts (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes] at hx
  simp only [node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  refine Or.inr (Or.inl ⟨assumedInjective_lit ba, Or.inl ?_⟩)
  dsimp only [DY.Libsignal.Composed.Refinement.ofByteArray]
  rw [List.length_map, Array.length_toList]
  exact hlen

theorem safeMemoReal_symDec {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m)
    (hct : SafeMemoReal interp S g pts ct) :
    SafeMemoReal interp S g pts m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' msg hx =>
    split_ifs at hdec
    cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv
    rw [← hpv] at hct
    exact memoOK_symEnc_elim (e := ⟨key', iv', m⟩) hct

private theorem termAtReal_of_node {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat} {cs : List ConcretizedTerm}
    (hid : id < dagSize)
    (hg : gamma' interp S g b = node (realDagBytes id) b (dagShape dagOp dagSize id) cs)
    (hai : assumedInjective b = true → (dagOp id).isAI = true)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, SafeEntry dagSize dagOp realDagBytes pts x) :
    TermAtReal interp S g pts b id := by
  refine ⟨hid, by rw [hg]; rfl, by rw [hg]; rfl, ?_⟩
  intro x hx
  rw [hg] at hx
  simp only [node, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨c, hc, hxc⟩
  · exact Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)
  · exact hcs c hc x hxc

theorem termAtReal_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ba : ByteArray} {id : Nat}
    (hid : id < dagSize)
    (hop : dagOp id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray ba)) :
    TermAtReal interp S g pts (DY.Literal.literalToBytes ba) id := by
  set v := DY.Libsignal.Composed.Refinement.ofByteArray ba
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id = litOf v := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
  have hba : DY.Literal.literalToBytes ba = litOf v := by
    unfold litOf DY.Literal.literalToBytes
    congr 1; apply ByteArray.ext
    change ba.data = (v.map UInt8.ofBitVec).toArray
    rw [← Array.toList_inj, List.toList_toArray]
    change ba.data.toList = (ba.data.toList.map UInt8.toBitVec).map UInt8.ofBitVec
    induction ba.data.toList with
    | nil => rfl
    | cons u us ih => exact congrArg (u :: ·) ih
  apply termAtReal_of_node hid (cs := [])
  · rw [gamma'_literalToBytes]; change node v _ _ [] = _
    rw [← hbok, hsh, ← hba]
  · intro h; rw [assumedInjective_lit ba] at h; cases h
  · intro _ hc; cases hc

theorem termAtReal_litOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {v : HwBytes} {id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .lit v) :
    TermAtReal interp S g pts (litOf v) id := by
  have hv_aux : ∀ l : HwBytes, (l.map UInt8.ofBitVec).map UInt8.toBitVec = l := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  let ba := ByteArray.mk (v.map UInt8.ofBitVec).toArray
  have hv : DY.Libsignal.Composed.Refinement.ofByteArray ba = v := hv_aux v
  exact termAtReal_lit hid (hop.trans (congrArg DagOp.lit hv.symm))

theorem randTerm_eq_realDagShape {ts sz id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .rand ts sz) :
    randTerm ts sz = dagShape dagOp dagSize id := by
  rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]

theorem termAtReal_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ts sz id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .rand ts sz)
    (hσ : g.σ ts sz = realDagBytes id) :
    TermAtReal interp S g pts (randTerm ts sz) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, decide_eq_true_eq] at hbok
  have hsh : dagShape dagOp dagSize id = randTerm ts sz := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
  have hg := ms_pack_random interp S g ⟨ts, sz⟩
  change gamma' interp S g (randTerm ts sz) = _ at hg
  apply termAtReal_of_node hid (cs := [])
  · rw [hg]; dsimp only [gRandom, concretizeRandom]
    simp only [hbok, ↓reduceIte, hσ, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro _ hc; cases hc

theorem termAtReal_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {a b : Bytes} {l r id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .concat l r)
    (ha : TermAtReal interp S g pts a l)
    (hb : TermAtReal interp S g pts b r) :
    TermAtReal interp S g pts (DY.Concat.concat a b) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id =
      DY.Concat.concat (dagShape dagOp dagSize l) (dagShape dagOp dagSize r) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_concat]; dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro h; rw [assumedInjective_concat] at h; cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtReal_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {sk : Bytes} {s id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dhPk s)
    (hs : TermAtReal interp S g pts sk s) :
    TermAtReal interp S g pts (dhPk sk) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbok
  obtain ⟨⟨idx, hidx⟩, hv⟩ := hbok
  have hpub := real_pub_of_secretIdx hReal hidx
  have hlkp : rcprLookupPub (clamp (realDagBytes s)) = rcprPubOfIdx idx := by
    unfold rcprLookupPub; rw [hidx]; rfl
  have hsh : dagShape dagOp dagSize id = dhPk (dagShape dagOp dagSize s) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  have hg := ms_pack_dhPk interp S g ⟨sk⟩
  change gamma' interp S g (dhPk sk) = _ at hg
  apply termAtReal_of_node hid (cs := [gamma' interp S g sk])
  · rw [hg]; unfold gDhPk concretizeDhPk; dsimp only
    rw [hs.2.1, hpub, ← hlkp, ← hv, hs.2.2.1, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact hs.2.2.2 x hxc

theorem termAtReal_dh {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dh pk1_id s2_id)
    (hop_pk1 : dagOp pk1_id = .dhPk s1_id)
    (hop_pk2 : dagOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape dagOp dagSize s1_id)
    (hsh2 : sk2 = dagShape dagOp dagSize s2_id)
    (hs1 : TermAtReal interp S g pts sk1 s1_id)
    (hp1 : TermAtReal interp S g pts (dhPk sk1) pk1_id)
    (hs2 : TermAtReal interp S g pts sk2 s2_id)
    (hp2 : TermAtReal interp S g pts (dhPk sk2) pk2_id) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have hbpk1 := bytesOkReal_of_lt hp1.1
  rw [hop_pk1] at hbpk1
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbpk1
  obtain ⟨⟨i1, hi1⟩, hv_pk1⟩ := hbpk1
  have hbpk2 := bytesOkReal_of_lt hp2.1
  rw [hop_pk2] at hbpk2
  simp only [dagOpBytesOkReal, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hbpk2
  obtain ⟨⟨i2, hi2⟩, hv_pk2⟩ := hbpk2
  have hpk1_idx : realDagBytes pk1_id = rcprPubOfIdx i1 := by
    rw [hv_pk1]; unfold rcprLookupPub; rw [hi1]; rfl
  have hpk2_idx : realDagBytes pk2_id = rcprPubOfIdx i2 := by
    rw [hv_pk2]; unfold rcprLookupPub; rw [hi2]; rfl
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok
  dsimp only [dagOpBytesOkReal] at hbok
  rw [hv_pk1, rcprPointIdx_rcprLookupPub, hi2, hi1] at hbok
  obtain ⟨hhit, hbok_eq⟩ := Bool.and_eq_true_iff.mp hbok
  have hhit21 : Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.rcprDhHitPair i2 i1 = true :=
    hhit
  have hhit12 : Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.rcprDhHitPair i1 i2 = true :=
    (RealDagBase.rcprDhPairOk_symm i2 i1).symm.trans hhit
  have hlkp_id : realDagBytes id = rcprDhByIdx i2 i1 := beq_iff_eq.mp hbok_eq
  have hsh_pk1 : dagShape dagOp dagSize pk1_id = dhPk (dagShape dagOp dagSize s1_id) := by
    rw [dagShape_unfold topo_real hp1.1]; simp only [evalDagShapeAux, hop_pk1]; rfl
  have hsh_pk2 : dagShape dagOp dagSize pk2_id = dhPk (dagShape dagOp dagSize s2_id) := by
    rw [dagShape_unfold topo_real hp2.1]; simp only [evalDagShapeAux, hop_pk2]; rfl
  have hsh_id : dagShape dagOp dagSize id =
      DY.DiffieHellman.dh (dhPk (dagShape dagOp dagSize s1_id))
        (dagShape dagOp dagSize s2_id) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
    change DY.DiffieHellman.dh (dagShape dagOp dagSize pk1_id) (dagShape dagOp dagSize s2_id) = _
    rw [hsh_pk1]
  by_cases hge : dagShape dagOp dagSize s2_id ≤ dagShape dagOp dagSize s1_id
  · have heq : DY.DiffieHellman.dh (dhPk (dagShape dagOp dagSize s1_id))
        (dagShape dagOp dagSize s2_id) =
        ({ pk := dhPk (dagShape dagOp dagSize s1_id),
           sk := dagShape dagOp dagSize s2_id } : DY.DiffieHellman.Dh.SubF Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    have hg := ms_pack_dh interp S g
      ⟨dhPk (dagShape dagOp dagSize s1_id), dagShape dagOp dagSize s2_id⟩
    apply termAtReal_of_node hid
      (cs := [gamma' interp S g (dhPk (dagShape dagOp dagSize s1_id)),
              gamma' interp S g (dagShape dagOp dagSize s2_id)])
    · rw [hg]; unfold gDh concretizeDh; dsimp only
      rw [hp1.2.1, hs2.2.1, real_dh_of_idx hReal hi2 hpk1_idx hhit21, ← hlkp_id,
          hp1.2.2.1, hs2.2.2.1, hsh_pk1, hsh]
    · intro _; rw [hop]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp1.2.2.2 x hxc
      · exact hs2.2.2.2 x hxc
  · have heq : DY.DiffieHellman.dh (dhPk (dagShape dagOp dagSize s1_id))
        (dagShape dagOp dagSize s2_id) =
        ({ pk := dhPk (dagShape dagOp dagSize s2_id),
           sk := dagShape dagOp dagSize s1_id } : DY.DiffieHellman.Dh.SubF Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    have hg := ms_pack_dh interp S g
      ⟨dhPk (dagShape dagOp dagSize s2_id), dagShape dagOp dagSize s1_id⟩
    apply termAtReal_of_node hid
      (cs := [gamma' interp S g (dhPk (dagShape dagOp dagSize s2_id)),
              gamma' interp S g (dagShape dagOp dagSize s1_id)])
    · rw [hg]; unfold gDh concretizeDh; dsimp only
      rw [hp2.2.1, hs1.2.1, real_dh_of_idx hReal hi1 hpk2_idx hhit12, rcprDhByIdx_comm,
          ← hlkp_id, hp2.2.2.1, hs1.2.2.1, hsh_pk2, hsh]
    · intro _; rw [hop]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp2.2.2.2 x hxc
      · exact hs1.2.2.2 x hxc

theorem termAtReal_dh_symm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .dh pk1_id s2_id)
    (hop_pk1 : dagOp pk1_id = .dhPk s1_id)
    (hop_pk2 : dagOp pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape dagOp dagSize s1_id)
    (hsh2 : sk2 = dagShape dagOp dagSize s2_id)
    (hs1 : TermAtReal interp S g pts sk1 s1_id)
    (hp1 : TermAtReal interp S g pts (dhPk sk1) pk1_id)
    (hs2 : TermAtReal interp S g pts sk2 s2_id)
    (hp2 : TermAtReal interp S g pts (dhPk sk2) pk2_id) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk sk2) sk1) id := by
  rw [DY.DiffieHellman.dh_commutes]
  exact termAtReal_dh hReal hid hop hop_pk1 hop_pk2 hsh1 hsh2 hs1 hp1 hs2 hp2

theorem termAtReal_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {a b : Bytes} {a_id b_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .kdf a_id b_id)
    (ha : TermAtReal interp S g pts a a_id)
    (hb : TermAtReal interp S g pts b b_id) :
    TermAtReal interp S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok
  simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id =
      DY.KdfExtract.kdfExtract (dagShape dagOp dagSize a_id) (dagShape dagOp dagSize b_id) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_kdfExtract_real S g hReal a b]; dsimp only
    rw [ha.2.1, hb.2.1, hmacSha256Fast_eq_realDagTabled, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtReal_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {a : Bytes} {a_id id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .trunc8 a_id)
    (ha : TermAtReal interp S g pts a a_id) :
    TermAtReal interp S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id = DY.Trunc.trunc8 (dagShape dagOp dagSize a_id) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a])
  · rw [gamma'_trunc8]; dsimp only
    rw [ha.2.1, ← hbok, ha.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact ha.2.2.2 x hxc

private theorem interp_aesEnc_eq_rcprAesPerm {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {k iv pt : HwBytes}
    (hk : k.length = 32) (hiv : 16 ≤ iv.length) :
    (interp aesCbcEncryptSymbol [pt, k, iv.take 16]).getD [] =
      rcprAesPerm k (iv.take 16) pt := by
  have hiv16 : (iv.take 16).length = 16 := by simp [Nat.min_eq_left hiv]
  have henc := hReal.2.1 pt k (iv.take 16) hk hiv16
  rw [henc, Option.getD_some]
  rfl

theorem termAtReal_symEncPt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {k iv : Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < dagSize) (hop : dagOp id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : TermAtReal interp S g pts k k_id)
    (hiv : TermAtReal interp S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts)
    (hσ : g.σ ptTs 32 = ptBs)
    (hlen : ptBs.length < 8) :
    TermAtReal interp S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok
  simp only [dagOpBytesOkReal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok
  obtain ⟨⟨hk_len, hiv_len⟩, hv⟩ := hbok
  have hsh : dagShape dagOp dagSize id =
      DY.SymEnc.symEnc (dagShape dagOp dagSize k_id) (dagShape dagOp dagSize iv_id) (randTerm ptTs 32) := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  have hgpt := ms_pack_random interp S g ⟨ptTs, 32⟩
  change gamma' interp S g (randTerm ptTs 32) = _ at hgpt
  have hpt_bs : (gamma' interp S g (randTerm ptTs 32)).bytes = ptBs := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]; simp only [Nat.reduceEqDiff, ↓reduceIte, node]; exact hσ
  have hpt_sh : (gamma' interp S g (randTerm ptTs 32)).shape = randTerm ptTs 32 := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]; simp only [Nat.reduceEqDiff, ↓reduceIte, node]; rfl
  have hpt_sm : SafeMemoReal interp S g pts (randTerm ptTs 32) :=
    safeMemoReal_plaintext hpt_mem (by rw [hσ]; exact hlen)
  have hg := ms_pack_sym interp S g ⟨k, iv, randTerm ptTs 32⟩
  change gamma' interp S g (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) = _ at hg
  apply termAtReal_of_node hid
    (cs := [gamma' interp S g k, gamma' interp S g iv, gamma' interp S g (randTerm ptTs 32)])
  · rw [hg]; unfold gSym0 concretizeSym; dsimp only
    rw [hk.2.1, hiv.2.1, hpt_bs, hk.2.2.1, hiv.2.2.1, hpt_sh, hsh,
        interp_aesEnc_eq_rcprAesPerm hReal hk_len hiv_len, ← rcprAesPermFast_eq, ← hv]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk.2.2.2 x hxc
    · exact hiv.2.2.2 x hxc
    · exact hpt_sm x hxc

theorem termAtReal_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {rk ct pq : Bytes} {cnt prev : UInt32} {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < dagSize) (hop : dagOp id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : TermAtReal interp S g pts rk rk_id)
    (hct : TermAtReal interp S g pts ct ct_id)
    (hpq : TermAtReal interp S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtReal interp S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id =
      DY.TrWire.trWireMsg messageVersion (dagShape dagOp dagSize rk_id) cnt prev
        (dagShape dagOp dagSize ct_id) (dagShape dagOp dagSize pq_id)
        { canonicalVariation with fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields } := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]; rfl
  have haddr' : g.addr (DY.BytesView.pack (SubF := DY.TrWire.TrWireMsg.SubF)
      ⟨messageVersion, rk, cnt, prev, ct, pq, canonicalVariation⟩) = addr := haddr
  have hg := ms_pack_trWire interp S g ⟨messageVersion, rk, cnt, prev, ct, pq, canonicalVariation⟩
  change gamma' interp S g (trHonestWireMsg rk cnt prev ct pq) = _ at hg
  apply termAtReal_of_node hid
    (cs := [gamma' interp S g rk, gamma' interp S g ct, gamma' interp S g pq])
  · rw [hg]; unfold gTrWire0 concretizeTrWire; dsimp only
    rw [haddr', hrk.2.1, hct.2.1, hpq.2.1, ← hbok, hrk.2.2.1, hct.2.2.1, hpq.2.2.1, hsh]; rfl
  · intro h
    have hw := assumedInjective_trWire messageVersion rk cnt prev ct pq canonicalVariation
    change assumedInjective (trHonestWireMsg rk cnt prev ct pq) = false at hw
    rw [hw] at h; cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hrk.2.2.2 x hxc
    · exact hct.2.2.2 x hxc
    · exact hpq.2.2.2 x hxc

theorem termAtReal_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < dagSize) (hop1 : dagOp id1 = .kemEncap p_id e_id)
    (hid2 : id2 < dagSize) (hop2 : dagOp id2 = .kemSS p_id e_id)
    (hp : TermAtReal interp S g pts pk p_id)
    (he : TermAtReal interp S g pts e e_id) :
    TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have hbok1 := bytesOkReal_of_lt hid1
  rw [hop1] at hbok1
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok1
  obtain ⟨⟨hpk_bs, he_bs⟩, hv1⟩ := hbok1
  have hbok2 := bytesOkReal_of_lt hid2
  rw [hop2] at hbok2
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok2
  obtain ⟨_, hv2⟩ := hbok2
  have hpk_g : (gamma' interp S g pk).bytes = rcprSetup.kyberPk :=
    (hp.2.1.trans hpk_bs).trans rcprKyberPk_eq.symm
  have he_g : (gamma' interp S g e).bytes = Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0KyberEnt :=
    (he.2.1.trans he_bs).trans ev0KyberEnt_eq_e1.symm
  have helen : (gamma' interp S g e).bytes.length = 32 := by
    rw [he_g]; exact ev0_coins_facts.2.2.2.1
  have henc := interp_kyberEncaps_rcpr hReal
  have hsh1 : dagShape dagOp dagSize id1 =
      ({ pk := dagShape dagOp dagSize p_id, entropy := dagShape dagOp dagSize e_id } :
        DY.PQKem.Encap.SubF Bytes).pack := by
    rw [dagShape_unfold topo_real hid1]; simp only [evalDagShapeAux, hop1]; rfl
  have hsh2 : dagShape dagOp dagSize id2 =
      ({ pk := dagShape dagOp dagSize p_id, entropy := dagShape dagOp dagSize e_id } :
        DY.PQKem.SharedSecret.SubF Bytes).pack := by
    rw [dagShape_unfold topo_real hid2]; simp only [evalDagShapeAux, hop2]; rfl
  constructor
  · apply termAtReal_of_node hid1 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · unfold gamma'
      change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF Bytes).pack).rec
        (concretizeAll interp S g)) = _
      rw [DY.Bytes.rec_eq (gKemEncap interp) (concretizeAll interp S g)]
      dsimp only [gKemEncap, concretizeKemEncap]
      simp only [bytes_rec_gAll]
      change (if (gamma' interp S g e).bytes.length = 32 then _ else _) = _
      simp only [helen, ↓reduceIte]
      rw [hpk_g, he_g, henc, Option.getD_some, List.take_left' compKyberCt1_length,
          ← hv1, hp.2.2.1, he.2.2.1, hsh1]
      rfl
    · intro _; rw [hop1]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc
  · apply termAtReal_of_node hid2 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · unfold gamma'
      change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF Bytes).pack).rec
        (concretizeAll interp S g)) = _
      rw [DY.Bytes.rec_eq (gKemSS interp S) (concretizeAll interp S g)]
      dsimp only [gKemSS, concretizeKemSS]
      simp only [bytes_rec_gAll]
      change (if (gamma' interp S g e).bytes.length = 32 then _ else _) = _
      simp only [helen, ↓reduceIte]
      rw [hpk_g, he_g, henc, Option.getD_some, List.drop_left' compKyberCt1_length,
          ← hv2, hp.2.2.1, he.2.2.1, hsh2]
      rfl
    · intro _; rw [hop2]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc

theorem termAtReal_of_opaque {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes} {v : HwBytes} {id : Nat}
    (hid : id < dagSize) (hop : dagOp id = .lit v)
    (hbs : (gamma' interp S g b).bytes = v)
    (hsh_b : (gamma' interp S g b).shape = litOf v)
    (hsm : SafeMemoReal interp S g pts b) :
    TermAtReal interp S g pts b id := by
  have hbok := bytesOkReal_of_lt hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape dagOp dagSize id = litOf v := by
    rw [dagShape_unfold topo_real hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, hbs.trans hbok.symm, hsh_b.trans hsh.symm, hsm⟩

theorem safeMemoReal_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {sk : Bytes}
    (hsk : SafeMemoReal interp S g pts sk) :
    SafeMemoReal interp S g pts (DY.PQKem.kemPk sk) :=
  memoOK_kemPk hsk

theorem safeMemoReal_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {k p : Bytes}
    (hk : SafeMemoReal interp S g pts k)
    (hp : SafeMemoReal interp S g pts p) :
    SafeMemoReal interp S g pts (DY.Spqr.spqrInit k p) :=
  memoOK_spqrInit hk hp

theorem safeMemoReal_spqrSend {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {st coins : Bytes}
    (hst : SafeMemoReal interp S g pts st)
    (hc : SafeMemoReal interp S g pts coins) :
    SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).1 ∧
      SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
      SafeMemoReal interp S g pts (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨memoOK_spqrSendState hst hc, ?_, memoOK_spqrSendMsg hst hc⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · next authKey params hx =>
    have hst' := hst
    rw [hx] at hpv; rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
    refine memoOK_spqrChainKey ha hp ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact safeMemoReal_lit_short (by decide)
    | some d => cases d <;> exact safeMemoReal_lit_short (by decide)
  · exact memoOK_spqrSendKey_pack hst hc

theorem safeMemoReal_spqrRecvState_pack {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {st msg : Bytes}
    (hst : SafeMemoReal interp S g pts st)
    (hm : SafeMemoReal interp S g pts msg) :
    SafeMemoReal interp S g pts (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF Bytes).pack) :=
  memoOK_spqrRecvState_pack hst hm

/-! ## 3. Bool-Checked `TermAtReal` Helpers & Trial Builders -/

theorem termAtReal_lit_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ba : ByteArray} {id : Nat}
    (hok : (decide (id < dagSize) &&
      isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray ba)) = true) :
    TermAtReal interp S g pts (DY.Literal.literalToBytes ba) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  exact termAtReal_lit hid (lit_of_isLitOp hop)

theorem termAtReal_strLit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {s : String} {id : Nat} (hid : id < dagSize)
    (hop : isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode) = true) :
    TermAtReal interp S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtReal_lit hid (by rw [hs]; exact lit_of_isLitOp hop)

theorem termAtReal_litOf_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {id : Nat} {bs : HwBytes}
    (hid : id < dagSize) (hop : isLitOp (dagOp id) bs = true) :
    TermAtReal interp S g pts (litOf bs) id :=
  termAtReal_litOf hid (lit_of_isLitOp hop)

theorem termAtReal_rand_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {ts sz id : Nat}
    (hσ : g.σ ts sz = realDagBytes id)
    (hok : (decide (id < dagSize) && isRandOp (dagOp id) ts sz) = true) :
    TermAtReal interp S g pts (randTerm ts sz) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  have hop' : dagOp id = .rand ts sz := by
    cases h : dagOp id <;> simp [isRandOp, h] at hop; obtain ⟨rfl, rfl⟩ := hop; rfl
  exact termAtReal_rand hid hop' hσ

theorem termAtReal_concat_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {a b : Bytes} {la rb id : Nat}
    (hok : (decide (id < dagSize) && isConcatOp (dagOp id) la rb) = true)
    (ha : TermAtReal interp S g pts a la)
    (hb : TermAtReal interp S g pts b rb) :
    TermAtReal interp S g pts (DY.Concat.concat a b) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  have hop' : dagOp id = .concat la rb := by
    cases h : dagOp id <;> simp [isConcatOp, h] at hop; obtain ⟨rfl, rfl⟩ := hop; rfl
  exact termAtReal_concat hid hop' ha hb

theorem termAtReal_dhPk_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {sk : Bytes} {s id : Nat}
    (hok : (decide (id < dagSize) && isDhPkOp (dagOp id) s) = true)
    (hs : TermAtReal interp S g pts sk s) :
    TermAtReal interp S g pts (dhPk sk) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  have hop' : dagOp id = .dhPk s := by
    cases h : dagOp id <;> simp [isDhPkOp, h] at hop; subst hop; rfl
  exact termAtReal_dhPk hReal hid hop' hs

private theorem unpack_checkDhRand_real {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true) :
    id < dagSize ∧ s1 < dagSize ∧ s2 < dagSize ∧
    dagOp id = .dh pk1 s2 ∧ dagOp pk1 = .dhPk s1 ∧ dagOp pk2 = .dhPk s2 ∧
    dagOp s1 = .rand ts1 32 ∧ dagOp s2 = .rand ts2 32 := by
  unfold checkDhRand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hid, hs1⟩, hs2⟩, hd⟩, hpk1⟩, hpk2⟩, hr1⟩, hr2⟩ := hok
  have hd' : dagOp id = .dh pk1 s2 := by
    cases h : dagOp id <;> simp [HandshakeWalk.isDhOp, h] at hd; obtain ⟨rfl, rfl⟩ := hd; rfl
  have hpk1' : dagOp pk1 = .dhPk s1 := by
    cases h : dagOp pk1 <;> simp [isDhPkOp, h] at hpk1; subst hpk1; rfl
  have hpk2' : dagOp pk2 = .dhPk s2 := by
    cases h : dagOp pk2 <;> simp [isDhPkOp, h] at hpk2; subst hpk2; rfl
  have hr1' : dagOp s1 = .rand ts1 32 := by
    cases h : dagOp s1 <;> simp [isRandOp, h] at hr1; obtain ⟨rfl, rfl⟩ := hr1; rfl
  have hr2' : dagOp s2 = .rand ts2 32 := by
    cases h : dagOp s2 <;> simp [isRandOp, h] at hr2; obtain ⟨rfl, rfl⟩ := hr2; rfl
  exact ⟨hid, hs1, hs2, hd', hpk1', hpk2', hr1', hr2'⟩

theorem termAtReal_dh_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal interp S g pts (randTerm ts1 32) s1)
    (hp1 : TermAtReal interp S g pts (dhPk (randTerm ts1 32)) pk1)
    (hs2 : TermAtReal interp S g pts (randTerm ts2 32) s2)
    (hp2 : TermAtReal interp S g pts (dhPk (randTerm ts2 32)) pk2) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk (randTerm ts1 32)) (randTerm ts2 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_real hok
  exact termAtReal_dh hReal hid hd hpk1 hpk2
    (randTerm_eq_realDagShape hs1_lt hr1)
    (randTerm_eq_realDagShape hs2_lt hr2)
    hs1 hp1 hs2 hp2

theorem termAtReal_dh_symm_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal interp S g pts (randTerm ts1 32) s1)
    (hp1 : TermAtReal interp S g pts (dhPk (randTerm ts1 32)) pk1)
    (hs2 : TermAtReal interp S g pts (randTerm ts2 32) s2)
    (hp2 : TermAtReal interp S g pts (dhPk (randTerm ts2 32)) pk2) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk (randTerm ts2 32)) (randTerm ts1 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_real hok
  exact termAtReal_dh_symm hReal hid hd hpk1 hpk2
    (randTerm_eq_realDagShape hs1_lt hr1)
    (randTerm_eq_realDagShape hs2_lt hr2)
    hs1 hp1 hs2 hp2

theorem termAtReal_kdf_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {salt ikm : Bytes} {s i id : Nat}
    (hok : (decide (id < dagSize) && isKdfOp (dagOp id) s i) = true)
    (hs : TermAtReal interp S g pts salt s)
    (hi : TermAtReal interp S g pts ikm i) :
    TermAtReal interp S g pts (DY.KdfExtract.kdfExtract salt ikm) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  have hop' : dagOp id = .kdf s i := by
    cases h : dagOp id <;> simp [isKdfOp, h] at hop; obtain ⟨rfl, rfl⟩ := hop; rfl
  exact termAtReal_kdf hReal hid hop' hs hi

theorem termAtReal_kemEncap_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hok : (decide (id1 < dagSize) && isKemEncapOp (dagOp id1) p_id e_id &&
            decide (id2 < dagSize) && isKemSSOp (dagOp id2) p_id e_id) = true)
    (hp : TermAtReal interp S g pts pk p_id)
    (he : TermAtReal interp S g pts e e_id) :
    TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtReal interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hid1, hop1⟩, hid2⟩, hop2⟩ := hok
  have hop1' : dagOp id1 = .kemEncap p_id e_id := by
    cases h : dagOp id1 <;> simp [isKemEncapOp, h] at hop1; obtain ⟨rfl, rfl⟩ := hop1; rfl
  have hop2' : dagOp id2 = .kemSS p_id e_id := by
    cases h : dagOp id2 <;> simp [isKemSSOp, h] at hop2; obtain ⟨rfl, rfl⟩ := hop2; rfl
  exact termAtReal_kemEncap hReal hid1 hop1' hid2 hop2' hp he

theorem wmkInfo_termAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) :
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) wmkInfo1Id ∧
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) wmkInfo2Id ∧
    TermAtReal interp S g pts (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) wmkInfo3Id := by
  have tlbl : TermAtReal interp S g pts (lit "WhisperMessageKeys") 11 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have tb1 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have tb2 : TermAtReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (by decide +kernel)
  have tb3 : TermAtReal interp S g pts (litByte 3) 4 := termAtReal_lit_b (by decide +kernel)
  exact ⟨termAtReal_concat_b (by decide +kernel) tlbl tb1,
         termAtReal_concat_b (by decide +kernel) tlbl tb2,
         termAtReal_concat_b (by decide +kernel) tlbl tb3⟩

theorem termAtReal_computeMac {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {mk pIk mIk w : Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < dagSize ∧ dagOp c1_id = .concat mIk_id w_id)
    (hc2 : c2_id < dagSize ∧ dagOp c2_id = .concat pIk_id c1_id)
    (hh : h_id < dagSize ∧ dagOp h_id = .kdf mk_id c2_id)
    (ht : t_id < dagSize ∧ dagOp t_id = .trunc8 h_id)
    (hmk : TermAtReal interp S g pts mk mk_id)
    (hpIk : TermAtReal interp S g pts pIk pIk_id)
    (hmIk : TermAtReal interp S g pts mIk mIk_id)
    (hw : TermAtReal interp S g pts w w_id) :
    TermAtReal interp S g pts (computeMac mk pIk mIk w) t_id := by
  unfold computeMac hmac
  exact termAtReal_trunc8 ht.1 ht.2
    (termAtReal_kdf hReal hh.1 hh.2 hmk
      (termAtReal_concat hc2.1 hc2.2 hpIk
        (termAtReal_concat hc1.1 hc1.2 hmIk hw)))

theorem termAtReal_trMsgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {salt seed : Bytes}
    {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : TermAtReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : TermAtReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : TermAtReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < dagSize ∧ dagOp prk_id = .kdf salt_id seed_id)
    (hck : ck_id < dagSize ∧ dagOp ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < dagSize ∧ dagOp c2_id = .concat ck_id info2_id)
    (hmk : mk_id < dagSize ∧ dagOp mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < dagSize ∧ dagOp c3_id = .concat mk_id info3_id)
    (hiv : iv_id < dagSize ∧ dagOp iv_id = .kdf prk_id c3_id)
    (hsalt : TermAtReal interp S g pts salt salt_id)
    (hseed : TermAtReal interp S g pts seed seed_id) :
    TermAtReal interp S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
      TermAtReal interp S g pts (trMsgKeys salt seed).macKey mk_id ∧
      TermAtReal interp S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := termAtReal_kdf hReal hprk.1 hprk.2 hsalt hseed
  have tck := termAtReal_kdf hReal hck.1 hck.2 tprk hi1
  have tmk := termAtReal_kdf hReal hmk.1 hmk.2 tprk (termAtReal_concat hc2.1 hc2.2 tck hi2)
  have tiv := termAtReal_kdf hReal hiv.1 hiv.2 tprk (termAtReal_concat hc3.1 hc3.2 tmk hi3)
  exact ⟨tck, tmk, tiv⟩

theorem safeMemoReal_trialTerms {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal interp S g pts t)
    (hct : SafeMemoReal interp S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoReal interp S g pts (trMsgKeys salt seed).cipherKey ∧
      SafeMemoReal interp S g pts (trMsgKeys salt seed).macKey ∧
      SafeMemoReal interp S g pts (trMsgKeys salt seed).iv ∧
      SafeMemoReal interp S g pts
        (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal interp S g pts t := by
  intro t ht
  unfold trialTerms at ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · exact hextra t ht
  · cases hs : ctx.seed? with
    | none => rw [hs] at ht; cases ht
    | some seed =>
      rw [hs, List.mem_flatMap] at ht
      rcases ht with ⟨salt, hsalt, ht⟩
      obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hck
        · exact hmk
        · exact hiv
        · exact hmac_ok
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht; simp only [Option.toList, List.mem_singleton] at ht; subst ht
          exact safeMemoReal_symDec hdec hct

/-! ## 4. `SafeMemo2Real` & `TRState` Serialization Closure -/

def SafeEntry2Real (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ id < dagSize, x.2.1 = dagShape dagOp dagSize id ∧ x.2.2 = realDagBytes id ∧
    (assumedInjective x.1 = true → (dagOp id).isAI = true))

def SafeMemo2Real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry2Real pts) b

theorem safeMemoReal_toSafeMemo2Real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes}
    (h : SafeMemoReal interp S g pts b) :
    SafeMemo2Real interp S g pts b := by
  intro x hx
  rcases h x hx with hpt | ⟨hnai, hlt | ⟨_, hd⟩⟩ | hdag
  · exact Or.inl hpt
  · exact Or.inr (Or.inl ⟨hnai, Or.inl hlt⟩)
  · refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨x.2.2.take (x.2.2.length - 2), ?_⟩⟩)
    rw [← hd, List.take_append_drop]
  · exact Or.inr (Or.inr hdag)

theorem not_memoCollisionOn_of_safeMemo2_real
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List Bytes}
    (hPref : ∀ t ∈ prefixTerms r0 tr vis,
      SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r0 S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : SafeEntry2Real pts x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntry2Real pts x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  have hAiLen : ∀ {id : Nat}, id < dagSize → (dagOp id).isAI = true → 8 ≤ (realDagBytes id).length := by
    intro id hid hai
    have hn := realDag_nodes_ok id hid
    unfold dagNodeOkReal at hn
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.2.1
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have h8 := hAiLen hid₂ (hai₂ (hpt₁ hm₁).2.1)
      rw [hbytes, hb₂] at hlen₁; omega
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h <;> simp_all
    · have hai₂' : (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁
      · have h8 := hAiLen hid₂ hai₂'
        rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁
        exact realDag_no_ai_0100_sfx hid₂ hai₂' hsfx₁
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · have h8 := hAiLen hid₁ (hai₁ (hpt₂ hm₂).2.1)
      rw [← hbytes, hb₁] at hlen₂; omega
    · have hai₁' : (dagOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases hni₂ with hlt₂ | hsfx₂
      · have h8 := hAiLen hid₁ hai₁'
        rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂
        exact realDag_no_ai_0100_sfx hid₁ hai₁' hsfx₂
    · have hor : (dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := realDag_no_collision id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq
      exact hsh (hsh₁.trans hsh₂.symm)

theorem safeMemoReal_bool_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      SafeMemoReal interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := bool_serialize_singleton b
  rw [heq]
  intro u hu
  rw [List.mem_singleton] at hu; subst hu
  exact safeMemoReal_lit_short (by omega)

theorem safeMemoReal_slowNat_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} :
    ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      SafeMemoReal interp S g pts u
  | 0, u, hu => by
    rw [slowNat_serialize_zero] at hu
    exact safeMemoReal_bool_serialize false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    rcases hu with hu | hu
    · exact safeMemoReal_bool_serialize true u hu
    · exact safeMemoReal_slowNat_serialize n u hu

theorem safeMemoReal_slowString_party {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize p,
      SafeMemoReal interp S g pts u := by
  rw [slowString_serialize_eq]
  intro u hu
  rw [List.mem_append] at hu
  rcases hu with hu | hu
  · exact safeMemoReal_slowNat_serialize p.utf8ByteSize u hu
  · rw [List.mem_singleton] at hu; subst hu
    rcases hp with rfl | rfl
    · exact safeMemoReal_lit_short (by rw [alice_utf8_sizes.2]; omega)
    · exact safeMemoReal_lit_short (by rw [bob_utf8_sizes.2]; omega)

theorem safeMemoReal_uint32_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      SafeMemoReal interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := uint32_serialize_singleton x
  rw [heq]
  intro u hu
  rw [List.mem_singleton] at hu; subst hu
  exact safeMemoReal_lit_short (by omega)

private theorem memo_concat_cases_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {a b : Bytes} {x : Bytes × Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧ x.2.2 = gamma interp S g a ++ gamma interp S g b) ∨
    x ∈ (gamma' interp S g a).memo ∨
    x ∈ (gamma' interp S g b).memo := by
  rw [gamma'_concat] at hx
  dsimp only [node] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl hxa)
  · exact Or.inr (Or.inr hxb)

private theorem safeMemo2Real_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    ∀ (ps : List Bytes) {s : Bytes},
      (∀ p ∈ ps, SafeMemo2Real interp S g pts p) →
      SafeMemo2Real interp S g pts s →
      [0x01#8, 0x00#8] <:+ gamma interp S g s →
      SafeMemo2Real interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
        [0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], s, _, hs, hsfx => by
    rw [concatPrefixes_nil]
    exact ⟨hs, hsfx⟩
  | p :: ps, s, hps, hs, hsfx => by
    rw [concatPrefixes_cons]
    obtain ⟨ih_sm, pfx, hpfx⟩ := safeMemo2Real_concatPrefixes_suffix ps
      (fun q hq => hps q (List.mem_cons_of_mem p hq)) hs hsfx
    have hsfx_new :
        [0x01#8, 0x00#8] <:+ gamma interp S g
          (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) := by
      rw [gamma_concat]
      exact ⟨gamma interp S g p ++ pfx, by rw [List.append_assoc, hpfx]⟩
    refine ⟨?_, hsfx_new⟩
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxp | hxr
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat]
      exact hsfx_new
    · exact hps p List.mem_cons_self x hxp
    · exact ih_sm x hxr

private theorem slowNat_pos_split_real :
    ∀ (r : Nat),
      ∃ mid : List Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (r + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 =>
    ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_true, bool_ser_false]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split_real r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

theorem safeMemo2Real_recvTail {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemo2Real interp S g pts (recvTailTerm c) ∧
      [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split_real (c.rIdx - 1)
  have temp : TermAtReal interp S g pts (_root_.Comparse.BytesLike.empty : Bytes) 0 := by
    change TermAtReal interp S g pts (DY.Literal.literalToBytes ByteArray.empty) 0
    exact termAtReal_lit_b (by decide +kernel)
  have tb0 : TermAtReal interp S g pts (litByte 0) 1 :=
    termAtReal_lit_b (by decide +kernel)
  have tb1 : TermAtReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  set s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat, tb0.gamma_eq, temp.gamma_eq]; rfl
  have hs0_sm : SafeMemo2Real interp S g pts s0 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2, ← gamma_concat, hs0_g]; decide
    · exact safeMemoReal_toSafeMemo2Real tb0.safeMemo x hxa
    · exact safeMemoReal_toSafeMemo2Real temp.safeMemo x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]; rw [gamma_concat, tb1.gamma_eq, hs0_g]; rfl
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : SafeMemo2Real interp S g pts s1 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat]; exact hs1_sfx
    · exact safeMemoReal_toSafeMemo2Real tb1.safeMemo x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++ mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine safeMemo2Real_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize c.index u hu32)
  · have hsn : u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx := by
      rw [hr_eq, hmid]
      exact List.mem_append_left _ hmid_u
    exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize c.rIdx u hsn)

private theorem mem_of_getLast?_real {α : Type} : ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: _ :: _, _, h => List.mem_cons_of_mem x (mem_of_getLast?_real h)

theorem safeMemo2Real_trState_of_dr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal interp S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal interp S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal interp S g pts c.ratchetKey ∧
      SafeMemoReal interp S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemo2Real interp S g pts (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair
    rw [hrecv_eq, hlast]
  obtain ⟨htail_sm2, pfx_tail, htail_sfx⟩ :=
    safeMemo2Real_recvTail (interp := interp) (S := S) (g := g) (pts := pts) hrIdx
  have hck_sm : SafeMemoReal interp S g pts cLast.chainKey :=
    (hrecv cLast (mem_of_getLast?_real hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm2 : SafeMemo2Real interp S g pts u := by
      unfold trStateProxyRoots at hu
      rw [hanchor, hpart] at hu
      dsimp only at hu
      have hpeer : ls.state.peer = ls₀.state.peer := congrArg (·.peer) hdr
      have hmyIk : ls.state.myIk = ls₀.state.myIk := congrArg (·.myIk) hdr
      have hpeerIk : ls.state.peerIk = ls₀.state.peerIk := congrArg (·.peerIk) hdr
      have hrk : ls.state.rk = ls₀.state.rk := congrArg (·.rk) hdr
      have hdhs : ls.state.dhs = ls₀.state.dhs := congrArg (·.dhs) hdr
      have hcks : ls.state.cks = ls₀.state.cks := congrArg (·.cks) hdr
      have hsid : ls.state.sid = ls₀.state.sid := congrArg (·.sid) hdr
      rw [hpeer, hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hrecv_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_bool_serialize true u h1)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_bool_serialize false u h2)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowString_party hp_party u h3)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowString_party hp_peer u h4)
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
          exact safeMemoReal_toSafeMemo2Real (hcore _ (by simp))
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize ls.state.ns u h6)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize ls.state.pn u h7)
      · subst h8; exact safeMemoReal_toSafeMemo2Real (hcore _ (by simp))
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize ls.state.rIdx u h9)
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real hspqr
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_lit_short (ba := ByteArray.empty) (by decide))
        · exact safeMemoReal_toSafeMemo2Real hck_sm
        · exact htail_sm2
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact safeMemoReal_toSafeMemo2Real (hrecv c hc_mem).1
        · exact safeMemoReal_toSafeMemo2Real (hrecv c hc_mem).2
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize c.index u hidx)
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize c.rIdx u hridx)
    exact hu_sm2 x hmx
  · rw [hanchor] at hsp
    dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
