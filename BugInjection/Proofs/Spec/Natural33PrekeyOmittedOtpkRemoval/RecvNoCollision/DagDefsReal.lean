/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.RealTableBridge
import BugInjection.Proofs.Spec.Common443.CompC2KdfInjRest
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import DY.Bytes.Basic
import Comparse.Basic
import DY.Comparse
import DY.Actions.PersistentLocalState
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Comparse

/-!
# Real-Primitive Certified DAG Combinators and `SafeMemo2R` (`DagDefsReal.lean`)

Generalizes `DagDefs` (`SafeMemo`, `TermAt`, `SafeMemo2`, `not_memoCollisionOn_of_safeMemo2`,
`safeMemo2_trState_of_dr`, and wire `pqMsg` pinning) from `keepOpkI0` to any `ExternInterpretation`
satisfying `RealPrimsMatch interp`, keeping `DagDefs.lean` and `DagData.lean` 100% unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDefsReal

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
  (aesCbcEncryptSymbol canonicalVariation sha256CompressFunction
   x25519AgreementSymbol x25519PublicKeySymbol WireFields)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry ConcretizedTerm TrialCtx trialTerms
   node concretizeRandom concretizeSym concretizeTrWire
   gRandom gLit0 gConcat0 gDhPk gDh gKdf0 gSym0 gTrunc0 gTrWire0
   gamma' gamma randTerm litOf clamp trWireBytes
   assumedInjective MemoCollisionOn prefixTerms plaintextTerms)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open ByteSpecs (hmacWith)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberPk)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK bytes_rec_gAll memoOK_kemPk memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrChainKey
   memoOK_spqrSendState memoOK_spqrSendKey_pack memoOK_spqrSendMsg memoOK_spqrRecvState_pack)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_random ms_pack_lit ms_pack_concat ms_pack_dhPk ms_pack_dh
   ms_pack_kdf ms_pack_sym ms_pack_trunc ms_pack_trWire)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (assumedInjective_lit memoOK_symEnc_elim)
open Symbolic.BugInjection.Proofs.Common443.CompC2KdfInjRest
  (assumedInjective_concat assumedInjective_trWire)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encMsg recvSt)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (trStateProxyRoots stateAnchorPair recvTailTerm serialize_localTR_memo)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq bool_serialize_singleton slowNat_serialize_zero slowNat_serialize_succ
   slowString_serialize_eq uint32_serialize_singleton concatPrefixes_cons concatPrefixes_nil
   concatPrefixes_append_eq alice_utf8_sizes bob_utf8_sizes)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
  (gamma'_kemEncap_of_len32 gamma'_kemSS_of_len32)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkSecretIdx keepOpkLookupPub keepOpkLookupDh
   keepOpkKyberE0 keepOpkKyberE1 keepOpkKyberEncaps)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.I0Laws (keepOpkLookupDh_comm)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup (n33AesPerm)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.RealTableBridge
  (koDhHitBool koHmacTabled interp_x25519Pub_of_secretIdx interp_x25519Dh_of_hit
   hmac_real_eq_koHmacTabled interp_aesEnc_eq_n33AesPerm interp_kyberEncaps_real_ko)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (DagOp evalDagShapeAux dagShape dagShape_unfold
   SafeEntry SafeEntry2 append_inj_right_len trWireBytes_canonical_pq_inj)

/-! ## 1. Per-Node Real-Primitive Table-Hit Certificate -/

def dagOpBytesRealOk (bytesOf : Nat → HwBytes) (id : Nat) (op : DagOp) : Bool :=
  let v := bytesOf id
  match op with
  | .rand _ sz => decide (sz ≠ 0)
  | .lit bs => v == bs
  | .concat l r => v == bytesOf l ++ bytesOf r
  | .dhPk s => v == keepOpkLookupPub (clamp (bytesOf s))
  | .dh pk sk => v == keepOpkLookupDh (clamp (bytesOf sk)) (bytesOf pk)
  | .kdf a b => v == koHmacTabled (bytesOf a) (bytesOf b)
  | .symEncPt k iv _ ptBs => v == n33AesPerm (bytesOf k) ((bytesOf iv).take 16) ptBs
  | .trunc8 a => v == (bytesOf a).take 8
  | .trWire ver rk cnt prev ct pq addr =>
      v == trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := bytesOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bytesOf ct } (bytesOf pq)
  | .kemEncap _ e =>
      decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).take 1568
  | .kemSS _ e =>
      decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).drop 1568

def dagNodeRealOk (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  match opOf id with
  | .dhPk s => (keepOpkSecretIdx (clamp (bytesOf s))).isSome
  | .dh pk1 s2 =>
      koDhHitBool (clamp (bytesOf s2)) (bytesOf pk1) &&
      match opOf pk1 with
      | .dhPk s1 => koDhHitBool (clamp (bytesOf s1)) (keepOpkLookupPub (clamp (bytesOf s2)))
      | _ => false
  | .kdf a b => koHmacTabled (bytesOf a) (bytesOf b) == bytesOf id
  | .symEncPt k iv _ _ => decide ((bytesOf k).length = 32 ∧ 16 ≤ (bytesOf iv).length)
  | .kemEncap p e =>
      (bytesOf p == compKyberPk) &&
      ((bytesOf e == keepOpkKyberE0) || (bytesOf e == keepOpkKyberE1))
  | .kemSS p e =>
      (bytesOf p == compKyberPk) &&
      ((bytesOf e == keepOpkKyberE0) || (bytesOf e == keepOpkKyberE1))
  | _ => true

def dagNodeRealFullOk (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id
  let v := bytesOf id
  op.childrenLt id &&
  decide (v.length < 2048) &&
  dagOpBytesRealOk bytesOf id op &&
  dagNodeRealOk opOf bytesOf id &&
  (!op.isAI || (decide (8 ≤ v.length) &&
    !(decide (38 ≤ v.length) && (v.drop (v.length - 2) == [0x01#8, 0x00#8]))))

/-! ## 2. Real-Primitive `SafeMemoR` and `TermAtR` -/

def SafeMemoR (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry dagSize opOf bytesOf pts) b

def TermAtR (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) (id : Nat) : Prop :=
  id < dagSize ∧
  (gamma' interp S g b).bytes = bytesOf id ∧
  (gamma' interp S g b).shape = dagShape opOf dagSize id ∧
  SafeMemoR interp dagSize opOf bytesOf S g pts b

theorem TermAtR.safeMemo {interp : ExternInterpretation} {dagSize : Nat}
    {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtR interp dagSize opOf bytesOf S g pts b id) :
    SafeMemoR interp dagSize opOf bytesOf S g pts b := h.2.2.2

theorem TermAtR.gamma_eq {interp : ExternInterpretation} {dagSize : Nat}
    {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtR interp dagSize opOf bytesOf S g pts b id) :
    gamma interp S g b = bytesOf id := h.2.1

section Combinators

variable {interp : ExternInterpretation}
variable {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
variable {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}

theorem safeMemoR_plaintext {ts : Nat}
    (hmem : randTerm ts 32 ∈ pts) (hlen : (g.σ ts 32).length < 8) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (randTerm ts 32) := by
  intro x hx
  unfold randTerm at hx
  rw [ms_pack_random interp S g ⟨ts, 32⟩] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  simp only [Nat.reduceEqDiff, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inl ⟨hmem, hlen⟩

theorem safeMemoR_symDec {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m)
    (hct : SafeMemoR interp dagSize opOf bytesOf S g pts ct) :
    SafeMemoR interp dagSize opOf bytesOf S g pts m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' msg hx =>
    split_ifs at hdec
    cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv; rw [← hpv] at hct
    exact memoOK_symEnc_elim (e := ⟨key', iv', m⟩) hct

theorem safeMemoR_lit_short {ba : ByteArray} (hlen : ba.size < 8) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Literal.literalToBytes ba) := by
  intro x hx
  have hg := ms_pack_lit interp S g ⟨ba⟩
  change gamma' interp S g (DY.Literal.literalToBytes ba) = _ at hg
  rw [hg] at hx
  unfold gLit0 DY.Libsignal.Composed.Refinement.concretizeLit node at hx
  simp only [List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  refine Or.inr (Or.inl ⟨assumedInjective_lit ba, Or.inl ?_⟩)
  dsimp only [DY.Libsignal.Composed.Refinement.ofByteArray]
  rw [List.length_map, Array.length_toList]
  exact hlen

private theorem topo_of_nodes (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true) :
    ∀ i < dagSize, (opOf i).childrenLt i = true := by
  intro i hi; have h := hNodes i hi; unfold dagNodeRealFullOk at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1

private theorem bytesOk_of_nodes (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {id : Nat} (hid : id < dagSize) :
    dagOpBytesRealOk bytesOf id (opOf id) = true := by
  have h := hNodes id hid; unfold dagNodeRealFullOk at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem realOk_of_nodes (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {id : Nat} (hid : id < dagSize) :
    dagNodeRealOk opOf bytesOf id = true := by
  have h := hNodes id hid; unfold dagNodeRealFullOk at h
  simp only [Bool.and_eq_true] at h; exact h.1.2

private theorem termAtR_of_node {b : Bytes} {id : Nat} {cs : List ConcretizedTerm}
    (hid : id < dagSize)
    (hg : gamma' interp S g b = node (bytesOf id) b (dagShape opOf dagSize id) cs)
    (hai : assumedInjective b = true → (opOf id).isAI = true)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, SafeEntry dagSize opOf bytesOf pts x) :
    TermAtR interp dagSize opOf bytesOf S g pts b id := by
  refine ⟨hid, by rw [hg]; rfl, by rw [hg]; rfl, ?_⟩
  intro x hx; rw [hg] at hx
  simp only [node, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨c, hc, hxc⟩
  · exact Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)
  · exact hcs c hc x hxc

theorem termAtR_lit (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {ba : ByteArray} {id : Nat} (hid : id < dagSize)
    (hop : opOf id = .lit (DY.Libsignal.Composed.Refinement.ofByteArray ba)) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Literal.literalToBytes ba) id := by
  set v := DY.Libsignal.Composed.Refinement.ofByteArray ba
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = litOf v := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]
  have hba : DY.Literal.literalToBytes ba = litOf v := by
    unfold litOf DY.Literal.literalToBytes; congr 1; apply ByteArray.ext
    change ba.data = (v.map UInt8.ofBitVec).toArray
    rw [← Array.toList_inj, List.toList_toArray]
    change ba.data.toList = (ba.data.toList.map UInt8.toBitVec).map UInt8.ofBitVec
    induction ba.data.toList with
    | nil => rfl
    | cons u us ih => exact congrArg (u :: ·) ih
  have hg := ms_pack_lit interp S g { lit := ba }
  change gamma' interp S g (DY.Literal.literalToBytes ba) = _ at hg
  apply termAtR_of_node hid (cs := [])
  · rw [hg]; unfold gLit0 DY.Libsignal.Composed.Refinement.concretizeLit
    change node v (DY.Literal.literalToBytes ba) (DY.Literal.literalToBytes ba) [] = _
    rw [← hbok, hsh, ← hba]
  · intro h; rw [assumedInjective_lit ba] at h; cases h
  · intro _ hc; cases hc

theorem termAtR_rand (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {ts sz id : Nat} (hid : id < dagSize) (hop : opOf id = .rand ts sz)
    (hσ : g.σ ts sz = bytesOf id) :
    TermAtR interp dagSize opOf bytesOf S g pts (randTerm ts sz) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, decide_eq_true_eq] at hbok
  have hsh : dagShape opOf dagSize id = randTerm ts sz := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]
  have hg := ms_pack_random interp S g ⟨ts, sz⟩
  change gamma' interp S g (randTerm ts sz) = _ at hg
  apply termAtR_of_node hid (cs := [])
  · rw [hg]; dsimp only [gRandom, concretizeRandom]
    simp only [hbok, ↓reduceIte, hσ, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro _ hc; cases hc

theorem termAtR_concat (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a b : Bytes} {l r id : Nat} (hid : id < dagSize) (hop : opOf id = .concat l r)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a l)
    (hb : TermAtR interp dagSize opOf bytesOf S g pts b r) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Concat.concat a b) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id =
      DY.Concat.concat (dagShape opOf dagSize l) (dagShape opOf dagSize r) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hg := ms_pack_concat interp S g ⟨a, b⟩
  change gamma' interp S g (DY.Concat.concat a b) = _ at hg
  apply termAtR_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [hg]; unfold gConcat0 DY.Libsignal.Composed.Refinement.concretizeConcat; dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]; rfl
  · intro h; rw [assumedInjective_concat] at h; cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtR_dhPk (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {sk : Bytes} {s id : Nat} (hid : id < dagSize) (hop : opOf id = .dhPk s)
    (hs : TermAtR interp dagSize opOf bytesOf S g pts sk s) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hrok := realOk_of_nodes hNodes hid
  unfold dagNodeRealOk at hrok; rw [hop] at hrok
  have hsh : dagShape opOf dagSize id = DY.DiffieHellman.dhPk (dagShape opOf dagSize s) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hg := ms_pack_dhPk interp S g ⟨sk⟩
  change gamma' interp S g (DY.DiffieHellman.dhPk sk) = _ at hg
  apply termAtR_of_node hid (cs := [gamma' interp S g sk])
  · rw [hg]; unfold gDhPk DY.Libsignal.Composed.Refinement.concretizeDhPk; dsimp only
    rw [hs.2.1, hs.2.2.1, hsh, interp_x25519Pub_of_secretIdx hReal hrok, ← hbok]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact hs.2.2.2 x hxc

theorem termAtR_dh (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : opOf id = .dh pk1_id s2_id)
    (hop_pk1 : opOf pk1_id = .dhPk s1_id)
    (hop_pk2 : opOf pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape opOf dagSize s1_id)
    (hsh2 : sk2 = dagShape opOf dagSize s2_id)
    (hs1 : TermAtR interp dagSize opOf bytesOf S g pts sk1 s1_id)
    (hp1 : TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : TermAtR interp dagSize opOf bytesOf S g pts sk2 s2_id)
    (hp2 : TermAtR interp dagSize opOf bytesOf S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    TermAtR interp dagSize opOf bytesOf S g pts
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hbpk1 := bytesOk_of_nodes hNodes hp1.1
  rw [hop_pk1] at hbpk1; simp only [dagOpBytesRealOk, beq_iff_eq] at hbpk1
  have hbpk2 := bytesOk_of_nodes hNodes hp2.1
  rw [hop_pk2] at hbpk2; simp only [dagOpBytesRealOk, beq_iff_eq] at hbpk2
  have hrok := realOk_of_nodes hNodes hid
  unfold dagNodeRealOk at hrok; rw [hop] at hrok; dsimp only at hrok; rw [hop_pk1] at hrok
  obtain ⟨hrok1, hrok2⟩ := Bool.and_eq_true_iff.mp hrok
  have hsh_pk1 : dagShape opOf dagSize pk1_id =
      DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hp1.1]; simp only [evalDagShapeAux, hop_pk1]; rfl
  have hsh_pk2 : dagShape opOf dagSize pk2_id =
      DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hp2.1]; simp only [evalDagShapeAux, hop_pk2]; rfl
  have hsh_id : dagShape opOf dagSize id =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id))
        (dagShape opOf dagSize s2_id) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]
    change DY.DiffieHellman.dh (dagShape opOf dagSize pk1_id) (dagShape opOf dagSize s2_id) = _
    rw [hsh_pk1]
  by_cases hge : dagShape opOf dagSize s2_id ≤ dagShape opOf dagSize s1_id
  · have heq : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id))
        (dagShape opOf dagSize s2_id) =
        ({ pk := DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id),
           sk := dagShape opOf dagSize s2_id } : DY.DiffieHellman.Dh.SubF Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    have hg := ms_pack_dh interp S g
      ⟨DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id), dagShape opOf dagSize s2_id⟩
    apply termAtR_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id)),
              gamma' interp S g (dagShape opOf dagSize s2_id)])
    · rw [hg]; unfold gDh DY.Libsignal.Composed.Refinement.concretizeDh; dsimp only
      rw [hp1.2.1, hs2.2.1, hp1.2.2.1, hs2.2.2.1, hsh_pk1, hsh,
          interp_x25519Dh_of_hit hReal hrok1, ← hbok]
    · intro _; rw [hop]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp1.2.2.2 x hxc
      · exact hs2.2.2.2 x hxc
  · have heq : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id))
        (dagShape opOf dagSize s2_id) =
        ({ pk := DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id),
           sk := dagShape opOf dagSize s1_id } : DY.DiffieHellman.Dh.SubF Bytes).pack := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hge, ↓reduceIte]
    have hsh := hsh_id.trans heq
    rw [heq]
    have hg := ms_pack_dh interp S g
      ⟨DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id), dagShape opOf dagSize s1_id⟩
    apply termAtR_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id)),
              gamma' interp S g (dagShape opOf dagSize s1_id)])
    · rw [hg]; unfold gDh DY.Libsignal.Composed.Refinement.concretizeDh; dsimp only
      rw [hp2.2.1, hs1.2.1, hp2.2.2.1, hs1.2.2.1, hsh_pk2, hsh, hbpk2,
          interp_x25519Dh_of_hit hReal hrok2, keepOpkLookupDh_comm, ← hbpk1, ← hbok]
    · intro _; rw [hop]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp2.2.2.2 x hxc
      · exact hs1.2.2.2 x hxc

theorem termAtR_kdf (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a b : Bytes} {a_id b_id id : Nat} (hid : id < dagSize) (hop : opOf id = .kdf a_id b_id)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a a_id)
    (hb : TermAtR interp dagSize opOf bytesOf S g pts b b_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hrok := realOk_of_nodes hNodes hid
  unfold dagNodeRealOk at hrok; rw [hop] at hrok
  have hkh : koHmacTabled (bytesOf a_id) (bytesOf b_id) = bytesOf id := beq_iff_eq.mp hrok
  have hsh : dagShape opOf dagSize id =
      DY.KdfExtract.kdfExtract (dagShape opOf dagSize a_id) (dagShape opOf dagSize b_id) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hg := ms_pack_kdf interp S g ⟨a, b⟩
  change gamma' interp S g (DY.KdfExtract.kdfExtract a b) = _ at hg
  apply termAtR_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [hg]; unfold gKdf0 DY.Libsignal.Composed.Refinement.concretizeKdf; dsimp only
    rw [ha.2.1, hb.2.1, hmac_real_eq_koHmacTabled hReal, hkh, ha.2.2.1, hb.2.2.1, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtR_trunc8 (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {a : Bytes} {a_id id : Nat} (hid : id < dagSize) (hop : opOf id = .trunc8 a_id)
    (ha : TermAtR interp dagSize opOf bytesOf S g pts a a_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = DY.Trunc.trunc8 (dagShape opOf dagSize a_id) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hg := ms_pack_trunc interp S g ⟨a⟩
  change gamma' interp S g (DY.Trunc.trunc8 a) = _ at hg
  apply termAtR_of_node hid (cs := [gamma' interp S g a])
  · rw [hg]; unfold gTrunc0 DY.Libsignal.Composed.Refinement.concretizeTrunc; dsimp only
    rw [ha.2.1, ← hbok, ha.2.2.1, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact ha.2.2.2 x hxc

theorem termAtR_symEncPt (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {k iv : Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : TermAtR interp dagSize opOf bytesOf S g pts k k_id)
    (hiv : TermAtR interp dagSize opOf bytesOf S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts)
    (hσ : g.σ ptTs 32 = ptBs)
    (hlen : ptBs.length < 8) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hrok := realOk_of_nodes hNodes hid
  unfold dagNodeRealOk at hrok; rw [hop] at hrok
  obtain ⟨hk_len, hiv_len⟩ := of_decide_eq_true hrok
  have hsh : dagShape opOf dagSize id =
      DY.SymEnc.symEnc (dagShape opOf dagSize k_id) (dagShape opOf dagSize iv_id) (randTerm ptTs 32) := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hgpt := ms_pack_random interp S g ⟨ptTs, 32⟩
  change gamma' interp S g (randTerm ptTs 32) = _ at hgpt
  have hpt_bs : (gamma' interp S g (randTerm ptTs 32)).bytes = ptBs := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]; simp only [Nat.reduceEqDiff, ↓reduceIte, node]; exact hσ
  have hpt_sh : (gamma' interp S g (randTerm ptTs 32)).shape = randTerm ptTs 32 := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]; simp only [Nat.reduceEqDiff, ↓reduceIte, node]; rfl
  have hpt_sm : SafeMemoR interp dagSize opOf bytesOf S g pts (randTerm ptTs 32) :=
    safeMemoR_plaintext hpt_mem (by rw [hσ]; exact hlen)
  have hg := ms_pack_sym interp S g ⟨k, iv, randTerm ptTs 32⟩
  change gamma' interp S g (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) = _ at hg
  apply termAtR_of_node hid
    (cs := [gamma' interp S g k, gamma' interp S g iv, gamma' interp S g (randTerm ptTs 32)])
  · rw [hg]; unfold gSym0 DY.Libsignal.Composed.Refinement.concretizeSym; dsimp only
    rw [hk.2.1, hiv.2.1, hpt_bs, hk.2.2.1, hiv.2.2.1, hpt_sh, hsh,
        interp_aesEnc_eq_n33AesPerm hReal hk_len hiv_len, ← hbok]; rfl
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk.2.2.2 x hxc
    · exact hiv.2.2.2 x hxc
    · exact hpt_sm x hxc

theorem termAtR_trWire (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {rk ct pq : Bytes} {cnt prev : UInt32} {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : TermAtR interp dagSize opOf bytesOf S g pts rk rk_id)
    (hct : TermAtR interp dagSize opOf bytesOf S g pts ct ct_id)
    (hpq : TermAtR interp dagSize opOf bytesOf S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtR interp dagSize opOf bytesOf S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id =
      DY.TrWire.trWireMsg messageVersion (dagShape opOf dagSize rk_id) cnt prev
        (dagShape opOf dagSize ct_id) (dagShape opOf dagSize pq_id)
        { canonicalVariation with fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields } := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have haddr' : g.addr (DY.BytesView.pack (SubF := DY.TrWire.TrWireMsg.SubF)
      ⟨messageVersion, rk, cnt, prev, ct, pq, canonicalVariation⟩) = addr := haddr
  have hg := ms_pack_trWire interp S g ⟨messageVersion, rk, cnt, prev, ct, pq, canonicalVariation⟩
  change gamma' interp S g (trHonestWireMsg rk cnt prev ct pq) = _ at hg
  apply termAtR_of_node hid
    (cs := [gamma' interp S g rk, gamma' interp S g ct, gamma' interp S g pq])
  · rw [hg]; unfold gTrWire0 DY.Libsignal.Composed.Refinement.concretizeTrWire; dsimp only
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

theorem termAtR_kemEncap (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < dagSize) (hop1 : opOf id1 = .kemEncap p_id e_id)
    (hid2 : id2 < dagSize) (hop2 : opOf id2 = .kemSS p_id e_id)
    (hp : TermAtR interp dagSize opOf bytesOf S g pts pk p_id)
    (he : TermAtR interp dagSize opOf bytesOf S g pts e e_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have hbok1 := bytesOk_of_nodes hNodes hid1
  rw [hop1] at hbok1
  simp only [dagOpBytesRealOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok1
  have hbok2 := bytesOk_of_nodes hNodes hid2
  rw [hop2] at hbok2
  simp only [dagOpBytesRealOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbok2
  have hrok1 := realOk_of_nodes hNodes hid1
  unfold dagNodeRealOk at hrok1; rw [hop1] at hrok1
  obtain ⟨hpk_b, he_b⟩ := Bool.and_eq_true_iff.mp hrok1
  have hpk_eq : bytesOf p_id = compKyberPk := beq_iff_eq.mp hpk_b
  have hp_g : gamma interp S g pk = bytesOf p_id := hp.2.1
  have he_g : gamma interp S g e = bytesOf e_id := he.2.1
  have helen : (gamma interp S g e).length = 32 := by rw [he_g, hbok1.1]
  have henc_ko := interp_kyberEncaps_real_ko hReal hpk_eq he_b
  have hsh1 : dagShape opOf dagSize id1 =
      ({ pk := dagShape opOf dagSize p_id, entropy := dagShape opOf dagSize e_id } :
        DY.PQKem.Encap.SubF Bytes).pack := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid1]; simp only [evalDagShapeAux, hop1]; rfl
  have hsh2 : dagShape opOf dagSize id2 =
      ({ pk := dagShape opOf dagSize p_id, entropy := dagShape opOf dagSize e_id } :
        DY.PQKem.SharedSecret.SubF Bytes).pack := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid2]; simp only [evalDagShapeAux, hop2]; rfl
  constructor
  · apply termAtR_of_node hid1 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [gamma'_kemEncap_of_len32 (i := interp) (S := S) (g := g) helen]
      rw [hp_g, he_g, henc_ko, Option.getD_some, ← hbok1.2, hp.2.2.1, he.2.2.1, hsh1]
    · intro _; rw [hop1]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc
  · apply termAtR_of_node hid2 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [gamma'_kemSS_of_len32 (i := interp) (S := S) (g := g) helen]
      rw [hp_g, he_g, henc_ko, Option.getD_some, ← hbok2.2, hp.2.2.1, he.2.2.1, hsh2]
    · intro _; rw [hop2]; rfl
    · intro c hc x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc

theorem termAtR_of_opaque (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {b : Bytes} {v : HwBytes} {id : Nat} (hid : id < dagSize) (hop : opOf id = .lit v)
    (hbs : (gamma' interp S g b).bytes = v)
    (hsh_b : (gamma' interp S g b).shape = litOf v)
    (hsm : SafeMemoR interp dagSize opOf bytesOf S g pts b) :
    TermAtR interp dagSize opOf bytesOf S g pts b id := by
  have hbok := bytesOk_of_nodes hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesRealOk, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = litOf v := by
    rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, hbs.trans hbok.symm, hsh_b.trans hsh.symm, hsm⟩

theorem safeMemoR_kemPk {sk : Bytes}
    (hsk : SafeMemoR interp dagSize opOf bytesOf S g pts sk) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.PQKem.kemPk sk) := memoOK_kemPk hsk

theorem safeMemoR_spqrInit {k p : Bytes}
    (hk : SafeMemoR interp dagSize opOf bytesOf S g pts k)
    (hp : SafeMemoR interp dagSize opOf bytesOf S g pts p) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrInit k p) := memoOK_spqrInit hk hp

theorem safeMemoR_recvSt {st msg : Bytes}
    (hst : SafeMemoR interp dagSize opOf bytesOf S g pts st)
    (hmsg : SafeMemoR interp dagSize opOf bytesOf S g pts msg) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (recvSt st msg) :=
  memoOK_spqrRecvState_pack hst hmsg

theorem safeMemoR_spqrSend {st coins : Bytes}
    (hst : SafeMemoR interp dagSize opOf bytesOf S g pts st)
    (hc : SafeMemoR interp dagSize opOf bytesOf S g pts coins) :
    SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).1 ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨memoOK_spqrSendState hst hc, ?_, memoOK_spqrSendMsg hst hc⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · next authKey params hx =>
    have hst' := hst; rw [hx] at hpv; rw [← hpv] at hst'
    obtain ⟨ha, hp⟩ := memoOK_spqrInit_elim (s := ⟨authKey, params⟩) hst'
    refine memoOK_spqrChainKey ha hp ?_
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact safeMemoR_lit_short (by decide)
    | some d => cases d <;> exact safeMemoR_lit_short (by decide)
  · exact memoOK_spqrSendKey_pack hst hc

theorem termAtR_computeMac (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {mk pIk mIk w : Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < dagSize ∧ opOf c1_id = .concat mIk_id w_id)
    (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat pIk_id c1_id)
    (hh : h_id < dagSize ∧ opOf h_id = .kdf mk_id c2_id)
    (ht : t_id < dagSize ∧ opOf t_id = .trunc8 h_id)
    (hmk : TermAtR interp dagSize opOf bytesOf S g pts mk mk_id)
    (hpIk : TermAtR interp dagSize opOf bytesOf S g pts pIk pIk_id)
    (hmIk : TermAtR interp dagSize opOf bytesOf S g pts mIk mIk_id)
    (hw : TermAtR interp dagSize opOf bytesOf S g pts w w_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (computeMac mk pIk mIk w) t_id := by
  unfold computeMac hmac
  exact termAtR_trunc8 hNodes ht.1 ht.2
    (termAtR_kdf hReal hNodes hh.1 hh.2 hmk
      (termAtR_concat hNodes hc2.1 hc2.2 hpIk
        (termAtR_concat hNodes hc1.1 hc1.2 hmIk hw)))

theorem termAtR_trMsgKeys (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeRealFullOk opOf bytesOf i = true)
    {salt seed : Bytes}
    {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : TermAtR interp dagSize opOf bytesOf S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : TermAtR interp dagSize opOf bytesOf S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : TermAtR interp dagSize opOf bytesOf S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < dagSize ∧ opOf prk_id = .kdf salt_id seed_id)
    (hck : ck_id < dagSize ∧ opOf ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat ck_id info2_id)
    (hmk : mk_id < dagSize ∧ opOf mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < dagSize ∧ opOf c3_id = .concat mk_id info3_id)
    (hiv : iv_id < dagSize ∧ opOf iv_id = .kdf prk_id c3_id)
    (hsalt : TermAtR interp dagSize opOf bytesOf S g pts salt salt_id)
    (hseed : TermAtR interp dagSize opOf bytesOf S g pts seed seed_id) :
    TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
      TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).macKey mk_id ∧
      TermAtR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := termAtR_kdf hReal hNodes hprk.1 hprk.2 hsalt hseed
  have tck := termAtR_kdf hReal hNodes hck.1 hck.2 tprk hi1
  have tmk := termAtR_kdf hReal hNodes hmk.1 hmk.2 tprk
    (termAtR_concat hNodes hc2.1 hc2.2 tck hi2)
  have tiv := termAtR_kdf hReal hNodes hiv.1 hiv.2 tprk
    (termAtR_concat hNodes hc3.1 hc3.2 tmk hi3)
  exact ⟨tck, tmk, tiv⟩

theorem safeMemoR_trialTerms {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoR interp dagSize opOf bytesOf S g pts t)
    (hct : SafeMemoR interp dagSize opOf bytesOf S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).cipherKey ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).macKey ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts (trMsgKeys salt seed).iv ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts
        (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoR interp dagSize opOf bytesOf S g pts t := by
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
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey
            (trMsgKeys salt seed).iv msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht; simp only [Option.toList, List.mem_singleton] at ht; subst ht
          exact safeMemoR_symDec hdec hct

end Combinators

/-! ## 3. `SafeMemo2R`, `not_memoCollisionOn_of_safeMemo2R`, and `TRState` Serialization -/

section StateSafe

variable {interp : ExternInterpretation}
variable {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}

def SafeMemo2R (interp : ExternInterpretation) (dagSize : Nat)
    (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry2 dagSize opOf bytesOf pts) b

theorem safeMemoR_toSafeMemo2R {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {b : Bytes} (h : SafeMemoR interp dagSize opOf bytesOf S g pts b) :
    SafeMemo2R interp dagSize opOf bytesOf S g pts b := by
  intro x hx
  rcases h x hx with hpt | ⟨hnai, hlt | ⟨_, hd⟩⟩ | hdag
  · exact Or.inl hpt
  · exact Or.inr (Or.inl ⟨hnai, Or.inl hlt⟩)
  · refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨x.2.2.take (x.2.2.length - 2), ?_⟩⟩)
    rw [← hd, List.take_append_drop]
  · exact Or.inr (Or.inr hdag)

theorem not_memoCollisionOn_of_safeMemo2R
    (hNodes : ∀ id < dagSize, dagNodeRealFullOk opOf bytesOf id = true)
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      ((opOf id₁).isAI = true ∨ (opOf id₂).isAI = true) →
      bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hNo0100 : ∀ {id : Nat}, id < dagSize → (opOf id).isAI = true →
      ¬ ([0x01#8, 0x00#8] <:+ bytesOf id))
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List Bytes}
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemo2R interp dagSize opOf bytesOf S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemo2R interp dagSize opOf bytesOf S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : SafeEntry2 dagSize opOf bytesOf pts x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntry2 dagSize opOf bytesOf pts x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  have hAiLen : ∀ {id : Nat}, id < dagSize → (opOf id).isAI = true → 8 ≤ (bytesOf id).length := by
    intro id hid hai
    have hn := hNodes id hid; unfold dagNodeRealFullOk at hn
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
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
    · have hai₂' : (opOf id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁
      · have h8 := hAiLen hid₂ hai₂'; rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁; exact hNo0100 hid₂ hai₂' hsfx₁
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, _hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · have h8 := hAiLen hid₁ (hai₁ (hpt₂ hm₂).2.1)
      rw [← hbytes, hb₁] at hlen₂; omega
    · have hai₁' : (opOf id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases _hni₂ with hlt₂ | hsfx₂
      · have h8 := hAiLen hid₁ hai₁'; rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂; exact hNo0100 hid₁ hai₁' hsfx₂
    · have hor : (opOf id₁).isAI = true ∨ (opOf id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := hNoColl id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq
      exact hsh (hsh₁.trans hsh₂.symm)

private theorem gamma_concat_any (S : OpaqueSymbolSemantics) (g : Ghost) (a b : Bytes) :
    gamma interp S g (DY.Concat.concat a b) = gamma interp S g a ++ gamma interp S g b := by
  have hg := ms_pack_concat interp S g ⟨a, b⟩
  change gamma' interp S g (DY.Concat.concat a b) = _ at hg
  unfold gamma; rw [hg]; rfl

private theorem gamma_lit_ba (S : OpaqueSymbolSemantics) (g : Ghost) (ba : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes ba) =
      DY.Libsignal.Composed.Refinement.ofByteArray ba := by
  have hg := ms_pack_lit interp S g { lit := ba }
  change gamma' interp S g (DY.Literal.literalToBytes ba) = _ at hg
  unfold gamma; rw [hg]; rfl

private theorem safeMemoR_bool_serialize {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      SafeMemoR interp dagSize opOf bytesOf S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := bool_serialize_singleton b
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact safeMemoR_lit_short (by omega)

private theorem safeMemoR_slowNat_serialize {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} :
    ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      SafeMemoR interp dagSize opOf bytesOf S g pts u
  | 0, u, hu => by rw [slowNat_serialize_zero] at hu; exact safeMemoR_bool_serialize false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    rcases hu with hu | hu
    · exact safeMemoR_bool_serialize true u hu
    · exact safeMemoR_slowNat_serialize n u hu

private theorem safeMemoR_slowString_party {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize p,
      SafeMemoR interp dagSize opOf bytesOf S g pts u := by
  rw [slowString_serialize_eq]; intro u hu; rw [List.mem_append] at hu
  rcases hu with hu | hu
  · exact safeMemoR_slowNat_serialize p.utf8ByteSize u hu
  · rw [List.mem_singleton] at hu; subst hu
    rcases hp with rfl | rfl
    · exact safeMemoR_lit_short (by rw [alice_utf8_sizes.2]; omega)
    · exact safeMemoR_lit_short (by rw [bob_utf8_sizes.2]; omega)

private theorem safeMemoR_uint32_serialize {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      SafeMemoR interp dagSize opOf bytesOf S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := uint32_serialize_singleton x
  rw [heq]; intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact safeMemoR_lit_short (by omega)

private theorem memo_concat_cases {S : OpaqueSymbolSemantics} {g : Ghost} {a b : Bytes}
    {x : Bytes × Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧ x.2.2 = gamma interp S g a ++ gamma interp S g b) ∨
    x ∈ (gamma' interp S g a).memo ∨
    x ∈ (gamma' interp S g b).memo := by
  unfold gamma' at hx
  rw [show DY.Concat.concat a b = ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF Bytes).pack from rfl,
    DY.Bytes.rec_eq gConcat0 (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hx
  dsimp only [gConcat0, DY.Libsignal.Composed.Refinement.concretizeConcat, node] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxa | hxb
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl hxa)
  · exact Or.inr (Or.inr hxb)

private theorem safeMemo2R_concatPrefixes_suffix {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} :
    ∀ (ps : List Bytes) {s : Bytes},
      (∀ p ∈ ps, SafeMemo2R interp dagSize opOf bytesOf S g pts p) →
      SafeMemo2R interp dagSize opOf bytesOf S g pts s →
      [0x01#8, 0x00#8] <:+ gamma interp S g s →
      SafeMemo2R interp dagSize opOf bytesOf S g pts (_root_.Comparse.concatPrefixes ps s) ∧
        [0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], s, _, hs, hsfx => by rw [concatPrefixes_nil]; exact ⟨hs, hsfx⟩
  | p :: ps, s, hps, hs, hsfx => by
    rw [concatPrefixes_cons]
    obtain ⟨ih_sm, pfx, hpfx⟩ := safeMemo2R_concatPrefixes_suffix ps
      (fun q hq => hps q (List.mem_cons_of_mem p hq)) hs hsfx
    have hsfx_new :
        [0x01#8, 0x00#8] <:+
          gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) := by
      rw [gamma_concat_any]
      exact ⟨gamma interp S g p ++ pfx, by rw [List.append_assoc, hpfx]⟩
    refine ⟨?_, hsfx_new⟩
    intro x hx
    rcases memo_concat_cases hx with ⟨hx1, hx2⟩ | hxp | hxr
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat_any]; exact hsfx_new
    · exact hps p List.mem_cons_self x hxp
    · exact ih_sm x hxr

private theorem bool_ser_false :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false =
      [litByte 0] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head false; exact heq

private theorem bool_ser_true :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true =
      [litByte 1] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head true; exact heq

private theorem slowNat_pos_split :
    ∀ (r : Nat),
      ∃ mid : List Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (r + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 =>
    ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_true, bool_ser_false]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

theorem safeMemo2R_recvTail {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemo2R interp dagSize opOf bytesOf S g pts (recvTailTerm c) ∧
      [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split (c.rIdx - 1)
  have temp_sm : SafeMemoR interp dagSize opOf bytesOf S g pts
      (_root_.Comparse.BytesLike.empty : Bytes) :=
    safeMemoR_lit_short (ba := ByteArray.empty) (by decide)
  have tb0_sm : SafeMemoR interp dagSize opOf bytesOf S g pts (litByte 0) :=
    safeMemoR_lit_short (ba := ⟨#[0]⟩) (by decide)
  have tb1_sm : SafeMemoR interp dagSize opOf bytesOf S g pts (litByte 1) :=
    safeMemoR_lit_short (ba := ⟨#[1]⟩) (by decide)
  set s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat_any]
    change gamma interp S g (DY.Literal.literalToBytes ⟨#[0]⟩) ++
      gamma interp S g (DY.Literal.literalToBytes ByteArray.empty) = [0x00#8]
    rw [gamma_lit_ba, gamma_lit_ba]; rfl
  have hs0_sm : SafeMemo2R interp dagSize opOf bytesOf S g pts s0 := by
    intro x hx
    rcases memo_concat_cases hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2, ← gamma_concat_any, hs0_g]; decide
    · exact safeMemoR_toSafeMemo2R tb0_sm x hxa
    · exact safeMemoR_toSafeMemo2R temp_sm x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]; rw [gamma_concat_any]
    change gamma interp S g (DY.Literal.literalToBytes ⟨#[1]⟩) ++ gamma interp S g s0 = _
    rw [gamma_lit_ba, hs0_g]; rfl
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : SafeMemo2R interp dagSize opOf bytesOf S g pts s1 := by
    intro x hx
    rcases memo_concat_cases hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat_any]; exact hs1_sfx
    · exact safeMemoR_toSafeMemo2R tb1_sm x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++ mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine safeMemo2R_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact safeMemoR_toSafeMemo2R (safeMemoR_uint32_serialize c.index u hu32)
  · have hsn : u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx := by
      rw [hr_eq, hmid]; exact List.mem_append_left _ hmid_u
    exact safeMemoR_toSafeMemo2R (safeMemoR_slowNat_serialize c.rIdx u hsn)

private theorem mem_of_getLast? {α : Type} : ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: y :: zs, a, h => List.mem_cons_of_mem x (mem_of_getLast? h)

theorem safeMemo2R_trState_of_dr {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoR interp dagSize opOf bytesOf S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoR interp dagSize opOf bytesOf S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoR interp dagSize opOf bytesOf S g pts c.ratchetKey ∧
      SafeMemoR interp dagSize opOf bytesOf S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemo2R interp dagSize opOf bytesOf S g pts (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hrecv_eq, hlast]
  obtain ⟨htail_sm2, pfx_tail, htail_sfx⟩ :=
    safeMemo2R_recvTail (interp := interp) (dagSize := dagSize) (opOf := opOf)
      (bytesOf := bytesOf) (S := S) (g := g) (pts := pts) hrIdx
  have hck_sm : SafeMemoR interp dagSize opOf bytesOf S g pts cLast.chainKey :=
    (hrecv cLast (mem_of_getLast? hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm2 : SafeMemo2R interp dagSize opOf bytesOf S g pts u := by
      unfold trStateProxyRoots at hu
      rw [hanchor, hpart] at hu; dsimp only at hu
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
      · exact safeMemoR_toSafeMemo2R (safeMemoR_bool_serialize true u h1)
      · exact safeMemoR_toSafeMemo2R (safeMemoR_bool_serialize false u h2)
      · exact safeMemoR_toSafeMemo2R (safeMemoR_slowString_party hp_party u h3)
      · exact safeMemoR_toSafeMemo2R (safeMemoR_slowString_party hp_peer u h4)
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
          exact safeMemoR_toSafeMemo2R (hcore _ (by simp))
      · exact safeMemoR_toSafeMemo2R (safeMemoR_uint32_serialize ls.state.ns u h6)
      · exact safeMemoR_toSafeMemo2R (safeMemoR_uint32_serialize ls.state.pn u h7)
      · subst h8; exact safeMemoR_toSafeMemo2R (hcore _ (by simp))
      · exact safeMemoR_toSafeMemo2R (safeMemoR_slowNat_serialize ls.state.rIdx u h9)
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact safeMemoR_toSafeMemo2R hspqr
        · exact safeMemoR_toSafeMemo2R (safeMemoR_lit_short (ba := ByteArray.empty) (by decide))
        · exact safeMemoR_toSafeMemo2R hck_sm
        · exact htail_sm2
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact safeMemoR_toSafeMemo2R (hrecv c hc_mem).1
        · exact safeMemoR_toSafeMemo2R (hrecv c hc_mem).2
        · exact safeMemoR_toSafeMemo2R (safeMemoR_uint32_serialize c.index u hidx)
        · exact safeMemoR_toSafeMemo2R (safeMemoR_slowNat_serialize c.rIdx u hridx)
    exact hu_sm2 x hmx
  · rw [hanchor] at hsp; dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai,
      Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

end StateSafe

/-! ## 4. Shapes & Pinning `pqMsg` from `encMsg` Bytes Given `ct` -/

theorem spqrSend_shapesR (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (spqr coins : Bytes) :
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.1).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.1) ∧
    (gamma' interp S g (DY.Spqr.spqrSend spqr coins).2.2).shape =
      litOf (gamma interp S g (DY.Spqr.spqrSend spqr coins).2.2) := by
  unfold DY.Spqr.spqrSend; dsimp only
  split
  · constructor
    · unfold gamma gamma'; dsimp only [DY.Spqr.spqrChainKey]
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrChainKey S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]; rfl
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]; rfl
  · constructor
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendKey S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]; rfl
    · unfold gamma gamma'
      rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSpqrSendMsg S)
        (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]; rfl

private theorem length_toBEBytes4_flatMap_bs :
    ∀ l : List (BitVec 32), (l.flatMap (ByteSpecs.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, length_toBEBytes4_flatMap_bs ws,
      List.length_cons]
    have h4 : (ByteSpecs.toBEBytes 4 w).length = 4 := by simp [ByteSpecs.toBEBytes]
    omega

private theorem length_byteSpecs_hmacWith
    (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState) (key data : HwBytes) :
    (ByteSpecs.hmacWith F key data).length = 32 := by
  unfold ByteSpecs.hmacWith ByteSpecs.sha256With
  rw [length_toBEBytes4_flatMap_bs, List.Vector.toList_length]

theorem encMsg_pins_pqMsg_of_ct {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {coins pq pt : Bytes}
    {rk₀ addr₀ pqm₀ ct₀ wire₀ mac₀ : HwBytes}
    (hmsg : gamma interp S g (encMsg st coins pq pt) = wire₀ ++ mac₀)
    (hmac_len : mac₀.length = 8)
    (hrk : gamma interp S g (dhPk st.dhs) = rk₀)
    (hct : gamma interp S g
      (DY.SymEnc.symEnc (trMsgKeys pq (kdfCk st.cks).2).cipherKey
        (trMsgKeys pq (kdfCk st.cks).2).iv pt) = ct₀)
    (haddr : g.addr
      (trHonestWireMsg (dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc (trMsgKeys pq (kdfCk st.cks).2).cipherKey
          (trMsgKeys pq (kdfCk st.cks).2).iv pt)
        (DY.Spqr.spqrSend st.spqr coins).2.2) = addr₀)
    (hwire₀ : trWireBytes addr₀ canonicalVariation
      { version := messageVersion.toNat, ratchetKey := rk₀, counter := st.ns.toNat,
        previousCounter := st.pn.toNat, ciphertext := ct₀ } pqm₀ = wire₀)
    (hwire₀_lt : wire₀.length < 2048) :
    gamma interp S g (DY.Spqr.spqrSend st.spqr coins).2.2 = pqm₀ := by
  set pqm := (DY.Spqr.spqrSend st.spqr coins).2.2
  set keys := trMsgKeys pq (kdfCk st.cks).2
  set wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv pt) pqm
  unfold encMsg at hmsg
  have hcat := ms_pack_concat interp S g ⟨wire, computeMac keys.macKey st.myIk st.peerIk wire⟩
  change gamma' interp S g (DY.Concat.concat wire (computeMac keys.macKey st.myIk st.peerIk wire)) = _ at hcat
  have hgcat : gamma interp S g (DY.Concat.concat wire (computeMac keys.macKey st.myIk st.peerIk wire)) =
      gamma interp S g wire ++ gamma interp S g (computeMac keys.macKey st.myIk st.peerIk wire) := by
    unfold gamma; rw [hcat]; rfl
  rw [hgcat] at hmsg
  have hgmac_len :
      (gamma interp S g (computeMac keys.macKey st.myIk st.peerIk wire)).length = 8 := by
    unfold computeMac hmac
    have htr := ms_pack_trunc interp S g
      ⟨DY.KdfExtract.kdfExtract keys.macKey (DY.Concat.concat st.myIk (DY.Concat.concat st.peerIk wire))⟩
    change gamma' interp S g (DY.Trunc.trunc8 _) = _ at htr
    have hkd := ms_pack_kdf interp S g
      ⟨keys.macKey, DY.Concat.concat st.myIk (DY.Concat.concat st.peerIk wire)⟩
    change gamma' interp S g (DY.KdfExtract.kdfExtract _ _) = _ at hkd
    unfold gamma
    rw [htr]
    dsimp only [gTrunc0, DY.Libsignal.Composed.Refinement.concretizeTrunc, node]
    rw [hkd]
    dsimp only [gKdf0, DY.Libsignal.Composed.Refinement.concretizeKdf, node]
    rw [List.length_take, length_byteSpecs_hmacWith]
    decide
  obtain ⟨hwire_eq, _⟩ := append_inj_right_len hmsg (hgmac_len.trans hmac_len.symm)
  have hgw : gamma interp S g wire =
      trWireBytes addr₀ canonicalVariation
        { version := messageVersion.toNat, ratchetKey := rk₀, counter := st.ns.toNat,
          previousCounter := st.pn.toNat, ciphertext := ct₀ }
        (gamma interp S g pqm) := by
    have hg := ms_pack_trWire interp S g
      ⟨messageVersion, dhPk st.dhs, st.ns, st.pn,
       DY.SymEnc.symEnc keys.cipherKey keys.iv pt, pqm, canonicalVariation⟩
    change gamma' interp S g wire = _ at hg
    have haddr' : g.addr (DY.BytesView.pack (SubF := DY.TrWire.TrWireMsg.SubF)
      ⟨messageVersion, dhPk st.dhs, st.ns, st.pn,
       DY.SymEnc.symEnc keys.cipherKey keys.iv pt, pqm, canonicalVariation⟩) = addr₀ := haddr
    unfold gamma
    rw [hg]; dsimp only [gTrWire0, concretizeTrWire, node]
    rw [haddr']
    change trWireBytes addr₀ canonicalVariation
      { version := messageVersion.toNat,
        ratchetKey := gamma interp S g (dhPk st.dhs),
        counter := st.ns.toNat,
        previousCounter := st.pn.toNat,
        ciphertext := gamma interp S g (DY.SymEnc.symEnc keys.cipherKey keys.iv pt) }
      (gamma interp S g pqm) = _
    rw [hrk, hct]; rfl
  exact trWireBytes_canonical_pq_inj (hwire₀.symm ▸ hwire₀_lt)
    (hgw.symm.trans (hwire_eq.trans hwire₀.symm))

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.DagDefsReal
