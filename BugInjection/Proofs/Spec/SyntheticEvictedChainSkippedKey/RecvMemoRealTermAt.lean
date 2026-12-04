/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoCombinators -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.Common443.CompC2KdfInjRest
import DY.Bytes.Basic
import DY.ALaCarte.Basic

/-!
# Real-Primitive `TermAtReal` and `SafeMemoReal` Combinators

Generalizes `RecvMemoCombinators` and `RecvMemoTermAt` from `evictedI0` to an arbitrary
`interp : ExternInterpretation` satisfying `ExternContractsHoldCli interp` and
`RealPrimsMatch interp` over `(dagSize, dagOp, dagBytesReal)`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt

open DY
open scoped DY.Libsignal.Composed
open CryptoGames.MLKEM (kyber1024Encaps kyber1024EncapsVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Refinement (canonicalVariation x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg computeMac hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac lit litByte messageVersion
   trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost OpaqueSymbolSemantics TrialCtx assumedInjective clamp concretizeAll
   concretizeKemEncap concretizeKemSS concretizeRandom gRandom gamma gamma' litOf node ofByteArray
   randTerm trWireBytes trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo
  (MemoOK memoOK_kemPk memoOK_spqrChainKey memoOK_spqrInit memoOK_spqrInit_elim memoOK_spqrSendKey_pack
   memoOK_spqrSendMsg memoOK_spqrSendState)
open Symbolic.BugInjection.Proofs.Common443.CompC2KdfInjRest
  (assumedInjective_concat assumedInjective_trWire)
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown
  (assumedInjective_lit memoOK_symEnc_elim)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_lit ms_pack_random)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (leBytesFast_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_litOf gamma'_literalToBytes gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8
   hmacSha256Fast interp_x25519Dh_real interp_x25519Pub_real x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs
  (DagOp evalDagShapeAux)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs
  (dagNodeOkReal dagOpBytesOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDh
  (lookupRealDagAes_sound lookupRealDagDh_sound lookupRealDagDhPk_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators
  (SafeEntry dagShape dagShape_unfold)

public section

set_option autoImplicit false

/-- Every memo entry of `b` under `(interp, S, g)` satisfies `SafeEntry dagSize opOf bytesOf pts`. -/
@[expose] def SafeMemoReal (dagSize : Nat) (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry dagSize opOf bytesOf pts) b

/-- Witnesses that `b` evaluates under `(interp, S, g)` to DAG node `id` and satisfies `SafeMemoReal`. -/
@[expose] def TermAtReal (dagSize : Nat) (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List Bytes) (b : Bytes) (id : Nat) : Prop :=
  id < dagSize ∧
  (gamma' interp S g b).bytes = bytesOf id ∧
  (gamma' interp S g b).shape = dagShape opOf dagSize id ∧
  SafeMemoReal dagSize opOf bytesOf interp S g pts b

theorem TermAtReal.safeMemo {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtReal dagSize opOf bytesOf interp S g pts b id) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts b :=
  h.2.2.2

theorem TermAtReal.gamma_eq {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {b : Bytes} {id : Nat}
    (h : TermAtReal dagSize opOf bytesOf interp S g pts b id) :
    gamma interp S g b = bytesOf id :=
  h.2.1

section Combinators

variable {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
variable {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}

theorem safeMemoReal_plaintext {ts : Nat}
    (hmem : randTerm ts 32 ∈ pts)
    (hlen : (g.σ ts 32).length < 8) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (randTerm ts 32) := by
  intro x hx
  unfold randTerm at hx
  rw [ms_pack_random interp S g ⟨ts, 32⟩] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  simp only [Nat.reduceEqDiff, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  exact Or.inl ⟨hmem, hlen⟩

theorem safeMemoReal_symDec {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m)
    (hct : SafeMemoReal dagSize opOf bytesOf interp S g pts ct) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts m := by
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

theorem safeMemoReal_lit_short {ba : ByteArray} (hlen : ba.size < 8) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.Literal.literalToBytes ba) := by
  intro x hx
  have hg := ms_pack_lit interp S g ⟨ba⟩
  change gamma' interp S g (DY.Literal.literalToBytes ba) = _ at hg
  rw [hg] at hx
  unfold DY.Libsignal.Composed.Refinement.gLit0 DY.Libsignal.Composed.Refinement.concretizeLit node at hx
  simp only [List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  refine Or.inr (Or.inl ⟨assumedInjective_lit ba, Or.inl ?_⟩)
  dsimp only [ofByteArray]
  rw [List.length_map, Array.length_toList]
  exact hlen

theorem safeMemoReal_randTerm_zero (ts : Nat) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (randTerm ts 0) := by
  intro x hx
  have hg := ms_pack_random interp S g ⟨ts, 0⟩
  change gamma' interp S g (randTerm ts 0) = _ at hg
  rw [hg] at hx
  dsimp only [gRandom, concretizeRandom] at hx
  simp only [↓reduceIte] at hx
  cases hx

private theorem topo_of_nodes_real (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true) :
    ∀ i < dagSize, (opOf i).childrenLt i = true := by
  intro i hi
  have h := hNodes i hi
  unfold dagNodeOkReal at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

private theorem bytesOk_of_nodes_real (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {id : Nat} (hid : id < dagSize) :
    dagOpBytesOkReal bytesOf id (opOf id) = true := by
  have h := hNodes id hid
  unfold dagNodeOkReal at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

private theorem termAtReal_of_node {b : Bytes} {id : Nat} {cs : List ConcretizedTerm}
    (hid : id < dagSize)
    (hg : gamma' interp S g b = node (bytesOf id) b (dagShape opOf dagSize id) cs)
    (hai : assumedInjective b = true → (opOf id).isAI = true)
    (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, SafeEntry dagSize opOf bytesOf pts x) :
    TermAtReal dagSize opOf bytesOf interp S g pts b id := by
  refine ⟨hid, by rw [hg]; rfl, by rw [hg]; rfl, ?_⟩
  intro x hx
  rw [hg] at hx
  simp only [node, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨c, hc, hxc⟩
  · exact Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)
  · exact hcs c hc x hxc

theorem termAtReal_lit (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {ba : ByteArray} {id : Nat} (hid : id < dagSize)
    (hop : opOf id = .lit (ofByteArray ba)) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.Literal.literalToBytes ba) id := by
  set v := ofByteArray ba
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = litOf v := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]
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
  · rw [gamma'_literalToBytes]
    change node v (DY.Literal.literalToBytes ba) (DY.Literal.literalToBytes ba) [] = _
    rw [← hbok, hsh, ← hba]
  · intro h; rw [assumedInjective_lit ba] at h; cases h
  · intro _ hc; cases hc

theorem termAtReal_litOf (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {v : HwBytes} {id : Nat} (hid : id < dagSize) (hop : opOf id = .lit v) :
    TermAtReal dagSize opOf bytesOf interp S g pts (litOf v) id := by
  have hv_aux : ∀ l : HwBytes, (l.map UInt8.ofBitVec).map UInt8.toBitVec = l := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  let ba := ByteArray.mk (v.map UInt8.ofBitVec).toArray
  have hv : ofByteArray ba = v := hv_aux v
  exact termAtReal_lit hNodes hid (hop.trans (congrArg DagOp.lit hv.symm))

theorem randTerm_eq_dagShape_real (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {ts sz id : Nat} (hid : id < dagSize) (hop : opOf id = .rand ts sz) :
    randTerm ts sz = dagShape opOf dagSize id := by
  rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]

theorem termAtReal_rand (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {ts sz id : Nat} (hid : id < dagSize) (hop : opOf id = .rand ts sz)
    (hσ : g.σ ts sz = bytesOf id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (randTerm ts sz) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, decide_eq_true_eq] at hbok
  have hsh : dagShape opOf dagSize id = randTerm ts sz := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]
  have hg := ms_pack_random interp S g ⟨ts, sz⟩
  change gamma' interp S g (randTerm ts sz) = _ at hg
  apply termAtReal_of_node hid (cs := [])
  · rw [hg]; dsimp only [gRandom, concretizeRandom]
    simp only [hbok, ↓reduceIte, hσ, hsh]; rfl
  · intro _; rw [hop]; rfl
  · intro _ hc; cases hc

theorem termAtReal_concat (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {a b : Bytes} {l r id : Nat} (hid : id < dagSize) (hop : opOf id = .concat l r)
    (ha : TermAtReal dagSize opOf bytesOf interp S g pts a l)
    (hb : TermAtReal dagSize opOf bytesOf interp S g pts b r) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.Concat.concat a b) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id =
      DY.Concat.concat (dagShape opOf dagSize l) (dagShape opOf dagSize r) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_concat]; dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro h; rw [assumedInjective_concat] at h; cases h
  · intro c hc x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtReal_dhPk (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {sk : Bytes} {s id : Nat} (hid : id < dagSize) (hop : opOf id = .dhPk s)
    (hs : TermAtReal dagSize opOf bytesOf interp S g pts sk s) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.DiffieHellman.dhPk sk) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok
  simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  obtain ⟨hs_len32, hpk_out⟩ := lookupRealDagDhPk_sound hbok
  have hsk_len : (gamma interp S g sk).length = 32 := by rw [hs.gamma_eq]; exact hs_len32
  have hsh : dagShape opOf dagSize id = DY.DiffieHellman.dhPk (dagShape opOf dagSize s) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g sk])
  · rw [gamma'_dhPk_real S g hReal hsk_len]; dsimp only
    rw [hs.2.1, hs.2.2.1, hsh, hpk_out]
  · intro _; rw [hop]; rfl
  · intro c hc x hxc
    simp only [List.mem_singleton] at hc; subst hc
    exact hs.2.2.2 x hxc

theorem termAtReal_dh (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : opOf id = .dh pk1_id s2_id)
    (hop_pk1 : opOf pk1_id = .dhPk s1_id)
    (hop_pk2 : opOf pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape opOf dagSize s1_id)
    (hsh2 : sk2 = dagShape opOf dagSize s2_id)
    (hs1 : TermAtReal dagSize opOf bytesOf interp S g pts sk1 s1_id)
    (hp1 : TermAtReal dagSize opOf bytesOf interp S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : TermAtReal dagSize opOf bytesOf interp S g pts sk2 s2_id)
    (hp2 : TermAtReal dagSize opOf bytesOf interp S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk1) sk2) id := by
  subst hsh1 hsh2
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  obtain ⟨hs2_len32, hpk1_len32, hdh_out⟩ := lookupRealDagDh_sound hbok
  have hbpk1_raw := bytesOk_of_nodes_real hNodes hp1.1
  rw [hop_pk1] at hbpk1_raw
  simp only [dagOpBytesOkReal, beq_iff_eq] at hbpk1_raw
  obtain ⟨hs1_len32, hpk1_out⟩ := lookupRealDagDhPk_sound hbpk1_raw
  have hbpk2_raw := bytesOk_of_nodes_real hNodes hp2.1
  rw [hop_pk2] at hbpk2_raw
  simp only [dagOpBytesOkReal, beq_iff_eq] at hbpk2_raw
  obtain ⟨hs2_len32', hpk2_out⟩ := lookupRealDagDhPk_sound hbpk2_raw
  have hsh_pk1 : dagShape opOf dagSize pk1_id = DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hp1.1]; simp only [evalDagShapeAux, hop_pk1]; rfl
  have hsh_pk2 : dagShape opOf dagSize pk2_id = DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hp2.1]; simp only [evalDagShapeAux, hop_pk2]; rfl
  have hsh_id : dagShape opOf dagSize id =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id))
        (dagShape opOf dagSize s2_id) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]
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
    have hpk1_g : (gamma interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id))).length = 32 := by
      rw [hp1.gamma_eq]; exact hpk1_len32
    have hs2_g : (gamma interp S g (dagShape opOf dagSize s2_id)).length = 32 := by
      rw [hs2.gamma_eq]; exact hs2_len32
    apply termAtReal_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s1_id)),
              gamma' interp S g (dagShape opOf dagSize s2_id)])
    · rw [gamma'_dh_pack_real S g hReal hpk1_g hs2_g]; dsimp only
      rw [hp1.2.1, hs2.2.1, hp1.2.2.1, hs2.2.2.1, hsh_pk1, hsh, hdh_out]
    · intro _; rw [hop]; rfl
    · intro c hc_m x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
      rcases hc_m with rfl | rfl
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
    have hpk2_len32 : (bytesOf pk2_id).length = 32 := by
      rw [← hpk2_out]; exact x25519PubBytesFast_length _
    have hpk2_g : (gamma interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id))).length = 32 := by
      rw [hp2.gamma_eq]; exact hpk2_len32
    have hs1_g : (gamma interp S g (dagShape opOf dagSize s1_id)).length = 32 := by
      rw [hs1.gamma_eq]; exact hs1_len32
    have hcomm : x25519DhBytesFast (bytesOf s1_id) (bytesOf pk2_id) = bytesOf id := by
      rw [← hpk2_out,
          ← interp_x25519Dh_real hReal hs1_len32 (x25519PubBytesFast_length _),
          ← interp_x25519Pub_real hReal hs2_len32',
          hc.1.x25519_agreement_commutes (clamp (bytesOf s1_id)) (clamp (bytesOf s2_id)),
          interp_x25519Pub_real hReal hs1_len32,
          interp_x25519Dh_real hReal hs2_len32 (x25519PubBytesFast_length _),
          hpk1_out, hdh_out]
    apply termAtReal_of_node hid
      (cs := [gamma' interp S g (DY.DiffieHellman.dhPk (dagShape opOf dagSize s2_id)),
              gamma' interp S g (dagShape opOf dagSize s1_id)])
    · rw [gamma'_dh_pack_real S g hReal hpk2_g hs1_g]; dsimp only
      rw [hp2.2.1, hs1.2.1, hp2.2.2.1, hs1.2.2.1, hsh_pk2, hsh, hcomm]
    · intro _; rw [hop]; rfl
    · intro c hc_m x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
      rcases hc_m with rfl | rfl
      · exact hp2.2.2.2 x hxc
      · exact hs1.2.2.2 x hxc

theorem termAtReal_dh_symm (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {sk1 sk2 : Bytes} {s1_id pk1_id s2_id pk2_id id : Nat}
    (hid : id < dagSize) (hop : opOf id = .dh pk1_id s2_id)
    (hop_pk1 : opOf pk1_id = .dhPk s1_id)
    (hop_pk2 : opOf pk2_id = .dhPk s2_id)
    (hsh1 : sk1 = dagShape opOf dagSize s1_id)
    (hsh2 : sk2 = dagShape opOf dagSize s2_id)
    (hs1 : TermAtReal dagSize opOf bytesOf interp S g pts sk1 s1_id)
    (hp1 : TermAtReal dagSize opOf bytesOf interp S g pts (DY.DiffieHellman.dhPk sk1) pk1_id)
    (hs2 : TermAtReal dagSize opOf bytesOf interp S g pts sk2 s2_id)
    (hp2 : TermAtReal dagSize opOf bytesOf interp S g pts (DY.DiffieHellman.dhPk sk2) pk2_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk sk2) sk1) id := by
  rw [DY.DiffieHellman.dh_commutes]
  exact termAtReal_dh hc hReal hNodes hid hop hop_pk1 hop_pk2 hsh1 hsh2 hs1 hp1 hs2 hp2

theorem termAtReal_kdf (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {a b : Bytes} {a_id b_id id : Nat} (hid : id < dagSize) (hop : opOf id = .kdf a_id b_id)
    (ha : TermAtReal dagSize opOf bytesOf interp S g pts a a_id)
    (hb : TermAtReal dagSize opOf bytesOf interp S g pts b b_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.KdfExtract.kdfExtract a b) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id =
      DY.KdfExtract.kdfExtract (dagShape opOf dagSize a_id) (dagShape opOf dagSize b_id) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a, gamma' interp S g b])
  · rw [gamma'_kdfExtract_real S g hReal]; dsimp only
    rw [ha.2.1, hb.2.1, ← hbok, ha.2.2.1, hb.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc_m x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
    rcases hc_m with rfl | rfl
    · exact ha.2.2.2 x hxc
    · exact hb.2.2.2 x hxc

theorem termAtReal_trunc8 (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {a : Bytes} {a_id id : Nat} (hid : id < dagSize) (hop : opOf id = .trunc8 a_id)
    (ha : TermAtReal dagSize opOf bytesOf interp S g pts a a_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.Trunc.trunc8 a) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = DY.Trunc.trunc8 (dagShape opOf dagSize a_id) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  apply termAtReal_of_node hid (cs := [gamma' interp S g a])
  · rw [gamma'_trunc8]; dsimp only
    rw [ha.2.1, ← hbok, ha.2.2.1, hsh]
  · intro _; rw [hop]; rfl
  · intro c hc_m x hxc
    simp only [List.mem_singleton] at hc_m; subst hc_m
    exact ha.2.2.2 x hxc

theorem termAtReal_symEncPt (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {k iv : Bytes} {k_id iv_id ptTs id : Nat} {ptBs : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .symEncPt k_id iv_id ptTs ptBs)
    (hk : TermAtReal dagSize opOf bytesOf interp S g pts k k_id)
    (hiv : TermAtReal dagSize opOf bytesOf interp S g pts iv iv_id)
    (hpt_mem : randTerm ptTs 32 ∈ pts)
    (hσ : g.σ ptTs 32 = ptBs)
    (hlen : ptBs.length < 8) :
    TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok
  simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  obtain ⟨hk_len32, hiv_len16, haes_out⟩ := lookupRealDagAes_sound hbok
  have hk_len : (gamma interp S g k).length = 32 := by rw [hk.gamma_eq]; exact hk_len32
  have hiv_len : 16 ≤ (gamma interp S g iv).length := by rw [hiv.gamma_eq]; exact hiv_len16
  have hsh : dagShape opOf dagSize id =
      DY.SymEnc.symEnc (dagShape opOf dagSize k_id) (dagShape opOf dagSize iv_id)
        (randTerm ptTs 32) := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hgpt := ms_pack_random interp S g ⟨ptTs, 32⟩
  change gamma' interp S g (randTerm ptTs 32) = _ at hgpt
  have hpt_bs : (gamma' interp S g (randTerm ptTs 32)).bytes = ptBs := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]
    simp only [Nat.reduceEqDiff, ↓reduceIte, node]; exact hσ
  have hpt_sh : (gamma' interp S g (randTerm ptTs 32)).shape = randTerm ptTs 32 := by
    rw [hgpt]; dsimp only [gRandom, concretizeRandom]
    simp only [Nat.reduceEqDiff, ↓reduceIte, node]; rfl
  have hpt_sm : SafeMemoReal dagSize opOf bytesOf interp S g pts (randTerm ptTs 32) :=
    safeMemoReal_plaintext hpt_mem (by rw [hσ]; exact hlen)
  apply termAtReal_of_node hid
    (cs := [gamma' interp S g k, gamma' interp S g iv, gamma' interp S g (randTerm ptTs 32)])
  · rw [gamma'_symEnc_real S g hReal hk_len hiv_len]; dsimp only
    rw [hk.2.1, hiv.2.1, hpt_bs, hk.2.2.1, hiv.2.2.1, hpt_sh, hsh, haes_out]
  · intro _; rw [hop]; rfl
  · intro c hc_m x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
    rcases hc_m with rfl | rfl | rfl
    · exact hk.2.2.2 x hxc
    · exact hiv.2.2.2 x hxc
    · exact hpt_sm x hxc

theorem termAtReal_trWire (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {rk ct pq : Bytes} {cnt prev : UInt32} {rk_id ct_id pq_id id : Nat} {addr : HwBytes}
    (hid : id < dagSize) (hop : opOf id = .trWire messageVersion rk_id cnt prev ct_id pq_id addr)
    (hrk : TermAtReal dagSize opOf bytesOf interp S g pts rk rk_id)
    (hct : TermAtReal dagSize opOf bytesOf interp S g pts ct ct_id)
    (hpq : TermAtReal dagSize opOf bytesOf interp S g pts pq pq_id)
    (haddr : g.addr (trHonestWireMsg rk cnt prev ct pq) = addr) :
    TermAtReal dagSize opOf bytesOf interp S g pts (trHonestWireMsg rk cnt prev ct pq) id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id =
      DY.TrWire.trWireMsg messageVersion (dagShape opOf dagSize rk_id) cnt prev
        (dagShape opOf dagSize ct_id) (dagShape opOf dagSize pq_id)
        { canonicalVariation with fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields } := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]; rfl
  have hgw := gamma'_trWireMsg interp S g messageVersion rk cnt prev ct pq canonicalVariation
  change gamma' interp S g (trHonestWireMsg rk cnt prev ct pq) = _ at hgw
  have hself : DY.TrWire.trWireMsg messageVersion rk cnt prev ct pq canonicalVariation =
      trHonestWireMsg rk cnt prev ct pq := rfl
  apply termAtReal_of_node hid
    (cs := [gamma' interp S g rk, gamma' interp S g ct, gamma' interp S g pq])
  · rw [hgw]; dsimp only
    rw [hself, haddr, hrk.2.1, hct.2.1, hpq.2.1, ← hbok, hrk.2.2.1, hct.2.2.1, hpq.2.2.1, hsh]
  · intro h
    have hw := assumedInjective_trWire messageVersion rk cnt prev ct pq canonicalVariation
    change assumedInjective (trHonestWireMsg rk cnt prev ct pq) = false at hw
    rw [hw] at h; cases h
  · intro c hc_m x hxc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
    rcases hc_m with rfl | rfl | rfl
    · exact hrk.2.2.2 x hxc
    · exact hct.2.2.2 x hxc
    · exact hpq.2.2.2 x hxc

private theorem compKyberE0_len : compKyberE0.length = 32 :=
  leBytesFast_length 32 _

attribute [local irreducible] compKyberPk compKyberE0 compKyberCt0 compKyberSs0 kyber1024Encaps

theorem termAtReal_kemEncap (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hid1 : id1 < dagSize) (hop1 : opOf id1 = .kemEncap p_id e_id)
    (hid2 : id2 < dagSize) (hop2 : opOf id2 = .kemSS p_id e_id)
    (hp : TermAtReal dagSize opOf bytesOf interp S g pts pk p_id)
    (he : TermAtReal dagSize opOf bytesOf interp S g pts e e_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (DY.PQKem.kemEncap pk e).1 id1 ∧
      TermAtReal dagSize opOf bytesOf interp S g pts (DY.PQKem.kemEncap pk e).2 id2 := by
  have hbok1 := bytesOk_of_nodes_real hNodes hid1
  rw [hop1] at hbok1
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok1
  have hbok2 := bytesOk_of_nodes_real hNodes hid2
  rw [hop2] at hbok2
  simp only [dagOpBytesOkReal, Bool.and_eq_true, beq_iff_eq] at hbok2
  have hpk_eq : gamma interp S g pk = compKyberPk := hp.gamma_eq.trans hbok1.1.1
  have he_eq : gamma interp S g e = compKyberE0 := he.gamma_eq.trans hbok1.1.2
  have he_len : (gamma interp S g e).length = 32 := by
    rw [he_eq]; exact compKyberE0_len
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, compKyberE0_len⟩
  have henc_spec := compKyberRow0_encaps_decaps.1
  have hct_vec : (kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold kyber1024EncapsVec
    dsimp only [List.Vector.toList]
    exact congrArg Prod.fst henc_spec
  have hss_vec : (kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold kyber1024EncapsVec
    dsimp only [List.Vector.toList]
    exact congrArg Prod.snd henc_spec
  have henc_row := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((kyber1024EncapsVec pkV eV).1.toList ++ (kyber1024EncapsVec pkV eV).2.toList) at henc_row
  rw [hct_vec, hss_vec] at henc_row
  have henc : interp kyberEncapsSymbol [gamma interp S g pk, gamma interp S g e] =
      some (compKyberCt0 ++ compKyberSs0) := by
    rw [hpk_eq, he_eq]; exact henc_row
  have hg1 : gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
      node compKyberCt0 (DY.PQKem.kemEncap pk e).1
        (DY.PQKem.kemEncap (gamma' interp S g pk).shape (gamma' interp S g e).shape).1
        [gamma' interp S g pk, gamma' interp S g e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)]
    dsimp only [concretizeKemEncap]
    change (if (gamma interp S g e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp kyberEncapsSymbol
      [gamma interp S g pk, gamma interp S g e]).getD []).take 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.take_left' compKyberCt0_length]
    rfl
  have hg2 : gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
      node compKyberSs0 (DY.PQKem.kemEncap pk e).2
        (DY.PQKem.kemEncap (gamma' interp S g pk).shape (gamma' interp S g e).shape).2
        [gamma' interp S g pk, gamma' interp S g e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
    dsimp only [concretizeKemSS]
    change (if (gamma interp S g e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp kyberEncapsSymbol
      [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.drop_left' compKyberCt0_length]
    rfl
  have hsh1 : dagShape opOf dagSize id1 =
      (DY.PQKem.kemEncap (dagShape opOf dagSize p_id) (dagShape opOf dagSize e_id)).1 := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid1]; simp only [evalDagShapeAux, hop1]; rfl
  have hsh2 : dagShape opOf dagSize id2 =
      (DY.PQKem.kemEncap (dagShape opOf dagSize p_id) (dagShape opOf dagSize e_id)).2 := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid2]; simp only [evalDagShapeAux, hop2]; rfl
  constructor
  · apply termAtReal_of_node hid1 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [hg1, hp.2.2.1, he.2.2.1, hsh1, ← hbok1.2]
    · intro _; rw [hop1]; rfl
    · intro c hc_m x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
      rcases hc_m with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc
  · apply termAtReal_of_node hid2 (cs := [gamma' interp S g pk, gamma' interp S g e])
    · rw [hg2, hp.2.2.1, he.2.2.1, hsh2, ← hbok2.2]
    · intro _; rw [hop2]; rfl
    · intro c hc_m x hxc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_m
      rcases hc_m with rfl | rfl
      · exact hp.2.2.2 x hxc
      · exact he.2.2.2 x hxc

theorem termAtReal_of_opaque (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {b : Bytes} {v : HwBytes} {id : Nat} (hid : id < dagSize) (hop : opOf id = .lit v)
    (hbs : (gamma' interp S g b).bytes = v)
    (hsh_b : (gamma' interp S g b).shape = litOf v)
    (hsm : SafeMemoReal dagSize opOf bytesOf interp S g pts b) :
    TermAtReal dagSize opOf bytesOf interp S g pts b id := by
  have hbok := bytesOk_of_nodes_real hNodes hid
  rw [hop] at hbok; simp only [dagOpBytesOkReal, beq_iff_eq] at hbok
  have hsh : dagShape opOf dagSize id = litOf v := by
    rw [dagShape_unfold (topo_of_nodes_real hNodes) hid]; simp only [evalDagShapeAux, hop]
  exact ⟨hid, hbs.trans hbok.symm, hsh_b.trans hsh.symm, hsm⟩

theorem safeMemoReal_kemPk {sk : Bytes}
    (hsk : SafeMemoReal dagSize opOf bytesOf interp S g pts sk) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.PQKem.kemPk sk) :=
  memoOK_kemPk hsk

theorem safeMemoReal_spqrInit {k p : Bytes}
    (hk : SafeMemoReal dagSize opOf bytesOf interp S g pts k)
    (hp : SafeMemoReal dagSize opOf bytesOf interp S g pts p) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.Spqr.spqrInit k p) :=
  memoOK_spqrInit hk hp

theorem safeMemoReal_spqrSend {st coins : Bytes}
    (hst : SafeMemoReal dagSize opOf bytesOf interp S g pts st)
    (hc : SafeMemoReal dagSize opOf bytesOf interp S g pts coins) :
    SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.Spqr.spqrSend st coins).1 ∧
      SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.Spqr.spqrSend st coins).2.1 ∧
      SafeMemoReal dagSize opOf bytesOf interp S g pts (DY.Spqr.spqrSend st coins).2.2 := by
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

theorem termAtReal_computeMac (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {mk pIk mIk w : Bytes} {mk_id pIk_id mIk_id w_id c1_id c2_id h_id t_id : Nat}
    (hc1 : c1_id < dagSize ∧ opOf c1_id = .concat mIk_id w_id)
    (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat pIk_id c1_id)
    (hh : h_id < dagSize ∧ opOf h_id = .kdf mk_id c2_id)
    (ht : t_id < dagSize ∧ opOf t_id = .trunc8 h_id)
    (hmk : TermAtReal dagSize opOf bytesOf interp S g pts mk mk_id)
    (hpIk : TermAtReal dagSize opOf bytesOf interp S g pts pIk pIk_id)
    (hmIk : TermAtReal dagSize opOf bytesOf interp S g pts mIk mIk_id)
    (hw : TermAtReal dagSize opOf bytesOf interp S g pts w w_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (computeMac mk pIk mIk w) t_id := by
  unfold computeMac hmac
  exact termAtReal_trunc8 hNodes ht.1 ht.2
    (termAtReal_kdf hReal hNodes hh.1 hh.2 hmk
      (termAtReal_concat hNodes hc2.1 hc2.2 hpIk
        (termAtReal_concat hNodes hc1.1 hc1.2 hmIk hw)))

theorem termAtReal_trMsgKeys (hReal : RealPrimsMatch interp)
    (hNodes : ∀ i < dagSize, dagNodeOkReal opOf bytesOf i = true)
    {salt seed : Bytes}
    {info1_id info2_id info3_id salt_id seed_id prk_id ck_id c2_id mk_id c3_id iv_id : Nat}
    (hi1 : TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) info1_id)
    (hi2 : TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) info2_id)
    (hi3 : TermAtReal dagSize opOf bytesOf interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) info3_id)
    (hprk : prk_id < dagSize ∧ opOf prk_id = .kdf salt_id seed_id)
    (hck : ck_id < dagSize ∧ opOf ck_id = .kdf prk_id info1_id)
    (hc2 : c2_id < dagSize ∧ opOf c2_id = .concat ck_id info2_id)
    (hmk : mk_id < dagSize ∧ opOf mk_id = .kdf prk_id c2_id)
    (hc3 : c3_id < dagSize ∧ opOf c3_id = .concat mk_id info3_id)
    (hiv : iv_id < dagSize ∧ opOf iv_id = .kdf prk_id c3_id)
    (hsalt : TermAtReal dagSize opOf bytesOf interp S g pts salt salt_id)
    (hseed : TermAtReal dagSize opOf bytesOf interp S g pts seed seed_id) :
    TermAtReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).cipherKey ck_id ∧
      TermAtReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).macKey mk_id ∧
      TermAtReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).iv iv_id := by
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have tprk := termAtReal_kdf hReal hNodes hprk.1 hprk.2 hsalt hseed
  have tck := termAtReal_kdf hReal hNodes hck.1 hck.2 tprk hi1
  have tmk := termAtReal_kdf hReal hNodes hmk.1 hmk.2 tprk
    (termAtReal_concat hNodes hc2.1 hc2.2 tck hi2)
  have tiv := termAtReal_kdf hReal hNodes hiv.1 hiv.2 tprk
    (termAtReal_concat hNodes hc3.1 hc3.2 tmk hi3)
  exact ⟨tck, tmk, tiv⟩

theorem safeMemoReal_trialTerms {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal dagSize opOf bytesOf interp S g pts t)
    (hct : SafeMemoReal dagSize opOf bytesOf interp S g pts msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).cipherKey ∧
      SafeMemoReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).macKey ∧
      SafeMemoReal dagSize opOf bytesOf interp S g pts (trMsgKeys salt seed).iv ∧
      SafeMemoReal dagSize opOf bytesOf interp S g pts
        (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal dagSize opOf bytesOf interp S g pts t := by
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
          exact safeMemoReal_symDec hdec hct

end Combinators

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
