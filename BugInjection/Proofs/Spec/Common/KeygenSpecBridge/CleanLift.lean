/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Block 4 General Lift: `swap16` Bridge, Extra-Setup Disjointness, and Recv-Collision Refutation

Bridges legacy real-primitive clean-prefix `ListCovers` / `noCandCollisionHsBool` / `KyberMismatch`
/ `MacTagForgery` proofs (which use legacy `fillFresh 16 64` at timestamp 16) directly to
`keygen`-bootstrapped `realOpaqueSem interp` (which uses the real 64-byte Kyber seed
`keygenLrKyberSeed ks.coinsB` at timestamp 16 and stores extra Alice/Bob `PQXDHState` secrets):

1. `swap16Ghost` and `swap16Sem`: swap ONLY timestamp 16 (`keygenLrKyberSeed ks.coinsB ↔
   fillFresh 16 64`) in the ghost and `kemPk`/`kemDecap`, preserving `RealSpqrSemantics` and all
   other primitives identically;
2. `NoBareRand16` and `gamma'_swap16_eq`: for every term where `randTerm 16 64` appears only under
   `kemPk` or `kemRejKey`, `gamma'` under `(realOpaqueSem interp, g)` has the **exact same** `bytes`
   and `shape` as under `(swap16Sem interp ks, swap16Ghost g)`, and its `memo` differs by at most
   the single leaf `(randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)`;
3. `extraSetupLeavesKg`, `extraLeavesDisjointBool`, and `not_memoCollisionOnKeygen_of_candHsBool_swap16`:
   refutes `MemoCollisionOnKeygen` by combining any legacy `noCandCollisionHsBool` certificate with
   one `< 5ms` `decide +kernel` disjointness check against the `≤ 5` extra/changed setup leaves;
4. `not_kyberMismatchOnKeygen_of_kemEncap_eq`, `not_kyberMismatchOnKeygen_compKyberRow0`,
   `not_kyberMismatchOnKeygen_of_view_none`, and `not_macTagForgeryOrCollisionKg_of_singleton_ownSalts_sub`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (PQXDHState agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk kdfRk lit litByte
   trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics VisEntry concretizeAll concretizeConcat concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej concretizeKemSS concretizeLit
   concretizeRandom concretizeSign concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey
   concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeSym concretizeTrWire concretizeTrunc concretizeVariant concretizeVk gamma gamma'
   kyberKey litOf node opaqueNode randTerm spqrKeyNode)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup KyberMismatchOnKeygen MacTagForgeryOrCollisionKg
   MemoCollisionOnKeygen PreKeyRepKg RealPrimsMatchKg TrialCtxKg assumedInjectiveKg
   keygenKyberSeed? keygenLrKyberSeed keygenOpkSec keygenOtKyberSeed keygenSpkSec plaintextTermsKg
   prefixTermsKeygen principalTermsKeygen realKemDecap realKemPk realOpaqueSem storedSecretsKg
   storedStatesN)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk
   compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers candPairSafe_sound kemEncap_fst_inj noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (realSpqrChainKeyKg_eq realSpqrInitKg_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (rec_eq_concretizeAll)

/-! ## 1. Contract & Semantics Bridges (`Keygen` → Legacy Real-Prim Predicates) -/

theorem externContractsHoldCli_of_kg {interp : ExternInterpretation}
    (hc : ExternContractsHoldKeygen interp) : ExternContractsHoldCli interp :=
  hc

theorem realPrimsMatch_of_kg {interp : ExternInterpretation}
    (hreal : RealPrimsMatchKg interp) : RealPrimsMatch interp :=
  hreal

/-- `swap16Ghost g` replaces only timestamp 16 (size 64) with legacy `fillFresh 16 64`, leaving
every other `(ts, sz)` and `addr` untouched. -/
@[expose] def swap16Ghost (g : Ghost) : Ghost where
  σ ts sz := if ts = 16 ∧ sz = 64 then fillFresh 16 64 else g.σ ts sz
  addr := g.addr

/-- `swap16Sem interp ks` agrees with `realOpaqueSem interp` everywhere except `kemPk`/`kemDecap` on
`fillFresh 16 64`, where it redirects to `keygenLrKyberSeed ks.coinsB`. -/
@[expose] noncomputable def swap16Sem (interp : ExternInterpretation) (ks : KeygenSetup) :
    OpaqueSymbolSemantics where
  vk := (realOpaqueSem interp).vk
  sign := (realOpaqueSem interp).sign
  kemPk x := realKemPk (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x)
  kemDecap x ct :=
    realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct
  init := (realOpaqueSem interp).init
  chainKey := (realOpaqueSem interp).chainKey
  sendState := (realOpaqueSem interp).sendState
  sendKey := (realOpaqueSem interp).sendKey
  sendMsg := (realOpaqueSem interp).sendMsg
  recvState := (realOpaqueSem interp).recvState
  recvKey := (realOpaqueSem interp).recvKey

private theorem realSpqrInitKg_eq_spqrEval :
    DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg =
      Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrInit := by
  funext k p
  unfold DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrInit
  have hdir : DY.Libsignal.Composed.Refinement.Keygen.spqrDirOfParamsKg? p =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p := rfl
  rw [hdir]; rfl

private theorem realSpqrChainKeyKg_eq_spqrEval :
    DY.Libsignal.Composed.Refinement.Keygen.realSpqrChainKeyKg =
      Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrChainKey := by
  funext k p i
  unfold DY.Libsignal.Composed.Refinement.Keygen.realSpqrChainKeyKg
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrChainKey
  have hdir : DY.Libsignal.Composed.Refinement.Keygen.spqrDirOfParamsKg? p =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p := rfl
  have hidx : DY.Libsignal.Composed.Refinement.Keygen.spqrIdxOfBytesKg? i =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrIdxOfBytes? i := rfl
  rw [hdir, hidx]; rfl

theorem realSpqrMatch_swap16Sem (interp : ExternInterpretation) (ks : KeygenSetup) :
    RealSpqrMatch (swap16Sem interp ks) :=
  ⟨realSpqrInitKg_eq, realSpqrChainKeyKg_eq, rfl, rfl, rfl, rfl, rfl⟩

theorem realSpqrSemantics_swap16Sem (interp : ExternInterpretation) (ks : KeygenSetup) :
    RealSpqrSemantics (swap16Sem interp ks) :=
  ⟨realSpqrInitKg_eq_spqrEval, realSpqrChainKeyKg_eq_spqrEval, rfl, rfl, rfl, rfl, rfl⟩

theorem realSpqrSemantics_realOpaqueSem (interp : ExternInterpretation) :
    RealSpqrSemantics (realOpaqueSem interp) :=
  ⟨realSpqrInitKg_eq_spqrEval, realSpqrChainKeyKg_eq_spqrEval, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `NoBareRand16` and Exact `gamma'` Agreement (`gamma'_swap16_eq`) -/

/-- A term satisfies `NoBareRand16 interp ks g` if `randTerm 16 64` appears only as the secret key
argument of `DY.PQKem.kemPk` or `DY.PQKem.kemRejKey`, and no other `kemPk`/`kemRejKey` secret key
concretizes to `fillFresh 16 64`. -/
inductive NoBareRand16 (interp : ExternInterpretation) (ks : KeygenSetup) (g : Ghost) :
    DY.Bytes → Prop where
  | rand (ts sz : Nat) (hne : ¬ (ts = 16 ∧ sz = 64)) :
      NoBareRand16 interp ks g (randTerm ts sz)
  | lit (v : ByteArray) :
      NoBareRand16 interp ks g (DY.Literal.literalToBytes v)
  | concat {a b : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g b →
      NoBareRand16 interp ks g (DY.Concat.concat a b)
  | dhPk {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk →
      NoBareRand16 interp ks g (DY.DiffieHellman.dhPk sk)
  | dhPack {pk sk : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g sk →
      NoBareRand16 interp ks g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)
  | kdf {salt ikm : DY.Bytes} :
      NoBareRand16 interp ks g salt → NoBareRand16 interp ks g ikm →
      NoBareRand16 interp ks g (DY.KdfExtract.kdfExtract salt ikm)
  | sym {key iv msg : DY.Bytes} :
      NoBareRand16 interp ks g key → NoBareRand16 interp ks g iv → NoBareRand16 interp ks g msg →
      NoBareRand16 interp ks g (DY.SymEnc.symEnc key iv msg)
  | trunc {a : DY.Bytes} :
      NoBareRand16 interp ks g a →
      NoBareRand16 interp ks g (DY.Trunc.trunc8 a)
  | variant {k : DY.Bytes} (v : Fin 4) (tor : Fin 8) :
      NoBareRand16 interp ks g k →
      NoBareRand16 interp ks g
        (({ key := k, variation := v, torsion := tor } : DY.X25519.Variant.SubF DY.Bytes).pack)
  | kemPk_rand16 :
      NoBareRand16 interp ks g (DY.PQKem.kemPk (randTerm 16 64))
  | kemPk_other {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk →
      gamma interp (realOpaqueSem interp) g sk ≠ fillFresh 16 64 →
      NoBareRand16 interp ks g (DY.PQKem.kemPk sk)
  | kemEncap {pk e : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g e →
      NoBareRand16 interp ks g (DY.PQKem.kemEncap pk e).1
  | kemSS {pk e : DY.Bytes} :
      NoBareRand16 interp ks g pk → NoBareRand16 interp ks g e →
      NoBareRand16 interp ks g (DY.PQKem.kemEncap pk e).2
  | kemRej_rand16 {ct : DY.Bytes} :
      NoBareRand16 interp ks g ct →
      NoBareRand16 interp ks g (DY.PQKem.kemRejKey (randTerm 16 64) ct)
  | kemRej_other {sk ct : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g ct →
      gamma interp (realOpaqueSem interp) g sk ≠ fillFresh 16 64 →
      NoBareRand16 interp ks g (DY.PQKem.kemRejKey sk ct)
  | vk {sk : DY.Bytes} :
      NoBareRand16 interp ks g sk →
      NoBareRand16 interp ks g (DY.Signature.vk sk)
  | sign {sk nonce msg : DY.Bytes} :
      NoBareRand16 interp ks g sk → NoBareRand16 interp ks g nonce → NoBareRand16 interp ks g msg →
      NoBareRand16 interp ks g (DY.Signature.sign sk nonce msg)
  | spqrInit {a p : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g p →
      NoBareRand16 interp ks g (DY.Spqr.spqrInit a p)
  | spqrSendState {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack)
  | spqrSendKey {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack)
  | spqrSendMsg {st c : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g c →
      NoBareRand16 interp ks g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)
  | spqrRecvState {st m : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g m →
      NoBareRand16 interp ks g (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack)
  | spqrRecvKey {st m : DY.Bytes} :
      NoBareRand16 interp ks g st → NoBareRand16 interp ks g m →
      NoBareRand16 interp ks g (({ st := st, msg := m } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)
  | spqrChainKey {a p i : DY.Bytes} :
      NoBareRand16 interp ks g a → NoBareRand16 interp ks g p → NoBareRand16 interp ks g i →
      NoBareRand16 interp ks g (DY.Spqr.spqrChainKey a p i)
  | trWire {rk ct pq : DY.Bytes} (ver : UInt8) (ctr prevCtr : UInt32)
      (ev : DY.TrWire.EncodingVariation) :
      NoBareRand16 interp ks g rk → NoBareRand16 interp ks g ct → NoBareRand16 interp ks g pq →
      NoBareRand16 interp ks g
        (({ version := ver, senderRatchetKey := rk, counter := ctr, previousCounter := prevCtr,
            ciphertext := ct, pqRatchet := pq, encodingVariation := ev } :
          DY.TrWire.TrWireMsg.SubF DY.Bytes).pack)

section Swap16Proof
unseal DY.Bytes

private theorem gamma'_randTerm_cl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts sz : Nat) :
    gamma' interp S g (randTerm ts sz) =
      if sz = 0 then opaqueNode [] []
      else node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
  unfold gamma' randTerm
  rw [rec_eq_concretizeAll (concretizeRandom g)]
  rfl

/-- **Main `swap16` Bridge Theorem:** on every `NoBareRand16` term `t`, `gamma'` under
`(realOpaqueSem interp, g)` produces the exact same `bytes` and `shape` as under
`(swap16Sem interp ks, swap16Ghost g)`, and its `memo` is a subset of the `swap16` memo together
with the single leaf `(randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)`. -/
theorem gamma'_swap16_eq {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB) :
    ∀ {t : DY.Bytes}, NoBareRand16 interp ks g t →
      (gamma' interp (realOpaqueSem interp) g t).bytes =
        (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).bytes ∧
      (gamma' interp (realOpaqueSem interp) g t).shape =
        (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).shape ∧
      (∀ x ∈ (gamma' interp (realOpaqueSem interp) g t).memo,
        x = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
        x ∈ (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo) := by
  intro t ht
  induction ht with
  | rand ts sz hne =>
    rw [gamma'_randTerm_cl, gamma'_randTerm_cl]
    have hσ : (swap16Ghost g).σ ts sz = g.σ ts sz := by
      simp only [swap16Ghost, hne, ↓reduceIte]
    rw [hσ]
    exact ⟨rfl, rfl, fun x hx => Or.inr hx⟩
  | lit v =>
    dsimp only [DY.Literal.literalToBytes]
    unfold gamma'
    rw [rec_eq_concretizeAll concretizeLit, rec_eq_concretizeAll concretizeLit]
    dsimp only [concretizeLit]
    exact ⟨rfl, rfl, fun x hx => Or.inr hx⟩
  | concat _ _ iha ihb =>
    dsimp only [DY.Concat.concat]
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll concretizeConcat, rec_eq_concretizeAll concretizeConcat]
    simp only [concretizeConcat, node, iha.1, iha.2.1, ihb.1, ihb.2.1,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | dhPk _ ih =>
    dsimp only [DY.DiffieHellman.dhPk]
    unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll (concretizeDhPk interp), rec_eq_concretizeAll (concretizeDhPk interp)]
    simp only [concretizeDhPk, node, ih.1, ih.2.1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons]
    exact ⟨trivial, trivial, fun x hx => hx.elim (fun h => Or.inr (Or.inl h))
      (fun h => (ih.2.2 x h).imp_right Or.inr)⟩
  | dhPack _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeDh interp), rec_eq_concretizeAll (concretizeDh interp)]
    simp only [concretizeDh, node, iha.1, iha.2.1, ihb.1, ihb.2.1,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | kdf _ _ iha ihb =>
    dsimp only [DY.KdfExtract.kdfExtract]
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeKdf interp), rec_eq_concretizeAll (concretizeKdf interp)]
    simp only [concretizeKdf, node, iha.1, iha.2.1, ihb.1, ihb.2.1,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | sym _ _ _ iha ihb ihc =>
    dsimp only [DY.SymEnc.symEnc]
    unfold gamma' at iha ihb ihc ⊢
    rw [rec_eq_concretizeAll (concretizeSym interp), rec_eq_concretizeAll (concretizeSym interp)]
    simp only [concretizeSym, node, iha.1, iha.2.1, ihb.1, ihb.2.1, ihc.1, ihc.2.1,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2 | h3
    · exact Or.inr (Or.inl rfl)
    · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact (ihc.2.2 x h3).imp_right (fun h => Or.inr (Or.inr (Or.inr h)))
  | trunc _ ih =>
    dsimp only [DY.Trunc.trunc8]
    unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll concretizeTrunc, rec_eq_concretizeAll concretizeTrunc]
    simp only [concretizeTrunc, node, ih.1, ih.2.1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons]
    exact ⟨trivial, trivial, fun x hx => hx.elim (fun h => Or.inr (Or.inl h))
      (fun h => (ih.2.2 x h).imp_right Or.inr)⟩
  | variant v tor _ ih =>
    unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll (concretizeVariant interp), rec_eq_concretizeAll (concretizeVariant interp)]
    simp only [concretizeVariant, node, ih.1, ih.2.1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons]
    exact ⟨trivial, trivial, fun x hx => hx.elim (fun h => Or.inr (Or.inl h))
      (fun h => (ih.2.2 x h).imp_right Or.inr)⟩
  | kemPk_rand16 =>
    dsimp only [DY.PQKem.kemPk]
    unfold gamma'
    rw [rec_eq_concretizeAll (concretizeKemPk (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemPk (swap16Sem interp ks))]
    dsimp only [concretizeKemPk]
    have hr1 : (randTerm 16 64).rec (concretizeAll interp (realOpaqueSem interp) g) =
        node (keygenLrKyberSeed ks.coinsB) (randTerm 16 64) (randTerm 16 64) [] := by
      have h := gamma'_randTerm_cl interp (realOpaqueSem interp) g 16 64
      unfold gamma' at h; rw [h, h16]; rfl
    have hr2 : (randTerm 16 64).rec (concretizeAll interp (swap16Sem interp ks) (swap16Ghost g)) =
        node (fillFresh 16 64) (randTerm 16 64) (randTerm 16 64) [] := by
      have h := gamma'_randTerm_cl interp (swap16Sem interp ks) (swap16Ghost g) 16 64
      unfold gamma' at h; rw [h]; rfl
    rw [hr1, hr2]
    simp only [swap16Sem, realOpaqueSem, opaqueNode, node, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton]
    exact ⟨trivial, trivial, fun x hx => Or.inl hx⟩
  | kemPk_other _ hne ih =>
    dsimp only [DY.PQKem.kemPk]
    unfold gamma gamma' at hne
    unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll (concretizeKemPk (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemPk (swap16Sem interp ks))]
    dsimp only [concretizeKemPk, opaqueNode]
    rw [← ih.1]
    have hreal_pk : (realOpaqueSem interp).kemPk = realKemPk := rfl
    have hsw_pk : (swap16Sem interp ks).kemPk =
        fun x => realKemPk (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) := rfl
    rw [hreal_pk, hsw_pk]
    simp only [hne, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨trivial, trivial, fun x hx => ih.2.2 x hx⟩
  | kemEncap _ _ iha ihb =>
    dsimp only [DY.PQKem.kemEncap]
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeKemEncap interp),
        rec_eq_concretizeAll (concretizeKemEncap interp)]
    simp only [concretizeKemEncap, iha.1, iha.2.1, ihb.1, ihb.2.1]
    split_ifs
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      refine ⟨trivial, trivial, fun x hx => ?_⟩
      rcases hx with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
      · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact ⟨trivial, trivial, fun x hx => hx.elim
        (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | kemSS _ _ iha ihb =>
    dsimp only [DY.PQKem.kemEncap]
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeKemSS interp (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemSS interp (swap16Sem interp ks))]
    simp only [concretizeKemSS, iha.1, iha.2.1, ihb.1, ihb.2.1]
    split_ifs
    · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      refine ⟨trivial, trivial, fun x hx => ?_⟩
      rcases hx with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact (iha.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
      · exact (ihb.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
    · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      exact ⟨trivial, trivial, fun x hx => hx.elim
        (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | kemRej_rand16 _ ihc =>
    dsimp only [DY.PQKem.kemRejKey]
    unfold gamma' at ihc ⊢
    rw [rec_eq_concretizeAll (concretizeKemRej (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemRej (swap16Sem interp ks))]
    dsimp only [concretizeKemRej]
    have hr1 : (randTerm 16 64).rec (concretizeAll interp (realOpaqueSem interp) g) =
        node (keygenLrKyberSeed ks.coinsB) (randTerm 16 64) (randTerm 16 64) [] := by
      have h := gamma'_randTerm_cl interp (realOpaqueSem interp) g 16 64
      unfold gamma' at h; rw [h, h16]; rfl
    have hr2 : (randTerm 16 64).rec (concretizeAll interp (swap16Sem interp ks) (swap16Ghost g)) =
        node (fillFresh 16 64) (randTerm 16 64) (randTerm 16 64) [] := by
      have h := gamma'_randTerm_cl interp (swap16Sem interp ks) (swap16Ghost g) 16 64
      unfold gamma' at h; rw [h]; rfl
    rw [hr1, hr2]
    dsimp only [node]
    rw [ihc.1, ihc.2.1]
    have hreal_dec : (realOpaqueSem interp).kemDecap = realKemDecap := rfl
    have hsw_dec : (swap16Sem interp ks).kemDecap =
        fun x ct => realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct := rfl
    rw [hreal_dec, hsw_dec]
    simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact (ihc.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | kemRej_other _ _ hne ihs ihc =>
    dsimp only [DY.PQKem.kemRejKey]
    unfold gamma gamma' at hne
    unfold gamma' at ihs ihc ⊢
    rw [rec_eq_concretizeAll (concretizeKemRej (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeKemRej (swap16Sem interp ks))]
    dsimp only [concretizeKemRej, node]
    rw [← ihs.1, ihs.2.1, ihc.1, ihc.2.1]
    have hreal_dec : (realOpaqueSem interp).kemDecap = realKemDecap := rfl
    have hsw_dec : (swap16Sem interp ks).kemDecap =
        fun x ct => realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct := rfl
    rw [hreal_dec, hsw_dec]
    simp only [hne, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact (ihs.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihc.2.2 x h2).imp_right (fun h => Or.inr (Or.inr h))
  | vk _ ih =>
    dsimp only [DY.Signature.vk]
    unfold gamma' at ih ⊢
    rw [rec_eq_concretizeAll (concretizeVk (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeVk (swap16Sem interp ks))]
    dsimp only [concretizeVk, opaqueNode]
    rw [ih.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨trivial, trivial, fun x hx => ih.2.2 x hx⟩
  | sign _ _ _ ihs ihn ihm =>
    dsimp only [DY.Signature.sign]
    unfold gamma' at ihs ihn ihm ⊢
    rw [rec_eq_concretizeAll (concretizeSign (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSign (swap16Sem interp ks))]
    dsimp only [concretizeSign, opaqueNode]
    rw [ihs.1, ihn.1, ihm.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with h1 | h2 | h3
    · exact (ihs.2.2 x h1).imp_right Or.inl
    · exact (ihn.2.2 x h2).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihm.2.2 x h3).imp_right (fun h => Or.inr (Or.inr h))
  | spqrInit _ _ iha ihp =>
    dsimp only [DY.Spqr.spqrInit]
    unfold gamma' at iha ihp ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrInit (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrInit (swap16Sem interp ks))]
    dsimp only [concretizeSpqrInit, opaqueNode]
    rw [iha.1, ihp.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihp.2.2 x h).imp_right Or.inr)⟩
  | spqrSendState _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrSendState (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrSendState (swap16Sem interp ks))]
    dsimp only [concretizeSpqrSendState, opaqueNode]
    rw [iha.1, ihb.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | spqrSendKey _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrSendKey (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrSendKey (swap16Sem interp ks))]
    dsimp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode]
    rw [iha.1, ihb.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | spqrSendMsg _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrSendMsg (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrSendMsg (swap16Sem interp ks))]
    dsimp only [concretizeSpqrSendMsg, opaqueNode]
    rw [iha.1, ihb.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | spqrRecvState _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrRecvState (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrRecvState (swap16Sem interp ks))]
    dsimp only [concretizeSpqrRecvState, opaqueNode]
    rw [iha.1, ihb.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | spqrRecvKey _ _ iha ihb =>
    unfold gamma' at iha ihb ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrRecvKey (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrRecvKey (swap16Sem interp ks))]
    dsimp only [concretizeSpqrRecvKey, spqrKeyNode, opaqueNode]
    rw [iha.1, ihb.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact ⟨trivial, trivial, fun x hx => hx.elim
      (fun h => (iha.2.2 x h).imp_right Or.inl) (fun h => (ihb.2.2 x h).imp_right Or.inr)⟩
  | spqrChainKey _ _ _ iha ihp ihi =>
    dsimp only [DY.Spqr.spqrChainKey]
    unfold gamma' at iha ihp ihi ⊢
    rw [rec_eq_concretizeAll (concretizeSpqrChainKey (realOpaqueSem interp)),
        rec_eq_concretizeAll (concretizeSpqrChainKey (swap16Sem interp ks))]
    dsimp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode]
    rw [iha.1, ihp.1, ihi.1]
    simp only [swap16Sem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with h1 | h2 | h3
    · exact (iha.2.2 x h1).imp_right Or.inl
    · exact (ihp.2.2 x h2).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihi.2.2 x h3).imp_right (fun h => Or.inr (Or.inr h))
  | trWire ver ctr prevCtr ev _ _ _ ihr ihc ihp =>
    unfold gamma' at ihr ihc ihp ⊢
    rw [rec_eq_concretizeAll (concretizeTrWire g),
        rec_eq_concretizeAll (concretizeTrWire (swap16Ghost g))]
    dsimp only [concretizeTrWire, node]
    rw [ihr.1, ihr.2.1, ihc.1, ihc.2.1, ihp.1, ihp.2.1]
    simp only [swap16Ghost, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append]
    refine ⟨trivial, trivial, fun x hx => ?_⟩
    rcases hx with rfl | h1 | h2 | h3
    · exact Or.inr (Or.inl rfl)
    · exact (ihr.2.2 x h1).imp_right (fun h => Or.inr (Or.inl h))
    · exact (ihc.2.2 x h2).imp_right (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact (ihp.2.2 x h3).imp_right (fun h => Or.inr (Or.inr (Or.inr h)))

theorem gamma_swap16_eq {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB) {t : DY.Bytes}
    (ht : NoBareRand16 interp ks g t) :
    gamma interp (realOpaqueSem interp) g t =
      gamma interp (swap16Sem interp ks) (swap16Ghost g) t :=
  (gamma'_swap16_eq h16 ht).1

end Swap16Proof

/-! ### `NoBareRand16` Derived Closure Lemmas for Protocol Operations -/

theorem noBareRand16_litOf {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    (bs : HwBytes) : NoBareRand16 interp ks g (litOf bs) :=
  .lit _

theorem noBareRand16_dh_dhPk {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {a b : DY.Bytes} (ha : NoBareRand16 interp ks g a) (hb : NoBareRand16 interp ks g b) :
    NoBareRand16 interp ks g (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b) := by
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk]
  rw [DY.BytesView.view_pack]
  dsimp only
  split_ifs
  · exact .dhPack (.dhPk ha) hb
  · exact .dhPack (.dhPk hb) ha

theorem noBareRand16_agree_dhPk {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {a b : DY.Bytes} (ha : NoBareRand16 interp ks g a) (hb : NoBareRand16 interp ks g b) :
    NoBareRand16 interp ks g (agree (DY.DiffieHellman.dhPk a) b) := by
  unfold agree
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]
  exact noBareRand16_dh_dhPk ha hb

theorem noBareRand16_hmac {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {k m : DY.Bytes} (hk : NoBareRand16 interp ks g k) (hm : NoBareRand16 interp ks g m) :
    NoBareRand16 interp ks g (hmac k m) :=
  .kdf hk hm

theorem noBareRand16_hkdfBlock1 {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {p i : DY.Bytes} (hp : NoBareRand16 interp ks g p) (hi : NoBareRand16 interp ks g i) :
    NoBareRand16 interp ks g (hkdfBlock1 p i) :=
  .kdf hp (.concat hi (.lit _))

theorem noBareRand16_hkdfBlock2 {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {p i : DY.Bytes} (hp : NoBareRand16 interp ks g p) (hi : NoBareRand16 interp ks g i) :
    NoBareRand16 interp ks g (hkdfBlock2 p i) :=
  .kdf hp (.concat (noBareRand16_hkdfBlock1 hp hi) (.concat hi (.lit _)))

theorem noBareRand16_hkdfBlock3 {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {p i : DY.Bytes} (hp : NoBareRand16 interp ks g p) (hi : NoBareRand16 interp ks g i) :
    NoBareRand16 interp ks g (hkdfBlock3 p i) :=
  .kdf hp (.concat (noBareRand16_hkdfBlock2 hp hi) (.concat hi (.lit _)))

theorem noBareRand16_pqxdhIkm {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {d1 d2 d3 ss : DY.Bytes} {d4 : Option DY.Bytes}
    (h1 : NoBareRand16 interp ks g d1) (h2 : NoBareRand16 interp ks g d2)
    (h3 : NoBareRand16 interp ks g d3)
    (h4 : ∀ d, d4 = some d → NoBareRand16 interp ks g d)
    (hss : NoBareRand16 interp ks g ss) :
    NoBareRand16 interp ks g (pqxdhIkm d1 d2 d3 d4 ss) := by
  unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
  cases d4 with
  | none => exact .concat (.lit _) (.concat h1 (.concat h2 (.concat h3 hss)))
  | some d => exact .concat (.lit _) (.concat h1 (.concat h2 (.concat h3 (.concat (h4 d rfl) hss))))

theorem noBareRand16_pqxdhKdf {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {ikm : DY.Bytes} (hikm : NoBareRand16 interp ks g ikm) :
    NoBareRand16 interp ks g (pqxdhKdf ikm).rk ∧
    NoBareRand16 interp ks g (pqxdhKdf ikm).ck ∧
    NoBareRand16 interp ks g (pqxdhKdf ikm).pqr := by
  unfold pqxdhKdf DY.Libsignal.PQXDH.pqxdhLabel DY.Libsignal.TripleRatchet.zeroSalt lit
  have hprk := noBareRand16_hmac (.lit { data := Array.replicate 32 0 }) hikm
  have hinfo : NoBareRand16 interp ks g
      (DY.Literal.literalToBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8) := .lit _
  exact ⟨noBareRand16_hkdfBlock1 hprk hinfo,
    noBareRand16_hkdfBlock2 hprk hinfo,
    noBareRand16_hkdfBlock3 hprk hinfo⟩

theorem noBareRand16_kdfRk {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {rk dhOut : DY.Bytes} (hrk : NoBareRand16 interp ks g rk) (hdh : NoBareRand16 interp ks g dhOut) :
    NoBareRand16 interp ks g (kdfRk rk dhOut).1 ∧
    NoBareRand16 interp ks g (kdfRk rk dhOut).2 := by
  unfold kdfRk lit
  have hprk := noBareRand16_hmac hrk hdh
  exact ⟨noBareRand16_hkdfBlock1 hprk (.lit _), noBareRand16_hkdfBlock2 hprk (.lit _)⟩

theorem noBareRand16_kdfCk {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {ck : DY.Bytes} (hck : NoBareRand16 interp ks g ck) :
    NoBareRand16 interp ks g (kdfCk ck).1 ∧
    NoBareRand16 interp ks g (kdfCk ck).2 := by
  unfold kdfCk litByte
  exact ⟨noBareRand16_hmac hck (.lit _), noBareRand16_hmac hck (.lit _)⟩

theorem noBareRand16_trMsgKeys {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {salt seed : DY.Bytes} (hs : NoBareRand16 interp ks g salt) (he : NoBareRand16 interp ks g seed) :
    NoBareRand16 interp ks g (trMsgKeys salt seed).cipherKey ∧
    NoBareRand16 interp ks g (trMsgKeys salt seed).macKey ∧
    NoBareRand16 interp ks g (trMsgKeys salt seed).iv := by
  unfold trMsgKeys lit
  have hprk := noBareRand16_hmac hs he
  exact ⟨noBareRand16_hkdfBlock1 hprk (.lit _),
    noBareRand16_hkdfBlock2 hprk (.lit _),
    noBareRand16_hkdfBlock3 hprk (.lit _)⟩

theorem noBareRand16_computeMac {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {mk sIk rIk wire : DY.Bytes}
    (hm : NoBareRand16 interp ks g mk) (hs : NoBareRand16 interp ks g sIk)
    (hr : NoBareRand16 interp ks g rIk) (hw : NoBareRand16 interp ks g wire) :
    NoBareRand16 interp ks g (computeMac mk sIk rIk wire) :=
  .trunc (noBareRand16_hmac hm (.concat hs (.concat hr hw)))

theorem noBareRand16_serializedIk {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    {ik : DY.Bytes} (hik : NoBareRand16 interp ks g ik) :
    NoBareRand16 interp ks g (serializedIk ik) :=
  .concat (.lit _) hik

private theorem noBareRand16_concatPrefixes {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} :
    ∀ {ps : List DY.Bytes} {tail : DY.Bytes},
      (∀ p ∈ ps, NoBareRand16 interp ks g p) →
      NoBareRand16 interp ks g tail →
      NoBareRand16 interp ks g (_root_.Comparse.concatPrefixes ps tail)
  | [], _, _, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
    exact ht
  | p :: ps, _, hps, ht => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
    exact .concat (hps p List.mem_cons_self)
      (noBareRand16_concatPrefixes (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ht)

private theorem noBareRand16_bool_mem {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    NoBareRand16 interp ks g p := by
  obtain ⟨ba, _, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp
  subst hp
  exact .lit ba

private theorem noBareRand16_slowNat_mem {interp : ExternInterpretation} {ks : KeygenSetup}
    {g : Ghost} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      NoBareRand16 interp ks g p
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact noBareRand16_bool_mem false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact noBareRand16_bool_mem true hb
    · exact noBareRand16_slowNat_mem n hp'

theorem noBareRand16_serialize_pqxdh {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hsk : NoBareRand16 interp ks g ls.state.sk) :
    NoBareRand16 interp ks g (DY.Comparse.serialize ls) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge]
  refine noBareRand16_concatPrefixes (fun p hp => ?_) hsk
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (hnat | rfl) | (hb1 | hb2)
  · exact noBareRand16_slowNat_mem _ hnat
  · exact .lit _
  · exact noBareRand16_bool_mem _ hb1
  · exact noBareRand16_bool_mem _ hb2

/-! ## 3. Computable Extra-Setup Disjointness & General `MemoCollisionOnKeygen` Refutation -/

/-- UTF-8 participant byte strings that can appear inside `Comparse.serialize` of a `PQXDHState`
record for `"alice"` or `"bob"`. -/
@[expose] def pqxdhSerNameBytes : List HwBytes :=
  [DY.Libsignal.Composed.Refinement.ofByteArray "alice".toUTF8,
   DY.Libsignal.Composed.Refinement.ofByteArray "bob".toUTF8]

/-- Extra / changed `PQXDHState` secret-key leaves in `setupTraceN ks` relative to legacy
`setupTrace r0` (`nA = 0`, `nB = 0 | 1`). -/
@[expose] def extraSetupLeavesKg (ks : KeygenSetup) : List (Nat × Nat × HwBytes) :=
  if ks.nB = 0 then
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenSpkSec ks.coinsA),
     (28, 64, keygenLrKyberSeed ks.coinsA)]
  else
    [(16, 64, keygenLrKyberSeed ks.coinsB),
     (22, 32, keygenOpkSec ks.coinsB 0),
     (26, 64, keygenOtKyberSeed ks.coinsB 0),
     (32, 32, keygenSpkSec ks.coinsA),
     (38, 64, keygenLrKyberSeed ks.coinsA)]

/-- Decidable check verifying that every extra/changed setup leaf `(ts, sz, bs)` in `extraLeaves`:
1. has `bs` distinct from `c.bytes` for every candidate `c ∈ allCs`;
2. does not end with any `sfx ∈ anchorSfxs`;
3. has pairwise distinct `bs` across distinct `(ts, sz)` entries in `extraLeaves`, and no leaf
   strictly suffixes another leaf, has length `1`, or matches a participant name literal;
4. no injective candidate `c ∈ allCs` ends with `bs`, has length `1`, or matches a participant name
   literal. -/
@[expose] def extraLeavesDisjointBool (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    allCs.all fun c => e.2.2 != c.bytes) &&
  (extraLeaves.all fun e =>
    anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx))) &&
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (pqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (allCs.all fun c =>
    !c.ai ||
      ((extraLeaves.all fun e =>
          !(decide (e.2.2.length ≤ c.bytes.length) &&
            (c.bytes.drop (c.bytes.length - e.2.2.length) == e.2.2))) &&
       (c.bytes.length != 1) &&
       (pqxdhSerNameBytes.all fun lb => c.bytes != lb)))

private theorem assumedInjectiveKg_eq_assumedInjective (t : DY.Bytes) :
    assumedInjectiveKg t = DY.Libsignal.Composed.Refinement.assumedInjective t := rfl

section PqxdhSerMemo
unseal DY.Bytes

private theorem gamma'_lit_eq_cl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : ByteArray) :
    gamma' interp S g (DY.Literal.literalToBytes v) =
      node (DY.Libsignal.Composed.Refinement.ofByteArray v)
        (DY.Literal.literalToBytes v) (DY.Literal.literalToBytes v) [] := by
  dsimp only [DY.Literal.literalToBytes]
  unfold gamma'
  rw [rec_eq_concretizeAll concretizeLit]
  rfl

private theorem concatPrefixes_memo_all (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
          List.IsSuffix (gamma interp S g tail) x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
          ∃ p ∈ ps, x.2.2 = gamma interp S g p)
  | [], _, _, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil] at hx
    exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons] at hx
    dsimp only [DY.Concat.concat] at hx
    unfold gamma' at hx
    rw [rec_eq_concretizeAll concretizeConcat] at hx
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos⟩ := hps p List.mem_cons_self
    have hps_tail : ∀ q ∈ ps, ∃ v : ByteArray, q = DY.Literal.literalToBytes v ∧ 0 < v.size :=
      fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hconcat_len_suf : ∀ (qs : List DY.Bytes),
        List.IsSuffix (gamma interp S g tail) (gamma interp S g (_root_.Comparse.concatPrefixes qs tail)) := by
      intro qs
      induction qs with
      | nil =>
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
      | cons q qs' ihq =>
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
        unfold gamma gamma'
        dsimp only [DY.Concat.concat]
        rw [rec_eq_concretizeAll concretizeConcat]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_concat _ _
      · exact (hconcat_len_suf ps).trans (List.suffix_append _ _)
      · have hp_len : 0 < (p.rec (concretizeAll interp S g)).bytes.length := by
          have hlit := gamma'_lit_eq_cl interp S g v
          unfold gamma' at hlit
          rw [hp_eq, hlit]
          simp only [node, DY.Libsignal.Composed.Refinement.ofByteArray,
            List.length_map, Array.length_toList]
          exact hv_pos
        have hsuf_le := (hconcat_len_suf ps).length_le
        rw [List.length_append]
        change (gamma interp S g tail).length <
          (p.rec (concretizeAll interp S g)).bytes.length +
            (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
        omega
    · have hlit := gamma'_lit_eq_cl interp S g v
      unfold gamma' at hlit
      rw [hp_eq, hlit] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp
      subst hxp
      refine Or.inr (Or.inr ⟨?_, p, List.mem_cons_self, ?_⟩)
      · exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol.assumedInjectiveKg_lit { lit := v }
      · rw [hp_eq]; unfold gamma; rw [gamma'_lit_eq_cl]; rfl
    · rcases concatPrefixes_memo_all interp S g ps tail hps_tail x hxt with h1 | h2 | ⟨ha, q, hq, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨ha, q, List.mem_cons_of_mem _ hq, hb⟩)

private theorem bool_lit_len1 (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
    (∀ interp S g, (gamma interp S g p).length = 1) := by
  obtain ⟨ba, hsz, hser⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hp; subst hp
  refine ⟨⟨ba, rfl, by omega⟩, fun interp S g => ?_⟩
  unfold gamma
  rw [gamma'_lit_eq_cl]
  simp only [node, DY.Libsignal.Composed.Refinement.ofByteArray, List.length_map, Array.length_toList]
  exact hsz

private theorem slowNat_lit_pos :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      (∀ interp S g, (gamma interp S g p).length = 1)
  | 0, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at hp
    exact bool_lit_len1 false hp
  | n + 1, _, hp => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with hb | hp'
    · exact bool_lit_len1 true hb
    · exact slowNat_lit_pos n hp'

private theorem serialize_pqxdh_memo_all (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' interp S g ls.state.sk).memo ∨
    (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
      List.IsSuffix (gamma interp S g ls.state.sk) x.2.2 ∧
      (gamma interp S g ls.state.sk).length < x.2.2.length) ∨
    (DY.Libsignal.Composed.Refinement.assumedInjective x.1 = false ∧
      (x.2.2.length = 1 ∨ x.2.2 ∈ pqxdhSerNameBytes)) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge] at hx
  have hps : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
          _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2),
      (∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size) ∧
      ((gamma interp S g p).length = 1 ∨ gamma interp S g p ∈ pqxdhSerNameBytes) := by
    intro p hp
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hnat | rfl) | (hb1 | hb2)
    · obtain ⟨hl, hval⟩ := slowNat_lit_pos _ hnat
      exact ⟨hl, Or.inl (hval interp S g)⟩
    · refine ⟨⟨ls.participant.toUTF8, rfl, ?_⟩, Or.inr ?_⟩
      · rcases hpart with h | h <;> rw [h]
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.alice_utf8_sizes.2; omega
        · have := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bob_utf8_sizes.2; omega
      · unfold gamma; rw [gamma'_lit_eq_cl]
        rcases hpart with h | h <;> simp [h, node, pqxdhSerNameBytes]
    · obtain ⟨hl, hval⟩ := bool_lit_len1 _ hb1
      exact ⟨hl, Or.inl (hval interp S g)⟩
    · obtain ⟨hl, hval⟩ := bool_lit_len1 _ hb2
      exact ⟨hl, Or.inl (hval interp S g)⟩
  rcases concatPrefixes_memo_all interp S g _ ls.state.sk (fun p hp => (hps p hp).1) x hx with
      h1 | h2 | ⟨ha, p, hp, hxb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨ha, hxb ▸ (hps p hp).2⟩)

end PqxdhSerMemo

/-- **General Block 4 `MemoCollisionOnKeygen` Refutation:**
Combines any legacy `noCandCollisionHsBool newCs proxyCs anchorSfxs = true` certificate with a fast
`extraLeavesDisjointBool (proxyCs ++ newCs) anchorSfxs extraLeaves = true` check to refute
`MemoCollisionOnKeygen` directly on `(realOpaqueSem interp, g)`! -/
theorem not_memoCollisionOnKeygen_of_candHsBool_swap16
    {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost} {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends visPts newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB)
    (h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves)
    (hsts : storedStatesN ks tr = sts)
    (hsends : ((vis.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hpts : plaintextTermsKg vis = visPts)
    (hNewNB : ∀ t ∈ newTerms, NoBareRand16 interp ks g t)
    (hNew : ListCovers (visPts ++ newPts) shapeFn newCs
      (newTerms.flatMap fun t => (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo))
    (hSendsNB : ∀ t ∈ sends, NoBareRand16 interp ks g t)
    (hPtsNB : ∀ t ∈ visPts, NoBareRand16 interp ks g t)
    (hStsRootsNB : ∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p)
    (hStsAnchorNB : ∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2)
    (hSecCover : ∀ i ls, tr.getLocalStateAt PQXDHState i = some ls →
      (NoBareRand16 interp ks g ls.state.sk ∧
        ListCovers (visPts ++ newPts) shapeFn proxyCs
          (gamma' interp (swap16Sem interp ks) (swap16Ghost g) (DY.Comparse.serialize ls)).memo) ∨
      ((ls.participant = "alice" ∨ ls.participant = "bob") ∧
        ∃ ts sz, sz ≠ 0 ∧ ls.state.sk = randTerm ts sz ∧ (ts, sz, g.σ ts sz) ∈ extraLeaves))
    (hProxy : ListCovers (visPts ++ newPts) shapeFn proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ visPts).flatMap
        fun t => (gamma' interp (swap16Sem interp ks) (swap16Ghost g) t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp (swap16Sem interp ks) (swap16Ghost g) (stateAnchorPair ls).1 ++
       gamma interp (swap16Sem interp ks) (swap16Ghost g) (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : noCandCollisionHsBool newCs proxyCs anchorSfxs = true)
    (hextra : extraLeavesDisjointBool (proxyCs ++ newCs) anchorSfxs extraLeaves = true) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp) g known tr vis newTerms newPts := by
  unfold noCandCollisionHsBool at hb
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hAnchorOk, hallPairs⟩ := hb
  unfold extraLeavesDisjointBool at hextra
  simp only [Bool.and_eq_true] at hextra
  obtain ⟨⟨⟨⟨hExCs, hExAnc⟩, hExPair⟩, hExLit⟩, hCsEx⟩ := hextra
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hpts] at hpt₁ hpt₂
  rw [assumedInjectiveKg_eq_assumedInjective, assumedInjectiveKg_eq_assumedInjective] at hinj
  have hpt₁' : x₁.1 ∈ visPts ++ newPts →
      x₂.1 ∉ visPts ++ newPts ∧ DY.Libsignal.Composed.Refinement.assumedInjective x₂.1 = true ∧
      ¬ known x₂.1 := fun h => by
    have r := hpt₁ h; exact ⟨r.1, r.2.1, r.2.2⟩
  have hpt₂' : x₂.1 ∈ visPts ++ newPts →
      x₁.1 ∉ visPts ++ newPts ∧ DY.Libsignal.Composed.Refinement.assumedInjective x₁.1 = true ∧
      ¬ known x₁.1 := fun h => by
    have r := hpt₂ h; exact ⟨r.1, r.2.1, r.2.2⟩
  have h_ex_ne_c : ∀ e ∈ extraLeaves, ∀ c ∈ proxyCs ++ newCs, e.2.2 ≠ c.bytes := fun e he c hc =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExCs e he) c hc)
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ anchorSfxs, ¬ List.IsSuffix sfx e.2.2 := by
    intro e he sfx hsfx hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1 hdrop
  have h_ex_nosuf : ∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves,
      List.IsSuffix e₂.2.2 e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2 := by
    intro e₁ he₁ e₂ he₂ hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
      exact absurd hdrop h
  have h_ex_ne_lit : ∀ e ∈ extraLeaves,
      e.2.2.length ≠ 1 ∧ ∀ lb ∈ pqxdhSerNameBytes, e.2.2 ≠ lb := fun e he => by
    have h1 := List.all_eq_true.mp hExLit e he
    simp only [Bool.and_eq_true] at h1
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  have h_cai_no_ex : ∀ c ∈ proxyCs ++ newCs, c.ai = true →
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 c.bytes) ∧
      c.bytes.length ≠ 1 ∧
      (∀ lb ∈ pqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc hai
    have h1 := List.all_eq_true.mp hCsEx c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    have h2 := List.all_eq_true.mp h1.1.1 e he
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop
  -- Classify `x₁`: covered by `newCs`, or equal to `(randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB)`
  have hx₁_cls : (∃ c₁ ∈ newCs, EntryCovered (visPts ++ newPts) shapeFn c₁ x₁) ∨
      (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ x₁ = (randTerm ts sz, randTerm ts sz, bs)) := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁
    rcases (gamma'_swap16_eq h16 (hNewNB t₁ ht₁)).2.2 x₁ hmx₁ with rfl | hsw
    · exact Or.inr ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩
    · exact Or.inl (hNew x₁ (List.mem_flatMap.mpr ⟨t₁, ht₁, hsw⟩))
  -- Classify `x₂`: covered by `proxyCs ++ newCs`, OR an extraLeaf, OR an anchor-suffix concat,
  -- OR a strict-longer suffix of an extraLeaf (non-injective `PQXDHState` concat),
  -- OR a non-injective `PQXDHState` serialization literal.
  have hx₂_cls : (∃ c₂ ∈ proxyCs ++ newCs, EntryCovered (visPts ++ newPts) shapeFn c₂ x₂) ∨
      (∃ ts sz bs, (ts, sz, bs) ∈ extraLeaves ∧ x₂ = (randTerm ts sz, randTerm ts sz, bs)) ∨
      (DY.Libsignal.Composed.Refinement.assumedInjective x₂.1 = false ∧
        ((∃ sfx ∈ anchorSfxs, List.IsSuffix sfx x₂.2.2) ∨
         (∃ e ∈ extraLeaves, List.IsSuffix e.2.2 x₂.2.2 ∧ e.2.2.length < x₂.2.2.length) ∨
         (x₂.2.2.length = 1 ∨ x₂.2.2 ∈ pqxdhSerNameBytes))) := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂
      rw [hsts, hsends, hpts] at ht₂
      simp only [List.mem_append, List.mem_map] at ht₂
      rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec') | hpt
      · rcases (gamma'_swap16_eq h16 (hSendsNB t₂ hsend)).2.2 x₂ hmx₂ with rfl | hsw
        · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩)
        · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hsend], hsw⟩)
          exact Or.inl ⟨c₂, List.mem_append_left _ hc₂, hcov₂⟩
      · rcases serialize_localTR_memo interp (realOpaqueSem interp) g ls hmx₂ with
            ⟨p, hp, hmxp⟩ | ⟨hinj₂, hsfx₂⟩
        · rcases (gamma'_swap16_eq h16 (hStsRootsNB ls hls p hp)).2.2 x₂ hmxp with rfl | hsw
          · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩)
          · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨p, by
              simp only [List.mem_append, List.mem_flatMap]
              exact Or.inl (Or.inr ⟨ls, hls, hp⟩), hsw⟩)
            exact Or.inl ⟨c₂, List.mem_append_left _ hc₂, hcov₂⟩
        · refine Or.inr (Or.inr ⟨hinj₂, Or.inl ⟨_, hAnchors ls hls, ?_⟩⟩)
          have hanc := hStsAnchorNB ls hls
          rw [← gamma_swap16_eq h16 hanc.1, ← gamma_swap16_eq h16 hanc.2]
          exact hsfx₂
      · unfold storedSecretsKg at hsec'
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec'
        cases hget : tr.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          rcases hSecCover i ls hget with ⟨hnb, hcov⟩ | ⟨hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
          · rcases (gamma'_swap16_eq h16 (noBareRand16_serialize_pqxdh ls hnb)).2.2 x₂ hmx₂ with rfl | hsw
            · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩)
            · obtain ⟨c₂, hc₂, hcov₂⟩ := hcov x₂ hsw
              exact Or.inl ⟨c₂, List.mem_append_left _ hc₂, hcov₂⟩
          · rcases serialize_pqxdh_memo_all interp (realOpaqueSem interp) g ls hpart hmx₂ with
                hmxsk | ⟨hinj₂, hsuf, hlt⟩ | ⟨hinj₂, hlit⟩
            · rw [hsk_eq, gamma'_randTerm_cl] at hmxsk
              simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
              exact Or.inr (Or.inl ⟨ts, sz, g.σ ts sz, hmem_ex, hmxsk⟩)
            · have hγsk : gamma interp (realOpaqueSem interp) g ls.state.sk = g.σ ts sz := by
                rw [hsk_eq]; unfold gamma; rw [gamma'_randTerm_cl]; simp [hsz, node]
              rw [hγsk] at hsuf hlt
              exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inl ⟨(ts, sz, g.σ ts sz), hmem_ex, hsuf, hlt⟩)⟩)
            · exact Or.inr (Or.inr ⟨hinj₂, Or.inr (Or.inr hlit)⟩)
      · rcases (gamma'_swap16_eq h16 (hPtsNB t₂ hpt)).2.2 x₂ hmx₂ with rfl | hsw
        · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩)
        · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy x₂ (List.mem_flatMap.mpr ⟨t₂, by simp [hpt], hsw⟩)
          exact Or.inl ⟨c₂, List.mem_append_left _ hc₂, hcov₂⟩
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      rcases (gamma'_swap16_eq h16 (hNewNB t₂ ht₂)).2.2 x₂ hmx₂ with rfl | hsw
      · exact Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed ks.coinsB, h16_in, rfl⟩)
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hNew x₂ (List.mem_flatMap.mpr ⟨t₂, ht₂, hsw⟩)
        exact Or.inl ⟨c₂, List.mem_append_right _ hc₂, hcov₂⟩
  -- Combine `hx₁_cls` and `hx₂_cls`:
  rcases hx₁_cls with ⟨c₁, hc₁_mem, hc₁_cov⟩ | ⟨ts₁, sz₁, bs₁, he₁, rfl⟩
  · rcases hx₂_cls with ⟨c₂, hc₂_mem, hc₂_cov⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hinj₂, hbad₂⟩
    · by_cases hb_eq : c₁.bytes = c₂.bytes
      · have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
        have hbuck : c₂ ∈ trieBucket
            ((proxyCs ++ newCs).foldl
              (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
            (firstTwoBytesKey c₁.bytes) := by
          rw [hkey]
          exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
            (Or.inl hc₂_mem)
        have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck
        exact candPairSafe_sound hc₁_cov hc₂_cov hsafe ⟨hne_sh, hinj, hpt₁', hpt₂', hbytes⟩
      · exact hb_eq (hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm))
    · exact h_ex_ne_c (ts₂, sz₂, bs₂) he₂ c₁ (List.mem_append_right _ hc₁_mem)
        (hbytes.symm.trans hc₁_cov.1.symm)
    · have hinj₁ : DY.Libsignal.Composed.Refinement.assumedInjective x₁.1 = true := by
        rcases hinj with h1 | h2
        · exact h1
        · rw [hinj₂] at h2; cases h2
      have hc₁_ai := hc₁_cov.2.1 hinj₁
      rcases hbad₂ with ⟨sfx, hsfx, hsub⟩ | ⟨e, he, hsub, _⟩ | hlit
      · have hanc₁ := List.all_eq_true.mp hAnchorOk c₁ hc₁_mem
        simp only [hc₁_ai, Bool.not_true, Bool.false_or] at hanc₁
        have hno_sfx := List.all_eq_true.mp hanc₁ sfx hsfx
        rw [← hbytes, ← hc₁_cov.1] at hsub
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
        rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop
      · rw [← hbytes, ← hc₁_cov.1] at hsub
        exact (h_cai_no_ex c₁ (List.mem_append_right _ hc₁_mem) hc₁_ai).1 e he hsub
      · rcases hlit with hlen1 | hname
        · exact (h_cai_no_ex c₁ (List.mem_append_right _ hc₁_mem) hc₁_ai).2.1
            (by rw [hc₁_cov.1, hbytes]; exact hlen1)
        · exact (h_cai_no_ex c₁ (List.mem_append_right _ hc₁_mem) hc₁_ai).2.2 x₂.2.2 hname
            (hc₁_cov.1.trans hbytes)
  · rcases hx₂_cls with ⟨c₂, hc₂_mem, hc₂_cov⟩ | ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, hbad₂⟩
    · exact h_ex_ne_c (ts₁, sz₁, bs₁) he₁ c₂ hc₂_mem (hbytes.trans hc₂_cov.1.symm)
    · obtain ⟨rfl, rfl, _⟩ := h_ex_nosuf (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂
        (by rw [hbytes])
      exact hne_sh rfl
    · rcases hbad₂ with ⟨sfx, hsfx, hsub⟩ | ⟨e, he, hsub, hlt⟩ | hlit
      · rw [← hbytes] at hsub
        exact h_ex_no_anc (ts₁, sz₁, bs₁) he₁ sfx hsfx hsub
      · rw [← hbytes] at hsub hlt
        obtain ⟨_, _, heq_bs⟩ := h_ex_nosuf (ts₁, sz₁, bs₁) he₁ e he hsub
        rw [heq_bs] at hlt; omega
      · rcases hlit with hlen1 | hname
        · exact (h_ex_ne_lit (ts₁, sz₁, bs₁) he₁).1 (by rw [hbytes]; exact hlen1)
        · exact (h_ex_ne_lit (ts₁, sz₁, bs₁) he₁).2 x₂.2.2 hname hbytes

/-! ## 4. `KyberMismatchOnKeygen` and `MacTagForgeryOrCollisionKg` Refutations -/

theorem not_kyberMismatchOnKeygen_of_view_none {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {p : PreKeyFields} {x : PreKeyRepKg}
    (hnone : x.ct.view? DY.PQKem.Encap.SubF = none) :
    ¬ KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hct_eq, _, _, _, _⟩
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) hct_eq
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [hnone, DY.BytesView.view_pack] at hv
  cases hv

theorem not_kyberMismatchOnKeygen_of_kemEncap_eq {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRepKg}
    {e₀ : DY.Bytes} {pk sk ct ss : HwBytes}
    (hReal : RealPrimsMatchKg interp)
    (hkid : p.kyberPreKeyId = some 1#32)
    (hxct : x.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) e₀).1)
    (hpk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).1 = pk)
    (hsk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 = sk)
    (hpk_len : pk.length = 1568)
    (hsk_len : sk.length = 3168)
    (he_len : (gamma interp S g e₀).length = 32)
    (hct_len : ct.length = 1568)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps pk (gamma interp S g e₀) = (ct, ss))
    (hDec : CryptoGames.MLKEM.kyber1024Decaps sk ct = ss) :
    ¬ KyberMismatchOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g p x := by
  rintro ⟨kid, pqskTerm, seed, eTerm, ct', ss', hkid', _, hseed', hct_eq, _, _, henc', hndec'⟩
  rw [hkid] at hkid'; injection hkid' with hkid_eq; subst hkid_eq
  unfold keygenKyberSeed? at hseed'
  simp only [↓reduceIte, Option.some.injEq] at hseed'; subst hseed'
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj (hxct.symm.trans hct_eq)
  rw [hpk] at henc'
  rw [hsk] at hndec'
  let pkV : List.Vector (BitVec 8) 1568 := ⟨pk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨gamma interp S g e₀, he_len⟩
  have henc_i := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [pk, gamma interp S g e₀] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc_i
  have henc_fst : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = ct := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hEnc
  have henc_snd : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = ss := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hEnc
  rw [henc_fst, henc_snd] at henc_i
  rw [henc_i] at henc'
  simp only [Option.map_some, List.take_left' hct_len, List.drop_left' hct_len,
    Option.some.injEq, Prod.mk.injEq] at henc'
  rcases henc' with ⟨rfl, rfl⟩
  let skV : List.Vector (BitVec 8) 3168 := ⟨sk, hsk_len⟩
  let ctV : List.Vector (BitVec 8) 1568 := ⟨ct, hct_len⟩
  have hdec_i := hReal.2.2.2.2.2.2 skV ctV
  change interp kyberDecapsSymbol [sk, ct] =
    some (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList at hdec_i
  have hdec_vec : (CryptoGames.MLKEM.kyber1024DecapsVec skV ctV).toList = ss := by
    unfold CryptoGames.MLKEM.kyber1024DecapsVec; exact hDec
  rw [hdec_vec] at hdec_i
  exact hndec' hdec_i

private theorem compKyberSk_len_cl : compKyberSk.length = 3168 := by
  unfold compKyberSk
  rw [List.length_drop, Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length]

private theorem compKyberE0_len_cl : compKyberE0.length = 32 :=
  Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast_length 32 _

theorem not_kyberMismatchOnKeygen_compKyberRow0 {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRepKg}
    {e₀ : DY.Bytes}
    (hReal : RealPrimsMatchKg interp)
    (hkid : p.kyberPreKeyId = some 1#32)
    (hxct : x.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) e₀).1)
    (hpk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).1 = compKyberPk)
    (hsk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 = compKyberSk)
    (he : gamma interp S g e₀ = compKyberE0) :
    ¬ KyberMismatchOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g p x := by
  obtain ⟨hEnc0, hDec0⟩ := compKyberRow0_encaps_decaps
  exact not_kyberMismatchOnKeygen_of_kemEncap_eq hReal hkid hxct hpk hsk
    compKyberPk_length compKyberSk_len_cl (he.symm ▸ compKyberE0_len_cl)
    compKyberCt0_length (he.symm ▸ hEnc0) hDec0

/-- Refutes `MacTagForgeryOrCollisionKg` whenever `ctxs = [ctx]` is a singleton trial whose
`ownSalts` are all contained in `honest`. -/
theorem not_macTagForgeryOrCollisionKg_of_singleton_ownSalts_sub {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : DY.Bytes → Prop} {honest : List DY.Bytes}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {ctx : TrialCtxKg}
    (hsub : ∀ k ∈ ctx.ownSalts, k ∈ honest) :
    ¬ MacTagForgeryOrCollisionKg interp S g known honest msg [ctx] := by
  rintro (hunk | htrunc)
  · obtain ⟨c, hc, seed, _, k, hk, _, _, hall⟩ := hunk
    rw [List.mem_singleton] at hc; subst hc
    exact hall k (hsub k hk) rfl
  · obtain ⟨c, hc, seed, hseed, _, _, _, c₀, hc₀, seed₀, hseed₀, hne, _⟩ := htrunc
    rw [List.mem_singleton] at hc hc₀; subst hc; subst hc₀
    rw [hseed] at hseed₀; injection hseed₀ with hseq; subst hseq
    exact hne rfl

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
