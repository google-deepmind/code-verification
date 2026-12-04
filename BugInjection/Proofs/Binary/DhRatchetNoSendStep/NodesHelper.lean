/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvCleanExplain
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.PtNoCollision
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.PtSymKem
import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.PtCoins
import DY.Bytes.Basic
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
Auxiliary lemmas for the `keygen` specification half of `DhRatchetNoSendStepCli`:
1. `not_memoCollisionOn_dhEv3_real`: single-ghost `¬ MemoCollisionOn` at Call 3 (`dhEv3`, 21B).
2. `extraLeavesDisjoint_dhEv2`: kernel-certified `ExtraLeavesDisjoint` at Call 2 (`dhEv2`, fresh
   PreKey) covering all 181 DAG nodes, `TRState` proxy roots, `PQXDHState` secrets, and
   `shiftExtraLeavesKg keygenSetup false`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open ByteSpecs (hmacWith)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet (TRState computeMac kdfCk spqrA2B trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BytesMatchEntry Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step
   VisEntry assumedInjective bobTrials clamp concretizeAll concretizeConcat concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemSS concretizeLit concretizeRandom
   concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeSym concretizeTrWire concretizeTrunc gDh gDhPk gKdf0 gKemEncap gKemSS gSym0 gamma
   gamma' honestSaltsOf litOf node ofByteArray opaqueNode plaintextTerms prefixTerms principalTerms
   randTerm runTrace setupRandomsAt setupTrace spqrKeyBytes spqrKeyNode storedSecrets storedStates
   trWireBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli (keygenSetup setup trace)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast_eq_real interp_aesEnc_real interp_x25519Dh_real interp_x25519Pub_real
   x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_sym ms_pack_trunc)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2 dhEv3 dhEv4)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.PtSymKem
  (SymKemRowOK prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.PtCoins
  (GoodSendLen matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
  (bOfFor bOfFor_eq_bytesOf bytesOfReal dagOpRealBytesOk dagPairwiseOk_eq_of_ai_for dagRealNodeOk
   dagRealNodeOkWith dagRealNodeOk_of_id withRealZ withRealZ_eq)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
  (IsU32SmallBytes gamma_concat_for gamma_literalToBytes_for gamma'_tLit_eq_for
   literalToBytes_eq_tLit safeMemoFor_bytesLike_empty safeMemoFor_mem_bool
   safeMemoFor_mem_uint32_small safeMemoFor_recvTailTerm_0_1)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
  (dhEv1CoinsFast dhEv1CoinsFast_len dhP0 ofByteArray_alice ofByteArray_bob ofByteArray_pqxdhLabel
   ofByteArray_whisperMsgKeys ofByteArray_whisperRatchet)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain
  (bobTrialTermsClean bobTrialTerms_clean2 bobTrials_clean2 gClean honestSaltsOf_ssClean2
   plaintextTerms_visClean2 pqAddrBytes_eq_serialize runTrace_ssClean2 sendTerms_visClean2
   ssClean2 storedSecretsClean storedSecrets_t6Clean storedStatesClean storedStates_t6Clean
   t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
  (encMacPure encMac_clean_eq encOutPure encOut_clean_eq encWirePure encWire_clean_eq
   key0Pure key0_eq keys1_eq o1Pure o1_eq pqMsgPure pts0 stA0Pure stA0_eq)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq ai_lit_pack_eq ai_trWire_pack_eq concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
  (bool_serialize_singleton_head uint32_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt gamma'_randTerm_32 gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tCat tDh tDhPk tKdf tKemEnc tKemSS tLit tRnd tSSendM tSym tTr8 tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesBytesDisjointBool
   shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhKeysDisjoint dhKeysDisjoint_of_bytesBool)

/-! ## 1. Single-Ghost `¬ MemoCollisionOn` for Call 3 (`dhEv3`) -/

private theorem length_flatMap_cbc_block :
    ∀ (cs : List CryptoGames.CBC.Block),
      (cs.flatMap CryptoGames.CBC.blockToBytesLE).length = 16 * cs.length
  | [] => rfl
  | _ :: cs => by
    have h16 : ∀ b, (CryptoGames.CBC.blockToBytesLE b).length = 16 := fun _ => by
      simp [CryptoGames.CBC.blockToBytesLE]
    simp only [List.flatMap_cons, List.length_append, h16,
      length_flatMap_cbc_block cs, List.length_cons]
    omega

private theorem aesCbcEncrypt_length_mod16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (p : List (BitVec 8)) :
    (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv p).length % 16 = 0 := by
  let vp : List.Vector (BitVec 8) p.length := ⟨p, rfl⟩
  change ((CryptoGames.CBC.cbcEncrypt (E k) iv
    (CryptoGames.CBC.pkcs7Blocks vp)).toList.flatMap
    CryptoGames.CBC.blockToBytesLE).length % 16 = 0
  rw [length_flatMap_cbc_block]
  omega

private theorem nonRandom_assumedInjective_real
    {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {T : ExecTrace} {u sh : DY.Bytes} {v : HwBytes}
    (hc : ExternContractsHoldCli i) (hReal : RealPrimsMatch i)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows T)
    (hrow : SymKemRowOK i S g T (u, sh, v))
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma i S g x.entropy).length = 32)
    (hlen : GoodSendLen (gamma i S g u).length) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  obtain ⟨hgt8, hmod16, hne32, _, hne1568⟩ := hlen
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk i S g x]
      dsimp only [gDhPk, concretizeDhPk, node]; exact hc.1.x25519_public_key_length _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh i S g x]
      dsimp only [gDh, concretizeDh, node]; exact hc.1.x25519_agreement_length _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kdf i S g x]
      exact length_hmacWith_32 (sha256CompressFunction i) _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    have ⟨hk32, hiv16_le⟩ :
        (gamma i S g x.key).length = 32 ∧ 16 ≤ (gamma i S g x.iv).length := by
      rcases hrow.1 x rfl with hak | hlen_kv
      · exact False.elim (hnot_known hak)
      · exact hlen_kv
    have hiv16 : ((gamma' i S g x.iv).bytes.take 16).length = 16 := by
      change ((gamma i S g x.iv).take 16).length = 16
      simp [Nat.min_eq_left hiv16_le]
    have henc := hReal.2.1 (gamma' i S g x.msg).bytes (gamma' i S g x.key).bytes
      ((gamma' i S g x.iv).bytes.take 16) hk32 hiv16
    have hg : (gamma i S g x.pack).length % 16 = 0 := by
      unfold gamma; rw [ms_pack_sym i S g x]
      dsimp only [gSym0, concretizeSym, node]; rw [henc, Option.getD_some]
      exact aesCbcEncrypt_length_mod16 _ _ _ _
    exact False.elim (hmod16 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma i S g x.pack).length ≤ 8 := by
      have htake : gamma i S g x.pack = (gamma i S g x.input).take 8 := by
        unfold gamma; rw [ms_pack_trunc i S g x]; rfl
      rw [htake]; exact List.length_take_le 8 _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    have hpk1568 : (gamma i S g x.pk).length = 1568 := by
      rcases hrow.2.1 x rfl with hak | hpk
      · exact False.elim (hnot_known hak)
      · exact hpk
    unfold gamma at hgt8 hne1568
    rw [ms_pack_kemEncap i S g x] at hgt8 hne1568
    dsimp only [gKemEncap, concretizeKemEncap] at hgt8 hne1568
    split at hgt8
    · rename_i h32
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' i S g x.pk).bytes, hpk1568⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' i S g x.entropy).bytes, h32⟩
      have henc := hReal.2.2.2.2.2.1 pkV eV
      change i kyberEncapsSymbol
        [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes] = some _ at henc
      simp only [h32, ↓reduceIte, node, henc, Option.getD_some,
        List.length_take, List.length_append, List.Vector.toList_length] at hne1568
      exact False.elim (hne1568 (by decide))
    · dsimp only [opaqueNode] at hgt8; cases hgt8
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    have hpk1568 : (gamma i S g x.pk).length = 1568 := by
      rcases hrow.2.2 x rfl with hak | hpk
      · exact False.elim (hnot_known hak)
      · exact hpk
    have he32 : (gamma' i S g x.entropy).bytes.length = 32 := hss32 x rfl
    let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' i S g x.pk).bytes, hpk1568⟩
    let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' i S g x.entropy).bytes, he32⟩
    have henc := hReal.2.2.2.2.2.1 pkV eV
    change i kyberEncapsSymbol
      [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes] = some _ at henc
    have hg : (gamma i S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kemSS i S g x]
      dsimp only [gKemSS, concretizeKemSS]
      simp only [he32, ↓reduceIte, node, henc, Option.getD_some,
        Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.realCliHooks_encaps_drop_length]
    exact False.elim (hne32 hg)

private def hasInfixDh (needle : HwBytes) : HwBytes → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || hasInfixDh needle xs

private theorem isPrefixOf_of_isPrefix_dh :
    ∀ {a b : HwBytes}, a <+: b → a.isPrefixOf b = true
  | [], _, _ => rfl
  | x :: xs, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    exact isPrefixOf_of_isPrefix_dh ⟨t, rfl⟩

private theorem hasInfixDh_append_left {a : HwBytes} :
    ∀ (s b : HwBytes), hasInfixDh a b = true → hasInfixDh a (s ++ b) = true
  | [], _, h => h
  | _ :: xs, b, h => by
    simp only [List.cons_append, hasInfixDh, Bool.or_eq_true]
    exact Or.inr (hasInfixDh_append_left xs b h)

private theorem hasInfixDh_of_isInfix {a c : HwBytes} (h : a <:+: c) :
    hasInfixDh a c = true := by
  rcases h with ⟨s, t, rfl⟩
  have hpre : hasInfixDh a (a ++ t) = true := by
    cases a with
    | nil => cases t <;> rfl
    | cons x xs =>
      simp only [List.cons_append, hasInfixDh, Bool.or_eq_true]
      exact Or.inl (isPrefixOf_of_isPrefix_dh ⟨t, rfl⟩)
  rw [List.append_assoc]
  exact hasInfixDh_append_left s _ hpre

private theorem dhEv3_good_len : GoodSendLen dhEv3.input.length := by decide +kernel

private theorem dhEv3_no_infix_0 : hasInfixDh dhEv3.input dhEv0.coins = false := by decide +kernel
private theorem dhEv3_no_infix_1 : hasInfixDh dhEv3.input dhEv1.coins = false := by decide +kernel
private theorem dhEv3_no_infix_2 : hasInfixDh dhEv3.input dhEv2.coins = false := by decide +kernel

private theorem setupRandomsAt_size_32_or_64_dh {r : ProtocolSetup} {p : Nat × Nat}
    (hne : r.alice ≠ r.bob) (hp : p ∈ setupRandomsAt r) : p.2 = 32 ∨ p.2 = 64 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hne] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      exact Or.inl rfl
    · cases hopk

theorem not_memoCollisionOn_dhEv3_real
    (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry)
    (hfit : CliSetupMatchesRealPinned setup (interp', realCliHooks) r0)
    (_hSpqr : RealSpqrMatch S)
    (hex : Explains interp' r0 S g0 ss0 vis0 [.run dhEv0, .run dhEv1, .run dhEv2])
    (hpt : g0.σ (runTrace r0 ss0).length 32 = dhEv3.input) :
    ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  have hlen_good : GoodSendLen dhEv3.input.length := dhEv3_good_len
  have hno_infix : ∀ rEv, CliEvent.run rEv ∈ [.run dhEv0, .run dhEv1, .run dhEv2] →
      ¬ (dhEv3.input <:+: rEv.coins) := by
    intro rEv hrEv hinf
    simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hrEv
    have ht := hasInfixDh_of_isInfix hinf
    rcases hrEv with rfl | rfl | rfl
    · rw [dhEv3_no_infix_0] at ht; cases ht
    · rw [dhEv3_no_infix_1] at ht; cases ht
    · rw [dhEv3_no_infix_2] at ht; cases ht
  obtain ⟨⟨hcf, hc, hReal⟩, _, _⟩ := hfit
  have hwf := hcf.1
  intro hmcol
  let tr := runTrace r0 ss0
  unfold MemoCollisionOn at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, _⟩ := gamma'_randTerm_32 interp' S g0 tr.length
  rw [hmemo_pt] at hx₁_new
  rcases List.mem_singleton.mp hx₁_new with rfl
  have hx₁_in_pts : randTerm tr.length 32 ∈ plaintextTerms vis0 ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hx₂_not_pts, hx₂_inj, hx₂_not_known⟩ := hx₁_pts_imp hx₁_in_pts
  have hx₂_bytes : x₂.2.2 = dhEv3.input := hbytes_eq.symm.trans hpt
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r0 tr vis0).flatMap (fun t => (gamma' interp' S g0 t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew
      rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_not_known hx₂_bytes
  cases hx₂_bytes
  have hrow := prefixTerms_symKemOK hwf hex ht₀ (u, sh, dhEv3.input) hx₂_memo
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv interp' S g0 t₀ u sh dhEv3.input hx₂_memo
  have hlen_u : GoodSendLen (gamma interp' S g0 u).length := hgam_u ▸ hlen_good
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_real hc hReal hx₂_inj hx₂_not_known hrow hss32 hlen_u
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero interp' S g0 rnd hsz_ne
  have hb_eq_σ : dhEv3.input = g0.σ rnd.timestamp rnd.size := by
    rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hNe : r0.alice ≠ r0.bob := hwf.1
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh dhEv3.input rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r0).length
  · have hrnd_s : RandAt (setupTrace r0) rnd.timestamp rnd.size :=
      randAt_of_le_of_lt (runSteps_le ss0 _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_eq : g0.σ rnd.timestamp rnd.size = r0.fresh rnd.timestamp rnd.size :=
      hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hfresh_b : dhEv3.input = r0.fresh rnd.timestamp rnd.size := hb_eq_σ.trans hfresh_eq
    have hfresh_len : (r0.fresh rnd.timestamp rnd.size).length = rnd.size :=
      hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hlen_eq : dhEv3.input.length = rnd.size := by rw [hfresh_b, hfresh_len]
    rcases setupRandomsAt_size_32_or_64_dh hNe hsetup_mem with h32 | h64
    · exact hlen_good.2.2.1 (hlen_eq.trans h32)
    · exact hlen_good.2.2.2.1 (hlen_eq.trans h64)
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g0.σ rnd.timestamp rnd.size).length = rnd.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : dhEv3.input.length = 32 := by rw [hb_eq_σ, hlen32, hsz32]
      exact hlen_good.2.2.1 hlen_eq
    · unfold BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hp_eq : gamma interp' S g0 (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      have hb_eq_p : dhEv3.input = p := by rw [hgam_u, hu_eq_rand, hp_eq]
      exact hno_infix rEv hrEv_mem (hb_eq_p ▸ hp_infix)

private theorem interp_kyberEncaps_row0_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyberPk, compKyberE0] = some (compKyberCt0 ++ compKyberSs0) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, by decide⟩
  have h := hReal.2.2.2.2.2.1 pkV eV
  obtain ⟨hEnc0, _⟩ := compKyberRow0_encaps_decaps
  change interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at h
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.fst hEnc0
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec; exact congrArg Prod.snd hEnc0
  rw [h1, h2] at h; exact h

/-! ## 2. Exact DAG-Bytes Coverage & `ExtraLeavesDisjoint` for Call 2 (`dhEv2`) -/

section Unsealed
unseal DY.Bytes

private def extraTinyBytes : List HwBytes :=
  [ dhAesPt0, [], [0#8], [1#8],
    [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8],
    [0x62#8, 0x6f#8, 0x62#8],
    [1#8, 0#8],
    [0#8, 0#8, 0#8, 0#8], [0#8, 0#8, 0#8, 1#8], [1#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 2#8], [2#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    [0#8, 0#8, 0#8, 1#8, 1#8, 0#8],
    [1#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    [0#8, 0#8, 0#8, 2#8, 1#8, 0#8],
    [2#8, 0#8, 0#8, 0#8, 1#8, 0#8] ]

private def allBytesDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  ((List.range dagSize).map bOf) ++ extraTinyBytes

private def injBytesDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  dhAesPt0 :: ((List.range dagSize).filter (fun id => (opOf id).isAI && id != 92)).map bOf

private def anchorSfxsDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  [ bOf ckInitId ++ [0#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    bOf ckInitId ++ [0#8, 0#8, 0#8, 1#8, 1#8, 0#8],
    bOf ckInitId ++ [1#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    bOf ckInitId ++ [0#8, 0#8, 0#8, 2#8, 1#8, 0#8],
    bOf ckInitId ++ [2#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    [0#8] ++ bOf ikAId, [1#8] ++ bOf ikAId,
    [0#8] ++ bOf ikBId, [1#8] ++ bOf ikBId,
    [0#8] ++ bOf spkBId, [1#8] ++ bOf spkBId,
    [0#8] ++ bOf pqskBId, [1#8] ++ bOf pqskBId ]

private abbrev allBytesDh : List HwBytes := allBytesDhWith bytesOfReal
private abbrev injBytesDh : List HwBytes := injBytesDhWith bytesOfReal
private abbrev anchorSfxsDh : List HwBytes := anchorSfxsDhWith bytesOfReal

set_option maxRecDepth 400000 in
private theorem dh_extra_disjoint_fast :
    withRealZ (fun bOf =>
      forceListBV8 keygenSetup.coinsA fun cA =>
      forceListBV8 keygenSetup.coinsB fun cB =>
        shiftExtraLeavesBytesDisjointBool
          (allBytesDhWith bOf) (injBytesDhWith bOf) (anchorSfxsDhWith bOf)
          (shiftExtraLeavesKg
            ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
              keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by
  rfl_kernel

private theorem dh_extra_disjoint_bool :
    shiftExtraLeavesBytesDisjointBool allBytesDh injBytesDh anchorSfxsDh
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := dh_extra_disjoint_fast
  rw [withRealZ_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

/-- Secret keys appearing in `Dh.SubF` subterms of Call 2 (`dhEv2`) clean terms. -/
@[expose] def dhKeysDh : List DY.Bytes :=
  [HonestSession.ikA, HonestSession.ikB, HonestSession.spkB, randTerm 22 32, HonestSession.dhsA]

private def DhPkMatchOk (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.2.2 = bytesOfReal pk0Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.ikA) ∧
  (x.2.2 = bytesOfReal pk1Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.ikB) ∧
  (x.2.2 = bytesOfReal pk2Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.spkB) ∧
  (x.2.2 = bytesOfReal ekId → x.2.1 = DY.DiffieHellman.dhPk (randTerm 22 32)) ∧
  (x.2.2 = bytesOfReal pk4Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.dhsA)

private def MemoInDag (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo,
    x.2.2 ∈ allBytesDh ∧ (assumedInjective x.1 = true → x.2.2 ∈ injBytesDh) ∧ DhPkMatchOk x

private def DagBytesAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) (id : Nat) : Prop :=
  id < dagSize ∧ (gamma' interp S g t).bytes = bytesOfReal id ∧ MemoInDag interp S g t

private theorem mem_allBytesDh_of_id {id : Nat} (hid : id < dagSize) :
    bytesOfReal id ∈ allBytesDh :=
  List.mem_append_left _ (List.mem_map.mpr ⟨id, List.mem_range.mpr hid, rfl⟩)

private theorem mem_injBytesDh_of_id {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true)
    (hne92 : id ≠ 92) :
    bytesOfReal id ∈ injBytesDh :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨id, List.mem_filter.mpr
    ⟨List.mem_range.mpr hid, Bool.and_eq_true_iff.mpr ⟨hai, bne_iff_ne.mpr hne92⟩⟩, rfl⟩)

private theorem dagRealOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpRealBytesOk bytesOfReal id (opOf id) (bytesOfReal id) = true := by
  have h := dagRealNodeOk_of_id hid
  unfold dagRealNodeOk dagRealNodeOkWith at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem bytesOfReal_eq_bytesOf {id : Nat} (hid : id < zPrkId) :
    bytesOfReal id = bytesOf id := by
  have h := bOfFor_eq_bytesOf true hid
  unfold bOfFor at h
  exact h

private theorem dhPk_bytes_len32 :
    (bytesOfReal pk0Id).length = 32 ∧ (bytesOfReal pk1Id).length = 32 ∧
    (bytesOfReal pk2Id).length = 32 ∧ (bytesOfReal ekId).length = 32 ∧
    (bytesOfReal pk4Id).length = 32 := by
  rw [bytesOfReal_eq_bytesOf (id := pk0Id) (by decide),
      bytesOfReal_eq_bytesOf (id := pk1Id) (by decide),
      bytesOfReal_eq_bytesOf (id := pk2Id) (by decide),
      bytesOfReal_eq_bytesOf (id := ekId) (by decide),
      bytesOfReal_eq_bytesOf (id := pk4Id) (by decide)]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem dhPkMatchOk_of_len_ne32 {x : DY.Bytes × DY.Bytes × HwBytes}
    (hne : x.2.2.length ≠ 32) : DhPkMatchOk x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := dhPk_bytes_len32
  exact ⟨fun h => absurd (h ▸ h0) hne, fun h => absurd (h ▸ h1) hne,
    fun h => absurd (h ▸ h2) hne, fun h => absurd (h ▸ h3) hne, fun h => absurd (h ▸ h4) hne⟩

private theorem ne_bytesOfReal_of_ne {i j : Nat} (hi : i < dagSize) (hj : j < dagSize)
    (hai : (opOf j).isAI = true) (hne : i ≠ j) : bytesOfReal i ≠ bytesOfReal j :=
  fun h => hne (dagPairwiseOk_eq_of_ai_for true hi hj (Or.inr hai) h)

private theorem dhPkMatchOk_of_id_ne {id : Nat} (hid : id < dagSize)
    (h0 : id ≠ pk0Id) (h1 : id ≠ pk1Id) (h2 : id ≠ pk2Id)
    (h3 : id ≠ ekId) (h4 : id ≠ pk4Id) (t sh : DY.Bytes) :
    DhPkMatchOk (t, sh, bytesOfReal id) :=
  ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h0),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h1),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h2),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h3),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h4)⟩

private theorem no_anchor_suffix_of_injBytesDh {b sfx : HwBytes}
    (hb : b ∈ injBytesDh) (hsfx : sfx ∈ anchorSfxsDh) : ¬ List.IsSuffix sfx b := by
  have hd := dh_extra_disjoint_bool
  unfold shiftExtraLeavesBytesDisjointBool at hd
  simp only [Bool.and_eq_true] at hd
  have h1 := List.all_eq_true.mp hd.2 b hb
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.1.1.2 sfx hsfx
  intro hsub
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exact h2 hdrop

private theorem dhPkMatchOk_of_anchor_sfx {x : DY.Bytes × DY.Bytes × HwBytes} {sfx : HwBytes}
    (hsfx : sfx ∈ anchorSfxsDh) (hsub : sfx <:+ x.2.2) : DhPkMatchOk x := by
  have h0 := no_anchor_suffix_of_injBytesDh
    (mem_injBytesDh_of_id (id := pk0Id) (by decide) (by decide) (by decide)) hsfx
  have h1 := no_anchor_suffix_of_injBytesDh
    (mem_injBytesDh_of_id (id := pk1Id) (by decide) (by decide) (by decide)) hsfx
  have h2 := no_anchor_suffix_of_injBytesDh
    (mem_injBytesDh_of_id (id := pk2Id) (by decide) (by decide) (by decide)) hsfx
  have h3 := no_anchor_suffix_of_injBytesDh
    (mem_injBytesDh_of_id (id := ekId) (by decide) (by decide) (by decide)) hsfx
  have h4 := no_anchor_suffix_of_injBytesDh
    (mem_injBytesDh_of_id (id := pk4Id) (by decide) (by decide) (by decide)) hsfx
  exact ⟨fun h => absurd (h ▸ hsub) h0, fun h => absurd (h ▸ hsub) h1,
    fun h => absurd (h ▸ hsub) h2, fun h => absurd (h ▸ hsub) h3, fun h => absurd (h ▸ hsub) h4⟩

private theorem dhPkMatchOk_dhPk_self {id : Nat} (hid : id < dagSize) (t : DY.Bytes)
    (hs : (id = pk0Id ∧ t = HonestSession.ikA) ∨
          (id = pk1Id ∧ t = HonestSession.ikB) ∨
          (id = pk2Id ∧ t = HonestSession.spkB) ∨
          (id = ekId ∧ t = randTerm 22 32) ∨
          (id = pk4Id ∧ t = HonestSession.dhsA)) :
    DhPkMatchOk (tDhPk t, tDhPk t, bytesOfReal id) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ => rfl,
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide))⟩
  · exact ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun _ => rfl,
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide))⟩
  · exact ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun _ => rfl,
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide))⟩
  · exact ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun _ => rfl,
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide))⟩
  · exact ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) (by decide)),
      fun _ => rfl⟩

private theorem gamma'_shape_rand32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) :
    (gamma' interp S g (randTerm ts 32)).shape = randTerm ts 32 := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom, node]

private theorem gamma'_shape_dhPk_rand32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) :
    (gamma' interp S g (DY.DiffieHellman.dhPk (randTerm ts 32))).shape =
      DY.DiffieHellman.dhPk (randTerm ts 32) := by
  have hg' := DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)
    ({ sk := randTerm ts 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  change (gamma' interp S g (tDhPk (randTerm ts 32))).shape = _
  rw [show gamma' interp S g (tDhPk (randTerm ts 32)) = _ from hg']
  dsimp only [concretizeDhPk, node]
  change tDhPk (gamma' interp S g (randTerm ts 32)).shape = _
  rw [gamma'_shape_rand32]; rfl

private theorem dba_congr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {t₁ t₂ : DY.Bytes} {id : Nat} (heq : t₁ = t₂) (h : DagBytesAt interp S g t₂ id) :
    DagBytesAt interp S g t₁ id := heq ▸ h

private theorem dba_litByteArray {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id : Nat} {ba : ByteArray} {bs : HwBytes}
    (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    DagBytesAt interp S g (DY.Literal.literalToBytes ba) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  have hbeq : bs = bytesOfReal id := beq_iff_eq.mp hok
  rw [literalToBytes_eq_tLit, hba]
  refine ⟨hid, by rw [gamma'_tLit_eq_for, hbeq], fun x hx => ?_⟩
  rw [gamma'_tLit_eq_for] at hx; rcases List.mem_singleton.mp hx with rfl
  refine ⟨hbeq ▸ mem_allBytesDh_of_id hid, fun hai => ?_, ?_⟩
  · dsimp only [tLit, litOf] at hai; rw [ai_lit_pack_eq] at hai; cases hai
  · rw [hbeq]
    exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _

private theorem dba_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id ts sz : Nat}
    (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hne92 : id ≠ 92 := by decide)
    (hg : g.σ ts sz = bytesOfReal id) :
    DagBytesAt interp S g (tRnd ts sz) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  have hpos : 0 < sz := of_decide_eq_true hok
  have hne0 : sz ≠ 0 := Nat.ne_of_gt hpos
  have hg' : gamma' interp S g (tRnd ts sz) =
      node (g.σ ts sz) (tRnd ts sz) (tRnd ts sz) [] := by
    unfold gamma' tRnd
    rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
    simp [concretizeRandom, hne0]
  refine ⟨hid, by rw [hg']; exact hg, fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_nil, List.mem_singleton] at hx
  rcases hx with rfl
  refine ⟨hg ▸ mem_allBytesDh_of_id hid,
    fun _ => hg ▸ mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92, ?_⟩
  change DhPkMatchOk (tRnd ts sz, tRnd ts sz, g.σ ts sz)
  rw [hg]
  exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
    (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _

private theorem dba_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : DagBytesAt interp S g tl l) (hr : DagBytesAt interp S g tr r) :
    DagBytesAt interp S g (tCat tl tr) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hg' : gamma' interp S g (tCat tl tr) =
      node ((gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes)
        (tCat tl tr) (tCat (gamma' interp S g tl).shape (gamma' interp S g tr).shape)
        [gamma' interp S g tl, gamma' interp S g tr] :=
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hl.2.1, hr.2.1, hok.2], fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · refine ⟨by dsimp only; rw [hl.2.1, hr.2.1, hok.2]; exact mem_allBytesDh_of_id hid, fun hai => ?_, ?_⟩
    · dsimp only [tCat] at hai
      change assumedInjective (DY.Concat.concat tl tr) = true at hai
      rw [ai_concat_eq] at hai; cases hai
    · change DhPkMatchOk (_, _, (gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes)
      rw [hl.2.1, hr.2.1, hok.2]
      exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
        (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
  · rcases List.mem_append.mp hsub with hxl | hxr
    · exact hl.2.2 x hxl
    · exact hr.2.2 x hxr

private theorem dba_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id sk : Nat} {tsk : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsh : (gamma' interp S g tsk).shape = tsk)
    (hself : (id = pk0Id ∧ tsk = HonestSession.ikA) ∨
             (id = pk1Id ∧ tsk = HonestSession.ikB) ∨
             (id = pk2Id ∧ tsk = HonestSession.spkB) ∨
             (id = ekId ∧ tsk = randTerm 22 32) ∨
             (id = pk4Id ∧ tsk = HonestSession.dhsA))
    (hsk : DagBytesAt interp S g tsk sk) :
    DagBytesAt interp S g (tDhPk tsk) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hlen32 : (bytesOfReal sk).length = 32 := Nat.beq_eq.mp hok.1.2
  have hi : (interp x25519PublicKeySymbol [clamp (bytesOfReal sk)]).getD [] = bytesOfReal id := by
    rw [interp_x25519Pub_real hReal hlen32, hok.2]
  have hg' : gamma' interp S g (tDhPk tsk) =
      node ((interp x25519PublicKeySymbol [clamp (gamma' interp S g tsk).bytes]).getD [])
        (tDhPk tsk) (tDhPk (gamma' interp S g tsk).shape) [gamma' interp S g tsk] :=
    DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)
      ({ sk := tsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hsk.2.1, hi], fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hxs
  · refine ⟨by dsimp only; rw [hsk.2.1, hi]; exact mem_allBytesDh_of_id hid,
      fun _ => by dsimp only; rw [hsk.2.1, hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
      ?_⟩
    change DhPkMatchOk (tDhPk tsk, tDhPk (gamma' interp S g tsk).shape, _)
    rw [hsh, hsk.2.1, hi]
    exact dhPkMatchOk_dhPk_self hid tsk hself
  · exact hsk.2.2 x hxs

private theorem dba_dh_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm : (bytesOfReal sk1).length = 32 ∧ (bytesOfReal pk2).length = 32 ∧
      x25519DhBytesFast (bytesOfReal sk1) (bytesOfReal pk2) = bytesOfReal id)
    (hsk1 : DagBytesAt interp S g tsk1 sk1)
    (hpk1 : DagBytesAt interp S g (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : DagBytesAt interp S g tsk2 sk2)
    (hpk2 : DagBytesAt interp S g (DY.DiffieHellman.dhPk tsk2) pk2) :
    DagBytesAt interp S g (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsk_len⟩, hpk_len⟩, hb_eq⟩ := hok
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
  by_cases hle : tsk2 ≤ tsk1
  · have hi : (interp x25519AgreementSymbol [clamp (bytesOfReal sk2), bytesOfReal pk1]).getD [] =
        bytesOfReal id := by
      rw [interp_x25519Dh_real hReal (Nat.beq_eq.mp hsk_len) (Nat.beq_eq.mp hpk_len), hb_eq]
    have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
        tDh (DY.DiffieHellman.dhPk tsk1) tsk2 := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hle, ↓reduceIte]
      rfl
    rw [hterm]
    have hg' := hg'_raw (DY.DiffieHellman.dhPk tsk1) tsk2
    refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hsk2.2.1, hpk1.2.1, hi], fun x hx => ?_⟩
    rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine ⟨by dsimp only; rw [hsk2.2.1, hpk1.2.1, hi]; exact mem_allBytesDh_of_id hid,
        fun _ => by dsimp only; rw [hsk2.2.1, hpk1.2.1, hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
        ?_⟩
      change DhPkMatchOk (_, _, _)
      rw [hsk2.2.1, hpk1.2.1, hi]
      exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
        (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
    · rcases List.mem_append.mp hsub with hxp | hxs
      · exact hpk1.2.2 x hxp
      · exact hsk2.2.2 x hxs
  · have hi : (interp x25519AgreementSymbol [clamp (bytesOfReal sk1), bytesOfReal pk2]).getD [] =
        bytesOfReal id := by
      rw [interp_x25519Dh_real hReal hcomm.1 hcomm.2.1, hcomm.2.2]
    have hterm : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 =
        tDh (DY.DiffieHellman.dhPk tsk2) tsk1 := by
      simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
        DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack, hle, ↓reduceIte]
      rfl
    rw [hterm]
    have hg' := hg'_raw (DY.DiffieHellman.dhPk tsk2) tsk1
    refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hsk1.2.1, hpk2.2.1, hi], fun x hx => ?_⟩
    rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine ⟨by dsimp only; rw [hsk1.2.1, hpk2.2.1, hi]; exact mem_allBytesDh_of_id hid,
        fun _ => by dsimp only; rw [hsk1.2.1, hpk2.2.1, hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
        ?_⟩
      change DhPkMatchOk (_, _, _)
      rw [hsk1.2.1, hpk2.2.1, hi]
      exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
        (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
    · rcases List.mem_append.mp hsub with hxp | hxs
      · exact hpk2.2.2 x hxp
      · exact hsk1.2.2 x hxs

private theorem dba_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id salt ikm : Nat} {tsalt tikm : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : DagBytesAt interp S g tsalt salt) (hikm : DagBytesAt interp S g tikm ikm) :
    DagBytesAt interp S g (tKdf tsalt tikm) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hi : hmacWith (sha256CompressFunction interp) (bytesOfReal salt) (bytesOfReal ikm) =
      bytesOfReal id := by
    rw [hmacSha256Fast_eq_real hReal, hok.2]
  have hg' : gamma' interp S g (tKdf tsalt tikm) =
      node (hmacWith (sha256CompressFunction interp)
          (gamma' interp S g tsalt).bytes (gamma' interp S g tikm).bytes)
        (tKdf tsalt tikm) (tKdf (gamma' interp S g tsalt).shape (gamma' interp S g tikm).shape)
        [gamma' interp S g tsalt, gamma' interp S g tikm] :=
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)
      ({ salt := tsalt, ikm := tikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)
  refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hsalt.2.1, hikm.2.1, hi], fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · refine ⟨by dsimp only; rw [hsalt.2.1, hikm.2.1, hi]; exact mem_allBytesDh_of_id hid,
      fun _ => by dsimp only; rw [hsalt.2.1, hikm.2.1, hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
      ?_⟩
    change DhPkMatchOk (_, _, _)
    rw [hsalt.2.1, hikm.2.1, hi]
    exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
  · rcases List.mem_append.mp hsub with hxs | hxi
    · exact hsalt.2.2 x hxs
    · exact hikm.2.2 x hxi

private theorem dba_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : DagBytesAt interp S g tinp inp) :
    DagBytesAt interp S g (tTr8 tinp) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hg' : gamma' interp S g (tTr8 tinp) =
      node ((gamma' interp S g tinp).bytes.take 8)
        (tTr8 tinp) (tTr8 (gamma' interp S g tinp).shape) [gamma' interp S g tinp] :=
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll interp S g)
      ({ input := tinp } : DY.Trunc.Trunc8.SubF DY.Bytes)
  refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hinp.2.1, hok.2], fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hxi
  · refine ⟨by dsimp only; rw [hinp.2.1, hok.2]; exact mem_allBytesDh_of_id hid,
      fun _ => by dsimp only; rw [hinp.2.1, hok.2]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
      ?_⟩
    change DhPkMatchOk (_, _, _)
    rw [hinp.2.1, hok.2]
    exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
  · exact hinp.2.2 x hxi

private theorem memoInDag_plaintext {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    MemoInDag interp S g (tRnd ts 32) ∧ (gamma' interp S g (tRnd ts 32)).bytes = dhAesPt0 := by
  have hg' : gamma' interp S g (tRnd ts 32) = node (g.σ ts 32) (tRnd ts 32) (tRnd ts 32) [] := by
    unfold gamma' tRnd
    rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
    simp [concretizeRandom]
  refine ⟨fun x hx => ?_, by rw [hg']; exact hg⟩
  rw [hg'] at hx; simp only [node, List.flatMap_nil, List.mem_singleton] at hx
  rcases hx with rfl
  refine ⟨by dsimp only; rw [hg]; exact List.mem_append_right _ List.mem_cons_self,
    fun _ => by dsimp only; rw [hg]; exact List.mem_cons_self, ?_⟩
  refine dhPkMatchOk_of_len_ne32 ?_
  change (g.σ ts 32).length ≠ 32; rw [hg]; decide

private theorem dba_symEncPt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id key iv ts : Nat} {tkey tiv : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : DagBytesAt interp S g tkey key) (hiv : DagBytesAt interp S g tiv iv)
    (hg_pt : g.σ ts 32 = dhAesPt0) :
    DagBytesAt interp S g (tSym tkey tiv (tRnd ts 32)) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hk_len⟩, hiv_le⟩, hb_eq⟩ := hok
  have hi : (interp aesCbcEncryptSymbol
      [dhAesPt0, bytesOfReal key, (bytesOfReal iv).take 16]).getD [] = bytesOfReal id := by
    rw [interp_aesEnc_real hReal (Nat.beq_eq.mp hk_len) hiv_le, hb_eq]
  obtain ⟨hpt_m, hpt_b⟩ := memoInDag_plaintext (interp := interp) (S := S) hg_pt
  have hg' : gamma' interp S g (tSym tkey tiv (tRnd ts 32)) =
      node ((interp aesCbcEncryptSymbol
          [(gamma' interp S g (tRnd ts 32)).bytes, (gamma' interp S g tkey).bytes,
           (gamma' interp S g tiv).bytes.take 16]).getD [])
        (tSym tkey tiv (tRnd ts 32))
        (tSym (gamma' interp S g tkey).shape (gamma' interp S g tiv).shape
          (gamma' interp S g (tRnd ts 32)).shape)
        [gamma' interp S g tkey, gamma' interp S g tiv, gamma' interp S g (tRnd ts 32)] :=
    DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)
      ({ key := tkey, iv := tiv, msg := tRnd ts 32 } : DY.SymEnc.Enc.SubF DY.Bytes)
  refine ⟨hid, by rw [hg']; dsimp only [node]; rw [hpt_b, hkey.2.1, hiv.2.1, hi], fun x hx => ?_⟩
  rw [hg'] at hx; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · refine ⟨by dsimp only; rw [hpt_b, hkey.2.1, hiv.2.1, hi]; exact mem_allBytesDh_of_id hid,
      fun _ => by dsimp only; rw [hpt_b, hkey.2.1, hiv.2.1, hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
      ?_⟩
    change DhPkMatchOk (_, _, _)
    rw [hpt_b, hkey.2.1, hiv.2.1, hi]
    exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
  · rcases List.mem_append.mp hsub with hxk | rest
    · exact hkey.2.2 x hxk
    · rcases List.mem_append.mp rest with hxi | hxp
      · exact hiv.2.2 x hxi
      · exact hpt_m x hxp

private theorem dba_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32} {ct pq : Nat} {addr : HwBytes}
    {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide)
    (hid : id < dagSize := by decide)
    (hrk : DagBytesAt interp S g trk rk) (hct : DagBytesAt interp S g tct ct)
    (hpq : DagBytesAt interp S g tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    DagBytesAt interp S g (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  let s : DY.TrWire.TrWireMsg.SubF DY.Bytes :=
    { version := ver, senderRatchetKey := trk, counter := cnt, previousCounter := prev,
      ciphertext := tct, pqRatchet := tpq, encodingVariation := DY.TrWire.canonicalVariation }
  have haddr' : g.addr s.pack = addr := haddr
  have hrec := DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g) s
  refine ⟨hid, ?_, fun x hx => ?_⟩
  · change (gamma' interp S g s.pack).bytes = _
    rw [show gamma' interp S g s.pack = _ from hrec]
    dsimp only [concretizeTrWire, node, s]
    change trWireBytes (g.addr s.pack) DY.TrWire.canonicalVariation
      { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
        counter := cnt.toNat, previousCounter := prev.toNat,
        ciphertext := (gamma' interp S g tct).bytes }
      (gamma' interp S g tpq).bytes = bytesOfReal id
    rw [haddr', hrk.2.1, hct.2.1, hpq.2.1, hok.2]
  · change x ∈ (gamma' interp S g s.pack).memo at hx
    rw [show gamma' interp S g s.pack = _ from hrec] at hx
    simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine ⟨?_, fun hai => ?_, ?_⟩
      · change trWireBytes (g.addr s.pack) DY.TrWire.canonicalVariation
          { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
            counter := cnt.toNat, previousCounter := prev.toNat,
            ciphertext := (gamma' interp S g tct).bytes }
          (gamma' interp S g tpq).bytes ∈ allBytesDh
        rw [haddr', hrk.2.1, hct.2.1, hpq.2.1, hok.2]
        exact mem_allBytesDh_of_id hid
      · dsimp only at hai
        have hfalse : assumedInjective s.pack = false := ai_trWire_pack_eq s
        rw [hfalse] at hai; cases hai
      · change DhPkMatchOk (_, _, trWireBytes (g.addr s.pack) DY.TrWire.canonicalVariation
          { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
            counter := cnt.toNat, previousCounter := prev.toNat,
            ciphertext := (gamma' interp S g tct).bytes }
          (gamma' interp S g tpq).bytes)
        rw [haddr', hrk.2.1, hct.2.1, hpq.2.1, hok.2]
        exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
          (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
    · rcases List.mem_append.mp hsub with hxr | rest
      · exact hrk.2.2 x hxr
      · rcases List.mem_append.mp rest with hxc | hxp
        · exact hct.2.2 x hxc
        · exact hpq.2.2 x hxp

private theorem dba_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : DagBytesAt interp S g tpk pk) (hent : DagBytesAt interp S g tent ent) :
    DagBytesAt interp S g (tKemEnc tpk tent) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
  have hlen32 : (DY.Bytes.rec (concretizeAll interp S g) tent).bytes.length = 32 := by
    change (gamma' interp S g tent).bytes.length = 32
    rw [hent.2.1, hent_eq]; decide
  have hi : ((interp kyberEncapsSymbol
      [(DY.Bytes.rec (concretizeAll interp S g) tpk).bytes,
       (DY.Bytes.rec (concretizeAll interp S g) tent).bytes]).getD []).take 1568 =
      bytesOfReal id := by
    change ((interp kyberEncapsSymbol
      [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).take 1568 = _
    rw [hpk.2.1, hent.2.1, hpk_eq, hent_eq, interp_kyberEncaps_row0_real hReal, Option.getD_some,
      List.take_left' compKyberCt0_length, hv_eq]
  have hrec := DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)
    ({ pk := tpk, entropy := tent } : DY.PQKem.Encap.SubF DY.Bytes)
  refine ⟨hid, ?_, fun x hx => ?_⟩
  · rw [show gamma' interp S g (tKemEnc tpk tent) = _ from hrec]
    simp only [concretizeKemEncap, hlen32, ↓reduceIte, node, hi]
  · change x ∈ (gamma' interp S g (tKemEnc tpk tent)).memo at hx
    rw [show gamma' interp S g (tKemEnc tpk tent) = _ from hrec] at hx
    simp only [concretizeKemEncap, hlen32, ↓reduceIte, node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine ⟨by dsimp only; rw [hi]; exact mem_allBytesDh_of_id hid,
        fun _ => by dsimp only; rw [hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
        ?_⟩
      change DhPkMatchOk (_, _, _)
      rw [hi]
      exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
        (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
    · rcases List.mem_append.mp hsub with hxp | hxe
      · exact hpk.2.2 x hxp
      · exact hent.2.2 x hxe

private theorem dba_kemSS {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : DagBytesAt interp S g tpk pk) (hent : DagBytesAt interp S g tent ent) :
    DagBytesAt interp S g (tKemSS tpk tent) id := by
  have hne92 : id ≠ 92 := fun h => by subst h; cases hop
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
  have hlen32 : (DY.Bytes.rec (concretizeAll interp S g) tent).bytes.length = 32 := by
    change (gamma' interp S g tent).bytes.length = 32
    rw [hent.2.1, hent_eq]; decide
  have hi : ((interp kyberEncapsSymbol
      [(DY.Bytes.rec (concretizeAll interp S g) tpk).bytes,
       (DY.Bytes.rec (concretizeAll interp S g) tent).bytes]).getD []).drop 1568 =
      bytesOfReal id := by
    change ((interp kyberEncapsSymbol
      [(gamma' interp S g tpk).bytes, (gamma' interp S g tent).bytes]).getD []).drop 1568 = _
    rw [hpk.2.1, hent.2.1, hpk_eq, hent_eq, interp_kyberEncaps_row0_real hReal, Option.getD_some,
      List.drop_left' compKyberCt0_length, hv_eq]
  have hrec := DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)
    ({ pk := tpk, entropy := tent } : DY.PQKem.SharedSecret.SubF DY.Bytes)
  refine ⟨hid, ?_, fun x hx => ?_⟩
  · rw [show gamma' interp S g (tKemSS tpk tent) = _ from hrec]
    simp only [concretizeKemSS, hlen32, ↓reduceIte, node, hi]
  · change x ∈ (gamma' interp S g (tKemSS tpk tent)).memo at hx
    rw [show gamma' interp S g (tKemSS tpk tent) = _ from hrec] at hx
    simp only [concretizeKemSS, hlen32, ↓reduceIte, node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hsub
    · refine ⟨by dsimp only; rw [hi]; exact mem_allBytesDh_of_id hid,
        fun _ => by dsimp only; rw [hi]; exact mem_injBytesDh_of_id hid (by rw [hop]; rfl) hne92,
        ?_⟩
      change DhPkMatchOk (_, _, _)
      rw [hi]
      exact dhPkMatchOk_of_id_ne hid (by rintro rfl; cases hop) (by rintro rfl; cases hop)
        (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop) _ _
    · rcases List.mem_append.mp hsub with hxp | hxe
      · exact hpk.2.2 x hxp
      · exact hent.2.2 x hxe

private theorem memoInDag_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {a p : DY.Bytes}
    (ha : MemoInDag interp S g a) (hp : MemoInDag interp S g p) :
    MemoInDag interp S g (DY.Spqr.spqrInit a p) := by
  intro x hx
  have hrec := DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)
    ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes)
  rw [show gamma' interp S g (DY.Spqr.spqrInit a p) = _ from hrec] at hx
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hx
  rcases List.mem_append.mp hx with hxa | hxp
  · exact ha x hxa
  · exact hp x hxp

private theorem memoInDag_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st c : DY.Bytes}
    (hst : MemoInDag interp S g st) (hc : MemoInDag interp S g c) :
    MemoInDag interp S g (DY.Spqr.spqrSend st c).1 := by
  intro x hx
  have hrec := DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)
    ({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes)
  rw [show gamma' interp S g (DY.Spqr.spqrSend st c).1 = _ from hrec] at hx
  simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hx
  rcases List.mem_append.mp hx with hxs | hxc
  · exact hst x hxs
  · exact hc x hxc

private theorem ofByteArray_zero32_dh :
    ofByteArray { data := Array.replicate 32 0 } = bytesOf zero32Id := by decide +kernel

private theorem ofByteArray_ff32_dh :
    ofByteArray { data := Array.replicate 32 255 } = bytesOf ff32Id := by decide +kernel

private theorem normalizeX25519Key_dhPk_dh (a : DY.Bytes) :
    DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk a) = DY.DiffieHellman.dhPk a :=
  x25519Key_dhPk_eq a

private theorem agree_dhPk_dh (a b : DY.Bytes) :
    DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b := by
  unfold DY.Libsignal.PQXDH.agree; rw [normalizeX25519Key_dhPk_dh]

private theorem dba_b00 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) spqrA2B b00Id := dba_litByteArray (bs := [0#8]) rfl
private theorem dba_b01 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Libsignal.TripleRatchet.litByte 1) b01Id :=
  dba_litByteArray (bs := [1#8]) rfl
private theorem dba_b02 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Libsignal.TripleRatchet.litByte 2) b02Id :=
  dba_litByteArray (bs := [2#8]) rfl
private theorem dba_b03 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Libsignal.TripleRatchet.litByte 3) b03Id :=
  dba_litByteArray (bs := [3#8]) rfl
private theorem dba_b05 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Literal.literalToBytes ⟨#[5]⟩) b05Id :=
  dba_litByteArray (bs := [5#8]) rfl
private theorem dba_u32_1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩) u32_1Id :=
  dba_litByteArray (bs := [1#8, 0#8, 0#8, 0#8]) rfl
private theorem dba_ff32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) DY.Libsignal.PQXDH.discontinuity ff32Id :=
  dba_litByteArray ofByteArray_ff32_dh
private theorem dba_zeroSalt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) DY.Libsignal.TripleRatchet.zeroSalt zero32Id :=
  dba_litByteArray ofByteArray_zero32_dh
private theorem dba_zeroKey (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) DY.Spqr.zeroKey zero32Id :=
  dba_litByteArray ofByteArray_zero32_dh
private theorem dba_wrLbl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") wrLblId :=
  dba_litByteArray ofByteArray_whisperRatchet
private theorem dba_wmkLbl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") wmkLblId :=
  dba_litByteArray ofByteArray_whisperMsgKeys
private theorem dba_pqxdhLbl (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) DY.Libsignal.PQXDH.pqxdhLabel pqxdhLblId :=
  dba_litByteArray ofByteArray_pqxdhLabel

private theorem dba_wmkInfo1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
        (DY.Libsignal.TripleRatchet.litByte 1)) wmkInfo1Id :=
  dba_concat (by decide) (by decide) (dba_wmkLbl interp S) (dba_b01 interp S)
private theorem dba_wmkInfo2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
        (DY.Libsignal.TripleRatchet.litByte 2)) wmkInfo2Id :=
  dba_concat (by decide) (by decide) (dba_wmkLbl interp S) (dba_b02 interp S)
private theorem dba_wmkInfo3 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys")
        (DY.Libsignal.TripleRatchet.litByte 3)) wmkInfo3Id :=
  dba_concat (by decide) (by decide) (dba_wmkLbl interp S) (dba_b03 interp S)
private theorem dba_wrInfo1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
        (DY.Libsignal.TripleRatchet.litByte 1)) wrInfo1Id :=
  dba_concat (by decide) (by decide) (dba_wrLbl interp S) (dba_b01 interp S)
private theorem dba_wrInfo2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")
        (DY.Libsignal.TripleRatchet.litByte 2)) wrInfo2Id :=
  dba_concat (by decide) (by decide) (dba_wrLbl interp S) (dba_b02 interp S)
private theorem dba_pqxdhInfo1 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat DY.Libsignal.PQXDH.pqxdhLabel (DY.Libsignal.TripleRatchet.litByte 1)) pqxdhInfo1Id :=
  dba_concat (by decide) (by decide) (dba_pqxdhLbl interp S) (dba_b01 interp S)
private theorem dba_pqxdhInfo2 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat DY.Libsignal.PQXDH.pqxdhLabel (DY.Libsignal.TripleRatchet.litByte 2)) pqxdhInfo2Id :=
  dba_concat (by decide) (by decide) (dba_pqxdhLbl interp S) (dba_b02 interp S)
private theorem dba_pqxdhInfo3 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (tCat DY.Libsignal.PQXDH.pqxdhLabel (DY.Libsignal.TripleRatchet.litByte 3)) pqxdhInfo3Id :=
  dba_concat (by decide) (by decide) (dba_pqxdhLbl interp S) (dba_b03 interp S)

private theorem gClean_coins32_eq : (gClean 64).σ 32 64 = bytesOf 155 := by decide +kernel

private theorem dba_ikA (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) HonestSession.ikA ikAId :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := ikAId) (by decide)).symm
private theorem dba_ikB (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) HonestSession.ikB ikBId :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := ikBId) (by decide)).symm
private theorem dba_spkB (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) HonestSession.spkB spkBId :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := spkBId) (by decide)).symm
private theorem dba_pqskB (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) HonestSession.pqskB pqskBId :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := pqskBId) (by decide)).symm
private theorem dba_r22 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (randTerm 22 32) r22Id :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := r22Id) (by decide)).symm
private theorem dba_r23 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (randTerm 23 32) r23Id :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := r23Id) (by decide)).symm
private theorem dba_dhsA (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) HonestSession.dhsA dhsAId :=
  dba_rand (by decide) (by decide) (by decide)
    (bytesOfReal_eq_bytesOf (id := dhsAId) (by decide)).symm

private theorem coins64_dag_eq : bytesOf 155 = dhEv1CoinsFast.take 64 := by decide +kernel

private theorem dba_coins32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (randTerm 32 64) 155 :=
  dba_rand (id := 155) (by decide) (by decide) (by decide)
    (gClean_coins32_eq.trans (bytesOfReal_eq_bytesOf (id := 155) (by decide)).symm)

private theorem dba_pk0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikA) pk0Id :=
  dba_dhPk hReal (by decide) (by decide) (gamma'_shape_rand32 interp S (gClean 64) 0)
    (Or.inl ⟨rfl, rfl⟩) (dba_ikA interp S)
private theorem dba_pk1 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikB) pk1Id :=
  dba_dhPk hReal (by decide) (by decide) (gamma'_shape_rand32 interp S (gClean 64) 5)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (dba_ikB interp S)
private theorem dba_pk2 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.spkB) pk2Id :=
  dba_dhPk hReal (by decide) (by decide) (gamma'_shape_rand32 interp S (gClean 64) 10)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (dba_spkB interp S)
private theorem dba_ik0s {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA)) ik0sId :=
  dba_concat (by decide) (by decide) (dba_b05 interp S) (dba_pk0 hReal S)
private theorem dba_ik1s {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB)) ik1sId :=
  dba_concat (by decide) (by decide) (dba_b05 interp S) (dba_pk1 hReal S)
private theorem dba_ek {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) o1Pure.ek ekId :=
  dba_dhPk hReal (by decide) (by decide) (gamma'_shape_rand32 interp S (gClean 64) 22)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (dba_r22 interp S)
private theorem dba_pk4 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.dhsA) pk4Id :=
  dba_dhPk hReal (by decide) (by decide) (gamma'_shape_rand32 interp S (gClean 64) 24)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (dba_dhsA interp S)

private theorem dba_pqpk (interp : ExternInterpretation) {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) (DY.PQKem.kemPk HonestSession.pqskB) pqpkId := by
  have hsk := dba_pqskB interp S
  have hrec := DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S (gClean 64))
    ({ sk := HonestSession.pqskB } : DY.PQKem.Pk.SubF DY.Bytes)
  refine ⟨by decide, ?_, fun x hx => ?_⟩
  · rw [show gamma' interp S (gClean 64) (DY.PQKem.kemPk HonestSession.pqskB) = _ from hrec]
    dsimp only [concretizeKemPk, opaqueNode]
    change S.kemPk (gamma' interp S (gClean 64) HonestSession.pqskB).bytes = bytesOfReal pqpkId
    rw [hsk.2.1, bytesOfReal_eq_bytesOf (id := pqskBId) (by decide),
      hpqpk, ← bytesOfReal_eq_bytesOf (id := pqpkId) (by decide)]
  · change x ∈ (gamma' interp S (gClean 64) (DY.PQKem.kemPk HonestSession.pqskB)).memo at hx
    rw [show gamma' interp S (gClean 64) (DY.PQKem.kemPk HonestSession.pqskB) = _ from hrec] at hx
    simp only [concretizeKemPk, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hx
    exact hsk.2.2 x hx

private theorem dba_ctKem {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) o1Pure.ct ctKemId :=
  dba_kemEncap hReal (by decide) (by decide) (dba_pqpk interp hpqpk) (dba_r23 interp S)

private theorem dba_ssKem {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64)
      (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (randTerm 23 32)).2 ssKemId :=
  dba_kemSS hReal (by decide) (by decide) (dba_pqpk interp hpqpk) (dba_r23 interp S)

private theorem dba_dh02 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.ikA)
      dh02Id :=
  dba_congr (agree_dhPk_dh _ _)
    (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := spkBId) (by decide),
              bytesOfReal_eq_bytesOf (id := pk0Id) (by decide),
              bytesOfReal_eq_bytesOf (id := dh02Id) (by decide)]; decide +kernel)
      (dba_spkB interp S) (dba_pk2 hReal S) (dba_ikA interp S) (dba_pk0 hReal S))

private theorem dba_dh13 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.ikB) (randTerm 22 32))
      dh13Id :=
  dba_congr ((agree_dhPk_dh _ _).trans (DY.DiffieHellman.dh_commutes _ _))
    (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := r22Id) (by decide),
              bytesOfReal_eq_bytesOf (id := pk1Id) (by decide),
              bytesOfReal_eq_bytesOf (id := dh13Id) (by decide)]; decide +kernel)
      (dba_r22 interp S) (dba_ek hReal S) (dba_ikB interp S) (dba_pk1 hReal S))

private theorem dba_dh23 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) (randTerm 22 32))
      dh23Id :=
  dba_congr ((agree_dhPk_dh _ _).trans (DY.DiffieHellman.dh_commutes _ _))
    (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := r22Id) (by decide),
              bytesOfReal_eq_bytesOf (id := pk2Id) (by decide),
              bytesOfReal_eq_bytesOf (id := dh23Id) (by decide)]; decide +kernel)
      (dba_r22 interp S) (dba_ek hReal S) (dba_spkB interp S) (dba_pk2 hReal S))

private theorem dba_prkPq {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.ikA)
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.ikB) (randTerm 22 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) (randTerm 22 32))
          none
          (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (randTerm 23 32)).2)) prkPqId := by
  have hc3 := dba_concat (id := c3Id) (by decide) (by decide) (dba_dh23 hReal S) (dba_ssKem hReal hpqpk)
  have hc2 := dba_concat (id := c2Id) (by decide) (by decide) (dba_dh13 hReal S) hc3
  have hc1 := dba_concat (id := c1Id) (by decide) (by decide) (dba_dh02 hReal S) hc2
  have hikm := dba_concat (id := ikmId) (by decide) (by decide) (dba_ff32 interp S) hc1
  exact dba_kdf hReal (by decide) (by decide) (dba_zeroSalt interp S) hikm

private theorem dba_keys_rk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) o1Pure.keys.rk rkInitId :=
  dba_kdf hReal (by decide) (by decide) (dba_prkPq hReal hpqpk) (dba_pqxdhInfo1 interp S)

private theorem dba_keys_ck {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) o1Pure.keys.ck ckInitId :=
  dba_kdf hReal (by decide) (by decide) (dba_prkPq hReal hpqpk)
    (dba_concat (id := pqi2CId) (by decide) (by decide)
      (dba_keys_rk hReal hpqpk) (dba_pqxdhInfo2 interp S))

private theorem dba_keys_pqr {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) o1Pure.keys.pqr pqrInitId :=
  dba_kdf hReal (by decide) (by decide) (dba_prkPq hReal hpqpk)
    (dba_concat (id := pqi3CId) (by decide) (by decide)
      (dba_keys_ck hReal hpqpk) (dba_pqxdhInfo3 interp S))

private theorem dba_sid {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) stA0Pure.sid sidId :=
  dba_concat (by decide) (by decide) (dba_pk4 hReal S) (dba_keys_rk hReal hpqpk)

private theorem dba_dh24 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) :
    DagBytesAt interp S (gClean 64)
      (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.dhsA) dh24Id :=
  dba_congr (DY.DiffieHellman.dh_commutes _ _)
    (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := dhsAId) (by decide),
              bytesOfReal_eq_bytesOf (id := pk2Id) (by decide),
              bytesOfReal_eq_bytesOf (id := dh24Id) (by decide)]; decide +kernel)
      (dba_dhsA interp S) (dba_pk4 hReal S) (dba_spkB interp S) (dba_pk2 hReal S))

private theorem dba_prkA {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64)
      (DY.Libsignal.TripleRatchet.hmac o1Pure.keys.rk
        (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.dhsA)) prkAId :=
  dba_kdf hReal (by decide) (by decide) (dba_keys_rk hReal hpqpk) (dba_dh24 hReal S)

private theorem dba_stA0_rk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) stA0Pure.rk stA0RkId := by
  unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
    DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree
  dsimp only [o1Pure]; rw [normalizeX25519Key_dhPk_dh]
  exact dba_kdf hReal (by decide) (by decide) (dba_prkA hReal hpqpk) (dba_wrInfo1 interp S)

private theorem dba_stA0_cks {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) stA0Pure.cks stA0CksId := by
  have hrk := dba_stA0_rk hReal (S := S) hpqpk
  unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
    DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree at hrk ⊢
  dsimp only [o1Pure] at hrk ⊢; rw [normalizeX25519Key_dhPk_dh] at hrk ⊢
  exact dba_kdf hReal (by decide) (by decide) (dba_prkA hReal hpqpk)
    (dba_concat (id := wri2CId) (by decide) (by decide) hrk (dba_wrInfo2 interp S))

private theorem dba_seed0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) (kdfCk stA0Pure.cks).2 seed0Id :=
  dba_kdf hReal (by decide) (by decide) (dba_stA0_cks hReal hpqpk) (dba_b01 interp S)

private theorem dba_nck0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics} (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId) :
    DagBytesAt interp S (gClean 64) (kdfCk stA0Pure.cks).1 nck0Id :=
  dba_kdf hReal (by decide) (by decide) (dba_stA0_cks hReal hpqpk) (dba_b02 interp S)

private theorem dba_key0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) =
      bytesOf pqKey0Id) :
    DagBytesAt interp S (gClean 64) key0Pure pqKey0Id := by
  have hpqr := dba_keys_pqr hReal (S := S) hpqpk
  have hp := dba_b00 interp S
  have hidx := dba_u32_1 interp S
  have hrec := DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S (gClean 64))
    ({ authKey := o1Pure.keys.pqr, params := spqrA2B,
       idx := DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩ } : DY.Spqr.ChainKey.SubF DY.Bytes)
  refine ⟨by decide, ?_, fun x hx => ?_⟩
  · rw [show gamma' interp S (gClean 64) key0Pure = _ from hrec]
    dsimp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode]
    change spqrKeyBytes (S.chainKey (gamma' interp S (gClean 64) o1Pure.keys.pqr).bytes
      (gamma' interp S (gClean 64) spqrA2B).bytes
      (gamma' interp S (gClean 64) (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩)).bytes) =
      bytesOfReal pqKey0Id
    rw [hpqr.2.1, hp.2.1, hidx.2.1,
      bytesOfReal_eq_bytesOf (id := pqrInitId) (by decide),
      bytesOfReal_eq_bytesOf (id := b00Id) (by decide),
      bytesOfReal_eq_bytesOf (id := u32_1Id) (by decide),
      bytesOfReal_eq_bytesOf (id := pqKey0Id) (by decide),
      show bytesOf b00Id = [0#8] by decide +kernel,
      show bytesOf u32_1Id = [1#8, 0#8, 0#8, 0#8] by decide +kernel, hck]
  · change x ∈ (gamma' interp S (gClean 64) key0Pure).memo at hx
    rw [show gamma' interp S (gClean 64) key0Pure = _ from hrec] at hx
    simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    rcases List.mem_append.mp hx with hxa | rest
    · exact hpqr.2.2 x hxa
    · rcases List.mem_append.mp rest with hxp | hxi
      · exact hp.2.2 x hxp
      · exact hidx.2.2 x hxi

private theorem dba_pqMsg0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) =
      bytesOf pqMsg0Id) :
    DagBytesAt interp S (gClean 64) (pqMsgPure 64) pqMsg0Id := by
  have hpqr := dba_keys_pqr hReal (S := S) hpqpk
  have hp := dba_b00 interp S
  have hc := dba_coins32 interp S
  have hst_m := memoInDag_spqrInit hpqr.2.2 hp.2.2
  have hst_b : (gamma' interp S (gClean 64) (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B)).bytes =
      S.init (bytesOf pqrInitId) [0#8] := by
    have hrec := DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S (gClean 64))
      ({ authKey := o1Pure.keys.pqr, params := spqrA2B } : DY.Spqr.InitState.SubF DY.Bytes)
    rw [show gamma' interp S (gClean 64) (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) = _ from hrec]
    dsimp only [concretizeSpqrInit, opaqueNode]
    change S.init (gamma' interp S (gClean 64) o1Pure.keys.pqr).bytes
      (gamma' interp S (gClean 64) spqrA2B).bytes = S.init (bytesOf pqrInitId) [0#8]
    rw [hpqr.2.1, hp.2.1,
      bytesOfReal_eq_bytesOf (id := pqrInitId) (by decide),
      bytesOfReal_eq_bytesOf (id := b00Id) (by decide),
      show bytesOf b00Id = [0#8] by decide +kernel]
  have hrec := DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S (gClean 64))
    ({ st := DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B, coins := randTerm 32 64 } :
      DY.Spqr.SendMsg.SubF DY.Bytes)
  have hpq_eq : pqMsgPure 64 = tSSendM (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B) (randTerm 32 64) :=
    rfl
  rw [hpq_eq]
  refine ⟨by decide, ?_, fun x hx => ?_⟩
  · rw [show gamma' interp S (gClean 64) (tSSendM _ _) = _ from hrec]
    dsimp only [concretizeSpqrSendMsg, opaqueNode]
    change S.sendMsg (gamma' interp S (gClean 64) (DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B)).bytes
      (gamma' interp S (gClean 64) (randTerm 32 64)).bytes = bytesOfReal pqMsg0Id
    rw [hst_b, hc.2.1,
      bytesOfReal_eq_bytesOf (id := 155) (by decide), coins64_dag_eq,
      hpqm, ← bytesOfReal_eq_bytesOf (id := pqMsg0Id) (by decide)]
  · rw [show gamma' interp S (gClean 64) (tSSendM _ _) = _ from hrec] at hx
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hx
    rcases List.mem_append.mp hx with hxs | hxc
    · exact hst_m x hxs
    · exact hc.2.2 x hxc

private theorem dba_mk1_and_out {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) =
      bytesOf pqKey0Id)
    (hpqm : S.sendMsg (S.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) =
      bytesOf pqMsg0Id) :
    let mk1 := trMsgKeys key0Pure (kdfCk stA0Pure.cks).2
    let mk0 := trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2
    DagBytesAt interp S (gClean 64) mk1.cipherKey ckey0Id ∧
    DagBytesAt interp S (gClean 64) mk1.macKey mkey0Id ∧
    DagBytesAt interp S (gClean 64) mk1.iv iv0Id ∧
    DagBytesAt interp S (gClean 64) (encMacPure 64) mac0Id ∧
    DagBytesAt interp S (gClean 64) (encOutPure 64) wmac0Id ∧
    DagBytesAt interp S (gClean 64) mk0.cipherKey zCkeyId ∧
    DagBytesAt interp S (gClean 64) mk0.macKey zMkeyId ∧
    DagBytesAt interp S (gClean 64) mk0.iv zIvId ∧
    DagBytesAt interp S (gClean 64)
      (computeMac mk0.macKey
        (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikA))
        (DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk HonestSession.ikB))
        (encWirePure 64)) zMacId := by
  have hprk := dba_kdf (id := prk0Id) hReal (by decide) (by decide)
    (dba_key0 hReal hpqpk hck) (dba_seed0 hReal hpqpk)
  have hckey := dba_kdf (id := ckey0Id) hReal (by decide) (by decide) hprk (dba_wmkInfo1 interp S)
  have hmkey := dba_kdf (id := mkey0Id) hReal (by decide) (by decide) hprk
    (dba_concat (id := wmki2_0Id) (by decide) (by decide) hckey (dba_wmkInfo2 interp S))
  have hiv := dba_kdf (id := iv0Id) hReal (by decide) (by decide) hprk
    (dba_concat (id := wmki3_0Id) (by decide) (by decide) hmkey (dba_wmkInfo3 interp S))
  have hct := dba_symEncPt (id := ct0Id) (ts := 31) hReal (by decide +kernel) (by decide)
    hckey hiv rfl
  have hwire := dba_trWire (id := wire0Id) (ver := 4) (cnt := 0) (prev := 0) (addr := pqAddrBytes)
    (by decide +kernel) (by decide)
    (dba_pk4 hReal S) hct (dba_pqMsg0 hReal hpqpk hpqm) pqAddrBytes_eq_serialize
  have hmi := dba_concat (id := mi0Id) (by decide) (by decide) (dba_ik0s hReal S)
    (dba_concat (id := miR0Id) (by decide) (by decide) (dba_ik1s hReal S) hwire)
  have hfmac := dba_kdf (id := fmac0Id) hReal (by decide) (by decide) hmkey hmi
  have hmac := dba_trunc8 (id := mac0Id) (by decide) (by decide) hfmac
  have hout := dba_concat (id := wmac0Id) (by decide) (by decide) hwire hmac
  have hzprk := dba_kdf (id := zPrkId) hReal (by decide) (by decide)
    (dba_zeroKey interp S) (dba_seed0 hReal hpqpk)
  have hzckey := dba_kdf (id := zCkeyId) hReal (by decide) (by decide) hzprk (dba_wmkInfo1 interp S)
  have hzmkey := dba_kdf (id := zMkeyId) hReal (by decide) (by decide) hzprk
    (dba_concat (id := zWmki2Id) (by decide) (by decide) hzckey (dba_wmkInfo2 interp S))
  have hziv := dba_kdf (id := zIvId) hReal (by decide) (by decide) hzprk
    (dba_concat (id := zWmki3Id) (by decide) (by decide) hzmkey (dba_wmkInfo3 interp S))
  have hzfmac := dba_kdf (id := zFmacId) hReal (by decide) (by decide) hzmkey hmi
  have hzmac := dba_trunc8 (id := zMacId) (by decide) (by decide) hzfmac
  exact ⟨hckey, hmkey, hiv, hmac, hout, hzckey, hzmkey, hziv, hzmac⟩

private theorem mem_allBytesDh_tiny {b : HwBytes} (hb : b ∈ extraTinyBytes) : b ∈ allBytesDh :=
  List.mem_append_right _ hb

private theorem memo_lit_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ba : ByteArray} (hmem : ofByteArray ba ∈ allBytesDh)
    (hne32 : (ofByteArray ba).length ≠ 32) :
    ∀ y ∈ (gamma' interp S g (DY.Literal.literalToBytes ba)).memo,
      y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
  intro y hy
  rw [literalToBytes_eq_tLit, gamma'_tLit_eq_for] at hy
  rcases List.mem_singleton.mp hy with rfl
  exact ⟨hmem, dhPkMatchOk_of_len_ne32 hne32⟩

private theorem memo_bool_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    (∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y) ∧
    (gamma interp S g p = [0#8] ∨ gamma interp S g p = [1#8]) := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
  rw [hser] at hp; rcases List.mem_singleton.mp hp with rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hba; subst hba
    have hob : ofByteArray ⟨#[0]⟩ = [0#8] := rfl
    refine ⟨memo_lit_allBytes (by rw [hob]; exact mem_allBytesDh_tiny (by simp [extraTinyBytes]))
        (by rw [hob]; decide),
      Or.inl (by rw [gamma_literalToBytes_for, hob])⟩
  · simp only [↓reduceIte] at hba; subst hba
    have hob : ofByteArray ⟨#[1]⟩ = [1#8] := rfl
    refine ⟨memo_lit_allBytes (by rw [hob]; exact mem_allBytesDh_tiny (by simp [extraTinyBytes]))
        (by rw [hob]; decide),
      Or.inr (by rw [gamma_literalToBytes_for, hob])⟩

private theorem memo_slowNat_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} : ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      ∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y
  | 0, _, hp => by
    rw [slowNat_serialize_zero] at hp; exact (memo_bool_allBytes false hp).1
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact (memo_bool_allBytes true h1).1
    · exact memo_slowNat_allBytes n h2

private theorem memo_slowString_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {s : String} (hs : ofByteArray s.toUTF8 ∈ allBytesDh)
    (hne32 : (ofByteArray s.toUTF8).length ≠ 32) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s) :
    ∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
  rw [slowString_serialize_eq] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact memo_slowNat_allBytes _ h1
  · rcases List.mem_singleton.mp h2 with rfl
    exact memo_lit_allBytes hs hne32

private theorem memo_uint32_small_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    ∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
  obtain ⟨ba, _, hba, hser⟩ := uint32_serialize_singleton_head x hx
  rw [hser] at hp; rcases List.mem_singleton.mp hp with rfl
  rcases hba with rfl | rfl | rfl | rfl | rfl <;>
    exact memo_lit_allBytes (mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray]))
      (by decide)

private theorem memo_concat_allBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tl tr : DY.Bytes}
    (hl : ∀ y ∈ (gamma' interp S g tl).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y)
    (hr : ∀ y ∈ (gamma' interp S g tr).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y)
    (hcat : gamma interp S g tl ++ gamma interp S g tr ∈ allBytesDh)
    (hne32 : (gamma interp S g tl ++ gamma interp S g tr).length ≠ 32) :
    ∀ y ∈ (gamma' interp S g (tCat tl tr)).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
  have hg' := DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
    ({ lhs := tl, rhs := tr } : DY.Concat.Concat.SubF DY.Bytes)
  intro y hy
  rw [show gamma' interp S g (tCat tl tr) = _ from hg'] at hy
  simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
  rcases List.mem_cons.mp hy with rfl | hsub
  · exact ⟨hcat, dhPkMatchOk_of_len_ne32 hne32⟩
  · rcases List.mem_append.mp hsub with hyl | hyr
    · exact hl y hyl
    · exact hr y hyr

private theorem memo_recvTailTerm_0_1_allBytes {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (rk ck : DY.Bytes) :
    let c : DY.Libsignal.TripleRatchet.RecvChain :=
      { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    ∀ y ∈ (gamma' interp S g (recvTailTerm c)).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
  dsimp only [recvTailTerm]
  obtain ⟨ba0, _, hba0, hu0⟩ := uint32_serialize_singleton_head 0 (Or.inl rfl)
  obtain ⟨bat, _, hbt_ba, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨baf, _, hbf_ba, hbf⟩ := bool_serialize_singleton_head false
  simp only [↓reduceIte] at hbt_ba; simp only [Bool.false_eq_true, ↓reduceIte] at hbf_ba
  subst hbt_ba; subst hbf_ba
  have hsn1 : (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 1 =
      [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩] := by
    rw [slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]; rfl
  rw [hu0, hsn1]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  have hf_m : ∀ y ∈ (gamma' interp S g (DY.Literal.literalToBytes ⟨#[0]⟩)).memo,
      y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y :=
    memo_lit_allBytes (mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray])) (by decide)
  have ht_m : ∀ y ∈ (gamma' interp S g (DY.Literal.literalToBytes ⟨#[1]⟩)).memo,
      y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y :=
    memo_lit_allBytes (mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray])) (by decide)
  have hemp_m : ∀ y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes)).memo,
      y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y :=
    memo_lit_allBytes (mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray])) (by decide)
  have hg_f : gamma interp S g (DY.Literal.literalToBytes ⟨#[0]⟩) = [0#8] := by
    rw [gamma_literalToBytes_for]; rfl
  have hg_t : gamma interp S g (DY.Literal.literalToBytes ⟨#[1]⟩) = [1#8] := by
    rw [gamma_literalToBytes_for]; rfl
  have hg_emp : gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
    change gamma interp S g (DY.Literal.literalToBytes .empty) = []
    rw [gamma_literalToBytes_for]; rfl
  have hm1 := memo_concat_allBytes hf_m hemp_m
    (by rw [hg_f, hg_emp]; exact mem_allBytesDh_tiny (by simp [extraTinyBytes]))
    (by rw [hg_f, hg_emp]; decide)
  have hg1 : gamma interp S g (tCat (DY.Literal.literalToBytes ⟨#[0]⟩) _root_.Comparse.BytesLike.empty) = [0#8] := by
    rw [gamma_concat_for, hg_f, hg_emp]; rfl
  have hm2 := memo_concat_allBytes ht_m hm1
    (by rw [hg_t, hg1]; exact mem_allBytesDh_tiny (by simp [extraTinyBytes]))
    (by rw [hg_t, hg1]; decide)
  have hg2 : gamma interp S g (DY.Concat.concat (DY.Literal.literalToBytes ⟨#[1]⟩)
      (DY.Concat.concat (DY.Literal.literalToBytes ⟨#[0]⟩) _root_.Comparse.BytesLike.empty)) = [1#8, 0#8] := by
    change gamma interp S g (tCat _ (tCat _ _)) = _
    rw [gamma_concat_for, hg_t, hg1]; rfl
  have hba0_m := memo_uint32_small_allBytes (interp := interp) (S := S) (g := g) (x := 0) (Or.inl rfl)
    (by rw [hu0]; exact List.mem_singleton.mpr rfl)
  refine memo_concat_allBytes hba0_m hm2 ?_ ?_
  · rw [hg2]
    rcases hba0 with rfl | rfl | rfl | rfl | rfl <;>
      (rw [gamma_literalToBytes_for]; exact mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray]))
  · rw [hg2]
    rcases hba0 with rfl | rfl | rfl | rfl | rfl <;>
      (rw [gamma_literalToBytes_for]; decide)

private theorem memo_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (sfx : HwBytes) (hsfx_in : sfx ∈ anchorSfxsDh) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      (∀ p ∈ ps, ∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y) →
      (∀ y ∈ (gamma' interp S g tail).memo, (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y) →
      sfx <:+ gamma interp S g tail →
      (∀ y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y) ∧
      sfx <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps tail)
  | [], tail, _, htail, hsuf => by
    rw [concatPrefixes_nil]; exact ⟨htail, hsuf⟩
  | p :: ps, tail, hps, htail, hsuf => by
    rw [concatPrefixes_cons]
    obtain ⟨hrest, hsuf_r⟩ := memo_concatPrefixes_suffix sfx hsfx_in ps tail
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) htail hsuf
    have hsuf' : sfx <:+ gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps tail)) := by
      change sfx <:+ gamma interp S g (tCat _ _)
      rw [gamma_concat_for]; exact hsuf_r.trans (List.suffix_append _ _)
    refine ⟨fun y hy => ?_, hsuf'⟩
    have hg' := DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := p, rhs := _root_.Comparse.concatPrefixes ps tail } : DY.Concat.Concat.SubF DY.Bytes)
    rw [show gamma' interp S g (DY.Concat.concat p _) = _ from hg'] at hy
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    rcases List.mem_cons.mp hy with rfl | hsub
    · have hs : sfx <:+ gamma interp S g p ++
          gamma interp S g (_root_.Comparse.concatPrefixes ps tail) :=
        hsuf_r.trans (List.suffix_append _ _)
      exact ⟨Or.inr hs, dhPkMatchOk_of_anchor_sfx hsfx_in hs⟩
    · rcases List.mem_append.mp hsub with hyp | hyr
      · exact ⟨Or.inl (hps p List.mem_cons_self y hyp).1, (hps p List.mem_cons_self y hyp).2⟩
      · exact hrest y hyr

private theorem memo_serialize_pqxdh_cov {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
    {skId : Nat}
    (hpart : ofByteArray ls.participant.toUTF8 ∈ allBytesDh)
    (hpart_ne32 : (ofByteArray ls.participant.toUTF8).length ≠ 32)
    (hsk : DagBytesAt interp S g ls.state.sk skId)
    (hsfx0 : [0#8] ++ bytesOfReal skId ∈ anchorSfxsDh)
    (hsfx1 : [1#8] ++ bytesOfReal skId ∈ anchorSfxsDh) :
    ∀ y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo,
      (y.2.2 ∈ allBytesDh ∨ ∃ sfx ∈ anchorSfxsDh, sfx <:+ y.2.2) ∧ DhPkMatchOk y := by
  rw [serialize_local_pqxdh_eq_bridge ls]
  obtain ⟨ba2, _, _, hser2⟩ := bool_serialize_singleton_head ls.state.kind.toBits.2
  have hb2_mem : DY.Literal.literalToBytes ba2 ∈
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize
        ls.state.kind.toBits.2 := by rw [hser2]; exact List.mem_singleton.mpr rfl
  obtain ⟨hb2_m, hb2_g⟩ := memo_bool_allBytes (interp := interp) (S := S) (g := g)
    ls.state.kind.toBits.2 hb2_mem
  have hsplit :
      (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.participant ++
        ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize ls.state.kind.toBits.1 ++
         (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize ls.state.kind.toBits.2) =
      ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize ls.state.kind.toBits.1) ++
        [DY.Literal.literalToBytes ba2] := by
    rw [hser2, List.append_assoc]
  rw [hsplit]
  have hcp_app : ∀ (ps : List DY.Bytes) (b t : DY.Bytes),
      _root_.Comparse.concatPrefixes (ps ++ [b]) t =
        _root_.Comparse.concatPrefixes ps (tCat b t) := by
    intro ps b t; induction ps with
    | nil => simp [concatPrefixes_cons, concatPrefixes_nil]; rfl
    | cons p qs ih => simp [concatPrefixes_cons, ih]
  rw [hcp_app]
  let sfx := gamma interp S g (DY.Literal.literalToBytes ba2) ++ bytesOfReal skId
  have hsfx_in : sfx ∈ anchorSfxsDh := by
    dsimp only [sfx]
    rcases hb2_g with h0 | h1
    · rw [h0]; exact hsfx0
    · rw [h1]; exact hsfx1
  have htail_g : sfx <:+ gamma interp S g (tCat (DY.Literal.literalToBytes ba2) ls.state.sk) := by
    rw [gamma_concat_for]; change sfx <:+ gamma interp S g _ ++ (gamma' interp S g ls.state.sk).bytes
    rw [hsk.2.1]
  have htail_m : ∀ y ∈ (gamma' interp S g (tCat (DY.Literal.literalToBytes ba2) ls.state.sk)).memo,
      (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y := by
    have hg' := DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)
      ({ lhs := DY.Literal.literalToBytes ba2, rhs := ls.state.sk } : DY.Concat.Concat.SubF DY.Bytes)
    intro y hy
    rw [show gamma' interp S g (tCat _ _) = _ from hg'] at hy
    simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    rcases List.mem_cons.mp hy with rfl | hsub
    · have hs : sfx <:+ gamma interp S g (DY.Literal.literalToBytes ba2) ++
          (gamma' interp S g ls.state.sk).bytes := by rw [hsk.2.1]
      exact ⟨Or.inr hs, dhPkMatchOk_of_anchor_sfx hsfx_in hs⟩
    · rcases List.mem_append.mp hsub with hyb | hysk
      · exact ⟨Or.inl (hb2_m y hyb).1, (hb2_m y hyb).2⟩
      · exact ⟨Or.inl (hsk.2.2 y hysk).1, (hsk.2.2 y hysk).2.2⟩
  have hps_m : ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize
        ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize
          ls.state.kind.toBits.1,
      ∀ y ∈ (gamma' interp S g p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y := by
    intro p hp
    rcases List.mem_append.mp hp with hs | hb1
    · exact memo_slowString_allBytes hpart hpart_ne32 hs
    · exact (memo_bool_allBytes _ hb1).1
  have hres := (memo_concatPrefixes_suffix sfx hsfx_in _ _ hps_m htail_m htail_g).1
  intro y hy
  rcases hres y hy with ⟨hall | hsuf, hdh⟩
  · exact ⟨Or.inl hall, hdh⟩
  · exact ⟨Or.inr ⟨sfx, hsfx_in, hsuf⟩, hdh⟩

private theorem trState_cov_clean {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {S : OpaqueSymbolSemantics}
    (hpqpk : S.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    {st : TRState}
    (hpeer : st.peer = "bob")
    (hmIk : st.myIk = stA0Pure.myIk)
    (hpIk : st.peerIk = stA0Pure.peerIk)
    (hrk : st.rk = stA0Pure.rk)
    (hdhs : st.dhs = HonestSession.dhsA)
    (hcks : MemoInDag interp S (gClean 64) st.cks)
    (hns : st.ns = 0 ∨ st.ns = 1 ∨ st.ns = 2)
    (hpn : st.pn = 0)
    (hsid : st.sid = stA0Pure.sid)
    (hspqr : MemoInDag interp S (gClean 64) st.spqr)
    (hrecv : st.recv = [{ ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB,
                          chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }]) :
    let ls : DY.PersistentLocalState.LocalState TRState := { participant := "alice", state := st }
    (∀ p ∈ trStateProxyRoots ls,
      ∀ y ∈ (gamma' interp S (gClean 64) p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y) ∧
    (gamma interp S (gClean 64) (stateAnchorPair ls).1 ++
     gamma interp S (gClean 64) (stateAnchorPair ls).2) ∈ anchorSfxsDh := by
  let ls : DY.PersistentLocalState.LocalState TRState := { participant := "alice", state := st }
  have hanc_eq : stateAnchorPair ls =
      (o1Pure.keys.ck, recvTailTerm { ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB,
                                      chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }) := by
    unfold stateAnchorPair; dsimp only [ls]; rw [hrecv]; rfl
  have hck := dba_keys_ck hReal (S := S) hpqpk
  obtain ⟨_, u, hu, hrt_gam⟩ := safeMemoFor_recvTailTerm_0_1
    (real := true) (interp := interp) (S := S) (g := gClean 64) (pts := pts0)
    (DY.DiffieHellman.dhPk HonestSession.spkB) o1Pure.keys.ck
  have halice : ofByteArray "alice".toUTF8 ∈ allBytesDh := by
    rw [ofByteArray_alice, ← bytesOfReal_eq_bytesOf (id := aliceLitId) (by decide)]
    exact mem_allBytesDh_of_id (id := aliceLitId) (by decide)
  have halice_ne32 : (ofByteArray "alice".toUTF8).length ≠ 32 := by
    rw [ofByteArray_alice]; decide
  have hbob : ofByteArray "bob".toUTF8 ∈ allBytesDh := by
    rw [ofByteArray_bob, ← bytesOfReal_eq_bytesOf (id := bobLitId) (by decide)]
    exact mem_allBytesDh_of_id (id := bobLitId) (by decide)
  have hbob_ne32 : (ofByteArray "bob".toUTF8).length ≠ 32 := by
    rw [ofByteArray_bob]; decide
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold trStateProxyRoots at hp
    rw [hanc_eq] at hp; dsimp only [ls] at hp
    rw [hpeer, hmIk, hpIk, hrk, hdhs, hpn, hsid, hrecv] at hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.mem_append] at hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact (memo_bool_allBytes true h1).1
    · exact (memo_bool_allBytes false h2).1
    · exact memo_slowString_allBytes halice halice_ne32 h3
    · exact memo_slowString_allBytes hbob hbob_ne32 h4
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · exact fun y hy => ⟨((dba_ik0s hReal S).2.2 y hy).1, ((dba_ik0s hReal S).2.2 y hy).2.2⟩
      · exact fun y hy => ⟨((dba_ik1s hReal S).2.2 y hy).1, ((dba_ik1s hReal S).2.2 y hy).2.2⟩
      · exact fun y hy => ⟨((dba_stA0_rk hReal hpqpk).2.2 y hy).1, ((dba_stA0_rk hReal hpqpk).2.2 y hy).2.2⟩
      · exact fun y hy => ⟨((dba_dhsA interp S).2.2 y hy).1, ((dba_dhsA interp S).2.2 y hy).2.2⟩
      · exact fun y hy => ⟨(hcks y hy).1, (hcks y hy).2.2⟩
    · exact memo_uint32_small_allBytes hns h6
    · exact memo_uint32_small_allBytes (Or.inl rfl) h7
    · rcases List.mem_singleton.mp h8 with rfl
      exact fun y hy => ⟨((dba_sid hReal hpqpk).2.2 y hy).1, ((dba_sid hReal hpqpk).2.2 y hy).2.2⟩
    · exact memo_slowNat_allBytes _ h9
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
      rcases h10 with rfl | rfl | rfl | rfl
      · exact fun y hy => ⟨(hspqr y hy).1, (hspqr y hy).2.2⟩
      · exact memo_lit_allBytes (mem_allBytesDh_tiny (by simp [extraTinyBytes, ofByteArray])) (by decide)
      · exact fun y hy => ⟨(hck.2.2 y hy).1, (hck.2.2 y hy).2.2⟩
      · exact memo_recvTailTerm_0_1_allBytes _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      rcases h11 with rfl | rfl
      · exact fun y hy => ⟨((dba_pk2 hReal S).2.2 y hy).1, ((dba_pk2 hReal S).2.2 y hy).2.2⟩
      · exact fun y hy => ⟨(hck.2.2 y hy).1, (hck.2.2 y hy).2.2⟩
    · exact memo_uint32_small_allBytes (Or.inl rfl) h12
    · exact memo_slowNat_allBytes _ h13
  · rw [hanc_eq]; dsimp only
    change (gamma' interp S (gClean 64) o1Pure.keys.ck).bytes ++
      gamma interp S (gClean 64) _ ∈ anchorSfxsDh
    rw [hck.2.1, hrt_gam]
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      simp [anchorSfxsDh, anchorSfxsDhWith]

private theorem memoInDag_proj {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {t : DY.Bytes} (h : MemoInDag interp S g t) :
    ∀ y ∈ (gamma' interp S g t).memo,
      y.2.2 ∈ allBytesDh ∧ (assumedInjective y.1 = true → y.2.2 ∈ injBytesDh) :=
  fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩

/-- Kernel-certified `ExtraLeavesDisjoint` for `DhRatchetNoSendStepCli` Call 2 (`dhEv2`). -/
theorem extraLeavesDisjoint_dhEv2
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hReal : RealPrimsMatch interp')
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpqpk : S0.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S0.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) =
      bytesOf pqKey0Id)
    (hpqm : S0.sendMsg (S0.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) =
      bytesOf pqMsg0Id) :
    ExtraLeavesDisjoint interp' r0 S0 (gClean 64)
      (runTrace r0 (ssClean2 64)) (visClean2 64)
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r0 (runTrace r0 (ssClean2 64)) dhP0 (xClean 64)
          (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
            HonestSession.t5 HonestSession.stA0 64 33)).flatMap
          (DY.Libsignal.Composed.Refinement.trialTerms (honestSaltsOf r0 (ssClean2 64))
            (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
              HonestSession.t5 HonestSession.stA0 64 33)))
      (shiftExtraLeavesKg keygenSetup false) := by
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2 ha hb hopk (t6Clean 64),
      honestSaltsOf_ssClean2 ha hb hopk, bobTrialTerms_clean2]
  obtain ⟨hckey, hmkey, hiv, hmac, hout, hzckey, hzmkey, hziv, hzmac⟩ :=
    dba_mk1_and_out hReal (S := S0) hpqpk hck hpqm
  refine extraLeavesDisjoint_of_bytesBool (allBytes := allBytesDh) (injBytes := injBytesDh)
    (anchorSfxs := anchorSfxsDh) ?_ ?_ ?_ ?_ ?_ dh_extra_disjoint_bool
  · intro y hy
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    dsimp only [bobTrialTermsClean, xClean,
      Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at ht
    rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at ht
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact memoInDag_proj (dba_ek hReal S0).2.2 y hmy
    · exact memoInDag_proj (dba_ctKem hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj hout.2.2 y hmy
    · exact memoInDag_proj (dba_keys_rk hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj (dba_keys_ck hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj (dba_keys_pqr hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj (dba_stA0_cks hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj (dba_nck0 hReal hpqpk).2.2 y hmy
    · exact memoInDag_proj hzckey.2.2 y hmy
    · exact memoInDag_proj hzmkey.2.2 y hmy
    · exact memoInDag_proj hziv.2.2 y hmy
    · exact memoInDag_proj hzmac.2.2 y hmy
    · exact memoInDag_proj hckey.2.2 y hmy
    · exact memoInDag_proj hmkey.2.2 y hmy
    · exact memoInDag_proj hiv.2.2 y hmy
    · exact memoInDag_proj hmac.2.2 y hmy
    · exact memoInDag_proj (memoInDag_plaintext (interp := interp') (S := S0) (g := gClean 64) (ts := 31) rfl).1 y hmy
  · intro t ht y hmy
    rw [sendTerms_visClean2, o1_eq] at ht
    simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ((dba_ek hReal S0).2.2 y hmy).1
    · exact ((dba_ctKem hReal hpqpk).2.2 y hmy).1
    · exact (hout.2.2 y hmy).1
  · intro ls hls
    rw [storedStates_t6Clean ha hb hopk] at hls
    dsimp only [storedStatesClean] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    have hspqr0 : MemoInDag interp' S0 (gClean 64) stA0Pure.spqr :=
      memoInDag_spqrInit (dba_keys_pqr hReal hpqpk).2.2 (dba_b00 interp' S0).2.2
    rcases hls with rfl | rfl
    · rw [stA0_eq]
      exact (fun h => ⟨fun p hp y hy => (h.1 p hp y hy).1, h.2⟩)
        (trState_cov_clean hReal hpqpk rfl rfl rfl rfl rfl
          (dba_stA0_cks hReal hpqpk).2.2 (Or.inl rfl) rfl rfl hspqr0 rfl)
    · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
      rw [HonestSession.t5_length, stA0_eq]
      exact (fun h => ⟨fun p hp y hy => (h.1 p hp y hy).1, h.2⟩)
        (trState_cov_clean
          (st := { stA0Pure with
            cks := (kdfCk stA0Pure.cks).1, ns := stA0Pure.ns + 1,
            spqr := (DY.Spqr.spqrSend stA0Pure.spqr (randTerm (31 + 1) 64)).1 })
          hReal hpqpk rfl rfl rfl rfl rfl
          (dba_nck0 hReal hpqpk).2.2 (Or.inr (Or.inl rfl)) rfl rfl
          (memoInDag_spqrSendState hspqr0 (dba_coins32 interp' S0).2.2) rfl)
  · intro t ht
    rw [storedSecrets_t6Clean] at ht
    dsimp only [storedSecretsClean,
      Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.pqSecretsList] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have halice : ofByteArray "alice".toUTF8 ∈ allBytesDh := by
      rw [ofByteArray_alice, ← bytesOfReal_eq_bytesOf (id := aliceLitId) (by decide)]
      exact mem_allBytesDh_of_id (id := aliceLitId) (by decide)
    have halice_ne32 : (ofByteArray "alice".toUTF8).length ≠ 32 := by
      rw [ofByteArray_alice]; decide
    have hbob : ofByteArray "bob".toUTF8 ∈ allBytesDh := by
      rw [ofByteArray_bob, ← bytesOfReal_eq_bytesOf (id := bobLitId) (by decide)]
      exact mem_allBytesDh_of_id (id := bobLitId) (by decide)
    have hbob_ne32 : (ofByteArray "bob".toUTF8).length ≠ 32 := by
      rw [ofByteArray_bob]; decide
    rcases ht with rfl | rfl | rfl | rfl
    · exact fun y hy => (memo_serialize_pqxdh_cov _ halice halice_ne32 (dba_ikA interp' S0)
        (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hy).1
    · exact fun y hy => (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_ikB interp' S0)
        (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hy).1
    · exact fun y hy => (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_spkB interp' S0)
        (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hy).1
    · exact fun y hy => (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_pqskB interp' S0)
        (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hy).1
  · intro t ht y hmy
    rw [plaintextTerms_visClean2] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact ((memoInDag_plaintext (interp := interp') (S := S0) (g := gClean 64) (ts := 31) rfl).1 y hmy).1

/-- Kernel-certified `DhKeysDisjoint` for `DhRatchetNoSendStepCli` Call 2 (`dhEv2`), reusing
`dh_extra_disjoint_bool` and `dagRealPairwiseNoCollide` with zero additional certificates. -/
theorem dhKeysDisjoint_dhEv2
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hReal : RealPrimsMatch interp')
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpqpk : S0.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S0.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) =
      bytesOf pqKey0Id)
    (hpqm : S0.sendMsg (S0.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) =
      bytesOf pqMsg0Id) :
    DhKeysDisjoint interp' r0 S0 (gClean 64)
      (runTrace r0 (ssClean2 64)) (visClean2 64)
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r0 (runTrace r0 (ssClean2 64)) dhP0 (xClean 64)
          (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
            HonestSession.t5 HonestSession.stA0 64 33)).flatMap
          (DY.Libsignal.Composed.Refinement.trialTerms (honestSaltsOf r0 (ssClean2 64))
            (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
              HonestSession.t5 HonestSession.stA0 64 33)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysDh := by
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2 ha hb hopk (t6Clean 64),
      honestSaltsOf_ssClean2 ha hb hopk, bobTrialTerms_clean2]
  obtain ⟨hckey, hmkey, hiv, hmac, hout, hzckey, hzmkey, hziv, hzmac⟩ :=
    dba_mk1_and_out hReal (S := S0) hpqpk hck hpqm
  have hpk0 := (dba_pk0 hReal S0).2.1
  have hpk1 := (dba_pk1 hReal S0).2.1
  have hpk2 := (dba_pk2 hReal S0).2.1
  have hek := (dba_ek hReal S0).2.1
  have hpk4 := (dba_pk4 hReal S0).2.1
  have hspqr0 : MemoInDag interp' S0 (gClean 64) stA0Pure.spqr :=
    memoInDag_spqrInit (dba_keys_pqr hReal hpqpk).2.2 (dba_b00 interp' S0).2.2
  have hStsCov : ∀ ls ∈ storedStates r0 (t6Clean 64),
      (∀ p ∈ trStateProxyRoots ls,
        ∀ y ∈ (gamma' interp' S0 (gClean 64) p).memo, y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y) ∧
      (gamma interp' S0 (gClean 64) (stateAnchorPair ls).1 ++
       gamma interp' S0 (gClean 64) (stateAnchorPair ls).2) ∈ anchorSfxsDh := by
    intro ls hls
    rw [storedStates_t6Clean ha hb hopk] at hls
    dsimp only [storedStatesClean] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · rw [stA0_eq]
      exact trState_cov_clean hReal hpqpk rfl rfl rfl rfl rfl
        (dba_stA0_cks hReal hpqpk).2.2 (Or.inl rfl) rfl rfl hspqr0 rfl
    · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
      rw [HonestSession.t5_length, stA0_eq]
      exact trState_cov_clean hReal hpqpk rfl rfl rfl rfl rfl
        (dba_nck0 hReal hpqpk).2.2 (Or.inr (Or.inl rfl)) rfl rfl
        (memoInDag_spqrSendState hspqr0 (dba_coins32 interp' S0).2.2) rfl
  have hAllMatch : ∀ y ∈ (prefixTerms r0 (t6Clean 64) (visClean2 64) ++
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64)).flatMap
        (fun t => (gamma' interp' S0 (gClean 64) t).memo),
      DhPkMatchOk y := by
    intro y hy
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · rw [sendTerms_visClean2, o1_eq] at hsend
        simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at hsend
        rcases hsend with rfl | rfl | rfl
        · exact ((dba_ek hReal S0).2.2 y hmy).2.2
        · exact ((dba_ctKem hReal hpqpk).2.2 y hmy).2.2
        · exact (hout.2.2 y hmy).2.2
      · rcases serialize_localTR_memo interp' S0 (gClean 64) ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact ((hStsCov ls hls).1 p hp y hmp).2
        · exact dhPkMatchOk_of_anchor_sfx (hStsCov ls hls).2 hsfx
      · rw [storedSecrets_t6Clean] at hsec
        dsimp only [storedSecretsClean,
          Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.pqSecretsList] at hsec
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsec
        have halice : ofByteArray "alice".toUTF8 ∈ allBytesDh := by
          rw [ofByteArray_alice, ← bytesOfReal_eq_bytesOf (id := aliceLitId) (by decide)]
          exact mem_allBytesDh_of_id (id := aliceLitId) (by decide)
        have halice_ne32 : (ofByteArray "alice".toUTF8).length ≠ 32 := by
          rw [ofByteArray_alice]; decide
        have hbob : ofByteArray "bob".toUTF8 ∈ allBytesDh := by
          rw [ofByteArray_bob, ← bytesOfReal_eq_bytesOf (id := bobLitId) (by decide)]
          exact mem_allBytesDh_of_id (id := bobLitId) (by decide)
        have hbob_ne32 : (ofByteArray "bob".toUTF8).length ≠ 32 := by
          rw [ofByteArray_bob]; decide
        rcases hsec with rfl | rfl | rfl | rfl
        · exact (memo_serialize_pqxdh_cov _ halice halice_ne32 (dba_ikA interp' S0)
            (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hmy).2
        · exact (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_ikB interp' S0)
            (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hmy).2
        · exact (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_spkB interp' S0)
            (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hmy).2
        · exact (memo_serialize_pqxdh_cov _ hbob hbob_ne32 (dba_pqskB interp' S0)
            (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith]) y hmy).2
      · rw [plaintextTerms_visClean2] at hpt
        rcases List.mem_singleton.mp hpt with rfl
        exact ((memoInDag_plaintext (interp := interp') (S := S0) (g := gClean 64) (ts := 31) rfl).1 y hmy).2.2
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
      dsimp only [bobTrialTermsClean, xClean,
        Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at ht
      rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at ht
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ((dba_ek hReal S0).2.2 y hmy).2.2
      · exact ((dba_ctKem hReal hpqpk).2.2 y hmy).2.2
      · exact (hout.2.2 y hmy).2.2
      · exact ((dba_keys_rk hReal hpqpk).2.2 y hmy).2.2
      · exact ((dba_keys_ck hReal hpqpk).2.2 y hmy).2.2
      · exact ((dba_keys_pqr hReal hpqpk).2.2 y hmy).2.2
      · exact ((dba_stA0_cks hReal hpqpk).2.2 y hmy).2.2
      · exact ((dba_nck0 hReal hpqpk).2.2 y hmy).2.2
      · exact (hzckey.2.2 y hmy).2.2
      · exact (hzmkey.2.2 y hmy).2.2
      · exact (hziv.2.2 y hmy).2.2
      · exact (hzmac.2.2 y hmy).2.2
      · exact (hckey.2.2 y hmy).2.2
      · exact (hmkey.2.2 y hmy).2.2
      · exact (hiv.2.2 y hmy).2.2
      · exact (hmac.2.2 y hmy).2.2
      · exact ((memoInDag_plaintext (interp := interp') (S := S0) (g := gClean 64) (ts := 31) rfl).1 y hmy).2.2
  refine dhKeysDisjoint_of_bytesBool (allBytes := allBytesDh) (injBytes := injBytesDh)
    (anchorSfxs := anchorSfxsDh) ?_ ?_ ?_ (fun ls hls => (hStsCov ls hls).2) dh_extra_disjoint_bool
  · intro s hs
    simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · change (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikA)).bytes ∈ _
      rw [hpk0]; exact mem_injBytesDh_of_id (id := pk0Id) (by decide) (by decide) (by decide)
    · change (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikB)).bytes ∈ _
      rw [hpk1]; exact mem_injBytesDh_of_id (id := pk1Id) (by decide) (by decide) (by decide)
    · change (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.spkB)).bytes ∈ _
      rw [hpk2]; exact mem_injBytesDh_of_id (id := pk2Id) (by decide) (by decide) (by decide)
    · change (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes ∈ _
      rw [hek]; exact mem_injBytesDh_of_id (id := ekId) (by decide) (by decide) (by decide)
    · change (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.dhsA)).bytes ∈ _
      rw [hpk4]; exact mem_injBytesDh_of_id (id := pk4Id) (by decide) (by decide) (by decide)
  · intro s hs y hy hbytes
    have hm := hAllMatch y hy
    simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (gamma'_shape_dhPk_rand32 interp' S0 (gClean 64) _).trans
        (hm.1 (hbytes.symm.trans hpk0)).symm
    · exact (gamma'_shape_dhPk_rand32 interp' S0 (gClean 64) _).trans
        (hm.2.1 (hbytes.symm.trans hpk1)).symm
    · exact (gamma'_shape_dhPk_rand32 interp' S0 (gClean 64) _).trans
        (hm.2.2.1 (hbytes.symm.trans hpk2)).symm
    · exact (gamma'_shape_dhPk_rand32 interp' S0 (gClean 64) _).trans
        (hm.2.2.2.1 (hbytes.symm.trans hek)).symm
    · exact (gamma'_shape_dhPk_rand32 interp' S0 (gClean 64) _).trans
        (hm.2.2.2.2 (hbytes.symm.trans hpk4)).symm
  · intro s₁ hs₁ s₂ hs₂ hbytes
    simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
    have hneq : ∀ {i j : Nat}, i < dagSize → j < dagSize → (opOf i).isAI = true → i ≠ j →
        bytesOfReal i ≠ bytesOfReal j := fun hi hj hai hne h =>
      hne (dagPairwiseOk_eq_of_ai_for true hi hj (Or.inl hai) h)
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hs₂ with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (change (gamma' interp' S0 (gClean 64) _).bytes = (gamma' interp' S0 (gClean 64) _).bytes at hbytes
         try rw [hpk0] at hbytes
         try rw [hpk1] at hbytes
         try rw [hpk2] at hbytes
         try (change (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes = _ at hbytes; rw [hek] at hbytes)
         try (change _ = (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes at hbytes; rw [hek] at hbytes)
         try rw [hpk4] at hbytes
         exact absurd hbytes (hneq (by decide) (by decide) (by decide) (by decide)))

end Unsealed

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper
