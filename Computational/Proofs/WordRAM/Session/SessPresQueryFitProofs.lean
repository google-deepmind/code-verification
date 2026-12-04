/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import SessPresNatFitStrict8/SessPresQueryFit14/SessPresSimClamped appear in public theorem signatures
import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalSan
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicSoundness
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFig8DF
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-!
# `.nat`-Leaf & Query-Bit-Length Preservation (`SessPresNatFitStrict8`, `SessPresQueryFit14`, `SessPresSimClamped`)

**Not trusted.** Instantiates the three `LinkSlices` preservation bundles on
`dslMaps q (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q)`:

1. **`sessPresNatFitStrict8_clamped`** (`SessPresNatFitStrict8`): `.nat`-leaf `< 2 ^ w` preservation
   across `multiRed`, `multiRedAuth`, `redFSAuth`, `redFSPriv`, `redFSPrivCoin`, `B_fs2`, `B_fs3`,
   and `B_fs_u`.
2. **`sessPresQueryFit14_clamped`** (`SessPresQueryFit14`): per-tag `queryFitClasses` preservation
   across all 14 downstream reductions (`pubRed`, `multiRed`, `multiRedAuth`, `slotSaltRed`,
   `slotWireRed`, `challSim`, `privRedB`, `redFSAuth`, `redFSPriv`, `redFSPrivCoin`, `challSimDF`,
   `B_fs2`, `B_fs3`, `B_fs_u`).
3. **`sessPresSimClamped_clamped`** (`SessPresSimClamped`): `.nat`-leaf (`< 2 ^ w` and `< 2 ^ 60`)
   and per-tag `fig8QueryFit` / `fig8DFQueryFit` + `fig8EqualPubChall` preservation for
   `clampAnsWF WF_f8 (M'.simFig8 X)` and `clampAnsWF WF_df (M'.simDeliverForge X)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (pubRed pubRedImpl)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState sameWireFig8)
open CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM (inTransit_mem_and_ct)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8Comp Fig8St GhostChain SemHook SimState
  deliverForgeSemHook fig8Clamp fsClampSim inReceiveOnlyEpoch initSim mkPub onAcceptPure
  onAnswerPure pushChain scPostSendPure simKDecryptFig8 simParseRecvC toWire)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState predictReceive sentEval)
open CryptoGames.SM (GameState MakesAtMostQueries Record RecvResult challQuery corrQuery
  deliverQuery injectQuery partyEnc transmitQuery)
open CryptoGames.SM.Construction.DeliverForge (AdversaryCompDF MakesAtMostQueriesDF challQueryDF
  challSimDF'Paper corrQueryDF deliverForgeQuery deliverQueryDF injectQueryDF simChallDF'Paper
  simCoinsDF simCorrDFPaper simDeliverDF simDeliverForgeDF simImplDF'Paper simInjectDF
  simOraclesDF'Paper simTransmitDF'Paper transmitQueryDF)
open CryptoGames.SM.Thm1 (Mirror challSim)
open CryptoGames.SM.ThmB (privRedB)
open CryptoVerification.E2E (Bytes Fig8AdvDF FsPubAdv SessAdv idsOf paramsV1
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_fs
  v1SessionRedsHaltedRaw v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8
  v1SessionRedsPaper_challSimDF_eval)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SessG SlotG fsQ
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv LCt pubToAD)
open CryptoVerification.LibsignalSession.HeadlineV1 (atomicLengthsOk_paramsIdsWithSpqr_v1
  atomicShortPubB_mkPub)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction SMTag SMTagDF Sig Ty atomicFig8Ops fig8CtV fig8SmCodec
  fig8SmCodecDF fig8SmIface fig8SmIfaceDF lctV lpubV partyToBool smRrEnc)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (evalCKS figS fsS semCorrHookTGB
  semFwdAnswerHookS semFwdEvictHookS semFwdHookS semHandleHookDedupS semRecvHookS semResyncHookS
  snapshotMessageKeySeedB)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted (
  simDeliverForgeRedProgHalted_eval_sanQ)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (semSendTrackHalted
  simDeliverForgeClampSanQTrackHalted simDeliverForgeClampSanTrackHalted
  simDeliverForgeOracleSanTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (semSendHookHalted
  simFig8ClampSanHalted simFig8OracleSanHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalSan (
  simFig8RedProgHalted_eval_san)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep (semSendHookHalted_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (fig8IdSemHook)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (simFig8OracleSan)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicSoundness (fsPubRedAtomic_eval_eq)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fig8RedsInst_challSim_eval
  fig8RedsInst_privRedB_eval)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions clampSessionCostedReductions_challSimDF
  clampSessionCostedReductions_fig8_challSim clampSessionCostedReductions_simDeliverForge
  clampSessionCostedReductions_simFig8 dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_party_len encode_plain_len encode_prod_len
  encode_salt32_len encode_sum_inl_len encode_sum_inr_len encode_unit_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (boolToParty_partyToBool fig8AnsBack
  fig8CtOfV_fig8CtV fig8DFAnsBack fig8DFToQ fig8ToQ lpubOfV_lpubV)
open Computational.Proofs.WordRAM.Session.LinkInst (natFitClasses)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt SessPresNatFitStrict8
  SessPresQueryFit14 SessPresSimClamped clampAnsImpl clampAnsWF fig8DFQueryFit fig8EqualPubChall
  fig8QueryFit fsQueryFit pubQueryFit sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPub
  sessQueryMaxSlot sessSendMaxF8 sessSendMaxFs sessSendMaxPub sessSendMaxSlot sharedWF_df
  sharedWF_f8 slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (allGameQueries_comp_of_queries_zero
  allGameQueries_eval_of_handle fig8ChallSim_pres_natFit fig8PrivRedB_pres_natFit
  fsPubRed_pres_natFit fsSlotSaltRed_pres_natFit fsSlotWireRed_pres_natFit
  natFieldsFit_fig8SmDF_tr natFieldsFit_fig8Sm_ch natFieldsFit_fig8Sm_tr
  outerChallSimDF_pres_natFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs (SlotFromPub fsMultiRedAuth_pres_natFit
  fsMultiRedAuth_slotFromPub fsMultiRed_pres_natFit fsMultiRed_slotFromPub
  sessionMultiRedAuth_pres_natFit sessionMultiRed_pres_natFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFig8DF (AllQueriesAndPost
  allQueriesAndPost_bind allQueriesAndPost_bind_of_queries allQueriesAndPost_map
  allQueriesAndPost_pure fig8RedFSAuth_pres_natFit fig8RedFSAuth_pres_queryFit
  fig8RedFSPrivCoin_pres_natFit fig8RedFSPrivCoin_pres_queryFit fig8RedFSPriv_pres_natFit
  fig8RedFSPriv_pres_queryFit outerBFsU_pres_natFit outerBFsU_pres_queryFit outerBFs_pres_natFit
  outerBFs_pres_queryFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (allGameQueriesFit_eq
  allGameQueries_and allGameQueries_bind allGameQueries_coin allGameQueries_lift_query_inr
  allGameQueries_map allGameQueries_map_query_inr allGameQueries_mono
  allGameQueries_probComp_liftM allGameQueries_query_inr allGameQueries_simulateQ_state
  encode_lPubOf_le_encode_lct encode_nat_len_le_of_lt_two_pow
  fsSlotSaltRed_pres_all fsSlotWireRed_pres_all)

namespace Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs

/-! ## 1. `SessPresNatFitStrict8` -/

section NatFitStrict8

private theorem natLeavesFit_mono {S : Sig} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    ∀ (t : Ty S) (v : t.denote), Ty.NatLeavesFit w₁ t v → Ty.NatLeavesFit w₂ t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .tbl _, _, _ | .opt _, none, _ => trivial
  | .nat, _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw)
  | .opt t, some a, h => natLeavesFit_mono hw t a h
  | .prod t u, _, h => ⟨natLeavesFit_mono hw t _ h.1, natLeavesFit_mono hw u _ h.2⟩
  | .sum t _, .inl a, h => natLeavesFit_mono hw t a h
  | .sum _ u, .inr b, h => natLeavesFit_mono hw u b h
  | .list t, _, h => fun a ha => natLeavesFit_mono hw t a (h a ha)

private theorem natFieldsFit_mono {S : Sig} {κ : Type} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂)
    (Q : Ty S) (qenc : κ → Q.denote) (t : κ) (h : natFieldsFit w₁ Q qenc t) :
    natFieldsFit w₂ Q qenc t :=
  natLeavesFit_mono hw Q (qenc t) h

private theorem fsSlotBound_lt_two_pow_32 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    fsQ q + maxForwardJumps + 2 < 2 ^ 32 := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hMj : maxForwardJumps = 25000 := rfl; omega

/-- **`SessPresNatFitStrict8` on `v1SessionRedsHaltedClamped`:** proves `.nat`-leaf `< 2 ^ w`
preservation across all 8 downstream Stage-2 / hybrid reductions. -/
theorem sessPresNatFitStrict8_clamped {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessPresNatFitStrict8 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)) := by
  have hw32 : 32 ≤ w := le_trans (by decide : 32 ≤ 64) hWin.1
  have hCapW : q + 11 < 2 ^ w :=
    lt_of_lt_of_le (by omega : q + 11 < 2 ^ 32) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw32)
  exact
    { multiRed := fun la X hX => sessionMultiRed_pres_natFit ℓ w n C K idA idB Dh encPt encT decT lam qep q hW la X hX.2
      multiRedAuth := fun la X hX => sessionMultiRedAuth_pres_natFit ℓ w n C K idA idB Dh encPt encT decT lam qep q hW la X hX.2
      redFSAuth := fun tL _ t _ j _ stage la X hX => fig8RedFSAuth_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCapW stage la j tL t X hX.2
      redFSPriv := fun i _ X hX => fig8RedFSPriv_pres_natFit C K idA idB Dh encPt encT decT lam qep q i hCapW X hX.2
      redFSPrivCoin := fun i _ X hX => fig8RedFSPrivCoin_pres_natFit C K idA idB Dh encPt encT decT lam qep q i hCapW X hX.2
      B_fs2 := fun t _ j _ stage la X hX => outerBFs_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCapW stage la j (some (t - 2)) t X hX.2
      B_fs3 := fun t _ j _ stage la X hX => outerBFs_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCapW stage la j (some (t - 3)) t X hX.2
      B_fs_u := fun tL _ par t _ j _ stage la X hX => outerBFsU_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCapW stage la j tL par t X hX.2 }

end NatFitStrict8

/-! ## 2. Per-tag `queryFit` preservation & `SessPresQueryFit14` -/

section QueryFit14

private theorem allGameQueries_eval_zero_queries {S : Sig} {O : ReductionDsl.Ops S}
    {ι₁ ι₂ : Type} {G₁ : OracleSpec.{0, 0} ι₁} {G₂ : OracleSpec.{0, 0} ι₂}
    {I : ReductionDsl.Iface S (unifSpec + G₂)} {C : ReductionDsl.GameCodec S G₁}
    {rIn aIn aOut rOut : Ty S}
    (R : CostedReduction O I G₁ C rIn aIn aOut rOut)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    (hi : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hh : R.handle.queries (fun _ => 1) (fun _ => 0) = 0)
    (hf : R.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (X : OracleComp (unifSpec + G₁) aOut.denote) (a : rIn.denote) (hX : AllGameQueries P₁ X) :
    AllGameQueries P₂ (R.eval (fun _ => X) a) :=
  allGameQueries_eval_of_handle R hfwd
    (allGameQueries_comp_of_queries_zero hfwd _ _ hi)
    (fun _ _ _ => allGameQueries_comp_of_queries_zero hfwd _ _ hh _)
    (allGameQueries_comp_of_queries_zero hfwd _ _ hf)
    (fun _ => X) a (fun _ => hX)

private theorem fsPubRed_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ℓ n : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (X : FsAdv Pt ℓ) (hX : AllGameQueries (fsQueryFit ℓ n) X) :
    AllGameQueries (pubQueryFit ℓ n)
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).pubRed).eval (fun _ => X) ()) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  dsimp only [fsCostedRedsInst]
  split_ifs with hℓ
  · rw [fsPubRedAtomic_eval_eq C ℓ encT X]; unfold pubToAD pubRed; rw [StateT.run'_eq]
    refine allGameQueries_map Prod.fst (allGameQueries_simulateQ_state
      (pubRedImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2))
      (fun m _ => by dsimp only [pubRedImpl]; simp only [StateT.run_lift]; exact allGameQueries_bind (allGameQueries_coin m) fun _ => trivial)
      (fun t _ ht => ?_) hX false)
    rcases t with (((((⟨h, p, m⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h, c⟩) | ⟨h, c⟩)
    · dsimp only [pubRedImpl]; simp only [StateT.run_lift]
      refine allGameQueries_bind (allGameQueries_lift_query_inr (pubQueryFit ℓ n) _ ?_) fun _ => trivial
      simp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub, encode_sum_inl_len, encode_prod_len] at ht ⊢; omega
    · dsimp only [pubRedImpl]; simp only [StateT.run_lift]
      refine allGameQueries_bind (allGameQueries_lift_query_inr (pubQueryFit ℓ n) _ ?_) fun _ => trivial
      simp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at ht ⊢; omega
    · dsimp only [pubRedImpl]; simp only [StateT.run_lift]
      refine allGameQueries_bind (allGameQueries_lift_query_inr (pubQueryFit ℓ n) _ ?_) fun _ => trivial
      simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len, encode_unit_len]; omega
    · dsimp only [pubRedImpl]; simp only [StateT.run_bind, StateT.run_lift]
      refine allGameQueries_bind (allGameQueries_lift_query_inr (pubQueryFit ℓ n) _ ?_)
        (fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure])
      simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len, encode_unit_len]; omega
    · dsimp only [pubRedImpl]
      cases hp : lPubOf protoSignalCodec c.2 with
      | none => simp [AllGameQueries]
      | some p =>
        simp only [StateT.run_lift]
        refine allGameQueries_bind (allGameQueries_map_query_inr (pubQueryFit ℓ n) _ _ ?_) fun _ => trivial
        have hpc := encode_lPubOf_le_encode_lct hp
        simp only [fsQueryFit, pubQueryFit, sessQueryMaxFs, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at ht hpc ⊢; omega
    · dsimp only [pubRedImpl]
      cases hp : lPubOf protoSignalCodec c.2 with
      | none => simp [AllGameQueries, StateT.run_get]
      | some p =>
        simp only [StateT.run_lift]
        refine allGameQueries_bind (allGameQueries_map_query_inr (pubQueryFit ℓ n) _ _ ?_) fun _ => trivial
        have hpc := encode_lPubOf_le_encode_lct hp
        simp only [fsQueryFit, pubQueryFit, sessQueryMaxFs, sessQueryMaxPub, encode_sum_inr_len, encode_prod_len] at ht hpc ⊢; omega
  · exact allGameQueries_eval_zero_queries (fsCostedRedsBoundedWitness C protoSignalCodec ℓ encT idOf).pubRed (fun _ => rfl) rfl rfl rfl X () hX

private theorem slotFromPub_imp_slotQueryFit {Pt : Type} [BitCodec Pt] {ℓ n qR : ℕ}
    (hqR : qR + maxForwardJumps + 2 < 2 ^ 32) (la : Bool) (qy : (SlotG Pt ℓ).Domain)
    (hq : SlotFromPub (pubQueryFit ℓ n) qR la qy) : slotQueryFit ℓ n qy := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hm : (if la then qR + (maxForwardJumps + 1) else qR) + 1 < 2 ^ 32 := by cases la <;> simp at * <;> omega
  rcases qy with ⟨⟨i, a⟩, msg⟩ | ⟨⟨i, a⟩, ct⟩
  · rcases hq with ⟨hi, htr | ⟨m0, m1, hEq, hch⟩⟩
    · have hiLen := encode_nat_len_le_of_lt_two_pow (by decide : 32 ≤ 192) (lt_trans hi hm)
      simp only [pubQueryFit, slotQueryFit, sessSendMaxPub, sessSendMaxSlot, encode_sum_inl_len, encode_prod_len] at htr hiLen ⊢; omega
    · have hiLen := encode_nat_len_le_of_lt_two_pow (by decide : 32 ≤ 192) (lt_trans hi hm)
      simp only [pubQueryFit, slotQueryFit, sessSendMaxPub, sessSendMaxSlot, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hch hiLen ⊢
      rcases hEq with rfl | rfl <;> omega
  · rcases hq with ⟨_, hdl | hij⟩
    · simp only [pubQueryFit, slotQueryFit, sessQueryMaxPub, sessQueryMaxSlot, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hdl ⊢; omega
    · simp only [pubQueryFit, slotQueryFit, sessQueryMaxPub, sessQueryMaxSlot, encode_sum_inr_len, encode_prod_len] at hij ⊢; omega

private theorem thm1_challSim_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ℓ n : ℕ}
    (Δ qep : ℕ) (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (fig8QueryFit ℓ n) X) :
    AllGameQueries (fig8QueryFit ℓ n) (challSim Δ qep X) ∧
    AllGameQueries fig8EqualPubChall (challSim Δ qep X) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  rw [← allGameQueries_and]; unfold challSim CryptoGames.SM.Thm1.simRun; simp only [bind_assoc]
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq, bind_map_left]
  refine allGameQueries_bind (allGameQueries_simulateQ_state
    (CryptoGames.SM.Thm1.simImpl Δ qep (fun _ => none) none)
    (fun m _ => by
      simp only [CryptoGames.SM.Thm1.simImpl, QueryImpl.add_apply_inl, CryptoGames.SM.Thm1.simCoins, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin m) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _)) fun _ => trivial
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.Thm1.simTransmit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨ht, trivial⟩)
      fun rc => by rcases rc.1 with _ | _ <;> cases s.epMgmt Δ qep P r.isSome <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.Thm1.simChall, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [CryptoGames.SM.Thm1.simSend, StateT.run_bind, StateT.run_lift]
        refine allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨?_, trivial⟩)
          fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
        simp only [fig8QueryFit, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at ht ⊢; cases s.b <;> simp <;> omega
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.Thm1.simDeliver, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨ht, trivial⟩)
      fun rc => by rcases rc.1 with _ | (_ | ⟨_, _, _⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.Thm1.simInject, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨ht, trivial⟩)
      fun rc => by rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.Thm1.simImpl, CryptoGames.SM.Thm1.simOracles, QueryImpl.add_apply_inr,
      CryptoGames.SM.Thm1.simCorr, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    refine allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨?_, trivial⟩)
      fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
    simp only [fig8QueryFit, sessQueryMaxF8, encode_sum_inr_len, encode_party_len]; omega

private theorem thmB_privRedB_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ℓ n : ℕ}
    (Δ qep i : ℕ) (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (fig8QueryFit ℓ n) X)
    (hEq : AllGameQueries fig8EqualPubChall X) :
    AllGameQueries (fig8QueryFit ℓ n) (privRedB Δ qep i (lBlank ℓ) X) ∧
    AllGameQueries fig8EqualPubChall (privRedB Δ qep i (lBlank ℓ) X) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  rw [← allGameQueries_and]
  have hIn := allGameQueries_and.mpr ⟨hX, hEq⟩
  unfold privRedB CryptoGames.SM.ThmB.simRun; simp only [bind_assoc]
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq, bind_map_left]
  refine allGameQueries_bind (allGameQueries_simulateQ_state
    (CryptoGames.SM.ThmB.simImpl Δ qep (fun t => if t < i then some (lBlank ℓ) else none) (some (i, lBlank ℓ)))
    (fun m _ => by
      simp only [CryptoGames.SM.ThmB.simImpl, QueryImpl.add_apply_inl, CryptoGames.SM.ThmB.simCoins, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin m) fun _ => trivial)
    (fun t s ht => ?_) hIn ({ st := fun _ => (), b } : Mirror _ _)) fun _ => trivial
  rcases t with ((((⟨P, m, r⟩ | ⟨P, ⟨pub0, pl0⟩, ⟨pub1, pl1⟩, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.ThmB.simTransmit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ht)
      fun rc => by rcases rc.1 with _ | _ <;> cases s.epMgmt Δ qep P r.isSome <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · obtain ⟨htFit, htEq⟩ := ht; dsimp only [fig8EqualPubChall] at htEq; subst htEq
    simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.ThmB.simChall, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P r.isSome with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [CryptoGames.SM.ThmB.simSend]; split
        · simp only [StateT.run_bind, StateT.run_lift]
          refine allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨?_, by cases s.b <;> rfl⟩)
            fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
          cases s.b <;> simp only [fig8QueryFit, Bool.false_eq_true, ↓reduceIte, lBlank,
            encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_plain_len] at htFit ⊢ <;> omega
        · simp only [StateT.run_bind, StateT.run_lift]
          refine allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨?_, trivial⟩)
            fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
          simp only [fig8QueryFit, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_plain_len] at htFit
          split_ifs <;> cases s.b <;> simp only [fig8QueryFit, Option.map_some, Option.map_none, Option.getD_some,
            Option.getD_none, lBlank, encode_sum_inl_len, encode_prod_len, encode_plain_len] <;> omega
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.ThmB.simDeliver, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ht)
      fun rc => by rcases rc.1 with _ | (_ | ⟨_, _, _⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      CryptoGames.SM.ThmB.simInject, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ht)
      fun rc => by rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [CryptoGames.SM.ThmB.simImpl, CryptoGames.SM.ThmB.simOracles, QueryImpl.add_apply_inr,
      CryptoGames.SM.ThmB.simCorr, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    refine allGameQueries_bind (allGameQueries_lift_query_inr (fun q => fig8QueryFit ℓ n q ∧ fig8EqualPubChall q) _ ⟨?_, trivial⟩)
      fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
    simp only [fig8QueryFit, sessQueryMaxF8, encode_sum_inr_len, encode_party_len]; omega

private theorem challSimDF'Paper_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ℓ n : ℕ}
    (Δ qep : ℕ) (X : Fig8AdvDF Pt ℓ) (hX : AllGameQueries (fig8DFQueryFit ℓ n) X) :
    AllGameQueries (fig8DFQueryFit ℓ n) (challSimDF'Paper Δ qep X) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  unfold challSimDF'Paper
  refine allGameQueries_bind (allGameQueries_probComp_liftM _ ($ᵗ Bool)) fun b => ?_
  rw [StateT.run'_eq]
  refine allGameQueries_map Prod.fst (allGameQueries_simulateQ_state (simImplDF'Paper Δ qep)
    (fun m _ => by
      simp only [simImplDF'Paper, QueryImpl.add_apply_inl, simCoinsDF, StateT.run_lift]
      exact allGameQueries_bind (allGameQueries_coin m) fun _ => trivial)
    (fun t s ht => ?_) hX ({ st := fun _ => (), b } : Mirror _ _))
  rcases t with (((((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c1, c2⟩)
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simTransmitDF'Paper, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    refine allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ?_)
      fun rc => by rcases rc.1 with _ | _ <;> cases s.epMgmt Δ qep P false <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
    simp only [fig8DFQueryFit, encode_sum_inl_len, encode_prod_len, encode_option_none_len] at ht ⊢
    rcases r with _ | _ <;> simp only [encode_option_none_len, encode_option_some_len] at ht <;> omega
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simChallDF'Paper, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.epMgmt Δ qep P false with
    | none => simp [AllGameQueries]
    | some _ =>
      simp only []; split
      · simp [AllGameQueries]
      · simp only [StateT.run_bind, StateT.run_lift]
        refine allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ?_)
          fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
        simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_option_none_len] at ht ⊢
        have hr1 : 1 ≤ (BitCodec.encode r).length := by rcases r with _ | _ <;> simp [encode_option_none_len, encode_option_some_len]
        cases s.b <;> simp <;> omega
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simDeliverDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ht)
      fun rc => by rcases rc.1 with _ | (_ | ⟨_, _, _⟩) <;> cases s.inTransit P.other c <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simInjectDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ht)
      fun rc => by rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      simCorrDFPaper, StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp [AllGameQueries]
    · simp only [StateT.run_bind, StateT.run_lift]
      refine allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ?_)
        fun rc => by cases rc.1 <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]
      simp only [fig8DFQueryFit, sessQueryMaxF8, encode_sum_inl_len, encode_sum_inr_len, encode_party_len]; omega
  · simp only [simImplDF'Paper, simOraclesDF'Paper, QueryImpl.add_apply_inr,
      simDeliverForgeDF, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift]
    exact allGameQueries_bind (allGameQueries_lift_query_inr (fig8DFQueryFit ℓ n) _ ht)
      fun rc => by rcases rc.1 with _ | (_ | _) <;> simp [AllGameQueries, StateT.run_set, StateT.run_pure]

private theorem fig8RedsInst_challSim_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ n : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (fig8QueryFit ℓ n) X) :
    AllGameQueries (fig8QueryFit ℓ n)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).challSim.eval (fun _ => X) ()) ∧
    AllGameQueries fig8EqualPubChall
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).challSim.eval (fun _ => X) ()) := by
  by_cases hℓ : ℓ < 10 ^ 6
  · rw [fig8RedsInst_challSim_eval Dh encPt C protoSignalCodec ℓ hℓ encT idOf lam qep q X hqX]
    exact thm1_challSim_pres_perTag (2 + 1) qep X hX
  · rw [← allGameQueries_and]; dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_zero_queries
      ({ σ := .unit, init := .ret (.pair .unit .unit),
         handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIface ℓ Pt) _ (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
      (fun _ => rfl) rfl rfl rfl X () hX

private theorem fig8RedsInst_privRedB_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ n : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q i : ℕ)
    (X : Fig8Adv Pt ℓ) (hqX : MakesAtMostQueries X q)
    (hX : AllGameQueries (fig8QueryFit ℓ n) X) (hEq : AllGameQueries fig8EqualPubChall X) :
    AllGameQueries (fig8QueryFit ℓ n)
      (((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).privRedB i).eval (fun _ => X) ()) ∧
    AllGameQueries fig8EqualPubChall
      (((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep q).privRedB i).eval (fun _ => X) ()) := by
  by_cases hℓ : ℓ < 10 ^ 6
  · rw [fig8RedsInst_privRedB_eval Dh encPt C protoSignalCodec ℓ hℓ encT idOf lam qep q i X hqX]
    exact thmB_privRedB_pres_perTag (2 + 1) qep i X hX hEq
  · rw [← allGameQueries_and]; dsimp only [fig8RedsInst, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_zero_queries
      ({ σ := .unit, init := .ret (.pair .unit .unit),
         handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIface ℓ Pt) _ (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
      (fun _ => rfl) rfl rfl rfl X () hX

private theorem raw_challSimDF_pres_perTag {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ n : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep0 q : ℕ)
    (X : Fig8AdvDF Pt ℓ) (hqX : X.IsQueryBoundP (· matches Sum.inr _) q)
    (hX : AllGameQueries (fig8DFQueryFit ℓ n) X) :
    AllGameQueries (fig8DFQueryFit ℓ n)
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep0 q).challSimDF.eval (fun _ => X) ()) := by
  rw [v1SessionRedsHaltedRaw_eq]; dsimp only []
  by_cases hℓ : ℓ < 10 ^ 6
  · have hqX' : MakesAtMostQueriesDF X q := by unfold MakesAtMostQueriesDF; convert hqX; rename_i qx; cases qx <;> rfl
    rw [v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K idA idB Dh encPt encT decT lam qep0 q X hqX']
    exact challSimDF'Paper_pres_perTag (2 + 1) (qep0 + 1) X hX
  · dsimp only [CryptoVerification.E2E.v1SessionRedsPaper, challSimDF'PaperAtomicProg, compileSmDFAtomic, guardRed]
    simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_zero_queries
      ({ σ := .unit, init := .ret (.pair .unit .unit),
         handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt) _ (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
      (fun _ => rfl) rfl rfl rfl X () hX

/-- **`SessPresQueryFit14` on `v1SessionRedsHaltedClamped`:** proves `queryFitClasses Pt ℓ n`
preservation across all 14 downstream reductions. -/
theorem sessPresQueryFit14_clamped {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (ℓ w n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    SessPresQueryFit14 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q)) := by
  have hCap32 : q + 11 < 2 ^ 32 := by omega
  have hCap60 : q + 11 < 2 ^ 60 := lt_of_lt_of_le hCap32 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 32 ≤ 60))
  have hSlot32 : fsQ q + maxForwardJumps + 2 < 2 ^ 32 := fsSlotBound_lt_two_pow_32 hq32
  have hSlot60 : fsQ q + maxForwardJumps + 2 ≤ 2 ^ 60 :=
    le_of_lt (lt_of_lt_of_le hSlot32 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 32 ≤ 60)))
  have hfs := v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  refine
    { pubRed := fun X hX => by dsimp only [dslMaps, fsDslMaps]; rw [hfs]; exact ⟨fsPubRed_pres_perTag C encT (idsOf idA idB) (fsQ q) X hX.2.1, fsPubRed_pres_natFit C encT (idsOf idA idB) (fsQ q) X hX.2.2⟩
      multiRed := fun la X hX => by dsimp only [dslMaps, fsDslMaps]; rw [hfs]; exact ⟨allGameQueries_mono (slotFromPub_imp_slotQueryFit hSlot32 la) (fsMultiRed_slotFromPub C encT (idsOf idA idB) (fsQ q) la _ X hX.2.1), fsMultiRed_pres_natFit C encT (idsOf idA idB) (fsQ q) hSlot60 la X hX.2.2⟩
      multiRedAuth := fun la X hX => by dsimp only [dslMaps, fsDslMaps]; rw [hfs]; exact ⟨allGameQueries_mono (slotFromPub_imp_slotQueryFit hSlot32 la) (fsMultiRedAuth_slotFromPub C encT (idsOf idA idB) (fsQ q) la _ X hX.2.1), fsMultiRedAuth_pres_natFit C encT (idsOf idA idB) (fsQ q) hSlot60 la X hX.2.2⟩
      slotSaltRed := fun j _ X hX => by dsimp only [dslMaps, fsDslMaps]; rw [hfs]; exact ⟨fsSlotSaltRed_pres_all C encT (idsOf idA idB) (fsQ q) (slotToHybridHopIndex (fsQ q) j) _ X hX.2.1, fsSlotSaltRed_pres_natFit C encT (idsOf idA idB) (fsQ q) (slotToHybridHopIndex (fsQ q) j) X hX.2.2⟩
      slotWireRed := fun j _ X hX => by dsimp only [dslMaps, fsDslMaps]; rw [hfs]; exact ⟨fsSlotWireRed_pres_all C encT (idsOf idA idB) (fsQ q) (slotToHybridHopIndex (fsQ q) j) _ X hX.2.1, fsSlotWireRed_pres_natFit C encT (idsOf idA idB) (fsQ q) (slotToHybridHopIndex (fsQ q) j) X hX.2.2⟩
      challSim := fun X hX => ?_
      privRedB := fun i _ X hX => ?_
      redFSAuth := fun tL _ t _ j _ stage la X hX => ⟨fig8RedFSAuth_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q hCap32 stage la j tL t X hX.2.1, fig8RedFSAuth_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCap60 stage la j tL t X hX.2.2.2⟩
      redFSPriv := fun i _ X hX => ⟨fig8RedFSPriv_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q i hCap32 X hX.2.1, fig8RedFSPriv_pres_natFit C K idA idB Dh encPt encT decT lam qep q i hCap60 X hX.2.2.2⟩
      redFSPrivCoin := fun i _ X hX => ⟨fig8RedFSPrivCoin_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q i hCap32 X hX.2.1, fig8RedFSPrivCoin_pres_natFit C K idA idB Dh encPt encT decT lam qep q i hCap60 X hX.2.2.2⟩
      challSimDF := fun X hX => ⟨?_, outerChallSimDF_pres_natFit C K idA idB Dh encPt encT decT lam qep q X hX.1.1 hX.2.2⟩
      B_fs2 := fun t _ j _ stage la X hX => ⟨outerBFs_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q hCap32 stage la j (some (t - 2)) t X hX.2.1, outerBFs_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCap60 stage la j (some (t - 2)) t X hX.2.2⟩
      B_fs3 := fun t _ j _ stage la X hX => ⟨outerBFs_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q hCap32 stage la j (some (t - 3)) t X hX.2.1, outerBFs_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCap60 stage la j (some (t - 3)) t X hX.2.2⟩
      B_fs_u := fun tL _ par t _ j _ stage la X hX => ⟨outerBFsU_pres_queryFit hPtFixed C K idA idB Dh encPt encT decT lam n qep q hCap32 stage la j tL par t X hX.2.1, outerBFsU_pres_natFit C K idA idB Dh encPt encT decT lam qep q hCap60 stage la j tL par t X hX.2.2⟩ }
  · have hNat := fig8ChallSim_pres_natFit C K idA idB Dh encPt encT decT lam qep q X hX.1.1 hX.2.2.2
    have hPer : AllGameQueries (fig8QueryFit ℓ n) ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).fig8.challSim X) ∧
        AllGameQueries fig8EqualPubChall ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).fig8.challSim X) := by
      dsimp only [dslMaps, fig8DslMaps]; rw [v1SessionRedsHaltedClamped_eq]
      by_cases hqep : qep ≤ q + 4
      · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_fig8]
        exact fig8RedsInst_challSim_pres_perTag Dh encPt C encT (idsOf idA idB) lam (qep + 1) q X hX.1.1 hX.2.1
      · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep)]
        simp only [clampSessionCostedReductions_fig8_challSim, v1SessionRedsHaltedRaw_fig8]
        exact fig8RedsInst_challSim_pres_perTag Dh encPt C encT (idsOf idA idB) lam ((q + 4) + 1) q X hX.1.1 hX.2.1
    exact ⟨hPer.1, hPer.2, hNat⟩
  · have hNat := fig8PrivRedB_pres_natFit C K idA idB Dh encPt encT decT lam qep q i X hX.1.1 hX.2.2.2
    have hPer : AllGameQueries (fig8QueryFit ℓ n) ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).fig8.privRedB i X) ∧
        AllGameQueries fig8EqualPubChall ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).fig8.privRedB i X) := by
      dsimp only [dslMaps, fig8DslMaps]; rw [v1SessionRedsHaltedClamped_eq]
      by_cases hqep : qep ≤ q + 4
      · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_fig8]
        exact fig8RedsInst_privRedB_pres_perTag Dh encPt C encT (idsOf idA idB) lam (qep + 1) q i X hX.1.1 hX.2.1 hX.2.2.1
      · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep)]
        dsimp only [clampSessionCostedReductions, clampFig8CostedReds]; split_ifs
        · rw [v1SessionRedsHaltedRaw_fig8]
          exact fig8RedsInst_privRedB_pres_perTag Dh encPt C encT (idsOf idA idB) lam ((q + 4) + 1) q i X hX.1.1 hX.2.1 hX.2.2.1
        · rw [← allGameQueries_and]; dsimp only [dummyFig8CostedReds]
          exact allGameQueries_eval_zero_queries (dummyFig8SmRed ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt)) (fun _ => rfl) rfl rfl rfl X () (allGameQueries_and.mpr ⟨hX.2.1, hX.2.2.1⟩)
    exact ⟨hPer.1, hPer.2, hNat⟩
  · dsimp only [dslMaps]; rw [v1SessionRedsHaltedClamped_eq]
    by_cases hqep : qep ≤ q + 4
    · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep]
      exact raw_challSimDF_pres_perTag C K idA idB Dh encPt encT decT lam qep q X hX.1.1 hX.2.1
    · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep)]
      simp only [clampSessionCostedReductions_challSimDF]
      exact raw_challSimDF_pres_perTag C K idA idB Dh encPt encT decT lam (q + 4) q X hX.1.1 hX.2.1

end QueryFit14

/-! ## 3. `clampAnsWF` combinators & `SessPresSimClamped` (`simFig8` and `simDeliverForge`) -/

section SimClamped

private theorem on_ite {α : Type _} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem allQueriesAndPost_map_of {κ α β : Type} {G : OracleSpec κ}
    {P : G.Domain → Prop} {R : α → Prop} {Q : β → Prop} (f : α → β)
    {x : OracleComp (unifSpec + G) α} (hx : AllQueriesAndPost P R x) (hf : ∀ a, R a → Q (f a)) :
    AllQueriesAndPost P Q (f <$> x) :=
  allQueriesAndPost_map f ⟨hx.1, fun a ha => hf a (hx.2 a ha)⟩

section ClampCombinators
open Classical

private theorem clampAnsWF_pure {κ α : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (a : α) : clampAnsWF WF_G (pure a) = pure a := rfl

private theorem clampAnsWF_bind {κ α β : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (x : OracleComp (unifSpec + G) α) (k : α → OracleComp (unifSpec + G) β) :
    clampAnsWF WF_G (x >>= k) = clampAnsWF WF_G x >>= fun a => clampAnsWF WF_G (k a) :=
  simulateQ_bind _ x k

private theorem clampAnsWF_map {κ α β : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (f : α → β) (x : OracleComp (unifSpec + G) α) :
    clampAnsWF WF_G (f <$> x) = f <$> clampAnsWF WF_G x := by
  rw [map_eq_bind_pure_comp, clampAnsWF_bind, map_eq_bind_pure_comp]; rfl

private theorem allQueriesAndPost_clampAnsWF_coin {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] (WF_G : ∀ t : G.Domain, G.Range t → Prop) {P : G.Domain → Prop} (u : ℕ) :
    AllQueriesAndPost P (fun _ => True) (clampAnsWF WF_G (query (spec := unifSpec + G) (.inl u))) := by
  have hEq : clampAnsWF WF_G (query (spec := unifSpec + G) (.inl u)) = query (spec := unifSpec + G) (.inl u) := by
    unfold clampAnsWF; change simulateQ (clampAnsImpl (fun _ => default) WF_G) (liftM ((unifSpec + G).query (.inl u))) = _
    rw [simulateQ_spec_query]; rfl
  rw [hEq]; exact ⟨allGameQueries_coin u, fun _ _ => trivial⟩

private theorem allQueriesAndPost_clampAnsWF_liftProb {κ α : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] (WF_G : ∀ t : G.Domain, G.Range t → Prop) {P : G.Domain → Prop} (p : ProbComp α) :
    AllQueriesAndPost P (fun _ => True) (clampAnsWF WF_G (liftM p : OracleComp (unifSpec + G) α)) := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact allQueriesAndPost_pure trivial
  | query_bind u mx ih =>
    have hLift : (liftM (liftM (unifSpec.query u) >>= mx) : OracleComp (unifSpec + G) α) =
        (query (spec := unifSpec + G) (.inl u) >>= fun v => (liftM (mx v) : OracleComp (unifSpec + G) α)) := rfl
    rw [hLift, clampAnsWF_bind]
    exact allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_coin WF_G u).1 ih

private theorem allQueriesAndPost_clampAnsWF_query_inr {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] (WF_G : ∀ t : G.Domain, G.Range t → Prop)
    {P : G.Domain → Prop} (t : G.Domain) (ht : P t) :
    AllQueriesAndPost P (fun z => WF_G t z ∨ z = default)
      (clampAnsWF WF_G (query (spec := unifSpec + G) (.inr t))) := by
  have hEq : clampAnsWF WF_G (query (spec := unifSpec + G) (.inr t)) =
      (fun y => if WF_G t y then y else default) <$> (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) _) := by
    unfold clampAnsWF; change simulateQ (clampAnsImpl (fun _ => default) WF_G) (liftM ((unifSpec + G).query (.inr t))) = _
    rw [simulateQ_spec_query]; rfl
  rw [hEq]; refine ⟨allGameQueries_map _ (allGameQueries_query_inr P t ht), fun z hz => ?_⟩
  rw [support_map, Set.mem_image] at hz; obtain ⟨y, _, rfl⟩ := hz
  by_cases h : WF_G t y <;> [exact Or.inl (by simp [h]); exact Or.inr (by simp [h])]

private theorem allQueriesAndPost_clampAnsWF_simulateQ_state {κ₁ κ₂ σ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂} [∀ t, Inhabited (G₂.Range t)]
    (WF_G : ∀ t : G₂.Domain, G₂.Range t → Prop) {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop} {Inv : σ → Prop}
    (impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂))))
    (hCoin : ∀ u s, Inv s → AllQueriesAndPost P₂ (fun p => Inv p.2) (clampAnsWF WF_G ((impl (.inl u)).run s)))
    (hGame : ∀ t s, Inv s → P₁ t → AllQueriesAndPost P₂ (fun p => Inv p.2) (clampAnsWF WF_G ((impl (.inr t)).run s)))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ s : σ, Inv s → AllQueriesAndPost P₂ (fun p => Inv p.2) (clampAnsWF WF_G ((simulateQ impl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hs; exact allQueriesAndPost_pure hs
  | query_bind qy _ ih =>
    intro s hs; rw [simulateQ_query_bind, StateT.run_bind, clampAnsWF_bind]
    rcases qy with u | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · exact allQueriesAndPost_bind (hCoin u s hs) fun p hp => ih p.1 (hoa p.1) p.2 hp
    · exact allQueriesAndPost_bind (hGame t s hs hoa.1) fun p hp => ih p.1 (hoa.2 p.1) p.2 hp

end ClampCombinators

/-- Good ciphertext invariant for `Fig8C Pt` emitted to `Fig8G` / `Fig8DFG`. -/
private def GoodFig8C {Pt : Type} (n : ℕ) (c : Fig8C Pt) : Prop :=
  c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ 9 * c.2.2.1.1.length + 1 ≤ n

/-- Base-state invariant preserved across both `simFig8` and `simDeliverForge` under `clampAnsWF`. -/
private def SimBaseInv {PQ Pt : Type} {ℓ : ℕ} (qep_eff : ℕ) (base : SimState PQ Pt ℓ) : Prop :=
  (∀ R, base.mir.epoch R ≤ qep_eff + 1) ∧
  (∀ r ∈ base.mir.trans, r.pos.epoch ≤ qep_eff) ∧
  (∀ R, ∀ g ∈ base.chains R, g.epoch < 2 ^ 60) ∧
  (∀ wc ∈ base.honest, wc.1 = toWire wc.2 ∧ wc.2.1.1 < 2 ^ 60 ∧ wc.2.2.1 < 2 ^ 60)

private theorem simBaseInv_initSim {PQ Pt : Type} {ℓ : ℕ} (qep_eff : ℕ) (pqA pqB : PQ) :
    SimBaseInv qep_eff (initSim (Pt := Pt) (ℓ := ℓ) pqA pqB) := by
  refine ⟨fun _ => Nat.zero_le _, fun _ hr => (by dsimp only [initSim] at hr; nomatch hr), fun R g hg => ?_,
    fun _ h => (by dsimp only [initSim] at h; nomatch h)⟩
  dsimp only [initSim] at hg; split_ifs at hg
  · simp only [List.mem_singleton] at hg; subst hg; decide
  · nomatch hg

private theorem simBaseInv_epMgmt {PQ Pt : Type} {ℓ qep_eff : ℕ}
    {base : SimState PQ Pt ℓ} {Q : Party} {bad : Bool} {s₁ : GameState Unit (Plain ℓ) (List (BitVec 8))}
    (hInv : SimBaseInv qep_eff base) (hep : base.mir.epMgmt 3 qep_eff Q bad = some s₁) :
    (∀ R, s₁.epoch R ≤ qep_eff + 1) ∧ s₁.epoch Q ≤ qep_eff ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≤ qep_eff) := by
  obtain ⟨hEp, hTr, _, _⟩ := hInv
  unfold GameState.epMgmt at hep
  by_cases hSend : Q.sendsIn (base.mir.epoch Q + 1) = true
  · simp only [hSend, ↓reduceIte] at hep
    by_cases hLt : qep_eff < base.mir.epoch Q + 1
    · simp only [hLt, ↓reduceIte] at hep; cases hep
    · simp only [hLt, ↓reduceIte, Option.some.injEq] at hep; subst hep
      have hBaseEp : ∀ R, (if (bad && !base.mir.safeCh 3 Q) = true then base.mir.leak (base.mir.epoch Q + 1) else base.mir).epoch R = base.mir.epoch R := fun _ => by split_ifs <;> rfl
      have hBaseTr : (if (bad && !base.mir.safeCh 3 Q) = true then base.mir.leak (base.mir.epoch Q + 1) else base.mir).trans = base.mir.trans := by split_ifs <;> rfl
      refine ⟨fun R => ?_, ?_, fun r hr => hTr r (hBaseTr ▸ hr)⟩
      · by_cases hR : R = Q
        · subst hR; simp only [Function.update_self]; rw [hBaseEp]; omega
        · simp only [Function.update_of_ne hR]; rw [hBaseEp]; exact hEp R
      · simp only [Function.update_self]; rw [hBaseEp]; omega
  · simp only [hSend, Bool.false_eq_true, ↓reduceIte] at hep
    by_cases hLt : qep_eff < base.mir.epoch Q
    · simp only [hLt, ↓reduceIte] at hep; cases hep
    · simp only [hLt, ↓reduceIte, Option.some.injEq] at hep; subst hep; exact ⟨hEp, by omega, hTr⟩

private theorem simBaseInv_postSend {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ qep_eff : ℕ}
    {base : SimState PQ Pt ℓ} {s₁ : GameState Unit (Plain ℓ) (List (BitVec 8))}
    {Q : Party} {m₀ : Plain ℓ} {isChall : Bool} {pq' : PQ} {pn : BitVec 32} {c : Fig8C Pt}
    (hInv : SimBaseInv qep_eff base)
    (hEp : (∀ R, s₁.epoch R ≤ qep_eff + 1) ∧ s₁.epoch Q ≤ qep_eff ∧ ∀ r ∈ s₁.trans, r.pos.epoch ≤ qep_eff)
    (hc1 : c.1.1 < 2 ^ 60) (hc2 : c.2.1 < 2 ^ 60) :
    let w := toWire c
    SimBaseInv qep_eff
      { base with mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩ isChall
                  pq := Function.update base.pq Q pq', pn := Function.update base.pn Q pn
                  honest := (w, c) :: base.honest } := by
  obtain ⟨hEp1, hEpQ, hTr1⟩ := hEp
  refine ⟨hEp1, fun r hr => ?_, hInv.2.2.1, fun wc hwc => ?_⟩
  · simp only [GameState.record, List.mem_cons] at hr; rcases hr with rfl | hr; exact hEpQ; exact hTr1 r hr
  · simp only [List.mem_cons] at hwc; rcases hwc with rfl | hwc; exact ⟨rfl, hc1, hc2⟩; exact hInv.2.2.2 wc hwc

private theorem mem_modify_chain_epoch {cs : List GhostChain} {ci i : ℕ}
    (hcs : ∀ g ∈ cs, g.epoch < 2 ^ 60) : ∀ g ∈ cs.modify ci (·.accept i), g.epoch < 2 ^ 60 := by
  induction cs generalizing ci with
  | nil => intro g hg; simp at hg
  | cons g₀ rest ih =>
    cases ci with
    | zero =>
      intro g hg; simp only [List.modify_zero_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · have hg₀ := hcs g₀ (List.mem_cons_self ..); unfold GhostChain.accept; split_ifs <;> exact hg₀
      · exact hcs g (List.mem_cons_of_mem _ hg)
    | succ k =>
      intro g hg; simp only [List.modify_succ_cons, List.mem_cons] at hg
      rcases hg with rfl | hg; exact hcs g (List.mem_cons_self ..); exact ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) g hg

private theorem mem_pushChain_epoch {cs : List GhostChain} {T : PublicKey} {t i : ℕ}
    (hcs : ∀ g ∈ cs, g.epoch < 2 ^ 60) (ht : t < 2 ^ 60) :
    ∀ g ∈ pushChain cs (GhostChain.accept ⟨some T, t, 0, []⟩ i), g.epoch < 2 ^ 60 := by
  intro g hg; unfold pushChain at hg
  have hg' := List.mem_of_mem_drop hg; simp only [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with hg' | rfl; exact hcs g hg'; unfold GhostChain.accept; split_ifs <;> exact ht

private theorem simBaseInv_onAcceptPure {PQ Pt : Type} {ℓ qep_eff : ℕ}
    {Q : Party} {w : List (BitVec 8)} {isDel : Bool} {t i : ℕ} {m : Plain ℓ}
    {ci? : Option ℕ} {T : PublicKey} {pq' : PQ} {s : SimState PQ Pt ℓ}
    (hInv : SimBaseInv qep_eff s) (ht : t < 2 ^ 60) :
    SimBaseInv qep_eff (onAcceptPure qep_eff Q w isDel t i m ci? T pq' s).2 := by
  obtain ⟨hEp, hTr, hCh, hHon⟩ := hInv
  have hChains' : ∀ R, ∀ g ∈ (Function.update s.chains Q
      (match ci? with | some ci => (s.chains Q).modify ci (·.accept i) | none => pushChain (s.chains Q) (GhostChain.accept ⟨some T, t, 0, []⟩ i))) R,
      g.epoch < 2 ^ 60 := fun R g hg => by
    by_cases hR : R = Q
    · subst hR; simp only [Function.update_self] at hg
      rcases ci? with _ | ci; exact mem_pushChain_epoch (hCh R) ht g hg; exact mem_modify_chain_epoch (hCh R) g hg
    · simp only [Function.update_of_ne hR] at hg; exact hCh R g hg
  unfold onAcceptPure; dsimp only []
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hgt htriv
    · exact ⟨hEp, hTr, hCh, hHon⟩
    · refine ⟨fun R => ?_, fun r hr => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hTr r hr.1, hChains', hHon⟩
      simp only [GameState.accept, GameState.delete]
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; have := hEp R; omega
      · simp only [Function.update_of_ne hR]; exact hEp R
    · exact ⟨hEp, hTr, hCh, hHon⟩
  · simp only [↓reduceIte]
    rcases hInT : s.mir.inTransit Q.other w with _ | r0
    · exact ⟨hEp, hTr, hCh, hHon⟩
    · have hr0Ep := hTr r0 (inTransit_mem_and_ct hInT).1
      refine ⟨fun R => ?_, fun r hr => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hTr r hr.1, hChains', hHon⟩
      simp only [GameState.accept, GameState.delete]
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; have := hEp R; omega
      · simp only [Function.update_of_ne hR]; exact hEp R

private theorem simBaseInv_onAnswerPure {PQ Pt : Type} {ℓ qep_eff : ℕ}
    {Q : Party} {w : List (BitVec 8)} {isDel : Bool} {ci? : Option ℕ} {T : PublicKey} {pq' : PQ}
    {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))} {s : SimState PQ Pt ℓ}
    (hInv : SimBaseInv qep_eff s) (hRes : ∀ t' i' pm, res = some (.accepted t' i' pm) → t' < 2 ^ 60) :
    SimBaseInv qep_eff (onAnswerPure qep_eff Q w isDel ci? T pq' res s).2 := by
  unfold onAnswerPure; rcases res with _ | (_ | ⟨t', i', pm⟩)
  · exact hInv
  · exact hInv
  · exact simBaseInv_onAcceptPure hInv (hRes t' i' pm rfl)

private theorem evalCKS_epoch_lt {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (lam : Pt) (T Kc B : ℕ) (hB : B < 2 ^ 60)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : List (BitVec 8))
    (c c' : Fig8C Pt) (hc' : c'.1.1 < 2 ^ 60) {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hev : evalCKS P Dh encPt encT lam T Kc B sC Q w c c' = some (some (t, i, pm))) :
    t < 2 ^ 60 := by
  unfold evalCKS at hev
  rcases hpred : predictReceive (fig := fig8Clamp B (figS P Dh encPt encT lam T)) (fs := fsClampSim B (fsS P encT T)) sC Q c c' with _ | rpred
  · rw [hpred] at hev; dsimp only [Option.orElse] at hev
    rcases hsnap : snapshotMessageKeySeedB Kc P sC.snaps Q c.1.1 w with _ | seed
    · rw [hsnap] at hev; cases hev
    · rw [hsnap] at hev; simp only [Option.map_some, Option.some.injEq] at hev; unfold simKDecryptFig8 at hev; dsimp only [] at hev
      split at hev; · simp only [Option.some.injEq, Prod.mk.injEq] at hev; exact hev.1 ▸ lt_of_le_of_lt (Nat.min_le_right _ _) hB
      · cases hev
  · rw [hpred] at hev; simp only [Option.orElse, Option.some.injEq] at hev; subst rpred; unfold predictReceive at hpred
    rcases hkept : Kept.eval (fig := fig8Clamp B (figS P Dh encPt encT lam T)) (fs := fsClampSim B (fsS P encT T)) c' (sC.kept Q) with _ | rkept
    · rw [hkept] at hpred; unfold sentEval at hpred
      rcases hsent : sC.sent.find? (fun e => decide (e.1 = c)) with _ | e
      · rw [hsent] at hpred; cases hpred
      · rw [hsent] at hpred; simp only [Option.map_some, Option.some.injEq] at hpred
        rcases hfs : (fsClampSim B (fsS P encT T)).receive ⟨e.2.chainKey, e.2.lastIndex, []⟩ c'.1 c'.2 with _ | x
        · rw [hfs] at hpred; cases hpred
        · rw [hfs] at hpred; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpred; exact hpred.1 ▸ hc'
    · rw [hkept] at hpred; simp only [Option.some.injEq] at hpred; subst rkept; unfold Kept.eval at hkept
      rcases hfull : (sC.kept Q).full with _ | st
      · rw [hfull] at hkept
        rcases hrs : (sC.kept Q).rs c'.1.1 with _ | v
        · rw [hrs] at hkept; cases hkept
        · rw [hrs] at hkept; simp only [Option.map_some, Option.some.injEq] at hkept
          rcases hfs : (fsClampSim B (fsS P encT T)).receive v c'.1 c'.2 with _ | x
          · rw [hfs] at hkept; cases hkept
          · rw [hfs] at hkept; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkept; exact hkept.1 ▸ hc'
      · rw [hfull] at hkept; simp only [Option.some.injEq] at hkept; unfold fig8Clamp at hkept; dsimp only [] at hkept
        rcases hfig : (figS P Dh encPt encT lam T).receive st c' with _ | ⟨_, t0, _, _⟩
        · rw [hfig] at hkept; cases hkept
        · rw [hfig] at hkept; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkept
          exact hkept.1 ▸ lt_of_le_of_lt (Nat.min_le_right _ _) hB

private theorem simParseRecvC_bounds {PQ PQC Pt : Type} (P : Params PQ PQC)
    (decT : PublicKey → Option Pt) (qB : Bool) (pq : PQ) (w : Bytes)
    {pq' : PQ} {i : ℕ} {pk : PublicKey} {T? : Option Pt} {lct : ℕ × LibsignalCiphertextWithSalt32}
    (hp : simParseRecvC P decT (2 ^ 32) qB pq w = some (pq', (i, (pk, (T?, lct))))) :
    lct.1 < 2 ^ 60 ∧ lct.2.1.1.length ≤ w.length := by
  unfold simParseRecvC at hp; split_ifs at hp; dsimp only [] at hp
  rcases hparse : (CryptoGames.LibsignalSession.signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩
  · rw [hparse] at hp; cases hp
  · rw [hparse] at hp; dsimp only [] at hp; split_ifs at hp
    rcases hspqr : P.spqr.recv pq h.pqRatchet with _ | ⟨_, _⟩
    · rw [hspqr] at hp; cases hp
    · rw [hspqr] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨_, _, _, _, hlct⟩ := hp; subst hlct
      have hc32 : h.counter.toNat < 2 ^ 32 := h.counter.isLt
      have h260 : (2 : ℕ) ^ 32 < 2 ^ 60 := by norm_num
      refine ⟨by omega, ?_⟩; rw [List.length_take]; omega

private theorem toWire_ser_le {Pt : Type} (c : Fig8C Pt) : c.2.2.1.1.length ≤ (toWire c).length := by
  unfold toWire; rw [List.length_append]; omega

/-- Hook obligations under `clampAnsWF` shared across `simFig8` and `simDeliverForge`. -/
private structure ClampedRecvCorrHookOK {Pt κ Ex : Type} {ℓ n : ℕ}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (P_out : G.Domain → Prop)
    (sh : SemHook (BitVec 512) Pt ℓ (unifSpec + G) Ex) : Prop where
  onDl : ∀ Q c ex, GoodFig8C n c → AllQueriesAndPost P_out (fun p => ∀ t' i' pm, p.1 = some (.accepted t' i' pm) → t' < 2 ^ 60) (clampAnsWF WF_G (sh.onDl Q c ex))
  onIj : ∀ Q c ex, GoodFig8C n c → AllQueriesAndPost P_out (fun p => ∀ t' i' pm, p.1 = some (.accepted t' i' pm) → t' < 2 ^ 60) (clampAnsWF WF_G (sh.onIj Q c ex))
  onCr : ∀ Q ex, AllQueriesAndPost P_out (fun _ => True) (clampAnsWF WF_G (sh.onCr Q ex))
  onProbe : ∀ Q c' ex, GoodFig8C n c' → AllQueriesAndPost P_out (fun _ => True) (clampAnsWF WF_G (sh.onProbe Q c' ex))

open Classical in
private theorem clampAnsWF_semRecvHookS_ok {PQ Pt κ Ex : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ n : ℕ} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (P_out : G.Domain → Prop)
    (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (T Kc qep_eff B : ℕ) (hqep_lt : qep_eff + 2 < 2 ^ 60) (hB : B < 2 ^ 60)
    {sh : SemHook (BitVec 512) Pt ℓ (unifSpec + G) Ex}
    (hSh : ClampedRecvCorrHookOK (n := n) WF_G P_out sh)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (hInv : SimBaseInv qep_eff sC.base) (Q : Party) (w : Bytes) (isDel : Bool) (hwFit : 9 * w.length + 1 ≤ n) :
    AllQueriesAndPost P_out (fun p => SimBaseInv qep_eff p.2.1.base)
      (clampAnsWF WF_G (semRecvHookS P Dh encPt encT decT lam T Kc sh qep_eff B sC ex Q w isDel)) := by
  let Post (x : OracleComp (unifSpec + G) (Option (RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState PQ Pt ℓ × Ex))) : Prop :=
    AllQueriesAndPost P_out (fun p => SimBaseInv qep_eff p.2.1.base) (clampAnsWF WF_G x)
  have hAns : ∀ (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ), SimBaseInv qep_eff sC'.base → ∀ ci? Tpk pq' c', GoodFig8C n c' →
      Post (semFwdAnswerHookS P Dh encPt encT lam T sh qep_eff sC' ex Q w isDel ci? Tpk pq' c') := fun sC' hsC' ci? Tpk pq' c' hc' => by
    dsimp only [Post]; unfold semFwdAnswerHookS; dsimp only []; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind
      (on_ite (fun z => AllQueriesAndPost P_out (fun p => ∀ t' i' pm, p.1 = some (.accepted t' i' pm) → t' < 2 ^ 60) (clampAnsWF WF_G z))
        (hSh.onDl Q c' ex hc') (hSh.onIj Q c' ex hc'))
      fun ⟨_, _⟩ hRes => allQueriesAndPost_pure (simBaseInv_onAnswerPure hsC' hRes)
  have hResync : ∀ (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ), SimBaseInv qep_eff sC'.base → ∀ ci? Tpk pq' c, GoodFig8C n c →
      ∀ r, (∀ t' i' pm, r = some (t', i', pm) → t' < 2 ^ 60) →
        Post (semResyncHookS P Dh encPt encT lam T sh qep_eff sC' ex Q w ci? Tpk pq' c r) := fun sC' hsC' ci? Tpk pq' c hc r hrLt => by
    dsimp only [Post]; unfold semResyncHookS; rcases r with _ | ⟨t, i, ⟨pub', m'⟩⟩
    · exact allQueriesAndPost_pure hsC'
    · rw [clampAnsWF_bind]
      refine allQueriesAndPost_bind (hSh.onDl Q c ex hc) fun ⟨res, _⟩ _ => ?_
      rcases res with _ | (_ | _) <;> [exact allQueriesAndPost_pure hsC'; exact allQueriesAndPost_pure hsC';
        exact allQueriesAndPost_pure (simBaseInv_onAcceptPure (Q := Q) (w := w) (isDel := true) (t := t) (i := i) (m := m') (ci? := ci?) (T := Tpk) (pq' := pq') hsC' (hrLt t i (pub', m') rfl))]
  have hEvict : ∀ (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ), SimBaseInv qep_eff sC'.base → ∀ Tpk pq' c', GoodFig8C n c' →
      Post (semFwdEvictHookS P Dh encPt encT lam T sh qep_eff sC' ex Q w isDel Tpk pq' c') := fun sC' hsC' Tpk pq' c' hc' => by
    dsimp only [Post]; unfold semFwdEvictHookS
    refine on_ite Post ?_ (hAns sC' hsC' none Tpk pq' c' hc')
    dsimp only [Post]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind_of_queries (hSh.onProbe Q c' ex hc').1 fun _ => allQueriesAndPost_pure hsC'
  have hFwd : ∀ (sC' : LibsignalToModularSchemeSimState PQ Pt ℓ), SimBaseInv qep_eff sC'.base → ∀ ci? Tpk pq' honestC,
      (∀ c, honestC = some c → GoodFig8C n c) → ∀ c', GoodFig8C n c' →
        Post (semFwdHookS P Dh encPt encT lam T Kc sh qep_eff B sC' ex Q w isDel ci? Tpk pq' honestC c') := fun sC' hsC' ci? Tpk pq' honestC hHon c' hc' => by
    dsimp only [Post]; unfold semFwdHookS; rcases honestC with _ | c
    · exact hAns sC' hsC' ci? Tpk pq' c' hc'
    · dsimp only []; refine on_ite Post ?_ (hAns sC' hsC' ci? Tpk pq' c' hc')
      rcases hev : evalCKS P Dh encPt encT lam T Kc B sC' Q w c c' with _ | r
      · dsimp only [Post]; rw [clampAnsWF_bind]
        exact allQueriesAndPost_bind_of_queries (hSh.onProbe Q c' ex hc').1 fun _ => allQueriesAndPost_pure hsC'
      · exact hResync sC' hsC' ci? Tpk pq' c (hHon c rfl) r fun t' i' pm hrEq =>
          evalCKS_epoch_lt P Dh encPt encT lam T Kc B hB sC' Q w c c' hc'.1 (hrEq ▸ hev)
  change Post _; unfold semRecvHookS; dsimp only []
  refine on_ite Post (allQueriesAndPost_pure hInv) ?_
  rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with _ | ⟨pq', i, pk, T?, lct⟩
  · exact allQueriesAndPost_pure hInv
  · obtain ⟨hlct1, hlctLen⟩ := simParseRecvC_bounds P decT (partyEnc Q) (sC.base.pq Q) w hp
    have hlctFit : 9 * lct.2.1.1.length + 1 ≤ n := by omega
    have hHonGood : ∀ c : Fig8C Pt, (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c → GoodFig8C n c := by
      intro c hcOpt; obtain ⟨wc, hfind, rfl⟩ := Option.mem_map.mp hcOpt
      obtain ⟨hwEq, hc1, hc2⟩ := hInv.2.2.2 wc (List.mem_of_find?_eq_some hfind)
      have hPred := List.find?_some hfind
      have hwEq' : wc.1 = w := eq_of_beq (Bool.and_eq_true_iff.mp hPred).1
      have hSerLe : wc.2.2.2.1.1.length ≤ w.length := by rw [← hwEq', hwEq]; exact toWire_ser_le wc.2
      exact ⟨hc1, hc2, by omega⟩
    have hMkGood : ∀ (t : ℕ) (To : Option Pt), t < 2 ^ 60 →
        GoodFig8C n (match (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with
          | some c => if c.2.2.2 = lct.2.2 then c else ((t, To), lct) | none => ((t, To), lct)) := fun t To htLt => by
      rcases hfind : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with _ | c <;> simp only [hfind]
      · exact ⟨htLt, hlct1, hlctFit⟩
      · exact on_ite (GoodFig8C n) (hHonGood c hfind) ⟨htLt, hlct1, hlctFit⟩
    have hsCAmbInv : SimBaseInv qep_eff (if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
        { sC.base with amb := sC.base.amb + 1 } else sC.base) := by split_ifs <;> exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
    have hEpNextLt : sC.base.mir.epoch Q + 1 < 2 ^ 60 := by have := hInv.1 Q; omega
    rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;> simp only [hidx]
    · refine on_ite Post (allQueriesAndPost_pure hInv) (on_ite Post (allQueriesAndPost_pure hInv) (on_ite Post (allQueriesAndPost_pure hsCAmbInv) ?_))
      rcases T? with _ | T₀
      · exact allQueriesAndPost_pure hsCAmbInv
      · exact on_ite Post (hEvict _ hsCAmbInv pk pq' ((sC.base.mir.epoch Q + 1, some T₀), lct) ⟨hEpNextLt, hlct1, hlctFit⟩)
          (hFwd _ hsCAmbInv none pk pq' _ hHonGood _ (hMkGood (sC.base.mir.epoch Q + 1) (some T₀) hEpNextLt))
    · refine on_ite Post (allQueriesAndPost_pure hInv) ?_
      have hgEp : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch < 2 ^ 60 := by
        unfold List.getD; rcases hget : (sC.base.chains Q)[ci]? with _ | g
        · decide
        · exact hInv.2.2.1 Q g (List.mem_of_getElem? hget)
      exact hFwd sC hInv (some ci) pk pq' _ hHonGood _ (hMkGood _ T? hgEp)

open Classical in
private theorem clampAnsWF_semCorrHookTGB_ok {PQ Pt κ Ex : Type} [Zero Pt]
    {ℓ n : ℕ} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (P_out : G.Domain → Prop)
    (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (qep_eff Bsk : ℕ)
    {sh : SemHook (BitVec 512) Pt ℓ (unifSpec + G) Ex}
    (hSh : ClampedRecvCorrHookOK (n := n) WF_G P_out sh)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (hInv : SimBaseInv qep_eff sC.base) (Q : Party) :
    AllQueriesAndPost P_out (fun p => SimBaseInv qep_eff p.2.1.base)
      (clampAnsWF WF_G (semCorrHookTGB P Dh encT sh Bsk sC ex Q)) := by
  let Post (x : OracleComp (unifSpec + G) (Option (GhostState PQ) × (LibsignalToModularSchemeSimState PQ Pt ℓ × Ex))) : Prop :=
    AllQueriesAndPost P_out (fun p => SimBaseInv qep_eff p.2.1.base) (clampAnsWF WF_G x)
  change Post _; unfold semCorrHookTGB; dsimp only []
  refine on_ite Post (allQueriesAndPost_pure hInv) ?_
  dsimp only [Post]; rw [clampAnsWF_bind]
  refine allQueriesAndPost_bind_of_queries (hSh.onCr Q ex).1 fun ⟨res, _⟩ => ?_
  rcases res with _ | fig8st
  · exact allQueriesAndPost_pure hInv
  · refine allQueriesAndPost_pure ⟨hInv.1, hInv.2.1, fun R g hg => ?_, hInv.2.2.2⟩
    change g ∈ (if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
        match fig8st.γ with
        | .exp x => Function.update sC.base.chains Party.A ((sC.base.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => sC.base.chains
      else sC.base.chains) R at hg
    split_ifs at hg
    · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg
      · exact hInv.2.2.1 R g hg
      · by_cases hRA : R = Party.A
        · subst hRA; simp only [Function.update_self, List.mem_map] at hg
          obtain ⟨g0, hg0, hgEq⟩ := hg; have hg0Lt := hInv.2.2.1 Party.A g0 hg0; split_ifs at hgEq <;> subst hgEq <;> exact hg0Lt
        · simp only [Function.update_of_ne hRA] at hg; exact hInv.2.2.1 R g hg
    · exact hInv.2.2.1 R g hg

/-! ### Encoding bit-length bounds & target-query predicates for `Fig8G` / `Fig8DFG` -/

private theorem encode_atomicShortPub_len_le {pub : LibsignalMsgPublicPart} (h : atomicShortPubB pub = true) :
    (BitCodec.encode pub).length ≤ 2307 := by
  simp only [atomicShortPubB, Bool.and_eq_true, decide_eq_true_eq] at h
  change (BitCodec.encode (pub.pn, pub.pqmsg, pub.salt, pub.addrs)).length ≤ 2307
  simp only [encode_prod_len, encode_bitvec_len, encode_bv8_list_len, encode_salt32_len]
  have hpq : pub.pqmsg.length ≤ 96 := h.1
  rcases haddr : pub.addrs with _ | a
  · rw [encode_option_none_len]; omega
  · rw [haddr] at h; simp only [Option.all_some, decide_eq_true_eq] at h
    rw [encode_option_some_len, encode_bv8_list_len]; have ha : a.length ≤ 128 := h.2; omega

private theorem encode_goodFig8C_len_le {Pt : Type} [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) {n : ℕ} {c : Fig8C Pt} (hc : GoodFig8C n c) :
    (BitCodec.encode c).length ≤ n + 1642 := by
  obtain ⟨k, hk512, hkEq⟩ := hPtFixed; obtain ⟨hc1, hc2, hser⟩ := hc
  have htLen := encode_nat_len_le_of_lt_two_pow (by decide : 60 ≤ 192) hc1
  have hiLen := encode_nat_len_le_of_lt_two_pow (by decide : 60 ≤ 192) hc2
  rcases c with ⟨⟨t, T?⟩, i, ⟨ser, tag⟩, salt⟩
  simp only [encode_prod_len, encode_bv8_list_len, encode_bitvec_len, encode_salt32_len] at htLen hiLen hser ⊢
  rcases T? with _ | p; rw [encode_option_none_len]; omega; rw [encode_option_some_len, hkEq p]; omega

private theorem sessRecvQuery_wire_fit {ℓ n : ℕ} {Q : Party} {w : Bytes}
    (h : (BitCodec.encode (.inl (.inl (.inr (Q, w))) : (SessG ℓ).Domain)).length ≤ n ∨
      (BitCodec.encode (.inl (.inr (Q, w)) : (SessG ℓ).Domain)).length ≤ n) :
    9 * w.length + 1 ≤ n := by
  rcases h with h | h <;>
    (simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len, encode_bv8_list_len] at h; omega)

private theorem fig8CtV_natLeavesFit {Pt : Type} {ℓ n : ℕ} {c : Fig8C Pt} (hc : GoodFig8C n c) :
    Ty.NatLeavesFit 60 (ReductionDsl.fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV c) := by
  dsimp only [fig8CtV, lctV, Ty.NatLeavesFit]
  rcases c with ⟨⟨_, _ | _⟩, _, _⟩ <;> exact ⟨⟨hc.1, trivial⟩, hc.2.1, ⟨⟨trivial, trivial⟩, trivial⟩⟩

section SharedWFAndOutOK

variable {Pt : Type} [BitCodec Pt]

private theorem sharedWF_f8_natLeavesLt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ}
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) {t : (Fig8G Pt ℓ).Domain} (ht : t = fig8ToQ ℓ Pt g x)
    {y : (Fig8G Pt ℓ).Range t} (hWF : sharedWF_f8 Pt ℓ w n q t y) {y' : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g x)} (hy : HEq y y') :
    NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod g) (fig8AnsBack ℓ Pt g x y') := by
  subst ht; cases eq_of_heq hy; exact hWF.2.2.2 g x rfl

private theorem sharedWF_df_natLeavesLt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ}
    (g : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) {t : (Fig8DFG Pt ℓ).Domain} (ht : t = fig8DFToQ ℓ Pt g x)
    {y : (Fig8DFG Pt ℓ).Range t} (hWF : sharedWF_df Pt ℓ w n q t y) {y' : (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g x)} (hy : HEq y y') :
    NatLeavesLt (2 ^ 60) ((fig8SmIfaceDF ℓ Pt).cod g) (fig8DFAnsBack ℓ Pt g x y') := by
  subst ht; cases eq_of_heq hy; exact hWF.2.2.2 g x rfl

private theorem sharedWF_f8_tr_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party}
    {pub : LibsignalMsgPublicPart} {m₀ : Plain ℓ} {rc : Option (BitVec 256)} {c : Fig8C Pt}
    (hWF : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))) (some c)) : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
  have hN := sharedWF_f8_natLeavesLt .tr (partyToBool Q, ((lpubV pub, m₀), rc)) (by dsimp only [fig8ToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV]) hWF (y' := some c) HEq.rfl
  dsimp only [fig8SmIface, fig8AnsBack, Option.map, fig8CtV, lctV, NatLeavesLt] at hN; exact ⟨hN.1.1, hN.2.1⟩

private theorem sharedWF_f8_ch_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party}
    {pub : LibsignalMsgPublicPart} {m₀ m₁ : Plain ℓ} {rc : Option (BitVec 256)} {c : Fig8C Pt}
    (hWF : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))) (some c)) : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
  have hN := sharedWF_f8_natLeavesLt .ch (partyToBool Q, ((lpubV pub, m₀), ((lpubV pub, m₁), rc))) (by dsimp only [fig8ToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV]) hWF (y' := some c) HEq.rfl
  dsimp only [fig8SmIface, fig8AnsBack, Option.map, fig8CtV, lctV, NatLeavesLt] at hN; exact ⟨hN.1.1, hN.2.1⟩

private theorem sharedWF_f8_dl_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {pm : Option (LibsignalMsgPublicPart × Plain ℓ)} (hWF : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (Q, c)))) (some (.accepted t' i' pm))) : t' < 2 ^ 60 := by
  have hN := sharedWF_f8_natLeavesLt .dl (partyToBool Q, fig8CtV c) (by dsimp only [fig8ToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]) hWF (y' := some (.accepted t' i' pm)) HEq.rfl
  dsimp only [fig8SmIface, fig8AnsBack, Option.map, smRrEnc, NatLeavesLt] at hN; exact hN.1

private theorem sharedWF_f8_ij_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {pm : Option (LibsignalMsgPublicPart × Plain ℓ)} (hWF : sharedWF_f8 Pt ℓ w n q (.inl (.inr (Q, c))) (some (.accepted t' i' pm))) : t' < 2 ^ 60 := by
  have hN := sharedWF_f8_natLeavesLt .ij (partyToBool Q, fig8CtV c) (by dsimp only [fig8ToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]) hWF (y' := some (.accepted t' i' pm)) HEq.rfl
  dsimp only [fig8SmIface, fig8AnsBack, Option.map, smRrEnc, NatLeavesLt] at hN; exact hN.1

private theorem sharedWF_df_tr_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party}
    {pub : LibsignalMsgPublicPart} {m₀ : Plain ℓ} {rc : Option (BitVec 256)} {c : Fig8C Pt}
    (hWF : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc)))))) (some c)) : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
  have hN := sharedWF_df_natLeavesLt .tr (partyToBool Q, ((lpubV pub, m₀), rc)) (by dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV]) hWF (y' := some c) HEq.rfl
  dsimp only [fig8SmIfaceDF, fig8DFAnsBack, Option.map, fig8CtV, lctV, NatLeavesLt] at hN; exact ⟨hN.1.1, hN.2.1⟩

private theorem sharedWF_df_ch_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party}
    {pub : LibsignalMsgPublicPart} {m₀ m₁ : Plain ℓ} {rc : Option (BitVec 256)} {c : Fig8C Pt}
    (hWF : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc)))))) (some c)) : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
  have hN := sharedWF_df_natLeavesLt .ch (partyToBool Q, ((lpubV pub, m₀), ((lpubV pub, m₁), rc))) (by dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, lpubOfV_lpubV]) hWF (y' := some c) HEq.rfl
  dsimp only [fig8SmIfaceDF, fig8DFAnsBack, Option.map, fig8CtV, lctV, NatLeavesLt] at hN; exact ⟨hN.1.1, hN.2.1⟩

private theorem sharedWF_df_dl_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {pm : Option (LibsignalMsgPublicPart × Plain ℓ)} (hWF : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr (Q, c))))) (some (.accepted t' i' pm))) : t' < 2 ^ 60 := by
  have hN := sharedWF_df_natLeavesLt .dl (partyToBool Q, fig8CtV c) (by dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]) hWF (y' := some (.accepted t' i' pm)) HEq.rfl
  dsimp only [fig8SmIfaceDF, fig8DFAnsBack, Option.map, smRrEnc, NatLeavesLt] at hN; exact hN.1

private theorem sharedWF_df_ij_lt [Inhabited Pt] [SampleableType Pt] {ℓ w n q : ℕ} {Q : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {pm : Option (LibsignalMsgPublicPart × Plain ℓ)} (hWF : sharedWF_df Pt ℓ w n q (.inl (.inl (.inr (Q, c)))) (some (.accepted t' i' pm))) : t' < 2 ^ 60 := by
  have hN := sharedWF_df_natLeavesLt .ij (partyToBool Q, fig8CtV c) (by dsimp only [fig8DFToQ]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]) hWF (y' := some (.accepted t' i' pm)) HEq.rfl
  dsimp only [fig8SmIfaceDF, fig8DFAnsBack, Option.map, smRrEnc, NatLeavesLt] at hN; exact hN.1

private def Fig8OutOK (ℓ n : ℕ) (qy : (Fig8G Pt ℓ).Domain) : Prop :=
  fig8QueryFit ℓ n qy ∧ fig8EqualPubChall qy ∧ natFieldsFit 60 (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc qy

private def Fig8DFOutOK (ℓ n : ℕ) (qy : (Fig8DFG Pt ℓ).Domain) : Prop :=
  fig8DFQueryFit ℓ n qy ∧ natFieldsFit 60 (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc qy

private theorem encode_opt_bv256_le (rc : Option (BitVec 256)) : (BitCodec.encode rc).length ≤ 257 := by
  rcases rc with _ | _
  · rw [encode_option_none_len]; omega
  · rw [encode_option_some_len, encode_bitvec_len]

private theorem fig8OutOK_tr {ℓ n : ℕ} (Q : Party) {pub : LibsignalMsgPublicPart} (hpub : atomicShortPubB pub = true) (m₀ : Plain ℓ) (rc : Option (BitVec 256)) :
    Fig8OutOK (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hpLen := encode_atomicShortPub_len_le hpub; have hrc := encode_opt_bv256_le rc
  refine ⟨?_, trivial, natFieldsFit_fig8Sm_tr Q (pub, m₀) rc⟩
  simp only [fig8QueryFit, sessSendMaxF8, encode_sum_inl_len, encode_prod_len, encode_party_len, encode_plain_len]; omega

private theorem fig8OutOK_ch {ℓ n : ℕ} (Q : Party) {pub : LibsignalMsgPublicPart} (hpub : atomicShortPubB pub = true) (m₀ m₁ : Plain ℓ) (rc : Option (BitVec 256)) :
    Fig8OutOK (Pt := Pt) ℓ n (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hpLen := encode_atomicShortPub_len_le hpub; have hrc := encode_opt_bv256_le rc
  refine ⟨?_, rfl, natFieldsFit_fig8Sm_ch Q (pub, m₀) (pub, m₁) rc⟩
  simp only [fig8QueryFit, sessSendMaxF8, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len, encode_plain_len]; omega

private theorem fig8OutOK_dl (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ n : ℕ} (Q : Party) {c : Fig8C Pt} (hc : GoodFig8C n c) : Fig8OutOK (Pt := Pt) ℓ n (.inl (.inl (.inr (Q, c)))) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hcLen := encode_goodFig8C_len_le hPtFixed hc
  refine ⟨?_, trivial, ⟨trivial, fig8CtV_natLeavesFit hc⟩⟩
  dsimp only [fig8QueryFit, sessQueryMaxF8]; rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; dsimp only []; rw [encode_party_len]; omega

private theorem fig8OutOK_ij (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ n : ℕ} (Q : Party) {c : Fig8C Pt} (hc : GoodFig8C n c) : Fig8OutOK (Pt := Pt) ℓ n (.inl (.inr (Q, c))) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hcLen := encode_goodFig8C_len_le hPtFixed hc
  refine ⟨?_, trivial, ⟨trivial, fig8CtV_natLeavesFit hc⟩⟩
  dsimp only [fig8QueryFit, sessQueryMaxF8]; rw [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; dsimp only []; rw [encode_party_len]; omega

private theorem fig8OutOK_cr {ℓ n : ℕ} (Q : Party) : Fig8OutOK (Pt := Pt) ℓ n (.inr Q) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨?_, trivial, trivial⟩; simp only [fig8QueryFit, sessQueryMaxF8, encode_sum_inr_len, encode_party_len]; omega

private theorem fig8DFOutOK_tr {ℓ n : ℕ} (Q : Party) {pub : LibsignalMsgPublicPart} (hpub : atomicShortPubB pub = true) (m₀ : Plain ℓ) (rc : Option (BitVec 256)) :
    Fig8DFOutOK (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc)))))) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hpLen := encode_atomicShortPub_len_le hpub; have hrc := encode_opt_bv256_le rc
  refine ⟨?_, natFieldsFit_fig8SmDF_tr Q (pub, m₀) rc⟩
  simp only [fig8DFQueryFit, sessSendMaxF8, encode_sum_inl_len, encode_prod_len, encode_party_len, encode_plain_len]; omega

private theorem fig8DFOutOK_ch {ℓ n : ℕ} (Q : Party) {pub : LibsignalMsgPublicPart} (hpub : atomicShortPubB pub = true) (m₀ m₁ : Plain ℓ) (rc : Option (BitVec 256)) :
    Fig8DFOutOK (Pt := Pt) ℓ n (.inl (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc)))))) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hpLen := encode_atomicShortPub_len_le hpub; have hrc := encode_opt_bv256_le rc
  refine ⟨?_, natFieldsFit_fig8Sm_ch (Pt := Pt) Q (pub, m₀) (pub, m₁) rc⟩
  simp only [fig8DFQueryFit, sessSendMaxF8, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len, encode_plain_len]; omega

private theorem fig8DFOutOK_dl (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ n : ℕ} (Q : Party) {c : Fig8C Pt} (hc : GoodFig8C n c) : Fig8DFOutOK (Pt := Pt) ℓ n (.inl (.inl (.inl (.inr (Q, c))))) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hcLen := encode_goodFig8C_len_le hPtFixed hc
  refine ⟨?_, ⟨trivial, fig8CtV_natLeavesFit hc⟩⟩
  dsimp only [fig8DFQueryFit, sessQueryMaxF8]; rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; dsimp only []; rw [encode_party_len]; omega

private theorem fig8DFOutOK_ij (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ n : ℕ} (Q : Party) {c : Fig8C Pt} (hc : GoodFig8C n c) : Fig8DFOutOK (Pt := Pt) ℓ n (.inl (.inl (.inr (Q, c)))) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hcLen := encode_goodFig8C_len_le hPtFixed hc
  refine ⟨?_, ⟨trivial, fig8CtV_natLeavesFit hc⟩⟩
  dsimp only [fig8DFQueryFit, sessQueryMaxF8]; rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; dsimp only []; rw [encode_party_len]; omega

private theorem fig8DFOutOK_cr {ℓ n : ℕ} (Q : Party) : Fig8DFOutOK (Pt := Pt) ℓ n (.inl (.inr Q)) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨?_, trivial⟩; simp only [fig8DFQueryFit, sessQueryMaxF8, encode_sum_inl_len, encode_sum_inr_len, encode_party_len]; omega

private theorem fig8DFOutOK_df (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ n : ℕ} (Q : Party) {c c' : Fig8C Pt} (hc : GoodFig8C n c) (hc' : GoodFig8C n c') : Fig8DFOutOK (Pt := Pt) ℓ n (.inr (Q, c, c')) := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hcLen := encode_goodFig8C_len_le hPtFixed hc; have hc'Len := encode_goodFig8C_len_le hPtFixed hc'
  refine ⟨?_, ⟨trivial, fig8CtV_natLeavesFit hc, fig8CtV_natLeavesFit hc'⟩⟩
  dsimp only [fig8DFQueryFit, sessQueryMaxF8]; rw [encode_sum_inr_len, encode_prod_len]; dsimp only []; rw [encode_party_len, encode_prod_len]; dsimp only []; omega

end SharedWFAndOutOK

/-! ### Hook instances & clamped `simFig8ClampSanHalted` / `simDeliverForgeClampSanTrackHalted` -/

open Classical in
private theorem clampAnsWF_recv_query_ok {κ Ex : Type} {ℓ : ℕ} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) {P_out : G.Domain → Prop}
    (t : G.Domain) (ht : P_out t) (ex : Ex)
    (f : G.Range t → Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (hfDef : f default = none)
    (hWF : ∀ res t' i' pm, WF_G t res → f res = some (.accepted t' i' pm) → t' < 2 ^ 60) :
    AllQueriesAndPost P_out (fun p => ∀ t' i' pm, p.1 = some (.accepted t' i' pm) → t' < 2 ^ 60)
      (clampAnsWF WF_G ((query (spec := unifSpec + G) (.inr t)) >>= fun res => pure (f res, ex))) := by
  rw [clampAnsWF_bind]
  refine allQueriesAndPost_bind (allQueriesAndPost_clampAnsWF_query_inr WF_G t ht) fun res hRes => ?_
  rw [clampAnsWF_pure]
  refine allQueriesAndPost_pure fun t' i' pm hrEq => ?_
  rcases hRes with hW | hD
  · exact hWF res t' i' pm hW hrEq
  · rw [hD, hfDef] at hrEq; cases hrEq

open Classical in
private theorem fig8IdSemHook_clamped_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) {ℓ w n q : ℕ}
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_f8 t y → sharedWF_f8 Pt ℓ w n q t y) :
    ClampedRecvCorrHookOK (n := n) WF_f8 (Fig8OutOK ℓ n) (fig8IdSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ) none) where
  onDl Q c _ hc := clampAnsWF_recv_query_ok WF_f8 _ (fig8OutOK_dl hPtFixed Q hc) () id rfl fun _ _ _ _ h hr => by dsimp only [id_eq] at hr; exact sharedWF_f8_dl_lt (hr ▸ hSub _ _ h)
  onIj Q c _ hc := clampAnsWF_recv_query_ok WF_f8 _ (fig8OutOK_ij hPtFixed Q hc) () id rfl fun _ _ _ _ h hr => by dsimp only [id_eq] at hr; exact sharedWF_f8_ij_lt (hr ▸ hSub _ _ h)
  onCr Q _ := by
    dsimp only [fig8IdSemHook, corrQuery]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_query_inr WF_f8 _ (fig8OutOK_cr (Pt := Pt) Q)).1 fun _ => allQueriesAndPost_pure trivial
  onProbe _ _ _ _ := allQueriesAndPost_pure trivial

open Classical in
private theorem deliverForgeSemHook_clamped_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) {ℓ w n q : ℕ}
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y) :
    ClampedRecvCorrHookOK (n := n) WF_df (Fig8DFOutOK ℓ n) (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) where
  onDl Q c ex hc := clampAnsWF_recv_query_ok WF_df _ (fig8DFOutOK_dl hPtFixed Q hc) ex id rfl fun _ _ _ _ h hr => by dsimp only [id_eq] at hr; exact sharedWF_df_dl_lt (hr ▸ hSub _ _ h)
  onIj Q c ex hc := clampAnsWF_recv_query_ok WF_df _ (fig8DFOutOK_ij hPtFixed Q hc) ex id rfl fun _ _ _ _ h hr => by dsimp only [id_eq] at hr; exact sharedWF_df_ij_lt (hr ▸ hSub _ _ h)
  onCr Q ex := by
    dsimp only [deliverForgeSemHook, corrQueryDF]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_query_inr WF_df _ (fig8DFOutOK_cr (Pt := Pt) Q)).1 fun _ => allQueriesAndPost_pure trivial
  onProbe Q c' ex hc' := by
    dsimp only [deliverForgeSemHook]
    rcases hfind : ex.find? (fun c => sameWireFig8 c c') with _ | c
    · rw [clampAnsWF_pure]; exact allQueriesAndPost_pure trivial
    · have hSame := List.find?_some hfind; unfold sameWireFig8 at hSame
      obtain ⟨hEq1, hEq21, hEq221⟩ := of_decide_eq_true hSame
      have hc : GoodFig8C n c := ⟨hEq1 ▸ hc'.1, hEq21 ▸ hc'.2.1, hEq221 ▸ hc'.2.2⟩
      dsimp only [deliverForgeQuery]; rw [clampAnsWF_bind]
      exact allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_query_inr WF_df _ (fig8DFOutOK_df hPtFixed Q hc hc')).1 fun _ => allQueriesAndPost_pure trivial

open Classical in
private theorem clampAnsWF_semSendHookHalted_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q qep_eff : ℕ} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_f8 t y → sharedWF_f8 Pt ℓ w n q t y)
    (st : LibsignalToModularSchemeSimState Bytes Pt ℓ × KemFailTrackState (paramsV1 C K idA idB).C.F)
    (hInv : SimBaseInv qep_eff st.1.base) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    AllQueriesAndPost (Fig8OutOK (Pt := Pt) ℓ n) (fun p => SimBaseInv qep_eff p.2.1.base)
      (clampAnsWF WF_f8 (semSendHookHalted (paramsV1 C K idA idB) K Dh encPt encT lam qep_eff st Q m₀ chal r)) := by
  let Post (x : Fig8Comp Pt ℓ (Option Bytes × (LibsignalToModularSchemeSimState Bytes Pt ℓ × KemFailTrackState (paramsV1 C K idA idB).C.F))) : Prop :=
    AllQueriesAndPost (Fig8OutOK (Pt := Pt) ℓ n) (fun p => SimBaseInv qep_eff p.2.1.base) (clampAnsWF WF_f8 x)
  have hLen := atomicLengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ
  rcases st with ⟨sC, tr⟩; change Post _; rw [semSendHookHalted_eq]; dsimp only []
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = p512; generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  refine on_ite Post (allQueriesAndPost_pure hInv) ?_
  rcases hep : sC.base.mir.epMgmt 3 qep_eff Q r.isSome with _ | s₁
  · exact allQueriesAndPost_pure hInv
  · dsimp only []; refine on_ite Post (allQueriesAndPost_pure hInv) ?_
    dsimp only [Post]; rw [clampAnsWF_bind]
    refine allQueriesAndPost_bind_of_queries (by rcases r with _ | _ <;> [exact (allQueriesAndPost_clampAnsWF_liftProb WF_f8 p512).1; exact trivial]) fun rq => ?_
    refine on_ite Post (allQueriesAndPost_pure hInv) ?_
    dsimp only [Post]; rw [clampAnsWF_bind]
    refine allQueriesAndPost_bind_of_queries (by rcases r with _ | _ <;> [exact trivial; (rw [clampAnsWF_map]; exact allGameQueries_map _ (allQueriesAndPost_clampAnsWF_liftProb WF_f8 p256).1)]) fun rc => ?_
    rcases hmk : mkPub (P := paramsV1 C K idA idB) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
    · exact allQueriesAndPost_pure hInv
    · have hPubShort := atomicShortPubB_mkPub hLen sC.base Q rq _ hmk
      have hEp1 := simBaseInv_epMgmt hInv hep
      rcases chal with _ | m₁
      · dsimp only [transmitQuery]; rw [clampAnsWF_bind]
        refine allQueriesAndPost_bind (allQueriesAndPost_clampAnsWF_query_inr WF_f8 _ (fig8OutOK_tr (Pt := Pt) Q hPubShort m₀ rc)) fun res hRes => ?_
        rcases res with _ | c; · exact allQueriesAndPost_pure hInv
        · rcases hRes with hWF | hDef; · obtain ⟨hc1, hc2⟩ := sharedWF_f8_tr_lt (hSub _ _ hWF); exact allQueriesAndPost_pure (simBaseInv_postSend hInv hEp1 hc1 hc2)
          · cases hDef
      · dsimp only [challQuery]; rw [clampAnsWF_bind]
        refine allQueriesAndPost_bind (allQueriesAndPost_clampAnsWF_query_inr WF_f8 _ (fig8OutOK_ch (Pt := Pt) Q hPubShort m₀ m₁ rc)) fun res hRes => ?_
        rcases res with _ | c; · exact allQueriesAndPost_pure hInv
        · rcases hRes with hWF | hDef; · obtain ⟨hc1, hc2⟩ := sharedWF_f8_ch_lt (hSub _ _ hWF); exact allQueriesAndPost_pure (simBaseInv_postSend hInv hEp1 hc1 hc2)
          · cases hDef

open Classical in
private theorem clampAnsWF_semSendTrackHalted_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q qep_eff : ℕ} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState (paramsV1 C K idA idB).C.F) (hInv : SimBaseInv qep_eff sC.base)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    AllQueriesAndPost (Fig8DFOutOK (Pt := Pt) ℓ n) (fun p => SimBaseInv qep_eff p.2.1.1.base)
      (clampAnsWF WF_df (semSendTrackHalted (paramsV1 C K idA idB) K Dh encPt encT lam qep_eff sC ex tr Q m₀ chal r)) := by
  let Post (x : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
      (Option Bytes × ((LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) × KemFailTrackState (paramsV1 C K idA idB).C.F))) : Prop :=
    AllQueriesAndPost (Fig8DFOutOK (Pt := Pt) ℓ n) (fun p => SimBaseInv qep_eff p.2.1.1.base) (clampAnsWF WF_df x)
  have hLen := atomicLengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ
  change Post _; unfold semSendTrackHalted
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = p512; generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  refine on_ite Post (allQueriesAndPost_pure hInv) ?_
  rcases hep : sC.base.mir.epMgmt 3 qep_eff Q r.isSome with _ | s₁
  · exact allQueriesAndPost_pure hInv
  · dsimp only []; refine on_ite Post (allQueriesAndPost_pure hInv) ?_
    dsimp only [Post]; rw [clampAnsWF_bind]
    refine allQueriesAndPost_bind_of_queries (by rcases r with _ | _ <;> [exact (allQueriesAndPost_clampAnsWF_liftProb WF_df p512).1; exact trivial]) fun rq => ?_
    refine on_ite Post (allQueriesAndPost_pure hInv) ?_
    dsimp only [Post]; rw [clampAnsWF_bind]
    refine allQueriesAndPost_bind_of_queries (by rcases r with _ | _ <;> [exact trivial; (rw [clampAnsWF_map]; exact allGameQueries_map _ (allQueriesAndPost_clampAnsWF_liftProb WF_df p256).1)]) fun rc => ?_
    rcases hmk : mkPub (P := paramsV1 C K idA idB) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
    · exact allQueriesAndPost_pure hInv
    · have hPubShort := atomicShortPubB_mkPub hLen sC.base Q rq _ hmk
      have hEp1 := simBaseInv_epMgmt hInv hep
      rcases chal with _ | m₁
      · dsimp only [transmitQueryDF]; rw [clampAnsWF_bind]
        refine allQueriesAndPost_bind (allQueriesAndPost_clampAnsWF_query_inr WF_df _ (fig8DFOutOK_tr (Pt := Pt) Q hPubShort m₀ rc)) fun res hRes => ?_
        rcases res with _ | c; · exact allQueriesAndPost_pure hInv
        · rcases hRes with hWF | hDef; · obtain ⟨hc1, hc2⟩ := sharedWF_df_tr_lt (hSub _ _ hWF); dsimp only [scPostSendPure]; exact allQueriesAndPost_pure (simBaseInv_postSend hInv hEp1 hc1 hc2)
          · cases hDef
      · dsimp only [challQueryDF]; rw [clampAnsWF_bind]
        refine allQueriesAndPost_bind (allQueriesAndPost_clampAnsWF_query_inr WF_df _ (fig8DFOutOK_ch (Pt := Pt) Q hPubShort m₀ m₁ rc)) fun res hRes => ?_
        rcases res with _ | c; · exact allQueriesAndPost_pure hInv
        · rcases hRes with hWF | hDef; · obtain ⟨hc1, hc2⟩ := sharedWF_df_ch_lt (hSub _ _ hWF); dsimp only [scPostSendPure]; exact allQueriesAndPost_pure (simBaseInv_postSend hInv hEp1 hc1 hc2)
          · cases hDef

open Classical in
private theorem simFig8ClampSanHalted_outOK {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ w n q qep_eff : ℕ} (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep_eff ≤ q + 4)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_f8 t y → sharedWF_f8 Pt ℓ w n q t y) (X : SessAdv ℓ) (hXFit : AllGameQueriesFit n X) :
    AllGameQueries (Fig8OutOK ℓ n)
      (clampAnsWF WF_f8 (simFig8ClampSanHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam qep_eff
        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) X)) := by
  have h260 : (2 : ℕ) ^ 32 + (2 : ℕ) ^ 32 < 2 ^ 60 := by norm_num
  have hqepLt : qep_eff + 2 < 2 ^ 60 := by omega
  have hBLt : 2 ^ 32 + q + 2 < 2 ^ 60 := by omega
  have hHk := fig8IdSemHook_clamped_ok hPtFixed WF_f8 hSub
  rw [allGameQueriesFit_eq] at hXFit; unfold simFig8ClampSanHalted; rw [clampAnsWF_bind]
  refine allGameQueries_bind (allQueriesAndPost_clampAnsWF_liftProb WF_f8 _).1 fun _ => ?_
  rw [StateT.run'_eq, clampAnsWF_map]
  refine allGameQueries_map Prod.fst (allQueriesAndPost_clampAnsWF_simulateQ_state WF_f8
    (simFig8OracleSanHalted (paramsV1 C K idA idB) K Dh encPt encT decT lam qep_eff (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q))
    (Inv := fun st => SimBaseInv qep_eff st.1.base)
    (fun u ⟨sC, tr⟩ hs => by
      unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl]
      change AllQueriesAndPost (Fig8OutOK ℓ n) (fun p => SimBaseInv qep_eff p.2.1.base)
        (clampAnsWF WF_f8 ((fun (a, sC') => (a, (sC', tr))) <$> (StateT.lift (query (spec := unifSpec + Fig8G Pt ℓ) (.inl u))).run sC))
      rw [StateT.run_lift, clampAnsWF_map, clampAnsWF_bind]
      exact allQueriesAndPost_map_of (R := fun p => SimBaseInv qep_eff p.2.base) _
        (allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_coin WF_f8 u).1 fun _ => allQueriesAndPost_pure hs) (by rintro ⟨_, _⟩ h; exact h))
    (fun t ⟨sC, tr⟩ hs ht => ?_) hXFit _ (simBaseInv_initSim qep_eff _ _)).1
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, wBytes⟩) | ⟨Q, wBytes⟩) | Q)
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]; dsimp only [StateT.run, StateT.mk]
    exact clampAnsWF_semSendHookHalted_ok hℓ C K idA idB Dh encPt encT lam WF_f8 hSub (sC, tr) hs Q m₀ none r
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]; dsimp only [StateT.run, StateT.mk]
    exact clampAnsWF_semSendHookHalted_ok hℓ C K idA idB Dh encPt encT lam WF_f8 hSub (sC, tr) hs Q m₀ (some m₁) r
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]; rw [bind_map_left, bind_assoc, clampAnsWF_bind]
    refine allQueriesAndPost_bind (clampAnsWF_semRecvHookS_ok WF_f8 _ (paramsV1 C K idA idB) Dh encPt encT decT lam _ _
      qep_eff (2 ^ 32 + q + 2) hqepLt hBLt hHk sC () hs Q wBytes true (sessRecvQuery_wire_fit (Or.inl ht))) fun ⟨_, _, _⟩ hs₁ => ?_
    dsimp only [fig8IdSemHook, Prod.map]; simp only [pure_bind, clampAnsWF_pure]; exact allQueriesAndPost_pure hs₁
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]; rw [Functor.map_map, clampAnsWF_map]
    exact allQueriesAndPost_map_of _ (clampAnsWF_semRecvHookS_ok WF_f8 _ (paramsV1 C K idA idB) Dh encPt encT decT lam _ _
      qep_eff (2 ^ 32 + q + 2) hqepLt hBLt hHk sC () hs Q wBytes false (sessRecvQuery_wire_fit (Or.inr ht))) (by rintro ⟨_, _, _⟩ h; exact h)
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]; rw [Functor.map_map, clampAnsWF_map]
    exact allQueriesAndPost_map_of _ (clampAnsWF_semCorrHookTGB_ok WF_f8 _ (paramsV1 C K idA idB) Dh encT qep_eff _ hHk sC () hs Q) (by rintro ⟨_, _, _⟩ h; exact h)

open Classical in
private theorem simDeliverForgeClampSanQTrackHalted_outOK {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ w n q qep_eff : ℕ} (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep_eff ≤ q + 4)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (hSub : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y) (X : SessAdv ℓ) (hXFit : AllGameQueriesFit n X) :
    AllGameQueries (Fig8DFOutOK ℓ n)
      (clampAnsWF WF_df (simDeliverForgeClampSanQTrackHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam qep_eff q X)) := by
  have h260 : (2 : ℕ) ^ 32 < 2 ^ 60 := by norm_num
  have hqepLt : qep_eff + 2 < 2 ^ 60 := by omega
  have hHk := deliverForgeSemHook_clamped_ok hPtFixed WF_df hSub
  rw [allGameQueriesFit_eq] at hXFit; unfold simDeliverForgeClampSanQTrackHalted simDeliverForgeClampSanTrackHalted; rw [clampAnsWF_bind]
  refine allGameQueries_bind (allQueriesAndPost_clampAnsWF_liftProb WF_df _).1 fun _ => ?_
  dsimp only []; rw [StateT.run'_eq, clampAnsWF_map]
  refine allGameQueries_map Prod.fst (allQueriesAndPost_clampAnsWF_simulateQ_state WF_df
    (simDeliverForgeOracleSanTrackHalted (paramsV1 C K idA idB) K Dh encPt encT decT lam qep_eff (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q))
    (Inv := fun st => SimBaseInv qep_eff st.1.1.base)
    (fun u _ hs => by
      dsimp only [simDeliverForgeOracleSanTrackHalted]; simp only [StateT.run_lift, clampAnsWF_bind]
      exact allQueriesAndPost_bind_of_queries (allQueriesAndPost_clampAnsWF_coin WF_df u).1 fun _ => allQueriesAndPost_pure hs)
    (fun t ⟨⟨sC, ex⟩, tr⟩ hs ht => ?_) hXFit _ (simBaseInv_initSim qep_eff _ _)).1
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, wBytes⟩) | ⟨Q, wBytes⟩) | Q)
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]
    exact clampAnsWF_semSendTrackHalted_ok hℓ C K idA idB Dh encPt encT lam WF_df hSub sC ex tr hs Q m₀ none r
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]
    exact clampAnsWF_semSendTrackHalted_ok hℓ C K idA idB Dh encPt encT lam WF_df hSub sC ex tr hs Q m₀ (some m₁) r
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind (clampAnsWF_semRecvHookS_ok WF_df _ (paramsV1 C K idA idB) Dh encPt encT decT lam _ _
      qep_eff (2 ^ 32) hqepLt h260 hHk sC ex hs Q wBytes true (sessRecvQuery_wire_fit (Or.inl ht))) fun _ hs' => allQueriesAndPost_pure hs'
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind (clampAnsWF_semRecvHookS_ok WF_df _ (paramsV1 C K idA idB) Dh encPt encT decT lam _ _
      qep_eff (2 ^ 32) hqepLt h260 hHk sC ex hs Q wBytes false (sessRecvQuery_wire_fit (Or.inr ht))) fun _ hs' => allQueriesAndPost_pure hs'
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]; rw [clampAnsWF_bind]
    exact allQueriesAndPost_bind (clampAnsWF_semCorrHookTGB_ok WF_df _ (paramsV1 C K idA idB) Dh encT qep_eff _ hHk sC ex hs Q)
      fun _ hs' => allQueriesAndPost_pure hs'

/-- **`SessPresSimClamped` on `v1SessionRedsHaltedClamped`:** proves `.nat`-leaf (`< 2 ^ w` and
`< 2 ^ 60`) and per-tag `queryFitClasses` preservation for `clampAnsWF WF_f8 (M'.simFig8 X)` and
`clampAnsWF WF_df (M'.simDeliverForge X)`. -/
theorem sessPresSimClamped_clamped {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    SessPresSimClamped ℓ w n q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)) := by
  have hw60 : 60 ≤ w := le_trans (by decide : 60 ≤ 64) hWin.1
  refine ⟨fun WF_f8 hSub X hX => ?_, fun WF_df hSub X hX => ?_⟩
  · have hOut : AllGameQueries (Fig8OutOK ℓ n) (clampAnsWF WF_f8
        ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).simFig8 X)) := by
      dsimp only [dslMaps]; rw [v1SessionRedsHaltedClamped_eq]
      by_cases hqep : qep ≤ q + 4
      · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; dsimp only []
        rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q X hX.1.1.1]
        exact simFig8ClampSanHalted_outOK hPtFixed hℓ hq32 hqep C K idA idB Dh encPt encT decT lam WF_f8 hSub X hX.1.1.2
      · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
            clampSessionCostedReductions_simFig8, v1SessionRedsHaltedRaw_eq]; dsimp only []
        rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam (q + 4) q X hX.1.1.1]
        exact simFig8ClampSanHalted_outOK hPtFixed hℓ hq32 (Nat.le_refl _) C K idA idB Dh encPt encT decT lam WF_f8 hSub X hX.1.1.2
    have hNat60 : (natFitClasses Pt ℓ 60).f8 _ := allGameQueries_mono (fun _ h => h.2.2) hOut
    exact ⟨allGameQueries_mono (natFieldsFit_mono hw60 _ _) hNat60, allGameQueries_mono (fun _ h => h.1) hOut,
      allGameQueries_mono (fun _ h => h.2.1) hOut, hNat60⟩
  · have hOut : AllGameQueries (Fig8DFOutOK ℓ n) (clampAnsWF WF_df
        ((dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).simDeliverForge X)) := by
      dsimp only [dslMaps]; rw [v1SessionRedsHaltedClamped_eq]
      by_cases hqep : qep ≤ q + 4
      · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, v1SessionRedsHaltedRaw_eq]; dsimp only []
        rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam qep q hℓ X hX.1.1.1]
        exact simDeliverForgeClampSanQTrackHalted_outOK hPtFixed hℓ hq32 hqep C K idA idB Dh encPt encT decT lam WF_df hSub X hX.1.1.2
      · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hqep),
            clampSessionCostedReductions_simDeliverForge, v1SessionRedsHaltedRaw_eq]; dsimp only []
        rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam (q + 4) q hℓ X hX.1.1.1]
        exact simDeliverForgeClampSanQTrackHalted_outOK hPtFixed hℓ hq32 (Nat.le_refl _) C K idA idB Dh encPt encT decT lam WF_df hSub X hX.1.1.2
    have hNat60 : (natFitClasses Pt ℓ 60).df _ := allGameQueries_mono (fun _ h => h.2) hOut
    exact ⟨allGameQueries_mono (natFieldsFit_mono hw60 _ _) hNat60, allGameQueries_mono (fun _ h => h.1) hOut, hNat60⟩

/-- Combined bundle packaging `SessPresNatFitStrict8`, `SessPresQueryFit14`, and
`SessPresSimClamped` at `lam = 0` for direct consumption by
`LinkSlices.sessionLinkHolesAbs_of_slices`. -/
theorem sessPresNatAndQueryFit_clamped {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessPresNatFitStrict8 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q)) ∧
    SessPresQueryFit14 ℓ w n qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q)) ∧
    SessPresSimClamped ℓ w n q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
        qep q)) :=
  ⟨sessPresNatFitStrict8_clamped ℓ w n hWin C K idA idB Dh encPt encT decT 0 qep q hq32 hW,
   sessPresQueryFit14_clamped hPtFixed ℓ w n C K idA idB Dh encPt encT decT 0 qep q hq32,
   sessPresSimClamped_clamped hPtFixed ℓ w n hWin C K idA idB Dh encPt encT decT 0 qep q hℓ hq32⟩

end SimClamped

end Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
