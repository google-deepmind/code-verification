/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec  -- proof-setup: allow-public-import dfQueryFit and DslRedWFit appear in exported theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEvalHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt

/-!
# Semantic `DslRedWFit` Answer-Fit for `B_cka`, `B_prng`, `B_cka_u`, `B_prng_u` (`OuterDFReachWFSem`)

**Not trusted.** Proves semantic `DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q`
for all CKA and PRF-PRNG `DeliverForge` reductions (`B_cka`, `B_prng`, `B_cka_u`, `B_prng_u`) of
`v1SessionRedsHaltedClamped`:

* **§1 `ImplWFit` support & `dslRedWFit_of_supportInv`**: reduces `DslRedWFit (fun _ _ => True)` to a
  pure `OracleComp` support invariant along `R.init` and `R.impl (.inr t)`.
* **§2 `lPubOf`, `aeadAtomicEnc`, `fsAtomicB`, and `dfQueryFit` bounds**: proves the disjoint-slice
  protobuf sum bound `lPubOf_pub_len_le`, `dfQueryFit` ciphertext slice bounds, and atomic send/receive
  encoded-length + `RSReachB` bounds on `fsAtomicB`.
* **§3 Unified `LocalFsHooksOk` engine invariant**: proves `sharedWF_df` output-fit and virtual-party
  reachability (`LocalVPInv`) across `implEDFPaper`, `implEDFShiftedPaperGen`, and
  `implEDFPaperBucketRaw` / `withWinEpDF` / `withWinEpDFMode`.
* **§4 Closed `v1SessionRedsHaltedClamped` theorems**: proves
  `v1SessionRedsHaltedClamped_B_cka_dslRedWFit`, `v1SessionRedsHaltedClamped_B_prng_dslRedWFit`,
  `v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit`, and `v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction handlerImpl)
open CryptoGames (Party AEADScheme CKAScheme PRFPRNG FSAEADScheme)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASort CKAOp ckaOps ckaIface ckaSMCodecDF ckaSMQDF ckaSMRDF)
open CryptoGames.PRFPRNG (prngOps prngIface prngSMCodecDF prngSig)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState fromAEADPRG skipKeys)
open CryptoGames.SM (Config Pos Record RecvResult specDF smRrEnc
  and_eval ite_eval letE_eval not_eval orE_eval pair_eval some_eval)
open CryptoGames.SM.Engine (ConfigECAgrees Policy VP Ctx EState HM Hooks HooksCAgrees HooksVRInv
  SMEngineInv SMStateBoundedEngine SMVRInv RSReach TComp
  vSend vSendStep1 vSend_eq_bind vRecv vRecvStep1 vRecv_eq_bind
  commitE abortE liftH run_liftH_bind epMgmt_st_eq
  transmitE challE deliverE injectE coinsE
  implEDFPaper_inv implEDFPaper_vrInv rdecDF_implECDFPaper_eval
  implEDFShiftedPaper_inv implEDFShiftedPaper_vrInv rdecDF_implECDFShiftedPaper_eval
  bucketHandleDFByCorrC bucketHandleDFPaperC rdecDF_bucketHandleDFPaperC_eval
  implEDFPaperBucketRaw_inv implEDFPaperBucketRaw_vrInv
  transmitEBucket_win_eq deliverE_win_eq_of_deliverWin_false corrEPaperBucket_win_eq
  cGsTy cGsEnc vpTblTy vpTblEnc esTy esEnc esH modeCfgEC modeCfgEC_agrees
  deliverForgeEC_eval injectEC_eval
  eval_bind eval_bind_ret eval_caseOpt eval_ret optNatLit)
open CryptoGames.SM.Construction (Header Mode PartyState CKAState PRNGState cacheC
  mkParties abortedParties realParty sampleT healEpoch
  ckaHsTy ckaHsEnc ckaVpEnc ckaEsTy ckaBucketEsTy
  prngHsEnc prngVpEnc prngVpTy prngEsTy
  prngBucketHsTy prngBucketHsEnc prngBucketEsTy
  hooksCKA hooksCKAC hooksCKAC_agrees_vr hooksCKA_startRecv_rs hooksCKA_commit_vR
  ckaStartSendC_eval ckaCommitC_eval ckaRevealC_eval ckaFsSendC ckaFsRecvC
  ckaStartRecvBucketParPaperAnsE hooksCKABucketParPaperC
  hooksCKAShiftedC hooksCKAShiftedC_agrees_vr hooksCKAShifted_startRecv_rs
  initCKAEStateC_eval initCKARaw initCKARaw_inv initCKARaw_vrInv
  initCKAShiftedEStateC_eval initCKAShiftedRaw
  hooksPRNG hooksPRNGC hooksPRNGC_agrees_vr hooksPRNG_startRecv_rs hooksPRNG_commit_vR
  initPRNGEStateC_eval initPRNGRaw initPRNGRaw_inv initPRNGRaw_vrInv
  bucketParPaperAuthCfgEC bucketParPaperAuthCfgEC_agrees
  validGuessBucketParPaperE validGuessBucketParPaperE_eval
  hooksPRNGBucketSplitPaperC
  redCKAAuthDFPaperProg redCKAAuthDFShiftedPaperGenProg
  redCKAAuthDFShiftedPaperProg redCKAAuthDFShiftedDir2PaperProg
  redCKAAuthDFPaperBucketProg redCKAAuthDFPaperBucketProgGen
  redPRNGAuthDFPaperProg redPRNGAuthDFShiftedPaperGenProg
  redPRNGAuthDFShiftedPaperProg redPRNGAuthDFShiftedDir2PaperProg
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen
  eval_caseSum_inl eval_caseSum_inr)
open CryptoGames.SM.Construction.DeliverForge (CKAStateShifted PRNGBucketState
  afterCorrShifted trivB1
  corrEPaper deliverForgeE implEDFPaper
  injectEB1 deliverForgeEB1 corrEShiftedPaper implEDFShiftedPaperGen
  transmitEBucket challEBucket corrEPaperBucket implEDFPaperBucketRaw implEDFPaperBucket
  withWinEpDF withWinEpDFMode implEDFPaperBucketMode
  hooksCKAShifted setγPreShifted liftCShifted cacheCShifted
  hooksCKABucket bucketAuthCfg
  inStage2Bucket inStage2BucketGen isActiveBucketEpoch
  hooksPRNGBucketHybrid hooksPRNGBucketHybridGen
  hooksPRNGBucketMainGen hooksPRNGBucketForgedHdrGen
  isHonestHdrPRNGBucket resolveCorrRoot liftPBucket)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lAead lPubOf lChainPRG)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey ProtoSignalMessage SignalMessage
  macLength signalWireCodec maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (WireType protoSignalCodec
  decodeVarintAux decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
  mergeBytes mergeUint32 mergeField decodeLoop)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.E2E.RAM (CkaG PrngG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFSem

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.LinkSlices (sharedWF_df sharedWF_df_dflt sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit optRsSkipCount
  encode_nat_length_le
  sharedWF_df_default sharedWF_df_tr_of_len sharedWF_df_ch_of_fs_len
  sharedWF_df_dl_some sharedWF_df_ij_some sharedWF_df_df_some sharedWF_df_cr_some
  dslRedWFit_const_default dslRedWFit_dummyFig8SmDFRed
  dslRedWFit_compileCkaDFAtomic dslRedWFit_compilePrngDFAtomic dslRedWFit_clampDFRed
  mem_support_of_mem_support_simulateQ_run)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb aeadAtomic aeadAtomicEnc
  fsAtomic fsAtomicB fsAtomicB_receive_eq_fsAtomic RSReachB skipKeys_length)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngStage2AtomicProg
  dummyPrngDFShallowProg redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductions
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
  (hooksPRNGBucketSplitGen hooksPRNGBucketSplitPaperC_agrees_vr hooksPRNGBucketSplit_vrInv
   implEDFPaperBucketRaw_split_bounded initPRNGBucketHybridEStateC_eval initPRNGBucketRaw
   initPRNGBucketRaw_inv initPRNGBucketRaw_vrInv isHonestHdrPRNGBucketE_eval
   prngBucketHBoundedStep prngBucketHBoundedStep_mono)

/-! ## 1. `ImplWFit` Support Preservation & Pure-Support `DslRedWFit` Constructor -/

section SupportWFit

/-- Simulating any `oa : OracleComp (unifSpec + W) α` against an `ImplWFit` challenger preserves
`Inv` and produces outputs inside `support oa`. -/
theorem support_simulateQ_implWFit {ιW σ α : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) (oa : OracleComp (unifSpec + W) α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), p.1 ∈ support oa ∧ Inv p.2 := by
  intro s hs p hp
  refine ⟨mem_support_of_mem_support_simulateQ_run impl oa s hp, ?_⟩
  induction oa using OracleComp.inductionOn generalizing s p with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact hs
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hp
    obtain ⟨z, hz, hpk⟩ := hp
    rcases q with u | t
    · exact ih z.1 z.2 (hFit.coin_inv u s hs z hz) p hpk
    · exact ih z.1 z.2 (hFit.chal_fit t s hs z hz).2 p hpk

/-- Pure-support constructor for `DslRedWFit` when `WF_W = fun _ _ => True`: eliminates the
challenger `(σ, impl, Inv)` completely! -/
theorem dslRedWFit_of_supportInv {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : ∀ p ∈ support (R.init.eval (.cons () .nil)), InvR qF p.2)
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      ∀ p ∈ support ((R.impl (.inr t)).run sR), WF_G t p.1 ∧ InvR k p.2) :
    DslRedWFit (fun _ _ => True) WF_G Q_in qF R := by
  refine DslRedWFit.of_stateInv hdflt InvR ?_ ?_
  · intro _ _ _ hFit s₀ hs₀ q hq
    obtain ⟨hq1, hs'⟩ := support_simulateQ_implWFit hFit (R.init.eval (.cons () .nil)) s₀ hs₀ q hq
    exact ⟨hInit q.1 hq1, hs'⟩
  · intro _ _ _ hFit k hk t ht sR s hsR hs q hq
    obtain ⟨hq1, hs'⟩ := support_simulateQ_implWFit hFit ((R.impl (.inr t)).run sR) s hs q hq
    obtain ⟨hWF, hInv'⟩ := hStep k hk t ht sR hsR q.1 hq1
    exact ⟨hWF, hInv', hs'⟩

end SupportWFit

/-! ## 2. Disjoint-Slice Protobuf Bound, `aeadAtomicEnc`, `fsAtomicB`, and `dfQueryFit` -/

section AtomicProtoBounds

private theorem prostDecodeVarintAux_len_le (i : ℕ) (acc : BitVec 64) (bs : List (BitVec 8))
    {v : BitVec 64} {rest : List (BitVec 8)} (h : decodeVarintAux i acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing i acc with
  | nil => simp [decodeVarintAux] at h
  | cons b tail ih =>
    simp only [decodeVarintAux] at h
    split at h
    · split at h
      · cases h
      · injection h with hp; injection hp with _ hr; subst hr; exact Nat.le_succ _
    · split at h
      · cases h
      · exact Nat.le_trans (ih _ _ h) (Nat.le_succ _)

private theorem prostDecodeVarint_len_le (bs : List (BitVec 8)) {v : BitVec 64} {rest : List (BitVec 8)}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  prostDecodeVarintAux_len_le 0 0 bs h

private theorem prostDecodeKey_len_le (bs : List (BitVec 8)) {kw : ℕ × WireType} {rest : List (BitVec 8)}
    (h : decodeKey bs = some (kw, rest)) : rest.length ≤ bs.length := by
  unfold decodeKey at h
  cases hd : decodeVarint bs with
  | none => rw [hd] at h; cases h
  | some kr =>
    rcases kr with ⟨key, r0⟩
    have hr0 := prostDecodeVarint_len_le bs hd
    rw [hd] at h; dsimp only at h
    split at h
    · cases h
    · cases hw : WireType.ofNat? (key.toNat % 8) with
      | none => rw [hw] at h; cases h
      | some wt =>
        rw [hw] at h; dsimp only at h
        split at h
        · cases h
        · injection h with hp; injection hp with _ hr; subst hr; exact hr0

private theorem prostSkipBytes_len_le (n : ℕ) (bs : List (BitVec 8)) {rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split at h
  · cases h
  · injection h with hr; subst hr; simp

private theorem prostSkipScalar_len_le (wt : WireType) (bs : List (BitVec 8))
    {rest : List (BitVec 8)} (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  unfold skipScalar at h
  cases wt with
  | varint =>
    rcases Option.mem_map.mp h with ⟨⟨_, _⟩, hd, rfl⟩
    exact prostDecodeVarint_len_le bs hd
  | thirtyTwoBit => exact prostSkipBytes_len_le 4 bs h
  | sixtyFourBit => exact prostSkipBytes_len_le 8 bs h
  | lengthDelimited =>
    cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      rw [hd] at h; dsimp only at h
      exact Nat.le_trans (prostSkipBytes_len_le len.toNat r0 h) (prostDecodeVarint_len_le bs hd)
  | startGroup => cases h
  | endGroup => cases h

private theorem prostSkipField_group_len_le : ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length)
  | 0 => ⟨(fun _ _ _ _ _ h => by simp [skipField] at h), (fun _ _ _ _ h => by simp [skipGroup] at h)⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := prostSkipField_group_len_le fuel
    refine ⟨?_, ?_⟩
    · intro depth tag wt bs rest h
      unfold skipField at h
      split at h
      · cases h
      · cases wt with
        | endGroup => cases h
        | startGroup => exact ihG depth tag bs rest h
        | varint => exact prostSkipScalar_len_le .varint bs h
        | sixtyFourBit => exact prostSkipScalar_len_le .sixtyFourBit bs h
        | lengthDelimited => exact prostSkipScalar_len_le .lengthDelimited bs h
        | thirtyTwoBit => exact prostSkipScalar_len_le .thirtyTwoBit bs h
    · intro depth tag bs rest h
      unfold skipGroup at h
      cases hk : decodeKey bs with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨itag, iwt⟩, r0⟩
        have hr0 := prostDecodeKey_len_le bs hk
        rw [hk] at h
        cases iwt with
        | endGroup =>
          dsimp only at h
          split at h
          · injection h with hr; subst hr; exact hr0
          · cases h
        | varint =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .varint r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | sixtyFourBit =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .sixtyFourBit r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | lengthDelimited =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .lengthDelimited r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | startGroup =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .startGroup r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | thirtyTwoBit =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .thirtyTwoBit r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)

private theorem prostMergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      have hr0 := prostDecodeVarint_len_le bs hd
      rw [hd] at h; dsimp only at h
      split at h
      · cases h
      · injection h with hp; injection hp with hv hr; subst hv hr
        simp only [List.length_take, List.length_drop]
        omega

private theorem prostMergeUint32_len_le (wt : WireType) (bs : List (BitVec 8))
    {v : BitVec 32} {rest : List (BitVec 8)} (h : mergeUint32 wt bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  unfold mergeUint32 at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some vr =>
      rcases vr with ⟨_, r0⟩
      rw [hd] at h; dsimp only at h
      injection h with hp; injection hp with _ hr; subst hr
      exact prostDecodeVarint_len_le bs hd

private def protoPubSum (p : ProtoSignalMessage) : ℕ :=
  (p.pqRatchet.map List.length).getD 0 + (p.addresses.map List.length).getD 0

private theorem prostMergeField_pubSum {p p' : ProtoSignalMessage}
    {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)} (h : mergeField p tag wt bs = some (p', rest)) :
    protoPubSum p' + rest.length ≤ protoPubSum p + bs.length := by
  unfold mergeField at h
  match tag with
  | 1 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeBytes_sum_le wt bs hm
    dsimp only [protoPubSum]; omega
  | 2 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeUint32_len_le wt bs hm
    dsimp only [protoPubSum]; omega
  | 3 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeUint32_len_le wt bs hm
    dsimp only [protoPubSum]; omega
  | 4 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeBytes_sum_le wt bs hm
    dsimp only [protoPubSum]; omega
  | 5 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeBytes_sum_le wt bs hm
    dsimp only [protoPubSum, Option.map_some, Option.getD_some]
    omega
  | 6 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := prostMergeBytes_sum_le wt bs hm
    dsimp only [protoPubSum, Option.map_some, Option.getD_some]
    omega
  | 0 | _ + 7 =>
    rcases Option.mem_map.mp h with ⟨r, hs, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have := (prostSkipField_group_len_le (2 * bs.length + 2)).1 _ _ _ bs r hs
    dsimp only [protoPubSum]; omega

private theorem prostDecodeLoop_pubSum (fuel : ℕ) (p : ProtoSignalMessage)
    (bs : List (BitVec 8)) {p' : ProtoSignalMessage} (h : decodeLoop fuel p bs = some p') :
    protoPubSum p' ≤ protoPubSum p + bs.length := by
  induction fuel generalizing p bs with
  | zero =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons _ _ => simp [decodeLoop] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons b tail =>
      simp only [decodeLoop] at h
      cases hk : decodeKey (b :: tail) with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨tag, wt⟩, rest⟩
        have hrest := prostDecodeKey_len_le (b :: tail) hk
        rw [hk] at h; dsimp only at h
        cases hm : mergeField p tag wt rest with
        | none => rw [hm] at h; cases h
        | some pr =>
          rcases pr with ⟨p1, rest'⟩
          have hstep := prostMergeField_pubSum hm
          rw [hm] at h; dsimp only at h
          have hih := ih p1 rest' h
          omega

/-- **Disjoint-slice protobuf sum bound on `lPubOf`:** whenever `lPubOf protoSignalCodec wsc = some pub`,
the combined byte length of `pub.pqmsg` and `pub.addrs` is bounded by `wsc.1.1.length`. -/
theorem lPubOf_pub_len_le {wsc : LibsignalCiphertextWithSalt32} {pub : LibsignalMsgPublicPart}
    (h : lPubOf protoSignalCodec wsc = some pub) :
    pub.pqmsg.length + (pub.addrs.map List.length).getD 0 ≤ wsc.1.1.length := by
  rcases wsc with ⟨⟨ser, tag⟩, salt⟩
  dsimp only [lPubOf, signalWireCodec] at h
  rcases Option.mem_map.mp h with ⟨⟨hdr, _⟩, hparse, hpub⟩
  dsimp only at hpub; subst hpub
  rcases htf : SignalMessage.tryFrom protoSignalCodec (ser ++ List.replicate macLength 0) with _ | m
  · rw [htf] at hparse; cases hparse
  · rw [htf] at hparse
    injection hparse with hpair
    injection hpair with hhdr _
    subst hhdr
    unfold SignalMessage.tryFrom at htf
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at htf
    split at htf
    · cases htf
    · split at htf
      · cases htf
      · split at htf
        · cases htf
        · set buf := ((ser ++ List.replicate macLength 0).take
              ((ser ++ List.replicate macLength 0).length - macLength)).drop 1
          cases hdec : protoSignalCodec.decode buf with
          | none => rw [hdec] at htf; cases htf
          | some p =>
            rw [hdec] at htf; dsimp only at htf
            cases hrk : p.ratchetKey with
            | none => rw [hrk] at htf; cases htf
            | some rk =>
              rw [hrk] at htf; dsimp only at htf
              cases hdes : PublicKey.deserialize rk with
              | error _ => rw [hdes] at htf; cases htf
              | ok srk =>
                rw [hdes] at htf; dsimp only at htf
                cases hctr : p.counter with
                | none => rw [hctr] at htf; cases htf
                | some ctr =>
                  rw [hctr] at htf; dsimp only at htf
                  cases hct : p.ciphertext with
                  | none => rw [hct] at htf; cases htf
                  | some ct =>
                    rw [hct] at htf; dsimp only at htf
                    injection htf with hm'; subst hm'
                    have hsum := prostDecodeLoop_pubSum _ _ buf hdec
                    have hdef : protoPubSum CryptoVerification.LibsignalProtoCodec.emptyProtoSignalMessage = 0 := rfl
                    rw [hdef] at hsum
                    have hbuf : buf.length ≤ ser.length := by
                      dsimp only [buf]
                      rw [List.length_append, List.length_replicate, Nat.add_sub_cancel,
                        List.take_append_of_le_length (Nat.le_refl _), List.take_length,
                        List.length_drop]
                      omega
                    dsimp only [SignalMessage.header, protoPubSum] at hsum ⊢
                    rcases hpq : p.pqRatchet with _ | pq <;>
                      rcases had : p.addresses with _ | ad <;>
                      simp only [hpq, had, Option.map, Option.getD, List.length_nil] at hsum ⊢ <;>
                      omega

theorem encode_bytes_length : ∀ bs : List (BitVec 8), (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: tl => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = 9 * (tl.length + 1) + 1
      simp only [List.length_cons, List.length_append, encode_bitVec_length, encode_bytes_length tl]
      omega

theorem encode_fig8C_ge_ser {Pt : Type} [BitCodec Pt] (c : Fig8C Pt) :
    9 * c.2.2.1.1.length ≤ (BitCodec.encode c).length := by
  rcases c with ⟨hdr, idx, ⟨ser, mac⟩, salt⟩
  change 9 * ser.length ≤
    (BitCodec.encode hdr ++ (BitCodec.encode idx ++
      ((BitCodec.encode ser ++ BitCodec.encode mac) ++ BitCodec.encode salt))).length
  simp only [List.length_append, encode_bytes_length]
  omega

/-- Any `dfQueryFit Pt ℓ n` `.dl` query `(P, c)` has `9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_dl_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ} {P : Party} {c : Fig8C Pt}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inr (P, c)))))) : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  change (false :: (false :: (false :: (true :: (BitCodec.encode P ++ BitCodec.encode c))))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1
  have h2 := encode_fig8C_ge_ser c
  omega

/-- Any `dfQueryFit Pt ℓ n` `.ij` query `(P, c)` has `9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_ij_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ} {P : Party} {c : Fig8C Pt}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inr (P, c))))) : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  change (false :: (false :: (true :: (BitCodec.encode P ++ BitCodec.encode c)))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1
  have h2 := encode_fig8C_ge_ser c
  omega

/-- Any `dfQueryFit Pt ℓ n` `.df` query `(P, c, c')` has `9 * c'.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n`. -/
theorem dfQueryFit_df_ser_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {c c' : Fig8C Pt} (h : dfQueryFit Pt ℓ n (.inr (P, c, c'))) :
    9 * c'.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  have h1 := h.1
  change (true :: (BitCodec.encode P ++ (BitCodec.encode c ++ BitCodec.encode c'))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1
  have h2 := encode_fig8C_ge_ser c'
  omega

/-- When `lPubOf protoSignalCodec wsc = some pub` and `9 * wsc.1.1.length ≤ sessQueryMaxF8 ℓ n`,
`(BitCodec.encode (some (pub, m))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25`. -/
theorem encode_some_msg_len_of_lPubOf {ℓ n : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {pub : LibsignalMsgPublicPart} (m : Plain ℓ) (hpub : lPubOf protoSignalCodec wsc = some pub)
    (hser : 9 * wsc.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    (BitCodec.encode (some (pub, m))).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have hsum := lPubOf_pub_len_le hpub
  rcases pub with ⟨pn, pqmsg, salt, addrs⟩
  dsimp only at hsum
  have hAddrLen : (BitCodec.encode addrs).length ≤ 9 * (addrs.map List.length).getD 0 + 2 := by
    cases addrs with
    | none => exact Nat.le_of_lt (by change 1 < _; omega)
    | some a =>
      change (true :: BitCodec.encode a).length ≤ 9 * a.length + 2
      simp only [List.length_cons, encode_bytes_length]
      omega
  change (true :: ((BitCodec.encode pn ++ (BitCodec.encode pqmsg ++
    (BitCodec.encode salt ++ BitCodec.encode addrs))) ++ BitCodec.encode m)).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bitVec_length, encode_bytes_length, vector_bv8_length]
  unfold sessQueryMaxF8 at hser
  omega

/-- `aeadAtomicEnc` clamps serialized wire output to `≤ 32 * (2 * (ℓ / 32) + 24)` bytes. -/
theorem aeadAtomicEnc_ser_len_le {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (seed : BitVec 256) (a : (ℕ × Header Pt) × LibsignalMsgPublicPart) (m : Plain ℓ) :
    (aeadAtomicEnc C ℓ encT idOf seed a m).1.1.length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  dsimp only [aeadAtomicEnc]
  simp only [List.length_take]
  omega

/-- Encoded bit-length of `some e` for `e = (idx, ((ser, mac), salt))` when `idx < 2 ^ 60` and
`ser.length ≤ 32 * (2 * (ℓ / 32) + 24)`. -/
theorem encode_some_lct_len_of_ser_le {ℓ : ℕ} {e : ℕ × LibsignalCiphertextWithSalt32} (hidx : e.1 < 2 ^ 60)
    (hser : e.2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)) : (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25 := by
  rcases e with ⟨idx, ⟨ser, mac⟩, salt⟩
  dsimp only at hidx hser
  have hIdxLen := encode_nat_length_le hidx
  change (true :: (BitCodec.encode idx ++
    ((BitCodec.encode ser ++ BitCodec.encode mac) ++ BitCodec.encode salt))).length ≤ _
  simp only [List.length_cons, List.length_append, encode_bytes_length, encode_bitVec_length, vector_bv8_length]
  omega

/-- Encoded bit-length of `some default` on `ℕ × LibsignalCiphertextWithSalt32`. -/
theorem encode_some_default_lct_le (ℓ _n : ℕ) :
    (BitCodec.encode (some (default : ℕ × LibsignalCiphertextWithSalt32))).length ≤ 48 * ℓ + 2 ^ 25 := by
  refine encode_some_lct_len_of_ser_le (e := default) ?_ ?_
  · show (0 : ℕ) < 2 ^ 60; decide
  · show ([] : List (BitVec 8)).length ≤ _; simp

/-- `(fsAtomicB C ℓ encT idOf B0).send` increments `lastIndex` by `1` and always outputs a
ciphertext within `48 * ℓ + 2 ^ 25` bits when `ss.lastIndex + 1 < 2 ^ 60`. -/
theorem fsAtomicB_send_wf_bounds {Pt : Type} (C : Crypto) (ℓ _n B0 : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ss : RatchetSenderState (BitVec 256)) (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hIdx : ss.lastIndex + 1 < 2 ^ 60) :
    let res := (fsAtomicB C ℓ encT idOf B0).send ss hdr pm
    res.1.lastIndex = ss.lastIndex + 1 ∧
    res.2.1 = ss.lastIndex + 1 ∧
    (BitCodec.encode (some res.2)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, AEADScheme.movePubPartToAD, aeadAtomic]
  refine ⟨rfl, rfl, encode_some_lct_len_of_ser_le hIdx ?_⟩
  exact aeadAtomicEnc_ser_len_le C ℓ encT idOf _ ((ss.lastIndex + 1, hdr), pm.1) pm.2

private theorem movePubPartToAD_dec_pub {K AD Pub M C : Type}
    (ae : AEADScheme K (AD × Pub) M C) (pubOf : C → Option Pub) {k : K} {a : AD} {c : C} {pm : Pub × M}
    (h : (ae.movePubPartToAD pubOf).dec k a c = some pm) : pubOf c = some pm.1 := by
  dsimp only [AEADScheme.movePubPartToAD] at h
  rcases hpub : pubOf c with _ | p
  · rw [hpub] at h; cases h
  · rw [hpub] at h
    rcases Option.mem_map.mp h with ⟨_, _, rfl⟩
    rfl

/-- Whenever `(fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip).receive` returns `some (rs', i, pm)`,
`pubOf c.2 = some pm.1`, `rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxSkip`, and `RSReachB`
advances from `m` to `m + 1`. -/
theorem fromAEADPRG_movePubPartToAD_receive_bounds {CK MK AD Pub M C : Type}
    (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip m : ℕ)
    {rs rs' : RatchetReceiverState CK MK} {a : AD} {c : ℕ × C} {i : ℕ} {pm : Pub × M}
    (hrs : RSReachB maxSkip m rs) (hrec : (fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip).receive rs a c =
      some (rs', i, pm)) :
    i ≤ (m + 1) * (maxSkip + 1) ∧
    RSReachB maxSkip (m + 1) rs' ∧
    rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxSkip ∧
    pubOf c.2 = some pm.1 := by
  have ⟨hi, hrs'⟩ := RSReachB.receive_fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip m hrs hrec
  refine ⟨hi, hrs', ?_⟩
  rcases c with ⟨idx, wsc⟩
  dsimp only [fromAEADPRG] at hrec
  rcases hlk : rs.skippedKeys.lookup idx with _ | key
  · rw [hlk] at hrec
    split_ifs at hrec with hbad
    have hnot : ¬ idx ≤ rs.lastIndex ∧ ¬ maxSkip < idx - rs.lastIndex - 1 := not_or.mp hbad
    rcases hdec : (ae.movePubPartToAD pubOf).dec
        ((G (idx - 1)).gen (skipKeys G (idx - rs.lastIndex - 1) rs.chainKey rs.lastIndex rs.skippedKeys).1).2
        (idx, a) wsc with _ | pm'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, rfl, rfl⟩
      refine ⟨?_, movePubPartToAD_dec_pub ae pubOf hdec⟩
      dsimp only
      rw [skipKeys_length]
      omega
  · rw [hlk] at hrec
    dsimp only at hrec
    rcases hdec : (ae.movePubPartToAD pubOf).dec key (idx, a) wsc with _ | pm'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, rfl, rfl⟩
      exact ⟨le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _), movePubPartToAD_dec_pub ae pubOf hdec⟩

/-- `(fsAtomicB C ℓ encT idOf B0).receive` step bounds on reachable receiver states (`RSReachB`). -/
theorem fsAtomicB_receive_wf_bounds {Pt : Type} (C : Crypto) (ℓ n B0 m : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {rs rs' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hdr : Header Pt} {e : ℕ × LibsignalCiphertextWithSalt32} {i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hrs : RSReachB maxForwardJumps m rs) (hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0)
    (hser : 9 * e.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive rs hdr e = some (rs', i, pm)) :
    i ≤ (m + 1) * (maxForwardJumps + 1) ∧
    RSReachB maxForwardJumps (m + 1) rs' ∧
    rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps ∧
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have hlenB : rs.skippedKeys.length ≤ B0 := by
    have h1 := hrs.1.1
    have h2 := hrs.2
    have h3 : m * (maxForwardJumps + 1) ≤ (m + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    omega
  rw [fsAtomicB_receive_eq_fsAtomic C ℓ encT idOf B0 rs hdr e hlenB] at hrec
  obtain ⟨hi, hrs', hsk, hpub⟩ := fromAEADPRG_movePubPartToAD_receive_bounds
    (aeadAtomic C ℓ encT idOf) (lPubOf protoSignalCodec) (lChainPRG C.F) maxForwardJumps m hrs hrec
  refine ⟨hi, hrs', hsk, ?_⟩
  rcases pm with ⟨pub, msg⟩
  dsimp only at hpub
  exact encode_some_msg_len_of_lPubOf msg hpub hser

end AtomicProtoBounds

/-! ## 3. Generic Local-FS Engine Step Invariant (`LocalVPInv`, `LocalFsHooksOk`) -/

section LocalFsEngine

private theorem list_sum_map_update_le {α : Type} [DecidableEq α] {β : Type}
    (g : β → ℕ) (f : α → β) (t : α) (val' : β) (K : ℕ) (hK : g val' ≤ g (f t) + K) : ∀ {l : List α}, l.Nodup →
      ((l.map (Function.update f t val')).map g).sum ≤ ((l.map f).map g).sum + K
  | [], _ => by simp
  | a :: tl, hnd => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hat : a = t
      · subst hat
        have hEq : tl.map (Function.update f a val') = tl.map f :=
          List.map_congr_left fun x hx => Function.update_of_ne (by rintro rfl; exact ha hx) val' f
        rw [Function.update_self, hEq]
        omega
      · rw [Function.update_of_ne hat]
        have ih := list_sum_map_update_le g f t val' K hK htl
        omega

private theorem range_succ_skipSum_update_zero (vR : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (tcur : ℕ) (rs₀ : RatchetReceiverState (BitVec 256) (BitVec 256)) (hrs₀ : rs₀.skippedKeys = []) :
    (((List.range (tcur + 1 + 1)).map (Function.update vR (tcur + 1) (some rs₀))).map optRsSkipCount).sum =
    (((List.range (tcur + 1)).map vR).map optRsSkipCount).sum := by
  rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
  have hLeft : (List.range (tcur + 1)).map (Function.update vR (tcur + 1) (some rs₀)) =
      (List.range (tcur + 1)).map vR :=
    List.map_congr_left fun ep hep => by
      have hlt : ep < tcur + 1 := List.mem_range.mp hep
      exact Function.update_of_ne (by omega) _ _
  rw [hLeft]
  simp [Function.update_self, optRsSkipCount, hrs₀]

/-- Per-party reachability invariant after `m` elapsed queries (`0 ≤ m ≤ q`) in any local-FS
(`fsAtomicB`) engine reduction. -/
structure LocalVPInv {γV Pt σV : Type} (m : ℕ)
    (vp : VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))) : Prop where
  tcur_le : vp.tcur ≤ m
  vr_gt_none : ∀ ep > vp.tcur, vp.vR ep = none
  vs_le : ∀ ss, vp.vS = some ss → ss.lastIndex ≤ m
  vr_reach : ∀ ep rs, vp.vR ep = some rs → RSReachB maxForwardJumps m rs
  sk_sum_le : (((List.range (vp.tcur + 1)).map vp.vR).map optRsSkipCount).sum ≤
    m * maxForwardJumps

theorem LocalVPInv.mono {γV Pt σV : Type} {m m' : ℕ} {vp : VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hmm' : m ≤ m') (h : LocalVPInv m vp) : LocalVPInv m' vp where
  tcur_le := le_trans h.tcur_le hmm'
  vr_gt_none := h.vr_gt_none
  vs_le ss hss := le_trans (h.vs_le ss hss) hmm'
  vr_reach ep rs hrs := (h.vr_reach ep rs hrs).mono hmm'
  sk_sum_le := le_trans h.sk_sum_le (Nat.mul_le_mul_right _ hmm')

theorem LocalVPInv.init_mkParties {γV Pt σV : Type} (C : Crypto) (ℓ B0 : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (γA γB : γV) (σ : σV) (k : BitVec 256) (P : Party) :
    LocalVPInv 0
      ((fun | .A => (mkParties (T := Pt) γA γB σ ((fsAtomicB C ℓ encT idOf B0).initSender k)
              ((fsAtomicB C ℓ encT idOf B0).initReceiver k)).1
            | .B => (mkParties (T := Pt) γA γB σ ((fsAtomicB C ℓ encT idOf B0).initSender k)
              ((fsAtomicB C ℓ encT idOf B0).initReceiver k)).2) P) := by
  cases P
  · refine ⟨Nat.le_refl 0, fun ep hep => ?_, fun ss hss => (by cases hss), fun ep rs hrs => ?_, ?_⟩
    · dsimp only [mkParties]
      split_ifs with h0
      · omega
      · rfl
    · dsimp only [mkParties] at hrs
      split_ifs at hrs with h0
      cases hrs
      exact RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k
    · simp [mkParties, optRsSkipCount, fsAtomicB, fsAtomic, fromAEADPRG]
  · refine ⟨Nat.le_refl 0, fun _ _ => rfl, fun ss hss => ?_, fun _ _ hrs => (by cases hrs), ?_⟩
    · simp only [mkParties, Option.some.injEq] at hss
      subst hss; simp [fsAtomicB, fsAtomic, fromAEADPRG]
    · simp [mkParties, optRsSkipCount]

theorem LocalVPInv.init_abortedParties {Γ Pt RSt : Type} (γA γB : Γ) (P : Party) : LocalVPInv 0
      ((fun | .A => (abortedParties (T := Pt) (RSt := RSt) (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) γA γB).1
            | .B => (abortedParties (T := Pt) (RSt := RSt) (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) γA γB).2) P) := by
  cases P <;>
    refine ⟨Nat.le_refl 0, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ h => (by cases h), ?_⟩ <;>
    simp [abortedParties, optRsSkipCount]

/-- Structural contract satisfied by all CKA and PRF-PRNG `Hooks` instantiated over
`fsAtomicB C ℓ encT idOf B0`. -/
structure LocalFsHooksOk {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} (C : Crypto) (ℓ B0 : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hk : Hooks tspec HS Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))) : Prop where
  startSend_ss : ∀ ctx P t γ σ r h res,
    res ∈ support ((hk.startSend ctx P t γ σ r).run h) →
    ∀ γ' T' σ' ss, res.1 = some (γ', T', σ', ss) → ss.lastIndex = 0
  startRecv_rs : ∀ ctx P t γ σ Tn h res,
    res ∈ support ((hk.startRecv ctx P t γ σ Tn).run h) →
    ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []
  fsSend_eq : ∀ ctx P t ss hdr m pair,
    hk.fsSend ctx P t ss hdr m pair = pure (some ((fsAtomicB C ℓ encT idOf B0).send ss hdr m))
  fsRecv_eq : ∀ ctx P t rs hdr e rec_,
    hk.fsRecv ctx P t rs hdr e rec_ = pure (some ((fsAtomicB C ℓ encT idOf B0).receive rs hdr e))
  commit_pres : ∀ ctx P old new h res,
    res ∈ support ((hk.commit ctx P old new).run h) →
    ∀ new', res.1 = some new' → new'.tcur = new.tcur ∧ new'.vS = new.vS ∧ new'.vR = new.vR
  reveal_pres : ∀ ctx P vp h res,
    res ∈ support ((hk.reveal ctx P vp).run h) →
    ∀ st, res.1 = some st → st.tcur = vp.tcur ∧ st.vS = vp.vS ∧ st.vR = vp.vR

theorem LocalFsHooksOk.vrInv {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γ Pt RSt γV σV : Type}
    {C : Crypto} {ℓ B0 : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hk : Hooks tspec HS Γ Pt RSt
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) : HooksVRInv (RSReach maxForwardJumps) hk where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t γ σ Tn h res hmem γ' σ' rs hEq :=
    (hOk.startRecv_rs ctx P t γ σ Tn h res hmem γ' σ' rs hEq).1.1
  fsRecv_step _ _ _ rs hdr e rec_ h res hVR hmem v' i' m' hEq := by
    rw [hOk.fsRecv_eq] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    injection hEq with hrec
    dsimp only [fsAtomicB, fsAtomic] at hrec
    have hrsTake : RSReach maxForwardJumps _ { rs with skippedKeys := rs.skippedKeys.take B0 } :=
      ⟨hVR.1, fun kv hkv => hVR.2 kv (List.mem_of_mem_take hkv)⟩
    exact (RSReach.receive ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
      (lChainPRG C.F) maxForwardJumps _ hrsTake hrec).2
  commit_vR ctx P old new h res hmem new' hEq := (hOk.commit_pres ctx P old new h res hmem new' hEq).2.2

/-- `vSend` preserves `LocalVPInv (m + 1)` and produces a bounded `(hdr, e)` ciphertext. -/
theorem vSend_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γ Pt RSt γV σV : Type}
    {C : Crypto} {ℓ q B0 m : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks tspec HS Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (ctx : Ctx γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (s : VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hs : LocalVPInv m s) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (pair : Option ((LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ)))
    (r : Option (BitVec 256)) (h : HS) {res : Option (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)) ×
      (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))) × HS}
    (hmem : res ∈ support ((vSend hk ctx P s pm pair r).run h))
    {st' : VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {hdr : Header Pt} {e : ℕ × LibsignalCiphertextWithSalt32} (hEq : res.1 = some (st', (hdr, e))) :
    LocalVPInv (m + 1) st' ∧
    hdr.1 < 2 ^ 60 ∧
    e.1 < 2 ^ 60 ∧
    (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hm60 : m + 1 < 2 ^ 60 := by omega
  rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hs₁Props : ∀ s₁, s₁? = some s₁ → s₁.tcur ≤ m + 1 ∧ (∀ ep > s₁.tcur, s₁.vR ep = none) ∧
      (∀ ss, s₁.vS = some ss → ss.lastIndex ≤ m) ∧
      (∀ ep rs, s₁.vR ep = some rs → RSReachB maxForwardJumps m rs) ∧
      (((List.range (s₁.tcur + 1)).map s₁.vR).map optRsSkipCount).sum ≤ m * maxForwardJumps := by
    unfold vSendStep1 at hmem1
    split_ifs at hmem1
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem1
      obtain ⟨⟨ssRes, h₁'⟩, hssMem, hmem1⟩ := hmem1
      rcases ssRes with _ | ⟨γ', T', σ', ss₀⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
        rcases hmem1 with ⟨rfl, _⟩; intro _ h; cases h
      · have hss0 := hOk.startSend_ss ctx P (s.tcur + 1) s.γ s.root r h (some (γ', T', σ', ss₀), h₁')
          hssMem γ' T' σ' ss₀ rfl
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
        rcases hmem1 with ⟨rfl, _⟩
        intro s₁ hs₁; injection hs₁ with hs₁; subst hs₁
        refine ⟨by show s.tcur + 1 ≤ m + 1; have := hs.tcur_le; omega,
          fun ep hep => hs.vr_gt_none ep (by dsimp only at hep; omega),
          fun ss hss => ?_, hs.vr_reach, ?_⟩
        · simp only [Option.some.injEq] at hss; subst hss; omega
        · dsimp only []
          rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
          have hNone : s.vR (s.tcur + 1) = none := hs.vr_gt_none (s.tcur + 1) (by omega)
          simp only [List.map_cons, List.map_nil, hNone, optRsSkipCount, List.sum_cons, List.sum_nil, Nat.add_zero]
          exact hs.sk_sum_le
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
      rcases hmem1 with ⟨rfl, _⟩
      intro s₁ hs₁; injection hs₁ with hs₁; subst hs₁
      exact ⟨le_trans hs.tcur_le (Nat.le_succ m), hs.vr_gt_none, hs.vs_le, hs.vr_reach, hs.sk_sum_le⟩
  rcases s₁? with _ | s₁
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
    subst hmem2; cases hEq
  · obtain ⟨htcur₁, hvrGt₁, hvs₁, hvrReach₁, hsk₁⟩ := hs₁Props s₁ rfl
    rcases hvS : s₁.vS with _ | ss
    · simp only [hvS, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
      subst hmem2
      injection hEq with hEq; injection hEq with hstEq hceEq
      injection hceEq with hhdrEq heEq
      subst hstEq hhdrEq heEq
      refine ⟨⟨htcur₁, hvrGt₁, fun _ h => (by rw [hvS] at h; cases h),
        fun ep rs hrs => (hvrReach₁ ep rs hrs).mono (Nat.le_succ m),
        le_trans hsk₁ (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩,
        by dsimp only; omega, by show (0 : ℕ) < 2 ^ 60; decide,
        encode_some_default_lct_le ℓ 0⟩
    · simp only [hvS, hOk.fsSend_eq, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem2
      subst hmem2
      injection hEq with hEq; injection hEq with hstEq hceEq
      injection hceEq with hhdrEq heEq
      subst hstEq hhdrEq heEq
      have hssLe := hvs₁ ss hvS
      have hss60 : ss.lastIndex + 1 < 2 ^ 60 := by omega
      obtain ⟨hLast', he1, heLen⟩ := fsAtomicB_send_wf_bounds C ℓ 0 B0 encT idOf ss
        (s₁.tcur, s₁.curCkaMsg) pm hss60
      refine ⟨⟨htcur₁, hvrGt₁, fun ss' hss' => ?_, fun ep rs hrs => (hvrReach₁ ep rs hrs).mono (Nat.le_succ m),
        le_trans hsk₁ (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩,
        by dsimp only; omega, by rw [he1]; exact hss60, heLen⟩
      simp only [Option.some.injEq] at hss'
      subst hss'; rw [hLast']; omega

/-- `vRecv` preserves `LocalVPInv (m + 1)` and produces a bounded `(t', i', pm)` plaintext. -/
theorem vRecv_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ n q B0 m : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks tspec HS Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q) (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (ctx : Ctx γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (s : VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hs : LocalVPInv m s) (c : Fig8C Pt) (hser : 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (rec_ : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))) (h : HS)
    {res : Option (Option (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)) ×
      ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × HS}
    (hmem : res ∈ support ((vRecv hk ctx P s c rec_).run h))
    {st' : VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {t' i' : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ} (hEq : res.1 = some (some (st', t', i', pm))) :
    LocalVPInv (m + 1) st' ∧
    t' < 2 ^ 60 ∧
    i' < 2 ^ 60 ∧
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  rw [vRecv_eq_bind] at hmem
  split_ifs at hmem with hguard
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; cases hEq
  rw [StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨s₁?, h₁⟩, hmem1, hmem2⟩ := hmem
  have hs₁Props : ∀ s₁, s₁? = some (some s₁) → c.1.1 ≤ s₁.tcur ∧ s₁.tcur ≤ m + 1 ∧
      (∀ ep > s₁.tcur, s₁.vR ep = none) ∧
      (∀ ss, s₁.vS = some ss → ss.lastIndex ≤ m) ∧
      (∀ ep rs, s₁.vR ep = some rs → RSReachB maxForwardJumps m rs) ∧
      (((List.range (s₁.tcur + 1)).map s₁.vR).map optRsSkipCount).sum ≤ m * maxForwardJumps := by
    unfold vRecvStep1 at hmem1
    split_ifs at hmem1 with hstep
    · rcases hc2 : c.1.2 with _ | Tn
      · rw [hc2] at hmem1; dsimp only at hmem1
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
        rcases hmem1 with ⟨rfl, _⟩; intro _ h; cases h
      · rw [hc2] at hmem1; dsimp only [HM] at hmem1
        rw [StateT.run_bind, mem_support_bind_iff] at hmem1
        obtain ⟨⟨srRes, h₁'⟩, hsrMem, hmem1⟩ := hmem1
        rcases srRes with _ | (_ | ⟨γ', σ', rs₀⟩)
        · dsimp only at hmem1
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
          rcases hmem1 with ⟨rfl, _⟩; intro _ h; cases h
        · dsimp only at hmem1
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
          rcases hmem1 with ⟨rfl, _⟩; intro _ h; cases h
        · obtain ⟨hrs₀R, hrs₀Sk⟩ := hOk.startRecv_rs ctx P c.1.1 s.γ s.root Tn h
            (some (some (γ', σ', rs₀)), h₁') hsrMem γ' σ' rs₀ rfl
          dsimp only at hmem1
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
          rcases hmem1 with ⟨rfl, _⟩
          intro s₁ hs₁
          simp only [Option.some.injEq] at hs₁; subst hs₁
          refine ⟨le_rfl, by dsimp only; have := hs.tcur_le; omega, fun ep hep => ?_, hs.vs_le,
            fun ep rs hrs => ?_, ?_⟩
          · dsimp only at hep ⊢
            rw [Function.update_of_ne (by omega)]
            exact hs.vr_gt_none ep (by omega)
          · dsimp only at hrs
            by_cases hep : ep = c.1.1
            · subst hep
              rw [Function.update_self] at hrs
              injection hrs with hrs; subst hrs
              exact hrs₀R.mono (Nat.zero_le m)
            · rw [Function.update_of_ne hep] at hrs
              exact hs.vr_reach ep rs hrs
          · dsimp only
            rw [hstep, range_succ_skipSum_update_zero s.vR s.tcur rs₀ hrs₀Sk]
            exact hs.sk_sum_le
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
      rcases hmem1 with ⟨rfl, _⟩
      intro s₁ hs₁
      simp only [Option.some.injEq] at hs₁; subst hs₁
      have hle1 : ¬ s.tcur + 1 < c.1.1 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard; omega
      exact ⟨by omega, le_trans hs.tcur_le (Nat.le_succ m), hs.vr_gt_none, hs.vs_le, hs.vr_reach, hs.sk_sum_le⟩
  rcases s₁? with _ | (_ | s₁)
  · dsimp only at hmem2
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
    subst hmem2; cases hEq
  · dsimp only at hmem2
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
    subst hmem2; cases hEq
  · dsimp only at hmem2
    dsimp only [HM] at hmem2
    obtain ⟨htle, htcur₁, hvrGt₁, hvs₁, hvrReach₁, hsk₁⟩ := hs₁Props s₁ rfl
    rcases hvRt : s₁.vR c.1.1 with _ | rs
    · simp only [hvRt, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
      subst hmem2; cases hEq
    · simp only [hvRt, hOk.fsRecv_eq, pure_bind] at hmem2
      rcases hrec : (fsAtomicB C ℓ encT idOf B0).receive rs c.1 c.2 with _ | ⟨rs', idx, pm0⟩
      · simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
        subst hmem2; cases hEq
      · simp only [hrec, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem2
        subst hmem2
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        have hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ q + 1)) hB0
        obtain ⟨hiLe, hrs', hskStep, hmLen⟩ := fsAtomicB_receive_wf_bounds C ℓ n B0 m encT idOf
          (hvrReach₁ c.1.1 rs hvRt) hmB0 hser hrec
        have hi60 : idx < 2 ^ 60 := by
          have hmfj : maxForwardJumps = 25000 := rfl
          have hq60 : (q + 1) * 25001 < 2 ^ 60 := by
            have hq2 : q + 1 < 2 ^ 31 := by omega
            have h25 : (25001 : ℕ) < 2 ^ 15 := by decide
            exact lt_trans (Nat.mul_lt_mul'' hq2 h25) (by decide : 2 ^ 31 * 2 ^ 15 < 2 ^ 60)
          have : idx ≤ (q + 1) * 25001 := by
            rw [hmfj] at hiLe
            exact le_trans hiLe (Nat.mul_le_mul_right _ (by omega))
          omega
        refine ⟨⟨htcur₁, fun ep hep => ?_, fun ss hss => le_trans (hvs₁ ss hss) (Nat.le_succ m),
          fun ep rs1 hrs1 => ?_, ?_⟩, by omega, hi60, hmLen⟩
        · dsimp only at hep ⊢
          rw [Function.update_of_ne (by omega)]
          exact hvrGt₁ ep hep
        · dsimp only at hrs1
          by_cases hep : ep = c.1.1
          · subst hep
            rw [Function.update_self] at hrs1
            injection hrs1 with hrs1; subst hrs1
            exact hrs'
          · rw [Function.update_of_ne hep] at hrs1
            exact (hvrReach₁ ep rs1 hrs1).mono (Nat.le_succ m)
        · dsimp only
          have hUpd := list_sum_map_update_le optRsSkipCount s₁.vR c.1.1 (some rs') maxForwardJumps
            (by simp [optRsSkipCount, hvRt, hskStep])
            (l := List.range (s₁.tcur + 1)) List.nodup_range
          have hmul : (m + 1) * maxForwardJumps = m * maxForwardJumps + maxForwardJumps :=
            Nat.succ_mul m maxForwardJumps
          omega

theorem commitE_preserves_localVPInv {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ Pt RSt γV σV : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ B0 m : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {hk : Hooks tspec HS Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (s : Ctx γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (hs : ∀ Q, LocalVPInv m (s.st Q)) (P : Party) (old st' : VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hst' : LocalVPInv (m + 1) st') (pos : Pos) (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS)
    {res : Option (Ctx γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) ×
      EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
        (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS}
    (hmem : res ∈ support ((commitE hk s P old st' pos).run es))
    {s₁ : Ctx γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (hEq : res.1 = some s₁) : ∀ Q, LocalVPInv (m + 1) (s₁.st Q) := by
  unfold commitE abortE at hmem
  rw [run_liftH_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨cRes, h'⟩, hcMem, hmem⟩ := hmem
  rcases cRes with _ | new'
  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; cases hEq
  · obtain ⟨htcur, hvS, hvR⟩ := hOk.commit_pres (s.accept P st' pos) P old st' es.h
      (some new', h') hcMem new' rfl
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    injection hEq with hs₁; subst hs₁
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      simp only [Function.update_self]
      exact ⟨htcur ▸ hst'.tcur_le, fun ep hep => hvR ▸ hst'.vr_gt_none ep (htcur ▸ hep),
        fun ss hss => hst'.vs_le ss (hvS ▸ hss),
        fun ep rs hrs => hst'.vr_reach ep rs (hvR ▸ hrs),
        by rw [htcur, hvR]; exact hst'.sk_sum_le⟩
    · simp only [CryptoGames.SM.GameState.accept, CryptoGames.SM.GameState.delete, Function.update_of_ne hQP]
      exact (hs Q).mono (Nat.le_succ m)

theorem reveal_sharedWF_df_cr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] {ℓ w n qep q m : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m ≤ q) {γV σV : Type} (P : Party)
    (vp : VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hvp : LocalVPInv m vp) (st : Fig8St Pt) (hEq : st.tcur = vp.tcur ∧ st.vS = vp.vS ∧ st.vR = vp.vR) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some st) := by
  rcases hEq with ⟨htcur, hvS, hvR⟩
  have hq60 : (q + 1) * 25001 < 2 ^ 60 := by
    have hq2 : q + 1 < 2 ^ 31 := by omega
    have h25 : (25001 : ℕ) < 2 ^ 15 := by decide
    exact lt_trans (Nat.mul_lt_mul'' hq2 h25) (by decide : 2 ^ 31 * 2 ^ 15 < 2 ^ 60)
  refine sharedWF_df_cr_some hWin hℓ hq32 hW hPt P st (by rw [htcur]; have := hvp.tcur_le; omega)
    (fun ep hep => by rw [hvR]; exact hvp.vr_gt_none ep (by omega)) (fun ss hss => by
      rw [hvS] at hss
      have := hvp.vs_le ss hss
      omega)
    (fun ep rs hrs => by
      rw [hvR] at hrs
      have hR := hvp.vr_reach ep rs hrs
      have hLastLe : rs.lastIndex ≤ (q + 1) * 25001 := by
        have h1 := hR.1.1
        have hmfj : maxForwardJumps = 25000 := rfl
        rw [hmfj] at h1
        exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
      exact ⟨by omega, fun p hp => by have := hR.1.2 p hp; omega⟩)
    (by
      rw [htcur, hvR]
      have h1 := hvp.sk_sum_le
      have hmfj : maxForwardJumps = 25000 := rfl
      rw [hmfj] at h1
      omega)

/-- Step theorem for `implEDFPaper` under `LocalFsHooksOk` and `dfQueryFit`. -/
theorem implEDFPaper_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Pt γV σV : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
    {C : Crypto} {ℓ w n qep q B0 m Δ qepE : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {hk : Hooks tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q) (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (LibsignalMsgPublicPart × Plain ℓ)) (π : Policy)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS)
    (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS}
    (hmem : res ∈ support ((implEDFPaper hk Δ qepE maxForwardJumps cfg π (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · -- `.tr`
    change res ∈ support ((transmitE hk Δ qepE π (P, pm, r)).run es) at hmem
    unfold transmitE abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · rw [hep] at hmem; dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hep] at hmem; dsimp only at hmem
        have hstEq := epMgmt_st_eq hep
        split at hmem
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · rw [run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩ := hmem
          rcases vsRes with _ | ⟨st', hdr, e⟩
          · dsimp only at hmem
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
          · dsimp only at hmem
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            obtain ⟨hst', hhdr, he60, heLen⟩ := vSend_localVPInv_and_wf hOk hmq hq32 s₁ P
              (s₁.st P) (hstEq ▸ hes P) pm none r es.h hvsMem rfl
            refine ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr hhdr e he60 heLen, fun Q => ?_⟩
            dsimp only [CryptoGames.SM.GameState.record]
            by_cases hQP : Q = P
            · subst hQP; simpa using hst'
            · simp only [Function.update_of_ne hQP, hstEq]; exact hesNext Q
  · -- `.ch`
    change res ∈ support ((challE hk Δ qepE cfg π (P, m₀, m₁, r)).run es) at hmem
    unfold challE abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · rw [hep] at hmem; dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hep] at hmem; dsimp only at hmem
        have hstEq := epMgmt_st_eq hep
        split at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · split at hmem
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
          · rw [run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩ := hmem
            rcases vsRes with _ | ⟨st', hdr, e⟩
            · dsimp only at hmem
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem
              subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
            · dsimp only at hmem
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              obtain ⟨hst', hhdr, he60, heLen⟩ := vSend_localVPInv_and_wf hOk hmq hq32 s₁ P
                (s₁.st P) (hstEq ▸ hes P) _ (some (m₀, m₁)) r es.h hvsMem rfl
              refine ⟨sharedWF_df_ch_of_fs_len hWin hℓ hq32 hW hPt (P, m₀, m₁, r)
                hdr hhdr e he60 heLen, fun Q => ?_⟩
              dsimp only [CryptoGames.SM.GameState.record]
              by_cases hQP : Q = P
              · subst hQP; simpa using hst'
              · simp only [Function.update_of_ne hQP, hstEq]; exact hesNext Q
  · -- `.dl`
    have hser := dfQueryFit_dl_ser_le ht
    change res ∈ support ((deliverE hk maxForwardJumps cfg (P, c)).run es) at hmem
    unfold deliverE abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hit : es.g.inTransit P.other c with _ | r
      · rw [hit] at hmem; dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hit] at hmem; dsimp only at hmem
        rw [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
        rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · dsimp only at hmem
          split at hmem
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            exact ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            exact ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
        · dsimp only at hmem
          obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
            es.g P (es.g.st P) (hes P) c hser (some r) es.h hvrMem rfl
          rw [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨cOut, es₁⟩, hcMem, hmem⟩ := hmem
          rcases cOut with _ | s₁
          · dsimp only at hmem
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            unfold commitE abortE at hcMem
            rw [run_liftH_bind, mem_support_bind_iff] at hcMem
            obtain ⟨⟨cRes, _⟩, _, hcMem⟩ := hcMem
            rcases cRes with _ | _
            · dsimp only at hcMem
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
              rcases hcMem with ⟨_, rfl⟩
              exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
            · dsimp only at hcMem
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
              cases hcMem.1
          · dsimp only at hmem
            have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
              r.pos { es with h := h' } hcMem rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            refine ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt (P, c) _ ⟨ht60, hi60, ?_⟩, fun Q => ?_⟩
            · split_ifs
              · exact Nat.le_of_lt (by change 1 < _; omega)
              · exact hmLen
            · split_ifs <;> exact hs₁Inv Q
  · -- `.ij`
    have hser := dfQueryFit_ij_ser_le ht
    change res ∈ support ((injectE hk Δ qepE cfg (P, c)).run es) at hmem
    unfold injectE abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rw [run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
      rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
      · dsimp only at hmem
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
      · dsimp only at hmem
        obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
          es.g P (es.g.st P) (hes P) c hser none es.h hvrMem rfl
        split at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
        · split at hmem
          · rw [StateT.run_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨cOut, es₁⟩, hcMem, hmem⟩ := hmem
            rcases cOut with _ | s₁
            · dsimp only at hmem
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              unfold commitE abortE at hcMem
              rw [run_liftH_bind, mem_support_bind_iff] at hcMem
              obtain ⟨⟨cRes, _⟩, _, hcMem⟩ := hcMem
              rcases cRes with _ | _
              · dsimp only at hcMem
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                rcases hcMem with ⟨_, rfl⟩
                exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
              · dsimp only at hcMem
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                cases hcMem.1
            · dsimp only at hmem
              have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
                ⟨P.other, t', i'⟩ { es with h := h' } hcMem rfl
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) _ ⟨ht60, hi60, hmLen⟩, hs₁Inv⟩
          · split at hmem
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
  · -- `.cr`
    change res ∈ support ((corrEPaper hk π P).run es) at hmem
    unfold corrEPaper abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · split at hmem
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨revRes, h'⟩, hrevMem, hmem⟩ := hmem
        rcases revRes with _ | stOut
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · dsimp only at hmem
          have hrevEq := hOk.reveal_pres es.g P (es.g.st P) es.h (some stOut, h') hrevMem stOut rfl
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact ⟨reveal_sharedWF_df_cr hWin hℓ hq32 hW hPt (by omega) P (es.g.st P) (hes P) stOut hrevEq, hesNext⟩
  · -- `.df`
    have hser := dfQueryFit_df_ser_le ht
    change res ∈ support ((deliverForgeE hk Δ qepE cfg (P, c, c')).run es) at hmem
    unfold deliverForgeE abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hit : es.g.inTransit P.other c with _ | r
      · rw [hit] at hmem; dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hit] at hmem; dsimp only at hmem
        split at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · rw [run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
          rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
          · dsimp only at hmem
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
          · dsimp only at hmem
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
          · dsimp only at hmem
            obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
              es.g P (es.g.st P) (hes P) c' hser none es.h hvrMem rfl
            split at hmem
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
            · split at hmem
              · rw [StateT.run_bind, mem_support_bind_iff] at hmem
                obtain ⟨⟨cOut, es₁⟩, hcMem, hmem⟩ := hmem
                rcases cOut with _ | s₁
                · dsimp only at hmem
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                  subst hmem
                  unfold commitE abortE at hcMem
                  rw [run_liftH_bind, mem_support_bind_iff] at hcMem
                  obtain ⟨⟨cRes, _⟩, _, hcMem⟩ := hcMem
                  rcases cRes with _ | _
                  · dsimp only at hcMem
                    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                    rcases hcMem with ⟨_, rfl⟩
                    exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
                  · dsimp only at hcMem
                    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                    cases hcMem.1
                · dsimp only at hmem
                  have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
                    ⟨P.other, t', i'⟩ { es with h := h' } hcMem rfl
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hmem
                  subst hmem
                  exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') _ ⟨ht60, hi60, hmLen⟩, hs₁Inv⟩
              · split at hmem
                · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hmem
                  subst hmem
                  exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
                · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                  subst hmem
                  exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩

/-- Step theorem for `implEDFShiftedPaperGen` under `LocalFsHooksOk` and `dfQueryFit`. -/
theorem implEDFShiftedPaperGen_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Pt γV σV : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
    {C : Crypto} {ℓ w n qep q B0 m l Δ qepE tStar : ℕ} {b1 : Bool}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {hk : Hooks tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q) (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (LibsignalMsgPublicPart × Plain ℓ)) (π : Policy)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS)
    (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS}
    (hmem : res ∈ support ((implEDFShiftedPaperGen b1 l hk Δ qepE maxForwardJumps tStar cfg π (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π
      (.inl (.inl (.inl (.inl (.inl (P, pm, r)))))) ht es hes hmem
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π
      (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) ht es hes hmem
  · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π
      (.inl (.inl (.inl (.inr (P, c))))) ht es hes hmem
  · -- `.ij` (`injectEGen`)
    cases b1
    · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π
        (.inl (.inl (.inr (P, c)))) ht es hes hmem
    · have hser := dfQueryFit_ij_ser_le ht
      change res ∈ support ((injectEB1 hk qepE tStar cfg (P, c)).run es) at hmem
      unfold injectEB1 abortE at hmem
      dsimp only [CryptoGames.SM.Engine.EM] at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
        rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
        · dsimp only at hmem
          obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
            es.g P (es.g.st P) (hes P) c hser none es.h hvrMem rfl
          split at hmem
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem
            exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
          · split at hmem
            · rw [StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨cOut, es₁⟩, hcMem, hmem⟩ := hmem
              rcases cOut with _ | s₁
              · dsimp only at hmem
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                subst hmem
                unfold commitE abortE at hcMem
                rw [run_liftH_bind, mem_support_bind_iff] at hcMem
                obtain ⟨⟨cRes, _⟩, _, hcMem⟩ := hcMem
                rcases cRes with _ | _
                · dsimp only at hcMem
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                  rcases hcMem with ⟨_, rfl⟩
                  exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
                · dsimp only at hcMem
                  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                  cases hcMem.1
              · dsimp only at hmem
                have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
                  ⟨P.other, t', i'⟩ { es with h := h' } hcMem rfl
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hmem
                subst hmem
                exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) _ ⟨ht60, hi60, hmLen⟩, hs₁Inv⟩
            · split at hmem
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hmem
                subst hmem
                exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                subst hmem
                exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt (P, c) .rejected trivial, hesNext⟩
  · -- `.cr` (`corrEShiftedPaper`)
    change res ∈ support ((corrEShiftedPaper l hk π P).run es) at hmem
    unfold corrEShiftedPaper abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · split at hmem
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨revRes, h'⟩, hrevMem, hmem⟩ := hmem
        rcases revRes with _ | stOut
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · dsimp only at hmem
          have hrevEq := hOk.reveal_pres es.g P (es.g.st P) es.h (some stOut, h') hrevMem stOut rfl
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          refine ⟨reveal_sharedWF_df_cr hWin hℓ hq32 hW hPt (by omega) P (es.g.st P) (hes P)
            stOut hrevEq, fun Q => ?_⟩
          have hstShifted : (afterCorrShifted l es.g P).st = es.g.st := by
            unfold afterCorrShifted
            split_ifs <;> rfl
          rw [hstShifted]; exact hesNext Q
  · -- `.df` (`deliverForgeEGen`)
    cases b1
    · exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg π
        (.inr (P, c, c')) ht es hes hmem
    · have hser := dfQueryFit_df_ser_le ht
      change res ∈ support ((deliverForgeEB1 hk qepE tStar cfg (P, c, c')).run es) at hmem
      unfold deliverForgeEB1 abortE at hmem
      dsimp only [CryptoGames.SM.Engine.EM] at hmem
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rcases hit : es.g.inTransit P.other c with _ | r
        · rw [hit] at hmem; dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · rw [hit] at hmem; dsimp only at hmem
          split at hmem
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
          · rw [run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vrRes, h'⟩, hvrMem, hmem⟩ := hmem
            rcases vrRes with _ | (_ | ⟨st', t', i', pm'⟩)
            · dsimp only at hmem
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff] at hmem
              subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
            · dsimp only at hmem
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              subst hmem
              exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
            · dsimp only at hmem
              obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecv_localVPInv_and_wf hOk hmq hB0 hq32
                es.g P (es.g.st P) (hes P) c' hser none es.h hvrMem rfl
              split at hmem
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                subst hmem
                exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
              · split at hmem
                · rw [StateT.run_bind, mem_support_bind_iff] at hmem
                  obtain ⟨⟨cOut, es₁⟩, hcMem, hmem⟩ := hmem
                  rcases cOut with _ | s₁
                  · dsimp only at hmem
                    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                    subst hmem
                    unfold commitE abortE at hcMem
                    rw [run_liftH_bind, mem_support_bind_iff] at hcMem
                    obtain ⟨⟨cRes, _⟩, _, hcMem⟩ := hcMem
                    rcases cRes with _ | _
                    · dsimp only at hcMem
                      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                      rcases hcMem with ⟨_, rfl⟩
                      exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
                    · dsimp only at hcMem
                      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcMem
                      cases hcMem.1
                  · dsimp only at hmem
                    have hs₁Inv := commitE_preserves_localVPInv hOk es.g hes P (es.g.st P) st' hst'
                      ⟨P.other, t', i'⟩ { es with h := h' } hcMem rfl
                    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                      support_pure, Set.mem_singleton_iff] at hmem
                    subst hmem
                    exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') _ ⟨ht60, hi60, hmLen⟩, hs₁Inv⟩
                · split at hmem
                  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                      support_pure, Set.mem_singleton_iff] at hmem
                    subst hmem
                    exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩
                  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                    subst hmem
                    exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt (P, c, c') .rejected trivial, hesNext⟩

private theorem implEDFPaperBucketRaw_dl_eq {Γ CCoins T Sig SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {tspec : OracleSpec ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (x : Party × (Header T × E)) :
    implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr (.inl (.inl (.inl (.inr x))))) =
      implEDFPaper hk Δ qep maxSkip cfg π (.inr (.inl (.inl (.inl (.inr x))))) := rfl

private theorem implEDFPaperBucketRaw_ij_eq {Γ CCoins T Sig SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {tspec : OracleSpec ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (x : Party × (Header T × E)) :
    implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr (.inl (.inl (.inr x)))) =
      implEDFPaper hk Δ qep maxSkip cfg π (.inr (.inl (.inl (.inr x)))) := rfl

private theorem implEDFPaperBucketRaw_df_eq {Γ CCoins T Sig SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {tspec : OracleSpec ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (x : Party × (Header T × E) × (Header T × E)) :
    implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr (.inr x)) =
      implEDFPaper hk Δ qep maxSkip cfg π (.inr (.inr x)) := rfl

/-- Step theorem for `implEDFPaperBucketRaw` under `LocalFsHooksOk` and `dfQueryFit`. -/
theorem implEDFPaperBucketRaw_localVPInv_and_wf {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Pt γV σV : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
    {C : Crypto} {ℓ w n qep q B0 m Δ qepE : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {hk : Hooks tspec HS (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × LibsignalCiphertextWithSalt32)
      (BitVec 256) γV σV
      (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hOk : LocalFsHooksOk C ℓ B0 encT idOf hk) (hmq : m + 1 ≤ q) (hB0 : (q + 1) * (maxForwardJumps + 1) ≤ B0)
    (cfg : Config (LibsignalMsgPublicPart × Plain ℓ)) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es : EState (VP γV Pt σV (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS)
    (hes : ∀ P, LocalVPInv m (es.g.st P))
    {res : (Fig8DFG Pt ℓ).Range t × EState (VP γV Pt σV (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) HS}
    (hmem : res ∈ support ((implEDFPaperBucketRaw hk Δ qepE maxForwardJumps cfg (.inr t)).run es)) :
    sharedWF_df Pt ℓ w n q t res.1 ∧ ∀ P, LocalVPInv (m + 1) (res.2.g.st P) := by
  have hesNext : ∀ P, LocalVPInv (m + 1) (es.g.st P) := fun P => (hes P).mono (Nat.le_succ m)
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · -- `.tr` (`transmitEBucket`)
    change res ∈ support ((transmitEBucket hk Δ qepE (P, pm, r)).run es) at hmem
    unfold transmitEBucket abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hep : es.g.epMgmt Δ qepE P r.isSome with _ | s₁
      · rw [hep] at hmem; dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hep] at hmem; dsimp only at hmem
        rw [run_liftH_bind, mem_support_bind_iff] at hmem
        have hstEq := epMgmt_st_eq hep
        obtain ⟨⟨vsRes, h'⟩, hvsMem, hmem⟩ := hmem
        rcases vsRes with _ | ⟨st', hdr, e⟩
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          subst hmem
          obtain ⟨hst', hhdr, he60, heLen⟩ := vSend_localVPInv_and_wf hOk hmq hq32 s₁ P
            (s₁.st P) (hstEq ▸ hes P) pm none r es.h hvsMem rfl
          refine ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr hhdr e he60 heLen, fun Q => ?_⟩
          dsimp only [CryptoGames.SM.GameState.record]
          by_cases hQP : Q = P
          · subst hQP; simpa using hst'
          · simp only [Function.update_of_ne hQP, hstEq]; exact hesNext Q
  · -- `.ch` (`challEBucket`)
    change res ∈ support ((challEBucket (P, m₀, m₁, r)).run es) at hmem
    simp only [challEBucket, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  · rw [implEDFPaperBucketRaw_dl_eq hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (P, c)] at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inl (.inl (.inl (.inr (P, c))))) ht es hes hmem
  · rw [implEDFPaperBucketRaw_ij_eq hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (P, c)] at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inl (.inl (.inr (P, c)))) ht es hes hmem
  · -- `.cr` (`corrEPaperBucket`)
    change res ∈ support ((corrEPaperBucket hk P).run es) at hmem
    unfold corrEPaperBucket abortE at hmem
    dsimp only [CryptoGames.SM.Engine.EM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rw [run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, hrevMem, hmem⟩ := hmem
      rcases revRes with _ | stOut
      · dsimp only at hmem
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · dsimp only at hmem
        have hrevEq := hOk.reveal_pres es.g P (es.g.st P) es.h (some stOut, h') hrevMem stOut rfl
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        exact ⟨reveal_sharedWF_df_cr hWin hℓ hq32 hW hPt (by omega) P (es.g.st P) (hes P) stOut hrevEq, hesNext⟩
  · rw [implEDFPaperBucketRaw_df_eq hk Δ qepE maxForwardJumps cfg ⟨true, none, 0⟩ (P, c, c')] at hmem
    exact implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk hmq hB0 cfg ⟨true, none, 0⟩
      (.inr (P, c, c')) ht es hes hmem

end LocalFsEngine

/-! ## 4. Concrete Hook Instantiations & Shallow Reduction `DslRedWFit` Proofs -/

section HookInstances

private theorem localFsHooksOk_hooksCKA {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (Δcka : ℕ) (mo : Mode) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKA (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo) where
  startSend_ss _ P t γv σ r h res hmem γ' T' σ' ss hEq := by
    dsimp only [hooksCKA, HM] at hmem
    rcases γv with _ | γ
    · rcases r with _ | c
      · dsimp only at hmem
        split at hmem <;>
        { simp only [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨ans, _⟩, _, hmem⟩ := hmem
          rcases ans with _ | ⟨T0, Ik⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq
          · simp only [cacheC, StateT.run_bind, StateT.run_modify, pure_bind] at hmem
            split at hmem
            · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
              rcases cAns with _ | γ1 <;>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
                rw [hmem] at hEq <;> cases hEq; rfl
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              rw [hmem] at hEq; cases hEq; rfl }
      · dsimp only at hmem
        simp only [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨ans, _⟩, _, hmem⟩ := hmem
        rcases ans with _ | ⟨T0, Ik⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · simp only [cacheC, StateT.run_bind, StateT.run_modify, pure_bind] at hmem
          split at hmem
          · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
            rcases cAns with _ | γ1 <;>
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
              rw [hmem] at hEq <;> cases hEq; rfl
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq; rfl
    · rcases r with _ | coins
      · simp only [StateT.run_bind, cacheC, StateT.run_modify, pure_bind,
          StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
        obtain ⟨_, _, hmem⟩ := hmem
        rw [hmem] at hEq; cases hEq; rfl
      · simp only [StateT.run_bind, cacheC, StateT.run_modify, pure_bind,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq; rfl
  startRecv_rs ctx P t γv σ Tn h :=
    hooksCKA_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) Δcka mo
      (fun k => ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k, rfl⟩)
      ctx P t γv σ Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ P old new h res hmem new' hEq := by
    dsimp only [hooksCKA, HM] at hmem
    by_cases hcond : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
    · simp only [hcond, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨rAns, h₁⟩, _, hmem⟩ := hmem
      rcases rAns with _ | ⟨⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq
      · dsimp only at hmem
        split_ifs at hmem
        · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨cAns, h₂⟩, _, hmem⟩ := hmem
          rcases cAns with _ | γ1 <;>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
            rw [hmem] at hEq <;> cases hEq; exact ⟨rfl, rfl, rfl⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
  reveal_pres _ P vp h res hmem st hEq := by
    dsimp only [hooksCKA, HM] at hmem
    rcases hγ : vp.γ with _ | γ0
    · simp only [hγ, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨γ?, h₁⟩, _, hmem⟩ := hmem
      rcases γ? with _ | γ <;>
        (dsimp only at hmem
         simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
         rw [hmem] at hEq; cases hEq)
      exact ⟨rfl, rfl, rfl⟩
    · simp only [hγ, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩

private theorem localFsHooksOk_hooksCKAShifted {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 l tStarH : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKAShifted (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        l tStarH) where
  startSend_ss _ P t γv σ r h res hmem γ' T' σ' ss hEq := by
    dsimp only [hooksCKAShifted, HM] at hmem
    rcases γv with _ | γ
    · rcases r with _ | c
      · dsimp only at hmem
        split at hmem <;>
        { simp only [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨ans, _⟩, _, hmem⟩ := hmem
          rcases ans with _ | ⟨T0, Ik⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq
          · simp only [cacheCShifted, StateT.run_bind, StateT.run_modify, pure_bind] at hmem
            split at hmem
            · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
              rcases cAns with _ | γ1 <;>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
                rw [hmem] at hEq <;> cases hEq; rfl
            · split at hmem
              · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
                obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
                rcases cAns with _ | γ1
                · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                  rw [hmem] at hEq; cases hEq
                · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, pure_bind,
                    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                  rw [hmem] at hEq; cases hEq; rfl
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq; rfl }
      · dsimp only at hmem
        simp only [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨ans, _⟩, _, hmem⟩ := hmem
        rcases ans with _ | ⟨T0, Ik⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · simp only [cacheCShifted, StateT.run_bind, StateT.run_modify, pure_bind] at hmem
          split at hmem
          · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
            rcases cAns with _ | γ1 <;>
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
              rw [hmem] at hEq <;> cases hEq; rfl
          · split at hmem
            · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
              rcases cAns with _ | γ1
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq
              · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, pure_bind,
                  StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq; rfl
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              rw [hmem] at hEq; cases hEq; rfl
    · rcases r with _ | coins
      · simp only [StateT.run_bind, cacheCShifted, StateT.run_modify, pure_bind,
          StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
        obtain ⟨_, _, hmem⟩ := hmem
        rw [hmem] at hEq; cases hEq; rfl
      · simp only [StateT.run_bind, cacheCShifted, StateT.run_modify, pure_bind,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq; rfl
  startRecv_rs ctx P t γv σ Tn h :=
    hooksCKAShifted_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) l tStarH
      (fun k => ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k, rfl⟩)
      ctx P t γv σ Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ P old new h res hmem new' hEq := by
    dsimp only [hooksCKAShifted, HM] at hmem
    by_cases hcond : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
    · simp only [hcond, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨rAns, h₁⟩, _, hmem⟩ := hmem
      rcases rAns with _ | ⟨⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq
      · dsimp only at hmem
        split_ifs at hmem
        · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨cAns, h₂⟩, _, hmem⟩ := hmem
          rcases cAns with _ | γ1 <;>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
            rw [hmem] at hEq <;> cases hEq; exact ⟨rfl, rfl, rfl⟩
        · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨cAns, h₂⟩, _, hmem⟩ := hmem
          rcases cAns with _ | γ1
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq
          · simp only [setγPreShifted, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
  reveal_pres _ P vp h res hmem st hEq := by
    dsimp only [hooksCKAShifted, HM] at hmem
    rcases hγ : vp.γ with _ | γ0
    · simp only [hγ] at hmem
      split at hmem
      · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
        split at hmem <;>
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
          rw [hmem] at hEq <;> cases hEq; exact ⟨rfl, rfl, rfl⟩
      · simp only [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨γ?, h₁⟩, _, hmem⟩ := hmem
        rcases γ? with _ | γ <;>
          (dsimp only at hmem
           simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
           rw [hmem] at hEq; cases hEq)
        exact ⟨rfl, rfl, rfl⟩
    · simp only [hγ, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩

private theorem startRecv_hooksCKABucket_df_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [SampleableType CCoins] (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : Sig) (Tn : T) : (hooksCKABucket cka prng fs Δcka tL par).startRecv ctx P t γv σ Tn =
      (hooksCKA cka prng fs Δcka ⟨true, tL, if inStage2Bucket Δcka tL par t then t else t + 1⟩).startRecv
        ctx P t γv σ Tn := by
  apply StateT.ext; intro h
  dsimp only [hooksCKABucket, hooksCKA, HM]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.cache t with
  | none =>
    cases hb : inStage2Bucket Δcka tL par t
    · simp
    · simp; rfl
  | some pair =>
    rcases pair with ⟨Tc, Ik⟩
    by_cases hTc : Tc = Tn
    · simp [hTc]
    · cases hb : inStage2Bucket Δcka tL par t
      · simp [hTc]
      · simp [hTc]; rfl

private theorem localFsHooksOk_hooksCKABucket {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 Δcka : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (tL : Option ℕ) (par : Bool) : LocalFsHooksOk C ℓ B0 encT idOf
      (hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0)
        Δcka tL par) where
  startSend_ss := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).startSend_ss
  startRecv_rs ctx P t γv σ Tn h res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka _).startRecv_rs
      ctx P t γv σ Tn h res hmem γ' σ' rs hEq
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).commit_pres
  reveal_pres := (localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf Δcka ⟨true, tL, 0⟩).reveal_pres

private theorem localFsHooksOk_hooksPRNG {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (mo : Mode) :
    LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNG (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo) where
  startSend_ss _ _ t γ σv r h res hmem γ' T' σ' ss hEq := by
    dsimp only [hooksPRNG, HM] at hmem
    rcases r with _ | c
    · dsimp only at hmem
      rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨_, _⟩, _, hmem⟩ := hmem
      dsimp only at hmem
      rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
      rcases rAns with _ | ⟨_, _⟩
      · dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq
      · dsimp only at hmem
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq; rfl
    · dsimp only at hmem
      rw [StateT.run_bind, StateT.run_pure, pure_bind] at hmem
      dsimp only at hmem
      rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
      rcases rAns with _ | ⟨_, _⟩
      · dsimp only at hmem
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq
      · dsimp only at hmem
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq; rfl
  startRecv_rs ctx P t γ σv Tn h :=
    hooksPRNG_startRecv_rs (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) mo
      (fun k => ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k, rfl⟩)
      ctx P t γ σv Tn h
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ new _ res hmem new' hEq := by
    dsimp only [hooksPRNG, HM] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
  reveal_pres _ _ vp _ res hmem st hEq := by
    dsimp only [hooksPRNG, HM] at hmem
    split at hmem <;>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
      rw [hmem] at hEq <;> cases hEq; exact ⟨rfl, rfl, rfl⟩

private theorem localFsHooksOk_hooksPRNGBucketHybrid {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 Δbucket qepE : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) : LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNGBucketHybridGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) Δbucket qepE tL par t0) where
  startSend_ss ctx _ t γ σv r h res hmem _ _ _ ss hEq := by
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    dsimp only at hmem
    split at hmem
    · rw [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
      dsimp only at hmem
      rcases r with _ | coins
      · dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨_, _⟩, _, hmem⟩ := hmem
        dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
        rcases rAns with _ | ⟨_, _⟩
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; rfl
      · dsimp only at hmem
        rw [StateT.run_bind, StateT.run_pure, pure_bind] at hmem
        dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
        rcases rAns with _ | ⟨_, _⟩
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; rfl
    · rcases r with _ | coins
      · dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨_, _⟩, _, hmem⟩ := hmem
        dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
        rcases rAns with _ | ⟨_, _⟩
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; rfl
      · dsimp only at hmem
        rw [StateT.run_bind, StateT.run_pure, pure_bind] at hmem
        dsimp only at hmem
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨rAns, _⟩, _, hmem⟩ := hmem
        rcases rAns with _ | ⟨_, _⟩
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; rfl
  startRecv_rs _ _ t γ σv Tn h res hmem γ' σ' rs hEq := by
    have hInit : ∀ k, RSReachB maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver k) ∧
        ((fsAtomicB C ℓ encT idOf B0).initReceiver k).skippedKeys = [] := fun k =>
      ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps k, rfl⟩
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq; exact hInit _
    · split at hmem
      · split at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · split at hmem
          · split at hmem
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              rw [hmem] at hEq; cases hEq
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
              rw [hmem] at hEq; cases hEq; exact hInit _
          · split at hmem
            · rw [StateT.run_bind, mem_support_bind_iff] at hmem
              obtain ⟨⟨chAns, _⟩, _, hmem⟩ := hmem
              rcases chAns with _ | ⟨σOut, kOut⟩
              · dsimp only at hmem
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq
              · dsimp only at hmem
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq; exact hInit _
            · split at hmem
              · rw [StateT.run_bind, mem_support_bind_iff] at hmem
                obtain ⟨⟨kOut, _⟩, _, hmem⟩ := hmem
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq; exact hInit _
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
                rw [hmem] at hEq; cases hEq
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq
  fsSend_eq _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ := rfl
  commit_pres _ _ _ _ _ res hmem _ hEq := by
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
  reveal_pres ctx _ vp h res hmem st hEq := by
    dsimp only [hooksPRNGBucketHybridGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · split at hmem
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
        split at hmem
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
      · split at hmem
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
    · split at hmem
      · rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨cAns, _⟩, _, hmem⟩ := hmem
        rcases cAns with _ | σOut
        · dsimp only at hmem
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
          rw [hmem] at hEq; cases hEq
        · dsimp only at hmem
          simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hmem
          split at hmem
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
            rw [hmem] at hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
        rw [hmem] at hEq; cases hEq

private theorem localFsHooksOk_hooksPRNGBucketSplit {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 Δbucket qepE : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) : LocalFsHooksOk C ℓ B0 encT idOf
      (hooksPRNGBucketSplitGen (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) Δbucket qepE tL par gMain t0) := by
  have hHyb := localFsHooksOk_hooksPRNGBucketHybrid Dh encPt C ℓ B0 Δbucket qepE encT idOf tL par t0
  unfold hooksPRNGBucketSplitGen
  cases gMain
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hHyb.startSend_ss, hHyb.startRecv_rs, hHyb.fsSend_eq, hHyb.fsRecv_eq, hHyb.commit_pres, ?_⟩
    intro _ _ vp _ res hmem st hEq
    dsimp only [hooksPRNGBucketForgedHdrGen, HM] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq
    · split at hmem <;>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
        rw [hmem] at hEq <;> cases hEq; exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    refine ⟨hHyb.startSend_ss, ?_, hHyb.fsSend_eq, hHyb.fsRecv_eq, hHyb.commit_pres, hHyb.reveal_pres⟩
    intro _ _ t _ _ Tn h res hmem _ _ rs hEq
    dsimp only [hooksPRNGBucketMainGen, HM] at hmem
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
      rw [hmem] at hEq; cases hEq
      exact ⟨RSReachB.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
        (lChainPRG C.F) maxForwardJumps _, rfl⟩
    · split at hmem <;>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem <;>
        rw [hmem] at hEq <;> cases hEq

/-! ### Helper agreement lemmas for `hooksCKABucketParPaperC` and `redPRNGAuthDFPaperBucketSplitProg` -/

private theorem caseOpt_eval_eq {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.opt a)) (n : Expr O' Γ' b) (s : Expr O' (a :: Γ') b) (ρ : Env Γ') :
    (Expr.caseOpt e n s).eval ρ =
      match e.eval ρ with | none => n.eval ρ | some x => s.eval (.cons x ρ) := rfl

private theorem ckaStartRecvBucketParPaperC_eval_local {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [SampleableType CCoins] {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
    {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K} (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitR : fsInitReceiver = fs.initReceiver) (heqT : eqT = (· == ·))
    (B Δcka : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ'
      (@ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E))
    (ctxE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ'
      (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
        (.opt (.base CKASort.γ)) (.base .sig) (.base .ss) (.base .rs))))
    (pE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ' .bool)
    (tE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ' .nat)
    (γvE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ' (.opt (.base .γ)))
    (σE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ' (.base .sig))
    (tnE : Expr (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
      fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE) Γ' (.base .t))
    (ρ : Env Γ') (h : CKAState T I) (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party)
    (hh : hE.eval ρ = ckaHsEnc h) :
    ((hooksCKABucketParPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B Δcka (3 + Δcka) tL par).startRecv
        hE ctxE pE tE γvE σE tnE).eval ρ =
      Prod.map id ckaHsEnc <$>
        ((hooksCKABucket cka prng fs Δcka tL par).startRecv ctx P
          (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  let OO := ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp fsInitSender
    fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
  dsimp only [hooksCKABucketParPaperC, ckaStartRecvBucketParPaperAnsE, hooksCKABucket]
  simp only [eval_ret, pair_eval, letE_eval, hh, StateT.run_bind, StateT.run_get, pure_bind]
  set t : ℕ := tE.eval ρ
  set γv : Option Γ := γvE.eval ρ
  set σ : RSt := σE.eval ρ
  set Tn : T := tnE.eval ρ
  set ρ₁ := Env.cons
    (t := .prod (@ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) (.prod .nat (.prod (.opt (.base CKASort.γ))
        (.prod (.base CKASort.sig) (.base CKASort.t)))))
    (ckaHsEnc h, t, γv, σ, Tn) ρ
  change (pure ((Expr.caseOpt _ _ _).eval ρ₁, ckaHsEnc h) : TComp (CryptoGames.CKA.spec Γ CCoins T I) _) = _
  have hHonest : (Expr.caseOpt (.tget (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))) .none
        (.ite (Expr.op (O := OO) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1))))))
          (.some (.snd .v0)) .none)).eval ρ₁ =
      (match h.cache t with
        | some (Tc, Ik) => if Tc = Tn then some Ik else none
        | none => none) := by
    have hGet : (Expr.tget (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))).eval ρ₁ = h.cache t := rfl
    rw [caseOpt_eval_eq, hGet]
    rcases h.cache t with _ | ⟨Tc, Ik⟩
    · rfl
    · simp only [ρ₁, OO, ckaOps, heqT, Expr.eval, Expr.v0, Expr.v1, BEq.beq]
      by_cases hEq : Tc = Tn <;> simp [hEq]
  rw [caseOpt_eval_eq, hHonest]
  have hCond : (validGuessBucketParPaperE (O' := OO) (3 + Δcka) tL par (.fst (.snd (Expr.v0 (O := OO))))).eval ρ₁ =
      inStage2Bucket Δcka tL par t := by
    have hEq := validGuessBucketParPaperE_eval (O' := OO) (3 + Δcka) tL par (.fst (.snd (Expr.v0 (O := OO)))) ρ₁
    have ht₁ : (Expr.fst (.snd (Expr.v0 (O := OO)))).eval ρ₁ = t := rfl
    rw [ht₁] at hEq
    simpa [inStage2Bucket, inStage2BucketGen] using hEq
  rcases h.cache t with _ | ⟨Tc, Ik⟩
  · dsimp only
    rw [ite_eval, hCond]
    by_cases hAdm : inStage2Bucket Δcka tL par t = true
    · simp only [hAdm, ↓reduceIte]
      rcases γv with _ | γ
      · simp only [StateT.run_pure, map_pure]; rfl
      · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]
        congr 1; congr 1
        simp [ρ₁, ckaOps, hRecv, hPrngUp, hFsInitR, Expr.eval, Expr.v0, Expr.v1]
    · simp only [hAdm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]; rfl
  · dsimp only
    by_cases hEq : Tc = Tn
    · simp only [hEq, ↓reduceIte]
      rcases γv with _ | γ <;>
      · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]
        congr 1; congr 1
        simp [ρ₁, ckaOps, hRecv, hPrngUp, hFsInitR, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    · simp only [hEq, ↓reduceIte]
      rw [ite_eval, hCond]
      by_cases hAdm : inStage2Bucket Δcka tL par t = true
      · simp only [hAdm, ↓reduceIte]
        rcases γv with _ | γ
        · simp only [StateT.run_pure, map_pure]; rfl
        · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]
          congr 1; congr 1
          simp [ρ₁, ckaOps, hRecv, hPrngUp, hFsInitR, Expr.eval, Expr.v0, Expr.v1]
      · simp only [hAdm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]; rfl

private theorem hooksCKABucketParPaperC_agrees_local {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [SampleableType CCoins] {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
    {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K} (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (B Δcka : ℕ) (tL : Option ℕ) (par : Bool) {VROk : RS → Prop}
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngUp : prngUp = prng.up) (hFsInitS : fsInitSender = fs.initSender)
    (hFsInitR : fsInitReceiver = fs.initReceiver) (hFsSend : fsSend = fs.send)
    (hFsRecv : fsReceive = fs.receive) (heqT : eqT = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins)) (hInitR : ∀ k, VROk (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROk rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B) :
    HooksCAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      ckaHsEnc (fun _ => True) (HBoundedPost := fun _ => True) (VROk := VROk)
      (hooksCKABucketParPaperC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B Δcka (3 + Δcka) tL par)
      (hooksCKABucket cka prng fs Δcka tL par) where
  hBounded_post _ _ := trivial
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ hp :=
    ckaStartSendC_eval cka prng fs hSend hPrngUp hFsInitS hSampCCoins Δcka ⟨true, tL, 0⟩
      hE ctxE pE tE γE σE rE ρ h ctx P hh hp
  startSend_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_eval hE ctxE pE tE γvE σE tnE ρ h ctx P _ hh _ _ :=
    ckaStartRecvBucketParPaperC_eval_local cka prng fs hRecv hPrngUp hFsInitR heqT B Δcka tL par
      hE ctxE pE tE γvE σE tnE ρ h ctx P hh
  startRecv_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_vrOk ctx P t γ σ Tn h _ res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact hooksCKA_startRecv_rs cka prng fs Δcka _ hInitR ctx P t γ σ Tn h res hmem γ' σ' rs hEq
  fsSend_eval hE _ _ _ ssE hdrE mE _ ρ h _ _ _ hh _ _ := by
    simp [hooksCKABucketParPaperC, ckaFsSendC, hooksCKABucket, hooksCKA, ckaOps,
      hFsSend, hh, StateT.run_pure, Prod.map, Expr.eval]
  fsRecv_eval hE _ _ _ rsE hdrE eE _ ρ h _ _ _ _ hVR hh _ _ _ := by
    simp only [hooksCKABucketParPaperC, ckaFsRecvC, hooksCKABucket, hooksCKA, eval_ret,
      ckaOps, hFsRecv, hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval]
    congr 2
    rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨rs', i, m⟩
    · rfl
    · simp [Nat.min_eq_left (hFsB _ _ _ _ _ _ hVR hrc)]
  fsRecv_bounded _ _ _ _ _ _ _ _ _ _ _ := trivial
  commit_eval hE ctxE pE oldE newE ρ h ctx P old new _ hh _ hp hold hnew :=
    ckaCommitC_eval cka prng fs Δcka ⟨true, tL, 0⟩ hE ctxE pE oldE newE ρ h ctx P old new hh hp hold hnew
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ hp hvp :=
    ckaRevealC_eval cka prng fs Δcka ⟨true, tL, 0⟩ hE ctxE pE vpE ρ h ctx P vp hh hp hvp

private theorem mem_support_withWinEpDF_raw {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {St Msg Coins C S' : Type} (ctEpoch : C → ℕ) (hasWin : S' → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S' (TComp TSpec)))
    (q : (unifSpec + specDF St Msg Coins C).Domain)
    (s : S') (winEp : Option ℕ) (u : (unifSpec + specDF St Msg Coins C).Range q) (s₁ : S') (winEp₁ : Option ℕ)
    (hmem : (u, (s₁, winEp₁)) ∈ support ((withWinEpDF ctEpoch hasWin impl q).run (s, winEp))) :
    (u, s₁) ∈ support ((impl q).run s) := by
  unfold withWinEpDF at hmem
  dsimp only [StateT.run_mk] at hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨r', s'⟩, hr, hp⟩ := hmem
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, _⟩
  exact hr

private theorem rdecDF_splitHandle_fst_eval_local {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType K] {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
    {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K} (hDefaultE : defaultE = default)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) (cfg : Config M)
    (hCfg : ConfigECAgrees (bucketParPaperAuthCfgEC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) Δbucket tL par) cfg)
    (hCfgWin : cfg.deliverWin = false) (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    {m : ℕ} {VROk : RS → Prop} (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0))
    (es : EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I)) (winEp : Option ℕ)
    (q : (specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t v, (es.g.st P).vR t = some v → VROk v) :
    ((fun p => ((ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).rdec q p.1, p.2.1)) <$>
      ((redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka Δbucket qep maxSkip tL par gMain t0).handle).eval
        (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp)
          (.cons ((ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc q) .nil))) =
      Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
        ((implEDFPaperBucketRaw (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0)
          (2 + Δcka) qep maxSkip cfg) (.inr q)).run es := by
  let OOev := prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
  let pbEsTyEv := @prngBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
  let hkC := hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t0
  let hk := hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0
  let cfgC := bucketParPaperAuthCfgEC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) Δbucket tL par
  let splitH := (redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
    L B Δcka Δbucket qep maxSkip tL par gMain t0).handle
  let ρ₀ : Env [.prod pbEsTyEv (.opt .nat), ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E] :=
    .cons (esEnc prngVpEnc prngBucketHsEnc es, winEp)
      (.cons ((ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc q) .nil)
  have hPaperFst : ((fun p => ((ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).rdec q p.1, p.2.1)) <$>
        (bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀) =
      Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
        ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxSkip cfg) (.inr q)).run es := by
    have hPaper := congrArg (Functor.map (Prod.map id Prod.fst))
      (rdecDF_bucketHandleDFPaperC_eval hDefaultE prngBucketHsEnc
        (prngBucketHBoundedStep L (m + 1)) hkC hk hHk L (2 + Δcka) qep maxSkip cfgC cfg hCfg
        hCfgWin heqT heqM heqE .v0 .v1 ρ₀ es winEp q hHB hBound hVR rfl rfl)
    simp only [Functor.map_map, Prod.map, id_eq] at hPaper
    refine hPaper.trans ?_
    unfold implEDFPaperBucket withWinEpDF
    simp only [StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]
  rcases q with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · have hL : splitH.eval ρ₀ =
        (bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀ := by
      dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, bucketHandleDFPaperC,
        bucketHandleDFByCorrC, hkC, cfgC]
      rw [eval_bind_ret, eval_bind_ret]
      have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
          (esEnc prngVpEnc prngBucketHsEnc es, winEp, (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc
             (.inl (.inl (.inl (.inl (.inl (P, msg, r))))))) := rfl
      rw [h0, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inl rfl, eval_caseSum_inl rfl]
    exact (congrArg _ hL).trans hPaperFst
  · have hL : splitH.eval ρ₀ =
        (bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀ := by
      dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, bucketHandleDFPaperC,
        bucketHandleDFByCorrC, hkC, cfgC]
      rw [eval_bind_ret, eval_bind_ret]
      have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
          (esEnc prngVpEnc prngBucketHsEnc es, winEp, (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc
             (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) := rfl
      rw [h0, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inl rfl, eval_caseSum_inr rfl,
        eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inl rfl, eval_caseSum_inr rfl]
    exact (congrArg _ hL).trans hPaperFst
  · have hL : splitH.eval ρ₀ =
        (bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀ := by
      dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, bucketHandleDFPaperC,
        bucketHandleDFByCorrC, hkC, cfgC]
      rw [eval_bind_ret, eval_bind_ret]
      have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
          (esEnc prngVpEnc prngBucketHsEnc es, winEp, (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc
             (.inl (.inl (.inl (.inr (P, c)))))) := rfl
      rw [h0, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl,
        eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
        eval_caseSum_inr rfl]
    exact (congrArg _ hL).trans hPaperFst
  · dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen]
    rw [eval_bind_ret]
    have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
        (esEnc prngVpEnc prngBucketHsEnc es, winEp,
         (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc (.inl (.inl (.inr (P, c))))) := rfl
    rw [h0]; clear h0
    rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl, eval_bind]
    have hVpEnc : @vpTblEnc KC Γ CCoins T I KR RSt K SS RS M E
          (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) = prngVpEnc := rfl
    rw [injectEC_eval prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) hkC hk hHk
      L (2 + Δcka) qep cfgC cfg hCfg heqT heqE _ _ _ es P c hHB hBound (hVR P) rfl rfl, hVpEnc]
    change _ = Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$> (injectE hk (2 + Δcka) qep cfg (P, c)).run es
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    refine bind_congr fun ⟨out, es'⟩ => ?_
    have hOut : (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).rdec
          (.inl (.inl (.inr (P, c)))) (.inl (.inl (.inr (Option.map smRrEnc out)))) = out := by
      rcases out with _ | (_ | ⟨m1, i1, m2⟩) <;> rfl
    rw [eval_ret, pure_bind, pair_eval, pair_eval]
    exact congrArg pure (Prod.ext hOut rfl)
  · have hL : splitH.eval ρ₀ =
        (bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀ := by
      dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, bucketHandleDFPaperC,
        bucketHandleDFByCorrC, hkC, cfgC, hooksPRNGBucketSplitPaperC]
      rw [eval_bind_ret, eval_bind_ret]
      have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
          (esEnc prngVpEnc prngBucketHsEnc es, winEp,
           (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc (.inl (.inr P))) := rfl
      rw [h0, eval_caseSum_inl rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl]
    exact (congrArg _ hL).trans hPaperFst
  · dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen]
    rw [eval_bind_ret]
    have h0 : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
        (esEnc prngVpEnc prngBucketHsEnc es, winEp,
         (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc (.inr (P, c, c'))) := rfl
    rw [h0]; clear h0
    rw [eval_caseSum_inr rfl, eval_bind]
    have hVpEnc : @vpTblEnc KC Γ CCoins T I KR RSt K SS RS M E
          (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) = prngVpEnc := rfl
    rw [deliverForgeEC_eval prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) hkC hk hHk
      L (2 + Δcka) qep cfgC cfg hCfg heqT heqE _ _ _ es P c c' hHB hBound (hVR P) rfl rfl, hVpEnc]
    change _ = Prod.map id (esEnc prngVpEnc prngBucketHsEnc) <$>
      (deliverForgeE hk (2 + Δcka) qep cfg (P, c, c')).run es
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    refine bind_congr fun ⟨out, es'⟩ => ?_
    have hOut : (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).rdec
          (.inr (P, c, c')) (.inr (Option.map smRrEnc out)) = out := by
      rcases out with _ | (_ | ⟨m1, i1, m2⟩) <;> rfl
    rw [eval_ret, pure_bind, pair_eval, pair_eval]
    exact congrArg pure (Prod.ext hOut rfl)

/-! ### Shallow `DslRedWFit` proofs for the 6 CKA / PRNG `Prog` families -/

private theorem fsAtomicB_receive_le_B0 {Pt : Type} (C : Crypto) (ℓ q : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {rs rs' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hdr : Header Pt} {e : ℕ × LibsignalCiphertextWithSalt32} {i : ℕ} {m : LibsignalMsgPublicPart × Plain ℓ}
    (hVR : RSReach maxForwardJumps q rs)
    (hrec : (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).receive rs hdr e = some (rs', i, m)) :
    i ≤ (q + 1) * (maxForwardJumps + 1) := by
  dsimp only [fsAtomicB, fsAtomic] at hrec
  have hrsTake : RSReach maxForwardJumps q
      { rs with skippedKeys := rs.skippedKeys.take ((q + 1) * (maxForwardJumps + 1)) } :=
    ⟨hVR.1, fun kv hkv => hVR.2 kv (List.mem_of_mem_take hkv)⟩
  exact (RSReach.receive ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps q hrsTake hrec).1

private theorem initCKARaw_localVPInv {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (mo : Mode)
    {es₀ : EState (VP (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt)) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) (CKAState Pt Pt)}
    (hes₀ : es₀ ∈ support (initCKARaw (M := LibsignalMsgPublicPart × Plain ℓ)
        (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo false)) :
    ∀ P, LocalVPInv 0 (es₀.g.st P) := by
  unfold initCKARaw at hes₀
  rw [mem_support_bind_iff] at hes₀
  obtain ⟨_, _, hes₀⟩ := hes₀
  rw [mem_support_bind_iff] at hes₀
  obtain ⟨_, _, hes₀⟩ := hes₀
  simp only [support_pure, Set.mem_singleton_iff] at hes₀
  subst hes₀
  exact LocalVPInv.init_mkParties C ℓ B0 encT idOf _ _ _ _

private theorem initCKAShiftedRaw_localVPInv_and_inv {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 q l : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {es₀ : EState (VP (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt)) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
      (CKAStateShifted (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt Pt)}
    (hes₀ : es₀ ∈ support (initCKAShiftedRaw (CCoins := BitVec 256) (M := LibsignalMsgPublicPart × Plain ℓ)
        (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam l false)) :
    SMEngineInv (q + 1) q q es₀.g ∧
    SMVRInv (RSReach maxForwardJumps) q q es₀.g ∧
    (∀ P, LocalVPInv 0 (es₀.g.st P)) := by
  unfold initCKAShiftedRaw at hes₀
  rw [mem_support_bind_iff] at hes₀
  obtain ⟨kr, _, hes₀⟩ := hes₀
  rw [mem_support_bind_iff] at hes₀
  obtain ⟨_, _, hes₀⟩ := hes₀
  simp only [support_pure, Set.mem_singleton_iff] at hes₀
  subst hes₀
  have hVP := LocalVPInv.init_mkParties C ℓ B0 encT idOf
    (none : Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt)) none
    ((rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam).1
    ((rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam).2
  refine ⟨SMEngineInv.init _ false (Nat.le_refl _)
    (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)), fun P ep rs hrs => ?_, hVP⟩
  rw [Nat.sub_self]
  exact ((hVP P).vr_reach ep rs hrs).1

private theorem initPRNGRaw_localVPInv {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (mo : Mode)
    {es₀ : EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (Option (BitVec 256))
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) (PRNGState Pt (BitVec 256) (BitVec 256))}
    (hes₀ : es₀ ∈ support (initPRNGRaw (M := LibsignalMsgPublicPart × Plain ℓ)
        (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam mo false)) :
    ∀ P, LocalVPInv 0 (es₀.g.st P) := by
  unfold initPRNGRaw at hes₀
  simp only [mem_support_bind_iff] at hes₀
  obtain ⟨kc, _, ⟨step, h₀⟩, _, hes₀⟩ := hes₀
  rcases step with _ | ⟨σv, k⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hes₀
    subst hes₀
    exact LocalVPInv.init_abortedParties _ _
  · simp only [support_pure, Set.mem_singleton_iff] at hes₀
    subst hes₀
    exact LocalVPInv.init_mkParties C ℓ B0 encT idOf _ _ _ _

private theorem initPRNGBucketRaw_localVPInv {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (ℓ B0 Δbucket : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ)
    {es₀ : EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (Option (BitVec 256))
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
      (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
      (PRNGBucketState Pt (BitVec 256) (BitVec 256) Pt)}
    (hes₀ : es₀ ∈ support (initPRNGBucketRaw (M := LibsignalMsgPublicPart × Plain ℓ)
        (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT idOf B0) lam Δbucket tL par t0
        false)) :
    ∀ P, LocalVPInv 0 (es₀.g.st P) := by
  unfold initPRNGBucketRaw at hes₀
  simp only [mem_support_bind_iff] at hes₀
  obtain ⟨kc, _, ⟨step, h₀⟩, _, hes₀⟩ := hes₀
  rcases step with _ | ⟨σv, k⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hes₀
    subst hes₀
    exact LocalVPInv.init_abortedParties _ _
  · simp only [support_pure, Set.mem_singleton_iff] at hes₀
    subst hes₀
    exact LocalVPInv.init_mkParties C ℓ B0 encT idOf _ _ _ _

section DslRedWFitProgs
variable {ℓ w n qep q : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "ckaIf" =>
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation "prngIf" =>
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation "ckaCd" =>
  ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Shared support-invariant lift from an abstract state-monad step to `DslRedWFit`. -/
private theorem dslRedWFit_sm_paper_core {S : Sig} {O : Ops S} {ι : Type} {Tspec : OracleSpec.{0, 0} ι}
    {If : Iface S (unifSpec + Tspec)} {Cd : GameCodec S (Fig8DFG Pt ℓ)}
    {R0 : CostedReduction O If (Fig8DFG Pt ℓ) Cd .unit .unit .bool .bool}
    {σE : Type} (encS : σE → R0.σ.denote) (inv : ℕ → σE → Prop) (initRaw : OracleComp (unifSpec + Tspec) σE)
    (hInitEq : R0.init.eval (.cons () .nil) = (fun es₀ => ((), encS es₀)) <$> initRaw)
    (hInitInv : ∀ es₀ ∈ support initRaw, inv q es₀) (stepRaw : ∀ (t : (Fig8DFG Pt ℓ).Domain),
      StateT σE (OracleComp (unifSpec + Tspec)) ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t)))
    (hStepEq : ∀ k < q, ∀ t, dfQueryFit Pt ℓ n t → ∀ es, inv (k + 1) es → (R0.impl (.inr t)).run (encS es) =
        (@id ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t) × R0.σ.denote) ∘ Prod.map id encS) <$>
          (stepRaw t).run es)
    (hStepInv : ∀ k < q, ∀ t, dfQueryFit Pt ℓ n t → ∀ es, inv (k + 1) es →
      ∀ ans es', (ans, es') ∈ support ((stepRaw t).run es) →
      sharedWF_df Pt ℓ w n q t ans ∧ inv k es') :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R0 := by
  refine dslRedWFit_of_supportInv (sharedWF_df_default ℓ w n q) (fun k sR => ∃ es, sR = encS es ∧ inv k es) ?_ ?_
  · intro p hp; erw [hInitEq, support_map] at hp
    obtain ⟨es₀, hes₀, rfl⟩ := hp; exact ⟨es₀, rfl, hInitInv es₀ hes₀⟩
  · intro k hkLt t ht sR ⟨es, hsR, hI⟩ p hp
    rw [hsR, hStepEq k hkLt t ht es hI, support_map] at hp
    obtain ⟨⟨ans, es'⟩, hmem, rfl⟩ := hp
    obtain ⟨hWF, hI'⟩ := hStepInv k hkLt t ht es hI ans es' hmem
    exact ⟨hWF, es', rfl, hI'⟩

private theorem dslRedWFit_redCKAAuthDFPaperProg {qepE : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (tL : Option ℕ) (tStar : ℕ) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFPaperProg (q + 1) B0 1 qepE maxForwardJumps tL tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ckaIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let mo : Mode := ⟨true, tL, tStar⟩; let hk := hooksCKA cka prng fs 1 mo
  have hOk := localFsHooksOk_hooksCKA Dh encPt C ℓ B0 encT idOf 1 mo; have hVRHk := hOk.vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  refine dslRedWFit_sm_paper_core (esEnc ckaVpEnc ckaHsEnc) (fun k es => SMEngineInv (q + 1) q k es.g ∧ SMVRInv (RSReach maxForwardJumps) q k es.g ∧ ∀ P, LocalVPInv (q - k) (es.g.st P))
    (initCKARaw cka prng fs lam mo false) ?_ ?_
    (fun t => implEDFPaper hk (2 + 1) qepE maxForwardJumps mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit := initCKAEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive)
      (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·))
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl mo (.bool false) (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFPaperProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]; simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro es₀ hes₀
    exact ⟨(initCKARaw_inv cka prng fs lam mo false le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
      initCKARaw_vrInv (B := q) (qAdv := q) cka prng fs lam mo false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀,
      Nat.sub_self q ▸ initCKARaw_localVPInv Dh encPt C ℓ B0 encT idOf lam mo hes₀⟩
  · intro k hkLt t _ es ⟨hInv, hVR, _⟩
    have hHk := hooksCKAC_agrees_vr (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
      (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
      (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs B0 1 mo rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun k0 => hVRHk.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → RSReach maxForwardJumps q v :=
      fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFPaper_eval rfl ckaHsEnc (fun _ => True) (hooksCKAC B0 1 mo) hk hHk (q + 1) (2 + 1) qepE maxForwardJumps
        (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc ckaVpEnc ckaHsEnc es) (.cons ((ckaCd).qenc t) .nil)) es t trivial hInv.toBoundedEngine hVRB rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaper_inv hk mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFPaper_vrInv hk hVRHk mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redCKAAuthDFShiftedPaperGenProg {Δcka qepE l tStarH tStar : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qepE maxForwardJumps l tStarH tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ckaIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let mo : Mode := ⟨true, some (l - 1), tStar⟩; let hk := hooksCKAShifted cka prng fs l tStarH
  have hOk := localFsHooksOk_hooksCKAShifted Dh encPt C ℓ B0 l tStarH encT idOf; have hVRHk := hOk.vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  refine dslRedWFit_sm_paper_core (esEnc ckaVpEnc CryptoGames.SM.Construction.ckaShiftedHsEnc) (fun k es => SMEngineInv (q + 1) q k es.g ∧ SMVRInv (RSReach maxForwardJumps) q k es.g ∧ ∀ P, LocalVPInv (q - k) (es.g.st P))
    (initCKAShiftedRaw prng fs lam l false) ?_ ?_
    (fun t => implEDFShiftedPaperGen (decide (Δcka = 0)) l hk (2 + Δcka) qepE maxForwardJumps tStar mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit := initCKAShiftedEStateC_eval (ckaInitA := cka.initA) (ckaInitB := cka.initB)
      (ckaSend := cka.send) (ckaReceive := cka.receive) (fsSend := fs.send) (fsReceive := fs.receive)
      (eqT := (· == ·)) (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKC := ($ᵗ (BitVec 256))) (sampCCoins := ($ᵗ (BitVec 256)))
      (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256))) prng fs rfl rfl rfl rfl rfl l (.bool false) (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFShiftedPaperGenProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]; simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro es₀ hes₀
    obtain ⟨hInv₀, hVR₀, hVP₀⟩ := initCKAShiftedRaw_localVPInv_and_inv encPt C ℓ B0 q l encT idOf lam hes₀
    exact ⟨hInv₀, hVR₀, Nat.sub_self q ▸ hVP₀⟩
  · intro k hkLt t _ es ⟨hInv, hVR, _⟩
    have hHk := hooksCKAShiftedC_agrees_vr (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
      (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
      (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs B0 l tStarH rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun k0 => hVRHk.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → RSReach maxForwardJumps q v :=
      fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFShiftedPaper_eval (decide (Δcka = 0)) rfl CryptoGames.SM.Construction.ckaShiftedHsEnc (fun _ => True)
        (hooksCKAShiftedC B0 l tStarH) hk hHk (q + 1) l (2 + Δcka) qepE maxForwardJumps tStar
        (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc ckaVpEnc CryptoGames.SM.Construction.ckaShiftedHsEnc es) (.cons ((ckaCd).qenc t) .nil)) es t trivial hInv.toBoundedEngine hVRB rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFShiftedPaperGen_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFShiftedPaper_inv (decide (Δcka = 0)) hk l mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFShiftedPaper_vrInv (decide (Δcka = 0)) hk hVRHk l mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redCKAAuthDFPaperBucketProg {qepE : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (tL : Option ℕ) (par : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redCKAAuthDFPaperBucketProg (q + 1) B0 1 qepE maxForwardJumps tL par :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ckaIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let hk := hooksCKABucket cka prng fs 1 tL par; let cfg := bucketAuthCfg (Msg := LibsignalMsgPublicPart × Plain ℓ) 1 tL par
  have hOk := localFsHooksOk_hooksCKABucket Dh encPt C ℓ B0 1 encT idOf tL par; have hVRHk := hOk.vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  refine dslRedWFit_sm_paper_core (Prod.map (esEnc ckaVpEnc ckaHsEnc) id) (fun k p => SMEngineInv (q + 1) q k p.1.g ∧ SMVRInv (RSReach maxForwardJumps) q k p.1.g ∧ ∀ P, LocalVPInv (q - k) (p.1.g.st P))
    ((fun es₀ => (es₀, (none : Option ℕ))) <$> initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false) ?_ ?_
    (fun t => implEDFPaperBucket hk (2 + 1) qepE maxForwardJumps cfg (.inr t)) ?_ ?_
  · have hInit := initCKAEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive)
      (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·))
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl ⟨true, tL, 0⟩ (.bool false) (.cons (t := .unit) () .nil)
    dsimp only [redCKAAuthDFPaperBucketProg, redCKAAuthDFPaperBucketProgGen, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]
    simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]
    exact bind_congr fun _ => rfl
  · intro p hp; rw [support_map] at hp; obtain ⟨es₀, hes₀, rfl⟩ := hp
    exact ⟨(initCKARaw_inv cka prng fs lam ⟨true, tL, 0⟩ false le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
      initCKARaw_vrInv (B := q) (qAdv := q) cka prng fs lam ⟨true, tL, 0⟩ false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀,
      Nat.sub_self q ▸ initCKARaw_localVPInv Dh encPt C ℓ B0 encT idOf lam ⟨true, tL, 0⟩ hes₀⟩
  · intro k hkLt t _ ⟨es, winEp⟩ ⟨hInv, hVR, _⟩
    have hHk := hooksCKABucketParPaperC_agrees_local (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
      (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
      (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs B0 1 tL par rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun k0 => hVRHk.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → RSReach maxForwardJumps q v :=
      fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_bucketHandleDFPaperC_eval rfl ckaHsEnc (fun _ => True) (hooksCKABucketParPaperC B0 1 (3 + 1) tL par) hk hHk
        (q + 1) (2 + 1) qepE maxForwardJumps (bucketParPaperAuthCfgEC (3 + 1) tL par) cfg (bucketParPaperAuthCfgEC_agrees 1 tL par)
        rfl rfl rfl rfl .v0 .v1 (.cons (esEnc ckaVpEnc ckaHsEnc es, winEp) (.cons ((ckaCd).qenc t) .nil))
        es winEp t trivial hInv.toBoundedEngine hVRB rfl rfl)
  · intro k hkLt t ht ⟨es, winEp⟩ ⟨hInv, hVR, hVP⟩ ans ⟨es', winEp'⟩ hmem
    have hmemRaw := mem_support_withWinEpDF_raw (fun c : Fig8C Pt => c.1.1) (fun s => s.g.win)
      (implEDFPaperBucketRaw hk (2 + 1) qepE maxForwardJumps cfg) (.inr t) es winEp ans es' winEp' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaperBucketRaw_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl cfg t ht es hVP hmemRaw
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaperBucketRaw_inv hk cfg es t hInv (ans, es') hmemRaw,
      implEDFPaperBucketRaw_vrInv hk hVRHk cfg es t hInv hVR (ans, es') hmemRaw, hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFPaperProg {qepE : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (tL : Option ℕ) (tStar : ℕ) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFPaperProg (q + 1) B0 1 qepE maxForwardJumps tL tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) prngIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let mo : Mode := ⟨true, tL, tStar⟩; let hk := hooksPRNG cka prng fs mo
  have hOk := localFsHooksOk_hooksPRNG Dh encPt C ℓ B0 encT idOf mo; have hVRHk := hOk.vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  refine dslRedWFit_sm_paper_core (esEnc prngVpEnc prngHsEnc) (fun k es => SMEngineInv (q + 1) q k es.g ∧ SMVRInv (RSReach maxForwardJumps) q k es.g ∧ ∀ P, LocalVPInv (q - k) (es.g.st P))
    (initPRNGRaw cka prng fs lam mo false) ?_ ?_
    (fun t => implEDFPaper hk (2 + 1) qepE maxForwardJumps mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit := initPRNGEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prng.init)
      (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·))
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampCCoins := ($ᵗ (BitVec 256)))
      (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256))) cka prng fs rfl rfl rfl rfl rfl rfl mo (.bool false) (.cons (t := .unit) () .nil)
    dsimp only [redPRNGAuthDFPaperProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]; simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro es₀ hes₀
    exact ⟨(initPRNGRaw_inv cka prng fs lam mo false le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
      initPRNGRaw_vrInv (B := q) (qAdv := q) cka prng fs lam mo false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀,
      Nat.sub_self q ▸ initPRNGRaw_localVPInv Dh encPt C ℓ B0 encT idOf lam mo hes₀⟩
  · intro k hkLt t _ es ⟨hInv, hVR, _⟩
    have hHk := hooksPRNGC_agrees_vr (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
      (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
      (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs B0 mo rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun k0 => hVRHk.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → RSReach maxForwardJumps q v :=
      fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFPaper_eval rfl prngHsEnc (fun _ => True) (hooksPRNGC B0 mo) hk hHk (q + 1) (2 + 1) qepE maxForwardJumps
        (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc prngVpEnc prngHsEnc es) (.cons ((ckaCd).qenc t) .nil)) es t trivial hInv.toBoundedEngine hVRB rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFPaper_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFPaper_inv hk mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFPaper_vrInv hk hVRHk mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFShiftedPaperGenProg {Δcka qepE l tStar : ℕ} {authH : Bool}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qepE maxForwardJumps l tStar authH :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) prngIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩; let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let hk := hooksPRNG cka prng fs moH
  have hOk := localFsHooksOk_hooksPRNG Dh encPt C ℓ B0 encT idOf moH; have hVRHk := hOk.vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  refine dslRedWFit_sm_paper_core (esEnc prngVpEnc prngHsEnc) (fun k es => SMEngineInv (q + 1) q k es.g ∧ SMVRInv (RSReach maxForwardJumps) q k es.g ∧ ∀ P, LocalVPInv (q - k) (es.g.st P))
    (initPRNGRaw cka prng fs lam moH false) ?_ ?_
    (fun t => implEDFShiftedPaperGen (!authH) l hk (2 + Δcka) qepE maxForwardJumps tStar mo.cfg mo.policy (.inr t)) ?_ ?_
  · have hInit := initPRNGEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prng.init)
      (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·))
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampCCoins := ($ᵗ (BitVec 256)))
      (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256))) cka prng fs rfl rfl rfl rfl rfl rfl moH (.bool false) (.cons (t := .unit) () .nil)
    dsimp only [redPRNGAuthDFShiftedPaperGenProg, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
    rw [eval_bind, hInit, bind_map_left]; simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
    exact bind_congr fun _ => rfl
  · intro es₀ hes₀
    exact ⟨(initPRNGRaw_inv cka prng fs lam moH false le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀).1,
      initPRNGRaw_vrInv (B := q) (qAdv := q) cka prng fs lam moH false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀,
      Nat.sub_self q ▸ initPRNGRaw_localVPInv Dh encPt C ℓ B0 encT idOf lam moH hes₀⟩
  · intro k hkLt t _ es ⟨hInv, hVR, _⟩
    have hHk := hooksPRNGC_agrees_vr (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
      (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
      (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
      cka prng fs B0 moH rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun k0 => hVRHk.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → RSReach maxForwardJumps q v :=
      fun P t₀ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₀ v hv)
    exact ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm).trans
      (rdecDF_implECDFShiftedPaper_eval (!authH) rfl prngHsEnc (fun _ => True) (hooksPRNGC B0 moH) hk hHk
        (q + 1) l (2 + Δcka) qepE maxForwardJumps tStar (modeCfgEC _ mo) mo.cfg (modeCfgEC_agrees mo) rfl rfl rfl mo.policy .v0 .v1
        (.cons (esEnc prngVpEnc prngHsEnc es) (.cons ((ckaCd).qenc t) .nil)) es t trivial hInv.toBoundedEngine hVRB rfl rfl)
  · intro k hkLt t ht es ⟨hInv, hVR, hVP⟩ ans es' hmem
    obtain ⟨hWF, hVP'⟩ := implEDFShiftedPaperGen_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl mo.cfg mo.policy t ht es hVP hmem
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨hWF, implEDFShiftedPaper_inv (!authH) hk l mo.cfg mo.policy es t hInv (ans, es') hmem,
      implEDFShiftedPaper_vrInv (!authH) hk hVRHk l mo.cfg mo.policy es t hInv hVR (ans, es') hmem, hVP'⟩

private theorem dslRedWFit_redPRNGAuthDFPaperBucketSplitProg {qepE t0 : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qepE maxForwardJumps tL par gMain t0 :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) prngIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) := by
  intro B0; let cka := dhSchemeFb Dh; let prng := rootPRNG C.F encPt; let fs := fsAtomicB C ℓ encT idOf B0
  let hk := hooksPRNGBucketSplitGen cka prng fs (3 + 1) qepE tL par gMain t0
  let cfg := bucketAuthCfg (Msg := LibsignalMsgPublicPart × Plain ℓ) 1 tL par
  have hOk := localFsHooksOk_hooksPRNGBucketSplit Dh encPt C ℓ B0 (3 + 1) qepE encT idOf tL par gMain t0
  have hVRHkHyb := (localFsHooksOk_hooksPRNGBucketHybrid Dh encPt C ℓ B0 (3 + 1) qepE encT idOf tL par t0).vrInv
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)) (lChainPRG C.F) maxForwardJumps
  have hVRHk := hooksPRNGBucketSplit_vrInv cka prng fs 1 qepE tL par gMain t0 hVRHkHyb hInitR
  refine dslRedWFit_of_supportInv (sharedWF_df_default ℓ w n q)
    (fun k sR => ∃ es winEp, sR = (esEnc prngVpEnc prngBucketHsEnc es, winEp) ∧
      prngBucketHBoundedStep (q + 1) k es.h ∧ SMEngineInv (q + 1) q k es.g ∧
      SMVRInv (RSReach maxForwardJumps) q k es.g ∧ ∀ P, LocalVPInv (q - k) (es.g.st P)) ?_ ?_
  · intro p hp
    have hInit := initPRNGBucketHybridEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prng.init)
      (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·))
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt))
      cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl (q + 1) (3 + 1) tL par t0 (.bool false) (.cons (t := .unit) () .nil)
    have hInitEq : ((redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qepE maxForwardJumps tL par gMain t0 :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) prngIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).init.eval (.cons () .nil)) =
        (fun es₀ => ((), (esEnc prngVpEnc prngBucketHsEnc es₀, none))) <$> initPRNGBucketRaw cka prng fs lam (3 + 1) tL par t0 false := by
      dsimp only [redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps]
      rw [eval_bind, hInit, bind_map_left]; simp only [eval_ret, Expr.eval, map_eq_bind_pure_comp, Function.comp_def]
      exact bind_congr fun _ => rfl
    erw [hInitEq, support_map] at hp; obtain ⟨es₀, hes₀, rfl⟩ := hp
    obtain ⟨hInv₀, _, hHB₀⟩ := initPRNGBucketRaw_inv cka prng fs lam (3 + 1) tL par t0 false le_rfl le_rfl (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀
    exact ⟨es₀, none, rfl, hHB₀, hInv₀,
      initPRNGBucketRaw_vrInv (B := q) (qAdv := q) cka prng fs lam (3 + 1) tL par t0 false (fun k => hVRHkHyb.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀,
      Nat.sub_self q ▸ initPRNGBucketRaw_localVPInv Dh encPt C ℓ B0 (3 + 1) encT idOf lam tL par t0 hes₀⟩
  · intro k hkLt t ht sR ⟨es, winEp, hsR, hHB, hInv, hVR, hVP⟩ p hp
    let R0 : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) prngIf (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 qepE maxForwardJumps tL par gMain t0
    have hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep (q + 1) (k + 1))
        (HBoundedPost := prngBucketHBoundedStep (q + 1) k) (VROk := RSReach maxForwardJumps q)
        (hooksPRNGBucketSplitPaperC (ckaInitA := cka.initA) (ckaInitB := cka.initB)
          (ckaSend := cka.send) (ckaReceive := cka.receive) (prngInit := prng.init) (prngUp := prng.up)
          (fsInitSender := fs.initSender) (fsInitReceiver := fs.initReceiver) (fsSend := fs.send) (fsReceive := fs.receive)
          (eqT := (· == ·)) (eqI := (· == ·)) (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
          (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
          (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
          (q + 1) B0 (3 + 1) qepE tL par gMain t0) hk :=
      hooksPRNGBucketSplitPaperC_agrees_vr (ckaInitA := cka.initA) (ckaInitB := cka.initB) (prngInit := prng.init)
        (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
        (lam := lam) (defaultE := (0, default)) (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt))
        cka prng fs (q + 1) B0 (3 + 1) qepE tL par gMain t0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun k0 => hVRHkHyb.mono (Nat.zero_le q) (hInitR k0)) (fun _ _ _ _ _ _ hVR0 hrec => fsAtomicB_receive_le_B0 C ℓ q encT idOf hVR0 hrec)
    have hVRB : ∀ P t₁ v, (es.g.st P).vR t₁ = some v → RSReach maxForwardJumps q v :=
      fun P t₁ v hv => hVRHk.mono (Nat.sub_le q (k + 1)) (hVR P t₁ v hv)
    have hStepEq := rdecDF_splitHandle_fst_eval_local rfl cka prng fs (q + 1) B0 1 (3 + 1) qepE maxForwardJumps tL par gMain t0 cfg
      (bucketParPaperAuthCfgEC_agrees 1 tL par) rfl rfl rfl rfl hHk es winEp t hHB hInv.toBoundedEngine hVRB
    have hRunEq : (R0.impl (.inr t)).run sR =
        (@id ((unifSpec + Fig8DFG Pt ℓ).Range (.inr t) × R0.σ.denote) ∘ fun q0 => ((ckaCd).rdec t q0.1, q0.2)) <$>
          (R0.handle).eval (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((ckaCd).qenc t) .nil)) :=
      (congrArg (fun s => (R0.impl (.inr t)).run s) hsR).trans ((bind_congr fun _ => rfl).trans (map_eq_bind_pure_comp _ _ _).symm)
    rw [hRunEq, support_map] at hp; obtain ⟨q0, hq0, hpEq⟩ := hp
    have hp1 : ((ckaCd).rdec t q0.1, q0.2.1) ∈ support ((fun q1 => ((ckaCd).rdec t q1.1, q1.2.1)) <$>
        (R0.handle).eval (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((ckaCd).qenc t) .nil))) :=
      by rw [support_map]; exact ⟨q0, hq0, rfl⟩
    rw [hStepEq, support_map] at hp1; obtain ⟨⟨ans, es'⟩, hmemRaw, hAnsEs⟩ := hp1
    dsimp only [Prod.map, id_eq] at hAnsEs; rcases Prod.mk.inj hAnsEs with ⟨hAns, hEs⟩
    obtain ⟨hWF, hVP'⟩ := implEDFPaperBucketRaw_localVPInv_and_wf hWin hℓ hq32 hW hPt hOk (m := q - (k + 1)) (by omega) le_rfl cfg t ht es hVP hmemRaw
    rw [show q - (k + 1) + 1 = q - k by omega] at hVP'
    exact ⟨((congrArg Prod.fst hpEq).symm.trans hAns.symm).symm ▸ hWF, es', q0.2.2,
      (congrArg Prod.snd hpEq).symm.trans (Prod.ext hEs.symm rfl),
      implEDFPaperBucketRaw_split_bounded cka prng fs (q + 1) B0 (2 + 1) (3 + 1) qepE maxForwardJumps tL par gMain t0 cfg hHk t es hHB (ans, es') hmemRaw,
      implEDFPaperBucketRaw_inv hk cfg es t hInv (ans, es') hmemRaw,
      implEDFPaperBucketRaw_vrInv hk hVRHk cfg es t hInv hVR (ans, es') hmemRaw, hVP'⟩

end DslRedWFitProgs

private theorem dslRedWFit_dummyPrngDFShallowProg {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) Q_in q
      (dummyPrngDFShallowProg Dh encPt C ℓ encT idOf lam) := by
  refine dslRedWFit_const_default Q_in q _ (sharedWF_df_default ℓ w n q) ⟨(), rfl⟩ fun t sR => ?_
  rcases sR with ⟨⟩
  rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

/-! ### Closed `v1SessionRedsHaltedClamped` theorems (`B_cka`, `B_prng`, `B_cka_u`, `B_prng_u`) -/

/-- **`DslRedWFit` for `R.B_cka` on `v1SessionRedsHaltedClamped`** (all `tL, t`, covering both
`B_cka2` and `B_cka3`). -/
theorem v1SessionRedsHaltedClamped_B_cka_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_cka tL t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]
    refine dslRedWFit_compileCkaDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ => ?_
    split_ifs
    · exact dslRedWFit_redCKAAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redCKAAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redCKAAuthDFPaperProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam tL t
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    exact dslRedWFit_clampDFRed _ _ _ tL t (fun _ => hRaw (q + 4))
      (dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q)

/-- **`DslRedWFit` for `R.B_prng` on `v1SessionRedsHaltedClamped`** (all `tL, t`, covering both
`B_prng2` and `B_prng3`). -/
theorem v1SessionRedsHaltedClamped_B_prng_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_prng tL t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redPRNGAuthDFCasePaperAtomicProg]
    refine dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ => ?_
    split_ifs
    · exact dslRedWFit_redPRNGAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redPRNGAuthDFShiftedPaperGenProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam
    · exact dslRedWFit_redPRNGAuthDFPaperProg hWin hℓ hq32 hW hPt C Dh encPt encT
        (idsOf idA idB) lam tL t
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    exact dslRedWFit_clampDFRed _ _ _ tL t (fun _ => hRaw (q + 4))
      (dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q)

/-- **`DslRedWFit` for `R.B_cka_u` on `v1SessionRedsHaltedClamped`** (all `tL, par`). -/
theorem v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (par : Bool) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_cka_u tL par) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redCKAAuthDFPaperBucketAtomicProg]
    exact dslRedWFit_compileCkaDFAtomic C Dh encPt encT (idsOf idA idB) lam _
      (sharedWF_df_default ℓ w n q) _ fun hℓ =>
        dslRedWFit_redCKAAuthDFPaperBucketProg hWin hℓ hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam tL par
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw (q + 4)
    · exact dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q

/-- **`DslRedWFit` for `R.B_prng_u` on `v1SessionRedsHaltedClamped`** (all `tL, par, t`). -/
theorem v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  have hRaw : ∀ qep0, DslRedWFit (fun _ _ => True) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).B_prng_u tL par t) := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
    split_ifs
    · exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
        (sharedWF_df_default ℓ w n q) _ fun hℓ =>
          dslRedWFit_redPRNGAuthDFPaperBucketSplitProg hWin hℓ hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam
    · exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam _
        (sharedWF_df_default ℓ w n q) _ fun hℓ =>
          dslRedWFit_redPRNGAuthDFPaperBucketSplitProg hWin hℓ hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam
    · dsimp only [dummyPrngStage2AtomicProg]
      exact dslRedWFit_compilePrngDFAtomic C Dh encPt encT (idsOf idA idB) lam 0
        (sharedWF_df_default ℓ w n q) _ fun _ =>
          dslRedWFit_dummyPrngDFShallowProg C Dh encPt encT (idsOf idA idB) lam _
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw (q + 4)
    · exact dslRedWFit_dummyFig8SmDFRed C Dh encPt encT lam _ (sharedWF_df_default ℓ w n q) _ q

end HookInstances

end Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
