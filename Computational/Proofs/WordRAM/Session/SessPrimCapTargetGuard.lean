/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import AmbEnv, CoinTopEnv, BankGeom, TopPrologue, SubSkel, AdvSubWhere, Coin1Spec, Coin2Spec, rChain appear in public closer theorems
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget, mprimAllCapBudget, sessAllPrimCap appear in public guard theorems
public import Computational.Specifications.Composition.AbstractInSec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Session.AutoSessRestRam
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Post-Link `sessAllPrimCap` Target Guard (`SessPrimCapTargetGuard`)

**Not trusted.** Proof-only post-link Word-RAM wrapper upgrading concrete single-hub linked
programs (`BankedChainLinkers.{closeAdvSubProg, closeCoin1Prog, closeCoin2Prog}`) from the tight
stage-compatible primitive answer budgets `sessPrimAllCapBudget ℓ` (L2) and `mprimAllCapBudget ℓ`
(L3) to `TargetRAMWithin` at the headline answer budgets `sessPrimAnsBudget ℓ` and
`mprimAnsBudget ℓ`, while preserving syntactic `IsQueryBoundP` and `eqOnAnsAt` agreement along all
`sessAllPrimCap`-fitting branches (hence commuting with `simSessAdv`, `simSessCoin`,
`simMPrimAdv`, and `simMPrimCoin` via `SessPrimCapDeadBranch`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519EncT)
open CryptoVerification.E2E (Bytes prefixAdvAvg prefixPrgAvg)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessMPrimOracleAdvRAMWithin
  SessMPrimPrgAdvRAMWithin SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle WireGA
  ckaAnsBudget mprimAnsBudget sessPrimAnsBudget sessionAnsSlack sessionDescH sessionGameAnsBound
  sessionIOBound sessionTimeH sessionWireMin simMPrimAdv simMPrimCoin simSessAdv simSessCoin
  wireAnsBudget)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalOracleRAM
  natFieldBits natToBits packBits ramInstrBits ramInstrPreCost ramLoad ramProgramBits
  ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicSpqrKemOp AtomicSymOp)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimSpec)
open SignalPqxdh (CryptoWellFormedPrimitivesδ primSpec)
open SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_prod_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_identityKey_len encode_plain_len encode_publicKey_len encode_sum_inl_len
  encode_sum_inr_len shortAnsAt_sessPrimSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff
  x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessOp)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt
  isQueryBoundP_evalOracleRAM_of_cfgBudget isQueryBoundP_mono_nat
  isQueryBoundP_ramRunWithin_of_cfgBudget liftPred natFieldBits_le_of_lt_pow ramExec ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapCfgB CapCfgInv CapInertInstr CapMode
  ConstBootInv DispatchTagInv ModeSpec ShortAnsNonemptyAt ValidCapTarget bootPrefixOK_const
  capLeafCode capReg capReg_ne_sys clsPredOne clsPredTwoSum constBootHeader constBootHeader_length
  fA fR findDBlock isPostDecOffset isProtectedCapReg leafBitTag leafBitTag_disjoint linkRegs
  modeNumClasses modeSpec_one modeSpec_twoSum not_isProtectedCapReg_fA not_isProtectedCapReg_fR
  packBits_getElem packBits_length packBits_mem_lt queryDispatchCode queryDispatchCode_length
  queryDispatchLen regALen regAPtr regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen
  regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne
  unpackWords_congr unpackWords_getElem wellFormedCapProg_cfgQueryBudget WellFormedCapProg
  WellFormedDispatchProg wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  capInertInstr_of_instrAllowed np_ramRunHaltsAt_iff progAllowed_append
  unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed hubLiftInrRawEntryPC idxTableCode
  idxTableCode_exec idxTableCode_length idxTableCode_progAllowed packBits_singleton_bool
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed relocCallDispPC
  relocCallUnit relocCallUnit_progAllowed simPrimAdv simPrimCoin
  wellFormedDispatchProg_singleHub)
open Computational.Proofs.WordRAM.Session.AutoSessRestRam (blkNoMem blkNoStore blkWritesReg
  instrWritesReg progAt_slice ramStepWithin_trace_one runSeg runSegSafeDet runSeg_chain
  runSeg_mem_of_no_store runSeg_regs_of_not_written runSeg_touched_of_no_mem stepData stepTouched
  traceStepPC traceStepSafeDet traceStepSafeDet_imp_traceStepSafe traceStepSafeDet_not_query
  traceStepSafeDet_touched_mem)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz embStage hrChain
  hubBuf1Addr hubBuf2Addr immCapC primEnv_l2Adv rChain sBit sFuel1 sFuel2 sMode slotBase
  stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv StageInMode stageInCode
  stageInCode_progAllowed stageInStepBound)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere loadBoolForStageCode
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadEmptyAtStageBankCode
  loadEmptyAtStageBankCode_length loadEmptyAtStageBankCode_progAllowed loadGQAtStageBankCode
  loadGQAtStageBankCode_length loadGQAtStageBankCode_progAllowed preExitCode preExitCode_length
  preExitCode_progAllowed relocCallDispPC_bounds relocCallUnit_stage_length stageInCodeLen
  stageInCode_length stageUnitLen)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  CoinTopEnv SubMatchesSkel SubSkel TopPrologue abortHaltCode abortHaltCode_length
  abortHaltCode_progAllowed ambCoinEval1 ambCoinEval2 bootPreBody bootPreBody_length
  bootPreBody_progAllowed canonBoolHaltCode canonBoolHaltCode_length
  canonBoolHaltCode_progAllowed capInrChal closeAdvSubProg closeAdvSub_prog_at15 closeCoin1Prog
  closeCoin1ProgBody closeCoin1_prog_at15 closeCoin2PostBody closeCoin2Prog closeCoin2ProgBody
  closeCoin2_prog_at15 coinPhaseCost coinQCallCode coinQCallCode_length
  coinQCallCode_progAllowed dropPrefixPackCode dropPrefixPackCode_length
  dropPrefixPackCode_progAllowed isQueryBoundP_map_iff isQueryBoundP_mono_pred
  isQueryBoundP_or_add targetRAMWithin_mono topBoolSlot topChalStepCost topChalUpCode
  topChalUpCode_length topChalUpCode_progAllowed topSlot28 topSlot30)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (abortQuery_fits_core
 mprimAllCapBudget mprimAllCapBudget_le_mprimAnsBudget mprimAnsBudget_le sessPrimAllCapBudget
 sessPrimAllCapBudget_le_sessPrimAnsBudget sessPrimAnsBudget_le sessionIOBound_ge
 shortAnsNonemptyAt_mprimAllCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget
 simMPrimAdv_eqOnAnsAt_of_allCap simMPrimCoin_eq_of_eqOnAnsAt_allCap
 simSessAdv_eqOnAnsAt_of_allCap simSessCoin_eq_of_eqOnAnsAt_allCap 
 x25519Pt_encode_le_512')

namespace Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard

/-! ## §1. 4-Operation Over-Cap Characterization & Prefix-Free LE Tag Matching -/

section OpCharacterization

@[expose] def isGuardedSessOp : SessOp → Bool
  | .sym .aes256CbcEnc => true
  | .grp .ptEncBytes => true
  | .spqr .spqrChainNextKey => true
  | .sym .signalMsgEncode => true
  | _ => false

/-- The 2 `SessOp`s whose `guardTailCode` branch scans `Bytes` inputs (`5` steps/word); all other
38 `SessOp`s and all `primSpec` ops finish in `≤ 32` steps. -/
@[expose] def isScannedSessOp : SessOp → Bool
  | .spqr .spqrChainNextKey => true
  | .sym .signalMsgEncode => true
  | _ => false

/-- Tight per-query step bound for `guardTailCode` (`32` on fixed-cost ops,
`5 * wordsFor w |encode q| + 1600` on `spqrChainNextKey` and `signalMsgEncode`). -/
@[expose] def guardStepCost {D : Type} [BitCodec D] (isScanned : D → Bool) (w : ℕ) (q : D) : ℕ :=
  if isScanned q then 5 * wordsFor w (BitCodec.encode q).length + 1600 else 32

private theorem encode_option_len_le' {α : Type} [BitCodec α] {k : ℕ}
    (h : ∀ x : α, (BitCodec.encode x).length ≤ k) (o : Option α) :
    (BitCodec.encode o).length ≤ 1 + k := by
  cases o with
  | none => change [false].length ≤ 1 + k; simp
  | some x =>
      change (true :: BitCodec.encode x).length ≤ 1 + k
      have := h x; simp; omega

theorem sessPrimAllCap_of_not_guarded {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (pq : (sessPrimSpec ℓ Pt).Domain) (ans : (sessPrimSpec ℓ Pt).Range pq)
    (hNotG : isGuardedSessOp pq.1 = false)
    (hHead : ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) pq ans) :
    ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) pq ans := by
  rw [shortAnsAt_sessPrimSigma_iff] at hHead ⊢
  refine le_min ?_ hHead
  rcases pq with ⟨o, x⟩
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp with
    | aes256CbcEnc | signalMsgEncode => simp [isGuardedSessOp] at hNotG
    | aes256CbcDec => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_option_len_le' (fun m => (encode_plain_len ℓ m).le) ans; omega
    | sessionKeyPairGen =>
        dsimp only [sessAllPrimCap, sessOpAnsCap]
        have : ((instBitCodecSessCod ℓ Pt (.sym .sessionKeyPairGen)).encode ans).length = 512 := by
          change (BitCodec.encode ans).length = 512; rw [encode_prod_length, encode_publicKey_len, encode_bitVec_length]
        omega
    | sessionRootCreateChain =>
        dsimp only [sessAllPrimCap, sessOpAnsCap]
        have := encode_option_len_le' (fun p => by rw [encode_prod_length, encode_bitVec_length, encode_bitVec_length]) ans; omega
    | chainStep =>
        dsimp only [sessAllPrimCap, sessOpAnsCap]
        have := encode_option_len_le' (fun p => by
          rw [encode_prod_length, encode_prod_length, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]) ans; omega
    | deriveMsgKeys =>
        dsimp only [sessAllPrimCap, sessOpAnsCap]
        have : ((instBitCodecSessCod ℓ Pt (.sym .deriveMsgKeys)).encode ans).length = 672 := by
          change (BitCodec.encode ans).length = 672
          rw [encode_prod_length, encode_prod_length, encode_prod_length,
            encode_bitVec_length, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]
        omega
    | signalMsgVerifyMac => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_bool_length ans; omega
    | hmacSha256Op _ | aes256EncBlock | aes256DecBlock => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_bitVec_length ans; omega
  · cases grpOp with
    | ptEncBytes => simp [isGuardedSessOp] at hNotG
    | ptBase | ptLam | ptDh => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := hPt ans; omega
    | ptIsZero | ptEq => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_bool_length ans; omega
    | extractPrfTag => dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_bitVec_length ans; omega
    | rootExpandPrg =>
        dsimp only [sessAllPrimCap, sessOpAnsCap]
        have : ((instBitCodecSessCod ℓ Pt (.grp .rootExpandPrg)).encode ans).length = 512 := by
          change (BitCodec.encode ans).length = 512; rw [encode_prod_length, encode_bitVec_length, encode_bitVec_length]
        omega
  · cases spqrOp with
    | spqrChainNextKey => simp [isGuardedSessOp] at hNotG
    | _ => dsimp only [sessAllPrimCap, spkOpCapTight, sessPrimAnsBudget] at hHead ⊢; omega
  · dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_publicKey_len ans; omega
  · dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_option_len_le' hPt ans; omega
  · dsimp only [sessAllPrimCap, sessOpAnsCap]; have := encode_bool_length ans; omega
  · dsimp only [sessAllPrimCap, sessOpAnsCap]; have := hPt ans; omega

private theorem encode_nat_len (n : ℕ) : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append]
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length := fun bs => by
    induction bs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  rw [hfm]; rfl

theorem encode_aes256CbcEnc_tag_len : (BitCodec.encode (SessOp.sym .aes256CbcEnc)).length = 10 := by
  change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (5 : Nat)).length = 10
  simp [List.length_append, encode_nat_len, natToBits]

theorem encode_ptEncBytes_tag_len : (BitCodec.encode (SessOp.grp .ptEncBytes)).length = 12 := by
  change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (5 : Nat)).length = 12
  simp [List.length_append, encode_nat_len, natToBits]

theorem encode_spqrChainNextKey_tag_len : (BitCodec.encode (SessOp.spqr .spqrChainNextKey)).length = 14 := by
  change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (6 : Nat)).length = 14
  simp [List.length_append, encode_nat_len, natToBits]

theorem encode_signalMsgEncode_tag_len : (BitCodec.encode (SessOp.sym .signalMsgEncode)).length = 10 := by
  change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (7 : Nat)).length = 10
  simp [List.length_append, encode_nat_len, natToBits]

theorem encode_sessOp_len_pos (o : SessOp) : 2 ≤ (BitCodec.encode o).length := by
  cases o with
  | sym o => change 2 ≤ (BitCodec.encode (0 : Nat) ++ BitCodec.encode o).length; rw [List.length_append, encode_nat_len]; omega
  | grp o => change 2 ≤ (BitCodec.encode (1 : Nat) ++ BitCodec.encode o).length; rw [List.length_append, encode_nat_len]; omega
  | spqr o => change 2 ≤ (BitCodec.encode (2 : Nat) ++ BitCodec.encode o).length; rw [List.length_append, encode_nat_len]; omega
  | ptEnc => change 2 ≤ (BitCodec.encode (3 : Nat)).length; rw [encode_nat_len]; omega
  | ptDec => change 2 ≤ (BitCodec.encode (4 : Nat)).length; rw [encode_nat_len]; omega
  | curve o => change 2 ≤ (BitCodec.encode (5 : Nat) ++ BitCodec.encode o).length; rw [List.length_append, encode_nat_len]; omega
  | samplePt => change 2 ≤ (BitCodec.encode (6 : Nat)).length; rw [encode_nat_len]; omega

theorem encode_aes256CbcEnc_query_len (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (x : SessionPrim.symDom ℓ .aes256CbcEnc) :
    (BitCodec.encode (⟨.sym .aes256CbcEnc, x⟩ : SessPrimQuery ℓ Pt)).length = 394 + 8 * ℓ := by
  change (BitCodec.encode (SessOp.sym .aes256CbcEnc) ++ BitCodec.encode x).length = 394 + 8 * ℓ
  rw [List.length_append, encode_aes256CbcEnc_tag_len, encode_prod_length, encode_prod_length,
    encode_bitVec_length, encode_bitVec_length, encode_plain_len]
  omega

theorem encode_ptEncBytes_query_len (ℓ : ℕ) {Pt : Type} [BitCodec Pt] {kPt : ℕ}
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (x : SessionPrim.grpDom Pt .ptEncBytes) :
    (BitCodec.encode (⟨.grp .ptEncBytes, x⟩ : SessPrimQuery ℓ Pt)).length = 12 + kPt := by
  change (BitCodec.encode (SessOp.grp .ptEncBytes) ++ BitCodec.encode x).length = 12 + kPt
  rw [List.length_append, encode_ptEncBytes_tag_len, hPtEq x]

theorem sessOp_eq_iff_take_eq (tagPref : List Bool) (o o_tgt : SessOp) (rest : List Bool) :
    (tagPref ++ BitCodec.encode o ++ rest).take (tagPref.length + (BitCodec.encode o_tgt).length) =
      tagPref ++ BitCodec.encode o_tgt ↔ o = o_tgt := by
  constructor
  · intro hTake
    have hFull := List.take_append_drop (tagPref.length + (BitCodec.encode o_tgt).length)
      (tagPref ++ BitCodec.encode o ++ rest)
    rw [hTake] at hFull
    simp only [List.append_assoc] at hFull
    have hEq := List.append_cancel_left hFull.symm
    have hDecL := lawful_sessOp o rest
    have hDecR := lawful_sessOp o_tgt
      ((tagPref ++ (BitCodec.encode o ++ rest)).drop
        (tagPref.length + (BitCodec.encode o_tgt).length))
    rw [← hEq] at hDecR
    rw [hDecL] at hDecR
    exact (Prod.mk.inj (Option.some.inj hDecR)).1
  · rintro rfl
    rw [List.append_assoc, ← List.length_append, ← List.append_assoc]
    exact List.take_left

private theorem bitsToNat_mod_two_pow :
    ∀ (k : ℕ) (bs : List Bool), bitsToNat bs % 2 ^ k = bitsToNat (bs.take k)
  | 0, _ => by simp [bitsToNat, Nat.mod_one]
  | k + 1, [] => by simp [bitsToNat]
  | k + 1, b :: bs => by
      simp only [bitsToNat, List.take_succ_cons, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      rw [← bitsToNat_mod_two_pow k bs]
      have hModLt : bitsToNat bs % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
      have hEq : (if b then 1 else 0) + 2 * bitsToNat bs =
          ((if b then 1 else 0) + 2 * (bitsToNat bs % 2 ^ k)) +
            (2 * 2 ^ k) * (bitsToNat bs / 2 ^ k) := by
        conv_lhs => rw [← Nat.div_add_mod (bitsToNat bs) (2 ^ k)]
        ring
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem bitsToNat_inj_of_len_eq :
    ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | b₁ :: l₁, b₂ :: l₂, hLen, hEq => by
      cases b₁ <;> cases b₂ <;> simp [bitsToNat] at hEq
      · exact congrArg (false :: ·) (bitsToNat_inj_of_len_eq (Nat.succ.inj hLen) (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (bitsToNat_inj_of_len_eq (Nat.succ.inj hLen) (by omega))

theorem word0_and_mask_eq_iff {w : ℕ} (bits pref : List Bool)
    (hw : pref.length ≤ w) (hLen : pref.length ≤ bits.length) :
    bitsToNat (bits.take w) &&& (2 ^ pref.length - 1) = bitsToNat pref ↔
      bits.take pref.length = pref := by
  rw [Nat.and_two_pow_sub_one_eq_mod, bitsToNat_mod_two_pow, List.take_take, Nat.min_eq_left hw]
  constructor
  · intro hEq
    exact bitsToNat_inj_of_len_eq (by simp [List.length_take, Nat.min_eq_left hLen]) hEq
  · intro h; rw [h]

end OpCharacterization

/-! ## §2. Register Lift (`castReg16`), `5`-Step/Word `scanBytesCode`, & `guardTailCode` -/

section GuardGadgets

@[expose] def castReg16 {r_R r_A : ℕ} (rg : Fin (linkRegs r_R r_A)) :
    Fin (linkRegs r_R (r_A + 16)) :=
  ⟨rg.val, by have := rg.isLt; unfold linkRegs at *; omega⟩

@[expose] def gReg {r_R r_A : ℕ} (u : ℕ) (hu : u < 16 := by decide) :
    Fin (linkRegs r_R (r_A + 16)) :=
  fA ⟨r_A + u, by omega⟩

@[simp] theorem castReg16_val {r_R r_A : ℕ} (rg : Fin (linkRegs r_R r_A)) :
    (castReg16 rg).val = rg.val := rfl

@[simp] theorem castReg16_sysReg {r_R r_A k : ℕ} (hk : k < 22) :
    castReg16 (sysReg (r_R := r_R) (r_A := r_A) k hk) =
      sysReg (r_R := r_R) (r_A := r_A + 16) k hk := rfl

@[simp] theorem castReg16_fR {r_R r_A : ℕ} (i : Fin r_R) :
    castReg16 (fR (r_A := r_A) i) = fR (r_A := r_A + 16) i := rfl

theorem castReg16_injective {r_R r_A : ℕ} :
    Function.Injective (castReg16 (r_R := r_R) (r_A := r_A)) :=
  fun _ _ h => Fin.ext (by simpa [castReg16] using congrArg Fin.val h)

theorem castReg16_ne_gReg {r_R r_A u : ℕ} (rg : Fin (linkRegs r_R r_A)) (hu : u < 16) :
    castReg16 rg ≠ gReg u hu := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := rg.isLt
  simp only [castReg16, gReg, fA, linkRegs] at hv hlt
  omega

theorem gReg_ne_gReg {r_R r_A u₁ u₂ : ℕ} {h₁ : u₁ < 16} {h₂ : u₂ < 16} (hne : u₁ ≠ u₂) :
    gReg (r_R := r_R) (r_A := r_A) u₁ h₁ ≠ gReg u₂ h₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [gReg, fA] at hv
  omega

theorem gReg_ne_sysReg {r_R r_A u k : ℕ} (hu : u < 16) (hk : k < 22) :
    gReg (r_R := r_R) (r_A := r_A) u hu ≠ sysReg k hk := by
  intro h
  have hv := congrArg Fin.val h
  simp only [gReg, fA, sysReg] at hv
  omega

@[simp] private theorem update_gReg_castReg16 {r_R r_A u v : ℕ} {hu : u < 16}
    (f : Fin (linkRegs r_R (r_A + 16)) → ℕ) (rg : Fin (linkRegs r_R r_A)) :
    Function.update f (gReg u hu) v (castReg16 rg) = f (castReg16 rg) :=
  Function.update_of_ne (castReg16_ne_gReg rg hu) v f

@[simp] private theorem update_gReg_gReg {r_R r_A u₁ u₂ v : ℕ} {h₁ : u₁ < 16} {h₂ : u₂ < 16}
    (f : Fin (linkRegs r_R (r_A + 16)) → ℕ) :
    Function.update f (gReg u₁ h₁) v (gReg u₂ h₂) = if u₂ = u₁ then v else f (gReg u₂ h₂) := by
  by_cases h : u₂ = u₁
  · subst h; simp
  · simp [Function.update_of_ne (gReg_ne_gReg h) v f, h]

@[simp] private theorem update_gReg_sysReg {r_R r_A u k v : ℕ} {hu : u < 16} {hk : k < 22}
    (f : Fin (linkRegs r_R (r_A + 16)) → ℕ) :
    Function.update f (gReg u hu) v (sysReg k hk) = f (sysReg k hk) :=
  Function.update_of_ne (gReg_ne_sysReg hu hk).symm v f

theorem isProtectedCapReg_gReg {r_R r_A u : ℕ} (hu : u < 16) :
    isProtectedCapReg (gReg (r_R := r_R) (r_A := r_A) u hu) = false :=
  not_isProtectedCapReg_fA _

theorem isProtectedCapReg_castReg16 {r_R r_A : ℕ} (rg : Fin (linkRegs r_R r_A)) :
    isProtectedCapReg (castReg16 rg) = isProtectedCapReg rg := by
  simp only [isProtectedCapReg, regZero, regOne, regCap0, regCap1, regCap2, regCap3,
    sysReg, Fin.ext_iff, castReg16_val]

@[expose] def mapInstr {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) : RAMInstr r₁ → RAMInstr r₂
  | .const d v => .const (f d) v
  | .copy d s => .copy (f d) (f s)
  | .bin op d i j => .bin op (f d) (f i) (f j)
  | .load d a => .load (f d) (f a)
  | .store a s => .store (f a) (f s)
  | .jump t => .jump t
  | .branch (.eq i j) t => .branch (.eq (f i) (f j)) t
  | .branch (.lt i j) t => .branch (.lt (f i) (f j)) t
  | .rand d s => .rand (f d) (f s)
  | .query p l o n => .query (f p) (f l) (f o) (f n)
  | .macro m p l o n => .macro m (f p) (f l) (f o) (f n)
  | .halt p l => .halt (f p) (f l)

theorem instrAllowed_castReg16 {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    {instr : RAMInstr (linkRegs r_R r_A)}
    (h : InstrAllowed (fun rg => !isProtectedCapReg rg) tgtOK instr) :
    InstrAllowed (fun rg => !isProtectedCapReg rg) tgtOK (mapInstr castReg16 instr) := by
  cases instr with
  | branch c _ => cases c <;> exact h
  | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ =>
      dsimp only [mapInstr, InstrAllowed] at h ⊢
      rwa [isProtectedCapReg_castReg16]
  | _ => exact h

theorem progAllowed_map_castReg16 {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    {code : RAMProgram (linkRegs r_R r_A)}
    (h : ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK code) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK (code.map (mapInstr castReg16)) := by
  intro instr hm
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.1 hm
  exact instrAllowed_castReg16 (h i₀ hi₀)

@[expose] def stride9MaskAux (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stride9MaskAux r k ||| 2 ^ (r + 9 * k)

@[expose] def stride9Count (w r : ℕ) : ℕ := (w - r + 8) / 9

@[expose] def stride9Mask (w r : ℕ) : ℕ := stride9MaskAux r (stride9Count w r)

@[expose] def nextRem9 (w r : ℕ) : ℕ := r + 9 * stride9Count w r - w

theorem nextRem9_spec (w r : ℕ) (hw : 9 ≤ w) (hr : r < 9) :
    nextRem9 w r < 9 ∧ w + nextRem9 w r = r + 9 * stride9Count w r := by
  unfold nextRem9 stride9Count; omega

theorem stride9MaskAux_lt_two_pow {w r : ℕ} :
    ∀ (k : ℕ), (∀ j < k, r + 9 * j < w) → stride9MaskAux r k < 2 ^ w
  | 0, _ => Nat.two_pow_pos w
  | k + 1, hlt =>
      Nat.or_lt_two_pow
        (stride9MaskAux_lt_two_pow k fun j hj => hlt j (Nat.lt_succ_of_lt hj))
        (Nat.pow_lt_pow_right (by decide) (hlt k (Nat.lt_succ_self k)))

theorem stride9Mask_lt_two_pow {w r : ℕ} (hw : 9 ≤ w) (hr : r < 9) :
    stride9Mask w r < 2 ^ w := by
  refine stride9MaskAux_lt_two_pow (stride9Count w r) fun j hj => ?_
  unfold stride9Count at hj; omega

theorem testBit_stride9MaskAux (r : ℕ) :
    ∀ (k b : ℕ), (stride9MaskAux r k).testBit b = true ↔ ∃ j < k, b = r + 9 * j
  | 0, b => by simp [stride9MaskAux]
  | k + 1, b => by
      simp only [stride9MaskAux, Nat.testBit_or, Bool.or_eq_true, testBit_stride9MaskAux r k b,
        Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, rfl⟩ | hEq)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, hEq.symm⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · exact Or.inl ⟨j, hj', rfl⟩
        · exact Or.inr rfl

theorem and_mask_eq_iff_forall_testBit (x m : ℕ) :
    x &&& m = m ↔ ∀ b, m.testBit b = true → x.testBit b = true := by
  constructor
  · intro h b hb
    have htb := congrArg (fun u => u.testBit b) h
    simp only [Nat.testBit_and, hb, Bool.and_true] at htb
    exact htb
  · intro h
    apply Nat.eq_of_testBit_eq; intro b
    simp only [Nat.testBit_and]
    cases hm : m.testBit b <;> simp [hm, h b]

abbrev rGAddr {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 9
abbrev rGWord {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 10
abbrev rGTmp  {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 11
abbrev rGPos  {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 12
abbrev rGOff  {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 13
abbrev rGNine {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 14
abbrev rGW    {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 15

@[expose] def scanSetupCode {r_A : ℕ} (w : ℕ) : RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .const (gReg 0) (stride9Mask w 0),
    .const (gReg 1) (stride9Mask w 1),
    .const (gReg 2) (stride9Mask w 2),
    .const (gReg 3) (stride9Mask w 3),
    .const (gReg 4) (stride9Mask w 4),
    .const (gReg 5) (stride9Mask w 5),
    .const (gReg 6) (stride9Mask w 6),
    .const (gReg 7) (stride9Mask w 7),
    .const (gReg 8) (stride9Mask w 8),
    .const rGNine 9,
    .const rGW w ]

@[simp] theorem scanSetupCode_length {r_A : ℕ} (w : ℕ) :
    (scanSetupCode (r_A := r_A) w).length = 11 := rfl

@[expose] def scanAlignLoopCode {r_A : ℕ} (alignPC dispPC doneIncPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .bin .div rGTmp rGPos rGW,
    .bin .mod rGOff rGPos rGW,
    .bin .add rGAddr regTmp2 rGTmp,
    .branch (.lt rGOff rGNine) dispPC,
    .load rGWord rGAddr,
    .bin .shiftRight rGTmp rGWord rGOff,
    .bin .and rGTmp rGTmp regOne,
    .branch (.eq rGTmp regZero) doneIncPC,
    .bin .add rGPos rGPos rGNine,
    .jump alignPC ]

@[simp] theorem scanAlignLoopCode_length {r_A : ℕ} (alignPC dispPC doneIncPC : ℕ) :
    (scanAlignLoopCode (r_A := r_A) alignPC dispPC doneIncPC).length = 10 := rfl

@[expose] def wordStateOne {r_A : ℕ} (w stateBase exitBase r : ℕ) (hr : r < 16) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .load rGWord rGAddr,
    .bin .and rGTmp rGWord (gReg r hr),
    .branch (.lt rGTmp (gReg r hr)) (exitBase + 2 * r),
    .bin .add rGAddr rGAddr regOne,
    .jump (stateBase + 5 * nextRem9 w r) ]

@[simp] theorem wordStateOne_length {r_A : ℕ} (w stateBase exitBase r : ℕ) (hr : r < 16) :
    (wordStateOne (r_A := r_A) w stateBase exitBase r hr).length = 5 := rfl

@[expose] def wordStatesAll {r_A : ℕ} (w stateBase exitBase : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  wordStateOne w stateBase exitBase 0 (by decide) ++
  wordStateOne w stateBase exitBase 1 (by decide) ++
  wordStateOne w stateBase exitBase 2 (by decide) ++
  wordStateOne w stateBase exitBase 3 (by decide) ++
  wordStateOne w stateBase exitBase 4 (by decide) ++
  wordStateOne w stateBase exitBase 5 (by decide) ++
  wordStateOne w stateBase exitBase 6 (by decide) ++
  wordStateOne w stateBase exitBase 7 (by decide) ++
  wordStateOne w stateBase exitBase 8 (by decide)

@[simp] theorem wordStatesAll_length {r_A : ℕ} (w stateBase exitBase : ℕ) :
    (wordStatesAll (r_A := r_A) w stateBase exitBase).length = 45 := rfl

@[expose] def wordExitStubs {r_A : ℕ} (tailInitPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .const rGOff 0, .jump tailInitPC,
    .const rGOff 1, .jump tailInitPC,
    .const rGOff 2, .jump tailInitPC,
    .const rGOff 3, .jump tailInitPC,
    .const rGOff 4, .jump tailInitPC,
    .const rGOff 5, .jump tailInitPC,
    .const rGOff 6, .jump tailInitPC,
    .const rGOff 7, .jump tailInitPC,
    .const rGOff 8, .jump tailInitPC ]

@[simp] theorem wordExitStubs_length {r_A : ℕ} (tailInitPC : ℕ) :
    (wordExitStubs (r_A := r_A) tailInitPC).length = 18 := rfl

@[expose] def scanByteTailCode {r_A : ℕ} (tailLoopPC doneIncPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .bin .sub rGTmp rGAddr regTmp2,
    .bin .mul rGPos rGTmp rGW,
    .bin .add rGPos rGPos rGOff,
    .bin .div rGTmp rGPos rGW,
    .bin .mod rGOff rGPos rGW,
    .bin .add rGAddr regTmp2 rGTmp,
    .load rGWord rGAddr,
    .bin .shiftRight rGTmp rGWord rGOff,
    .bin .and rGTmp rGTmp regOne,
    .branch (.eq rGTmp regZero) doneIncPC,
    .bin .add rGPos rGPos rGNine,
    .jump tailLoopPC,
    .bin .add rGPos rGPos regOne ]

@[simp] theorem scanByteTailCode_length {r_A : ℕ} (tailLoopPC doneIncPC : ℕ) :
    (scanByteTailCode (r_A := r_A) tailLoopPC doneIncPC).length = 13 := rfl

@[expose] def scanBytesCode {r_A : ℕ} (w basePC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  let alignPC := basePC + 11
  let dispPC := basePC + 21
  let stateBase := basePC + 40
  let exitBase := basePC + 85
  let tailInitPC := basePC + 103
  let tailLoopPC := basePC + 106
  let doneIncPC := basePC + 115
  let stateTgts :=
    [ stateBase + 0, stateBase + 5, stateBase + 10, stateBase + 15, stateBase + 20,
      stateBase + 25, stateBase + 30, stateBase + 35, stateBase + 40 ]
  scanSetupCode w ++
  scanAlignLoopCode alignPC dispPC doneIncPC ++
  idxTableCode rGOff rGTmp 0 stateTgts doneIncPC ++
  wordStatesAll w stateBase exitBase ++
  wordExitStubs tailInitPC ++
  scanByteTailCode tailLoopPC doneIncPC

@[simp] theorem scanBytesCode_length {r_A : ℕ} (w basePC : ℕ) :
    (scanBytesCode (r_A := r_A) w basePC).length = 116 := rfl

@[expose] def guardPrefixIfMatchCode {r_A : ℕ} (pref : List Bool) (skipPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .const rGTmp pref.length,
    .branch (.lt regOutLen rGTmp) skipPC,
    .const rGOff (2 ^ pref.length - 1),
    .bin .and rGTmp rGWord rGOff,
    .const rGOff (bitsToNat pref),
    .branch (.lt rGTmp rGOff) skipPC,
    .branch (.lt rGOff rGTmp) skipPC ]

@[simp] theorem guardPrefixIfMatchCode_length {r_A : ℕ} (pref : List Bool) (skipPC : ℕ) :
    (guardPrefixIfMatchCode (r_A := r_A) pref skipPC).length = 7 := rfl

inductive GuardKind where
  | l2Coin | l2Adv | l3Coin | l3Adv
  deriving DecidableEq

@[expose] def GuardKind.tagPrefix : GuardKind → List Bool
  | .l2Coin => []
  | .l2Adv => [false]
  | .l3Coin => [true]
  | .l3Adv => [false, true]

theorem GuardKind.tagPrefix_len_le (k : GuardKind) : k.tagPrefix.length ≤ 2 := by
  cases k <;> decide

@[expose] def guardTailCode {r_A : ℕ} (kind : GuardKind) (w ℓ kPt guardPC afterDPC abortPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  let tp := kind.tagPrefix
  let pref1 := tp ++ BitCodec.encode (SessOp.sym .aes256CbcEnc)
  let pref2 := tp ++ BitCodec.encode (SessOp.grp .ptEncBytes)
  let pref3 := tp ++ BitCodec.encode (SessOp.spqr .spqrChainNextKey)
  let pref4 := tp ++ BitCodec.encode (SessOp.sym .signalMsgEncode)
  let op1PC := guardPC + 1
  let op2PC := op1PC + 10
  let op3PC := op2PC + 10
  let op3ScanPC := op3PC + 8
  let op4PC := op3ScanPC + 116 + 4
  let op4Scan1PC := op4PC + 8
  let op4Scan2PC := op4Scan1PC + 116
  let op4OptPC := op4Scan2PC + 116
  let op4Scan3PC := op4OptPC + 10
  let op4DonePC := op4Scan3PC + 116
  let passPC := op4DonePC + 4
  [ .load rGWord regTmp2 ] ++
  guardPrefixIfMatchCode pref1 op2PC ++
  [ .const rGTmp (tp.length + 26 * ℓ + 16778),
    .branch (.lt rGTmp regOutLen) abortPC,
    .jump afterDPC ] ++
  guardPrefixIfMatchCode pref2 op3PC ++
  [ .const rGTmp (tp.length + kPt + 1036),
    .branch (.lt rGTmp regOutLen) abortPC,
    .jump afterDPC ] ++
  guardPrefixIfMatchCode pref3 op4PC ++
  [ .const rGPos (tp.length + 14) ] ++
  scanBytesCode w op3ScanPC ++
  [ .bin .sub rGTmp regOutLen rGPos,
    .const rGOff 1056,
    .branch (.lt rGOff rGTmp) abortPC,
    .jump afterDPC ] ++
  guardPrefixIfMatchCode pref4 passPC ++
  [ .const rGPos (tp.length + 338) ] ++
  scanBytesCode w op4Scan1PC ++
  scanBytesCode w op4Scan2PC ++
  [ .const rGW w,
    .bin .div rGTmp rGPos rGW,
    .bin .mod rGOff rGPos rGW,
    .bin .add rGAddr regTmp2 rGTmp,
    .load rGWord rGAddr,
    .bin .shiftRight rGTmp rGWord rGOff,
    .bin .and rGTmp rGTmp regOne,
    .bin .add rGPos rGPos regOne,
    .branch (.eq rGTmp regZero) op4DonePC,
    .jump op4Scan3PC ] ++
  scanBytesCode w op4Scan3PC ++
  [ .bin .sub rGTmp regOutLen rGPos,
    .const rGOff (18 * ℓ + 17152),
    .branch (.lt rGOff rGTmp) abortPC,
    .jump afterDPC ] ++
  [ .jump afterDPC ]

@[simp] theorem guardTailCode_length {r_A : ℕ} (kind : GuardKind)
    (w ℓ kPt guardPC afterDPC abortPC : ℕ) :
    (guardTailCode (r_A := r_A) kind w ℓ kPt guardPC afterDPC abortPC).length = 520 := by
  simp only [guardTailCode, List.length_append, guardPrefixIfMatchCode_length,
    scanBytesCode_length, List.length_cons, List.length_nil]

@[expose] def class0JumpPC : CapMode → ℕ
  | .one => 13
  | .twoSum => 20
  | _ => 13

@[expose] def modeAfterDPC (mode : CapMode) : ℕ := 8 + queryDispatchLen mode

@[expose] def guardSingleHubProg {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt abortPC : ℕ) (p₀ : RAMProgram (linkRegs rChain r_A)) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  (p₀.map (mapInstr castReg16)).set (class0JumpPC mode) (.jump p₀.length) ++
    guardTailCode kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC

@[simp] theorem guardSingleHubProg_length {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt abortPC : ℕ) (p₀ : RAMProgram (linkRegs rChain r_A)) :
    (guardSingleHubProg kind mode w ℓ kPt abortPC p₀).length = p₀.length + 520 := by
  simp [guardSingleHubProg]

@[simp] private theorem progAllowed_append_iff {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (a b : RAMProgram r) :
    ProgAllowed regOK tgtOK (a ++ b) ↔ ProgAllowed regOK tgtOK a ∧ ProgAllowed regOK tgtOK b := by
  simp [ProgAllowed, List.mem_append, or_imp, forall_and]

private theorem scanBytesCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w basePC : ℕ)
    (hTgt : ∀ t, basePC ≤ t → t ≤ basePC + 116 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg) tgtOK
      (scanBytesCode w basePC) := by
  have hWS : ∀ (r : ℕ) (hr : r < 16), r < 9 →
      ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
        (wordStateOne (r_A := r_A) w (basePC + 40) (basePC + 85) r hr) := fun r hr hr9 => by
    have hn0 : nextRem9 w r ≤ 8 := by unfold nextRem9 stride9Count; omega
    simp [wordStateOne, ProgAllowed, InstrAllowed, rGWord, rGTmp, rGAddr, isProtectedCapReg_gReg,
      hTgt (basePC + 85 + 2 * r) (by omega) (by omega), hTgt (basePC + 40 + 5 * nextRem9 w r) (by omega) (by omega)]
  simp only [scanBytesCode, wordStatesAll, progAllowed_append_iff]
  repeat' constructor
  · simp [scanSetupCode, ProgAllowed, InstrAllowed, rGNine, rGW, isProtectedCapReg_gReg]
  · simp [scanAlignLoopCode, ProgAllowed, InstrAllowed, rGTmp, rGOff, rGAddr, rGWord, rGPos,
      isProtectedCapReg_gReg, hTgt (basePC + 21) (by omega) (by omega),
      hTgt (basePC + 115) (by omega) (by omega), hTgt (basePC + 11) (by omega) (by omega)]
  · exact idxTableCode_progAllowed _ _ (by simp [rGTmp, isProtectedCapReg_gReg])
      (hTgt _ (by omega) (by omega)) 0 _ fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTgt _ (by omega) (by omega)
  · exact hWS 0 _ (by decide)
  · exact hWS 1 _ (by decide)
  · exact hWS 2 _ (by decide)
  · exact hWS 3 _ (by decide)
  · exact hWS 4 _ (by decide)
  · exact hWS 5 _ (by decide)
  · exact hWS 6 _ (by decide)
  · exact hWS 7 _ (by decide)
  · exact hWS 8 _ (by decide)
  · simp [wordExitStubs, ProgAllowed, InstrAllowed, rGOff, isProtectedCapReg_gReg, hTgt (basePC + 103) (by omega) (by omega)]
  · simp [scanByteTailCode, ProgAllowed, InstrAllowed, rGTmp, rGPos, rGOff, rGAddr, rGWord,
      isProtectedCapReg_gReg, hTgt (basePC + 115) (by omega) (by omega), hTgt (basePC + 106) (by omega) (by omega)]

theorem guardTailCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (kind : GuardKind)
    (w ℓ kPt guardPC afterDPC abortPC : ℕ)
    (hAfter : tgtOK afterDPC) (hAbort : tgtOK abortPC)
    (hInternal : ∀ t, guardPC ≤ t → t ≤ guardPC + 520 → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg) tgtOK
      (guardTailCode kind w ℓ kPt guardPC afterDPC abortPC) := by
  have hPref : ∀ (pref : List Bool) (sk : ℕ), tgtOK sk →
      ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK (guardPrefixIfMatchCode (r_A := r_A) pref sk) :=
    fun _ _ hSk => by simp [guardPrefixIfMatchCode, ProgAllowed, InstrAllowed, rGTmp, rGOff, isProtectedCapReg_gReg, hSk]
  have hSc : ∀ b, guardPC ≤ b → b + 116 ≤ guardPC + 520 →
      ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg) tgtOK (scanBytesCode w b) :=
    fun _ h1 h2 => scanBytesCode_progAllowed w _ fun t ht1 ht2 => hInternal t (by omega) (by omega)
  simp only [guardTailCode, progAllowed_append_iff]
  repeat' constructor
  all_goals first
    | exact hPref _ _ (hInternal _ (by omega) (by omega))
    | exact hSc _ (by omega) (by omega)
    | simp [ProgAllowed, InstrAllowed, rGW, rGTmp, rGOff, rGAddr, rGWord, rGPos, isProtectedCapReg_gReg,
        hAbort, hAfter, hInternal (guardPC + 1 + 10 + 10 + (8 + 116 + 4) + 8 + 116 + 116 + 10 + 116) (by omega) (by omega),
        hInternal (guardPC + 1 + 10 + 10 + (8 + 116 + 4) + 8 + 116 + 116 + 10) (by omega) (by omega)]

private def InstrLtC {r : ℕ} : RAMInstr r → Prop
  | .const d v => d.val < immCapC ∧ v < immCapC
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s => d.val < immCapC ∧ s.val < immCapC
  | .bin _ d i j => d.val < immCapC ∧ i.val < immCapC ∧ j.val < immCapC
  | .jump t => t < immCapC
  | .branch (.eq i j) t | .branch (.lt i j) t => i.val < immCapC ∧ j.val < immCapC ∧ t < immCapC
  | .query p l o n => p.val < immCapC ∧ l.val < immCapC ∧ o.val < immCapC ∧ n.val < immCapC
  | .macro m p l o n => m < immCapC ∧ p.val < immCapC ∧ l.val < immCapC ∧ o.val < immCapC ∧ n.val < immCapC

private def ProgLtC {r : ℕ} (p : RAMProgram r) : Prop :=
  ∀ instr ∈ p, InstrLtC instr

@[simp] private theorem progLtC_append_iff {r : ℕ} (a b : RAMProgram r) :
    ProgLtC (a ++ b) ↔ ProgLtC a ∧ ProgLtC b := by
  simp [ProgLtC, List.mem_append, or_imp, forall_and]

private theorem natFieldBits_lt_immCapC {x : ℕ} (h : x < immCapC) : natFieldBits x ≤ 392 :=
  le_trans (natFieldBits_le_of_lt_pow h) (by decide : 2 * 195 + 2 ≤ 392)

private theorem ramInstrBits_le_of_instrLtC {r : ℕ} {instr : RAMInstr r} (h : InstrLtC instr) :
    ramInstrBits instr ≤ 2000 := by
  cases instr with
  | const d v | copy d v | load d v | store d v | rand d v | halt d v =>
      have := natFieldBits_lt_immCapC h.1; have := natFieldBits_lt_immCapC h.2; dsimp [ramInstrBits]; omega
  | bin _ d i j =>
      have := natFieldBits_lt_immCapC h.1; have := natFieldBits_lt_immCapC h.2.1
      have := natFieldBits_lt_immCapC h.2.2; dsimp [ramInstrBits]; omega
  | jump t => have := natFieldBits_lt_immCapC h; dsimp [ramInstrBits]; omega
  | branch c t =>
      cases c with | eq i j | lt i j =>
        have := natFieldBits_lt_immCapC h.1; have := natFieldBits_lt_immCapC h.2.1
        have := natFieldBits_lt_immCapC h.2.2; dsimp [ramInstrBits]; omega
  | query p l o n =>
      have := natFieldBits_lt_immCapC h.1; have := natFieldBits_lt_immCapC h.2.1
      have := natFieldBits_lt_immCapC h.2.2.1; have := natFieldBits_lt_immCapC h.2.2.2; dsimp [ramInstrBits]; omega
  | «macro» m p l o n =>
      have := natFieldBits_lt_immCapC h.1; have := natFieldBits_lt_immCapC h.2.1
      have := natFieldBits_lt_immCapC h.2.2.1; have := natFieldBits_lt_immCapC h.2.2.2.1
      have := natFieldBits_lt_immCapC h.2.2.2.2; dsimp [ramInstrBits]; omega

private theorem ramInstrBits_sum_le_of_progLtC {r : ℕ} {p : RAMProgram r} (h : ProgLtC p) :
    (p.map ramInstrBits).sum ≤ 2000 * p.length := by
  induction p with
  | nil => simp
  | cons i tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := ramInstrBits_le_of_instrLtC (h i List.mem_cons_self)
      have := ih fun j hj => h j (List.mem_cons_of_mem _ hj); omega

private theorem gReg_lt_immCapC {r_A u : ℕ} (hrA : r_A + 4096 < immCapC) (hu : u < 16) :
    (gReg (r_R := rChain) (r_A := r_A) u hu).val < immCapC := by
  simp only [gReg, fA, rChain]; omega

private theorem sysReg_lt_immCapC {r_R r_A k : ℕ} (hk : k < 22) :
    (sysReg (r_R := r_R) (r_A := r_A) k hk).val < immCapC := by
  simp only [sysReg]; unfold immCapC; omega

private theorem scanBytesCode_progLtC {r_A w basePC : ℕ}
    (hw : 9 ≤ w) (hwHi : w ≤ 192) (hrA : r_A + 4096 < immCapC)
    (hPC : basePC + 120 < immCapC) :
    ProgLtC (scanBytesCode (r_A := r_A) w basePC) := by
  have hPow : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans hwHi (by decide))
  have hMaskLt : ∀ r < 9, stride9Mask w r < immCapC := fun r hr => lt_of_lt_of_le (stride9Mask_lt_two_pow hw hr) hPow
  have hG : ∀ (u : ℕ) (hu : u < 16), (gReg (r_R := rChain) (r_A := r_A) u hu).val < immCapC := fun _ hu => gReg_lt_immCapC hrA hu
  have hSys : ∀ (k : ℕ) (hk : k < 22), (sysReg (r_R := rChain) (r_A := r_A + 16) k hk).val < immCapC := fun _ hk => sysReg_lt_immCapC hk
  have hwLt : w < immCapC := by unfold immCapC; omega
  have hWS : ∀ (r : ℕ) (hr : r < 16), r < 9 → ProgLtC (wordStateOne (r_A := r_A) w (basePC + 40) (basePC + 85) r hr) := by
    intro r hr hr9; have hn := (nextRem9_spec w r hw hr9).1
    simp only [wordStateOne, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
      simp only [InstrLtC, rGWord, rGAddr, rGTmp, regOne, hG, hSys, and_self, true_and] <;> omega
  simp only [scanBytesCode, wordStatesAll, progLtC_append_iff]
  repeat' constructor
  · simp only [scanSetupCode, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [InstrLtC, rGNine, rGW, hG, true_and] <;> first | exact hMaskLt _ (by decide) | exact hwLt | (unfold immCapC; decide)
  · simp only [scanAlignLoopCode, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [InstrLtC, rGTmp, rGPos, rGW, rGOff, rGAddr, rGNine, rGWord, regTmp2, regOne, regZero, hG, hSys, and_self, true_and] <;> omega
  · simp only [idxTableCode, ProgLtC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) |
      (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | rfl) <;>
      simp only [InstrLtC, rGOff, rGTmp, hG, true_and] <;> omega
  · exact hWS 0 _ (by decide)
  · exact hWS 1 _ (by decide)
  · exact hWS 2 _ (by decide)
  · exact hWS 3 _ (by decide)
  · exact hWS 4 _ (by decide)
  · exact hWS 5 _ (by decide)
  · exact hWS 6 _ (by decide)
  · exact hWS 7 _ (by decide)
  · exact hWS 8 _ (by decide)
  · simp only [wordExitStubs, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [InstrLtC, rGOff, hG, true_and] <;> omega
  · simp only [scanByteTailCode, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [InstrLtC, rGTmp, rGAddr, rGPos, rGW, rGOff, rGWord, rGNine, regTmp2, regOne, regZero, hG, hSys, and_self, true_and] <;> omega

private theorem bitsToNat_lt_two_pow_len :
    ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by have ih := bitsToNat_lt_two_pow_len bs; cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

theorem guardTailCode_instrBits_le {r_A w ℓ kPt guardPC afterDPC abortPC : ℕ}
    (kind : GuardKind) (hw : 64 ≤ w) (hwHi : w ≤ 192)
    (hrA : r_A + 4096 < immCapC) (hEll : 26 * ℓ + 20000 < immCapC) (hkPt : kPt ≤ 512)
    (hPC : guardPC + 530 < immCapC) (hAfter : afterDPC < immCapC) (hAbort : abortPC < immCapC) :
    ((guardTailCode (r_A := r_A) kind w ℓ kPt guardPC afterDPC abortPC).map ramInstrBits).sum ≤
      2000 * 520 := by
  have hG : ∀ (u : ℕ) (hu : u < 16), (gReg (r_R := rChain) (r_A := r_A) u hu).val < immCapC := fun _ hu => gReg_lt_immCapC hrA hu
  have hSys : ∀ (k : ℕ) (hk : k < 22), (sysReg (r_R := rChain) (r_A := r_A + 16) k hk).val < immCapC := fun _ hk => sysReg_lt_immCapC hk
  have hTp := kind.tagPrefix_len_le
  have hSmallC : 20000 < immCapC := by unfold immCapC; decide
  have hPrefSm : ∀ (pref : List Bool) (sk : ℕ), pref.length ≤ 16 → sk < immCapC →
      ProgLtC (guardPrefixIfMatchCode (r_A := r_A) pref sk) := fun pref sk hPL hSk => by
    have h1 : pref.length < immCapC := by omega
    have h2 : 2 ^ pref.length - 1 < immCapC := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hPL; unfold immCapC; omega
    have h3 : bitsToNat pref < immCapC := by
      have := lt_of_lt_of_le (bitsToNat_lt_two_pow_len pref) (Nat.pow_le_pow_right (by decide) hPL); unfold immCapC; omega
    simp only [guardPrefixIfMatchCode, ProgLtC, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [InstrLtC, rGTmp, rGOff, rGWord, regOutLen, hG, hSys, h1, h2, h3, hSk, and_self]
  have hSm : ProgLtC (guardTailCode (r_A := r_A) kind w ℓ kPt guardPC afterDPC abortPC) := by
    simp only [guardTailCode, progLtC_append_iff]
    repeat' constructor
    all_goals first
      | exact scanBytesCode_progLtC (by omega) hwHi hrA (by omega)
      | exact hPrefSm _ _ (by rw [List.length_append, encode_aes256CbcEnc_tag_len]; omega) (by omega)
      | exact hPrefSm _ _ (by rw [List.length_append, encode_ptEncBytes_tag_len]; omega) (by omega)
      | exact hPrefSm _ _ (by rw [List.length_append, encode_spqrChainNextKey_tag_len]; omega) (by omega)
      | exact hPrefSm _ _ (by rw [List.length_append, encode_signalMsgEncode_tag_len]; omega) (by omega)
      | (simp only [ProgLtC, List.mem_cons, List.not_mem_nil, or_false]; intro _ hm;
         rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [InstrLtC, rGW, rGTmp, rGPos, rGOff, rGAddr, rGWord, regTmp2, regOutLen, regOne, regZero,
             hG, hSys, hAbort, hAfter, and_self, true_and] <;> omega)
  simpa [guardTailCode_length] using ramInstrBits_sum_le_of_progLtC hSm

theorem ramInstrBits_mapInstr_castReg16 {r_R r_A : ℕ} (instr : RAMInstr (linkRegs r_R r_A)) :
    ramInstrBits (mapInstr castReg16 instr) = ramInstrBits instr := by
  cases instr with
  | branch c _ => cases c <;> rfl
  | _ => rfl

theorem guardSingleHubProg_ramProgramBits_le {r_A w ℓ kPt abortPC : ℕ}
    (kind : GuardKind) (mode : CapMode) (p₀ : RAMProgram (linkRegs rChain r_A))
    (hw : 64 ≤ w) (hwHi : w ≤ 192) (hrA : r_A + 4096 < immCapC)
    (hEll : 26 * ℓ + 20000 < immCapC) (hkPt : kPt ≤ 512)
    (hPLen : p₀.length + 530 < immCapC) (hAbort : abortPC < immCapC) :
    ramProgramBits (guardSingleHubProg kind mode w ℓ kPt abortPC p₀) ≤
      ramProgramBits p₀ + 1050000 := by
  let p' := guardSingleHubProg kind mode w ℓ kPt abortPC p₀
  have hAfterLt : modeAfterDPC mode < immCapC := by
    unfold modeAfterDPC; cases mode <;> (unfold immCapC; decide)
  have hTailBits := guardTailCode_instrBits_le (r_A := r_A) kind hw hwHi hrA hEll hkPt
    hPLen hAfterLt hAbort
  have hSetSum : (((p₀.map (mapInstr castReg16)).set (class0JumpPC mode) (.jump p₀.length)).map
      ramInstrBits).sum ≤ (p₀.map ramInstrBits).sum + 400 := by
    have hMapEq : ((p₀.map (mapInstr castReg16)).map ramInstrBits).sum =
        (p₀.map ramInstrBits).sum := by
      simp [List.map_map, Function.comp_def, ramInstrBits_mapInstr_castReg16]
    have hJBits : ramInstrBits (.jump p₀.length : RAMInstr (linkRegs rChain (r_A + 16))) ≤ 400 := by
      dsimp only [ramInstrBits]
      have := natFieldBits_lt_immCapC (by omega : p₀.length < immCapC)
      omega
    have hSetLe : ∀ (xs : List (RAMInstr (linkRegs rChain (r_A + 16)))) (idx : ℕ)
        (v : RAMInstr (linkRegs rChain (r_A + 16))),
        ((xs.set idx v).map ramInstrBits).sum ≤ (xs.map ramInstrBits).sum + ramInstrBits v := by
      intro xs idx v
      induction xs generalizing idx with
      | nil => simp
      | cons _ tl ih =>
          cases idx with
          | zero => simp; omega
          | succ k =>
              simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
              have := ih k; omega
    calc (((p₀.map (mapInstr castReg16)).set (class0JumpPC mode) (.jump p₀.length)).map
          ramInstrBits).sum
        ≤ ((p₀.map (mapInstr castReg16)).map ramInstrBits).sum +
            ramInstrBits (.jump p₀.length : RAMInstr (linkRegs rChain (r_A + 16))) :=
          hSetLe _ _ _
      _ ≤ (p₀.map ramInstrBits).sum + 400 := by rw [hMapEq]; omega
  have hRegBits : natFieldBits (linkRegs rChain (r_A + 16)) ≤
      natFieldBits (linkRegs rChain r_A) + 400 := by
    have hLt : linkRegs rChain (r_A + 16) < immCapC := by
      unfold linkRegs rChain; omega
    have := natFieldBits_lt_immCapC hLt
    omega
  have hLenBits : natFieldBits p'.length ≤ 400 := by
    have hLt : p'.length < immCapC := by
      dsimp only [p']; rw [guardSingleHubProg_length]; omega
    have := natFieldBits_lt_immCapC hLt
    omega
  dsimp only [p', guardSingleHubProg, ramProgramBits]
  rw [List.map_append, List.sum_append]
  change natFieldBits (linkRegs rChain (r_A + 16)) + natFieldBits p'.length + _ ≤ _
  omega

end GuardGadgets

/-! ### Deterministic Multi-Step Relation (`DetSteps`) & `guardTailCode` Execution -/

section GuardExec

/-- `k` deterministic non-query `.next` transitions of `ramStepWithin` preserving `< 2 ^ w` touched
addresses and `queries`. -/
inductive DetSteps {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) :
    ℕ → RAMCfg r → RAMCfg r → Prop where
  | refl (c : RAMCfg r) : DetSteps w maxTime p 0 c c
  | step {k : ℕ} {c c₁ c₂ : RAMCfg r} :
      c.time ≤ maxTime →
      c₁.queries = c.queries →
      (∀ a ∈ c₁.touched, a < 2 ^ w ∨ a ∈ c.touched) →
      (∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol)) →
      (∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
         [BitCodec (Σ q : spec.Domain, spec.Range q)],
         ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c₁)) →
      DetSteps w maxTime p k c₁ c₂ →
      DetSteps w maxTime p (k + 1) c c₂

theorem DetSteps.trans {r w maxTime k₁ k₂ : ℕ} {p : RAMProgram r} {c₁ c₂ c₃ : RAMCfg r}
    (h₁ : DetSteps w maxTime p k₁ c₁ c₂) (h₂ : DetSteps w maxTime p k₂ c₂ c₃) :
    DetSteps w maxTime p (k₁ + k₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step ht hq htc hnq hst _ ih =>
      rw [Nat.succ_add]
      exact DetSteps.step ht hq htc hnq hst (ih h₂)

theorem DetSteps.mono_le {r w maxTime k₁ k₂ : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k₁ c₁ c₂) (hk : k₁ ≤ k₂) :
    ∃ k ≤ k₂, DetSteps w maxTime p k c₁ c₂ :=
  ⟨k₁, hk, h⟩

theorem DetSteps.queries_eq {r w maxTime k : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k c₁ c₂) : c₂.queries = c₁.queries := by
  induction h with
  | refl => rfl
  | step _ hq _ _ _ _ ih => exact ih.trans hq

theorem DetSteps.touched_lt {r w maxTime k : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k c₁ c₂) (h₁ : ∀ a ∈ c₁.touched, a < 2 ^ w) :
    ∀ a ∈ c₂.touched, a < 2 ^ w := by
  induction h with
  | refl => exact h₁
  | step _ _ htc _ _ _ ih =>
      exact ih fun a ha => (htc a ha).elim id (h₁ a)

theorem DetSteps.ramRunWithin_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime k fuel : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k c₁ c₂) :
    ramRunWithin (spec := spec) w RAMMacros.none p maxTime (k + fuel) c₁ =
      ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c₂ := by
  induction h with
  | refl => simp
  | step _ _ _ _ hst _ ih =>
      rw [Nat.succ_add, ramRunWithin, hst, pure_bind]
      exact ih

theorem card_le_two_pow_of_lt {w : ℕ} {s : Finset ℕ} (h : ∀ a ∈ s, a < 2 ^ w) :
    s.card ≤ 2 ^ w :=
  le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (h a ha)) (by simp)

theorem DetSteps.ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q k fuel : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k c₁ c₂)
    (hQ : c₁.queries ≤ Q) (hTch : ∀ a ∈ c₁.touched, a < 2 ^ w)
    (hCont : ramRunHaltsAt spec w p maxTime Q (2 ^ w) ansB (fun _ => True) post fuel c₂) :
    ramRunHaltsAt spec w p maxTime Q (2 ^ w) ansB (fun _ => True) post (k + fuel) c₁ := by
  induction h with
  | refl => simpa using hCont
  | @step k' c c_mid _ ht hq htc hnq hst _ ih =>
      rw [Nat.succ_add]
      have hQMid : c_mid.queries ≤ Q := by omega
      have hTchMid : ∀ a ∈ c_mid.touched, a < 2 ^ w :=
        fun a ha => (htc a ha).elim id (hTch a)
      have hIH := ih hQMid hTchMid hCont
      refine ⟨ht, hQ, card_le_two_pow_of_lt hTch, trivial, ?_, fun st hstSupp => ?_⟩
      · unfold ramQueryPreOK
        rcases hp : p[c.pc]? with _ | instr
        · trivial
        · cases instr with
          | query p' l' o' n' => exact False.elim (hnq p' l' o' n' hp)
          | _ => trivial
      · dsimp only [supportAnsAt] at hstSupp
        rw [hst, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hstSupp
        subst hstSupp
        exact hIH

private theorem DetSteps.congr_k {r w maxTime k₁ k₂ : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k₁ c₁ c₂) (hk : k₁ = k₂) :
    DetSteps w maxTime p k₂ c₁ c₂ :=
  hk ▸ h

private theorem progAt_shift {r : ℕ} {p seg : RAMProgram r} {a : ℕ} (b : ℕ)
    (h : ProgAt p a seg) (hab : a = b) : ProgAt p b seg :=
  hab ▸ h

private theorem detStep_one {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hs : traceStepSafeDet w instr c.data) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := traceStepPC c.pc instr c.data, data := stepData instr c.data,
               time := c.time + 1, touched := stepTouched instr c.data c.touched } :=
  DetSteps.step
    (c₁ := { c with pc := traceStepPC c.pc instr c.data, data := stepData instr c.data,
                    time := c.time + 1, touched := stepTouched instr c.data c.touched })
    (by omega) rfl (fun _ h => traceStepSafeDet_touched_mem hs h)
    (fun _ _ _ _ h => traceStepSafeDet_not_query hs _ _ _ _ (Option.some.inj (hp.symm.trans h)))
    (fun {_} {_} _ _ => ramStepWithin_trace_one hp (traceStepSafeDet_imp_traceStepSafe hs) hT)
    (DetSteps.refl _)

private theorem detSteps_runSeg {r w basePC : ℕ} (maxTime : ℕ) {p seg : RAMProgram r}
    (hProg : ProgAt p basePC seg) (n : ℕ) (c : RAMCfg r)
    (hSafe : runSegSafeDet w basePC seg n c.pc c.data) (hTime : c.time + n ≤ maxTime) :
    let res := runSeg basePC seg n c.pc c.data c.touched
    DetSteps w maxTime p n c
      { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 } :=
  runSeg_chain hProg (fun k c₁ c₂ => c₁.time + k ≤ maxTime → DetSteps w maxTime p k c₁ c₂)
    (fun c₁ _ => DetSteps.refl c₁)
    (fun k _ _ _ hp hs ih htk =>
      DetSteps.congr_k ((detStep_one hp hs (by omega)).trans (ih (by dsimp only; omega))) (by omega))
    n c hSafe hTime

private theorem detSteps_runSeg_at {r w basePC startPC : ℕ} (maxTime : ℕ) {p seg : RAMProgram r}
    (hProg : ProgAt p basePC seg) (n : ℕ) (c : RAMCfg r) (hpc : c.pc = startPC)
    (hSafe : runSegSafeDet w basePC seg n startPC c.data) (hTime : c.time + n ≤ maxTime) :
    let res := runSeg basePC seg n startPC c.data c.touched
    DetSteps w maxTime p n c
      { c with pc := res.1, data := res.2.1, time := c.time + n, touched := res.2.2 } := by
  subst hpc; exact detSteps_runSeg maxTime hProg n c hSafe hTime

private theorem runSeg_regs_of_forall {r : ℕ} (basePC : ℕ) (seg : RAMProgram r) (rg : Fin r)
    (h : ∀ instr ∈ seg, instrWritesReg rg instr = false) (n pc : ℕ) (x : RAMData r) (t : Finset ℕ) :
    (runSeg basePC seg n pc x t).2.1.regs rg = x.regs rg :=
  runSeg_regs_of_not_written basePC seg rg
    (List.any_eq_false.2 fun instr hm => Bool.eq_false_iff.1 (h instr hm)) n pc x t

private theorem detStep_const {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d : Fin r} {v : ℕ} (hp : p[c.pc]? = some (.const d v))
    (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } :=
  detStep_one hp hF hT

private theorem detStep_bin {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {op : RAMBinOp} {d i j : Fin r} (hp : p[c.pc]? = some (.bin op d i j))
    (hF : Fits w (op.eval (c.data.regs i) (c.data.regs j))) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := c.data.set d (op.eval (c.data.regs i) (c.data.regs j)),
               time := c.time + 1 } :=
  detStep_one hp hF hT

private theorem detStep_load {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d a : Fin r} (hp : p[c.pc]? = some (.load d a))
    (hAddr : c.data.regs a < 2 ^ w) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1,
               touched := insert (c.data.regs a) c.touched } :=
  detStep_one hp hAddr hT

private theorem detStep_copy {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d s : Fin r} (hp : p[c.pc]? = some (.copy d s)) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 } :=
  detStep_one hp trivial hT

private theorem detStep_store {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {a s : Fin r} (hp : p[c.pc]? = some (.store a s))
    (hAddr : c.data.regs a < 2 ^ w) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1, touched := insert (c.data.regs a) c.touched } :=
  detStep_one hp hAddr hT

private theorem detStep_jump {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {tgt : ℕ} (hp : p[c.pc]? = some (.jump tgt)) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c { c with pc := tgt, time := c.time + 1 } :=
  detStep_one (w := w) hp trivial hT

private theorem detStep_branch_lt {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {i j : Fin r} {tgt : ℕ} (hp : p[c.pc]? = some (.branch (.lt i j) tgt))
    (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := if decide (c.data.regs i < c.data.regs j) then tgt else c.pc + 1,
               time := c.time + 1 } := by
  have h := detStep_one (w := w) hp trivial hT
  by_cases hlt : c.data.regs i < c.data.regs j <;>
    simpa only [traceStepPC, stepData, stepTouched, hlt, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using h

private theorem detStep_branch_eq {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {i j : Fin r} {tgt : ℕ} (hp : p[c.pc]? = some (.branch (.eq i j) tgt))
    (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := if decide (c.data.regs i = c.data.regs j) then tgt else c.pc + 1,
               time := c.time + 1 } := by
  have h := detStep_one (w := w) hp trivial hT
  by_cases heq : c.data.regs i = c.data.regs j <;>
    simpa only [traceStepPC, stepData, stepTouched, heq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using h

/-! ### Bit-array & `bytesAt` Helpers -/

private theorem bitsToNat_testBit_lt' :
    ∀ (bs : List Bool) (k : ℕ) (hk : k < bs.length), (bitsToNat bs).testBit k = bs[k]
  | [], _, hk => by simp at hk
  | b :: bs, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: bs, k + 1, hk => by
      simp only [bitsToNat, List.getElem_cons_succ, Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b
        · dsimp; omega
        · dsimp; omega
      rw [hdiv]
      exact bitsToNat_testBit_lt' bs k (Nat.lt_of_succ_lt_succ hk)

private theorem packBits_word_testBit {w : ℕ} (hw : 0 < w) (bits : List Bool) (wi off : ℕ)
    (hoff : off < w) (hpos : wi * w + off < bits.length) :
    ∃ hwi : wi < (packBits w bits).length,
      ((packBits w bits)[wi]'hwi).testBit off = bits[wi * w + off] := by
  have hwi : wi < (packBits w bits).length := by
    rw [packBits_length hw]; unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_div_iff_mul_lt hw |>.2 (by omega)
  refine ⟨hwi, ?_⟩
  rw [packBits_getElem bits wi hwi]
  have htk : off < ((bits.drop (wi * w)).take w).length := by
    simp only [List.length_take, List.length_drop]; omega
  rw [bitsToNat_testBit_lt' _ off htk, List.getElem_take, List.getElem_drop]

@[expose] def bytesAt (bits : List Bool) (pos : ℕ) (bs : Bytes) : Prop :=
  ∃ pref suf, bits = pref ++ BitCodec.encode bs ++ suf ∧ pref.length = pos

private theorem bytesAt_len_le {bits : List Bool} {pos : ℕ} {bs : Bytes}
    (h : bytesAt bits pos bs) : pos + 9 * bs.length + 1 ≤ bits.length := by
  obtain ⟨pref, suf, rfl, rfl⟩ := h
  simp only [List.length_append, encode_bv8_list_len]; omega

private theorem bytesAt_nil_getElem {bits : List Bool} {pos : ℕ} (h : bytesAt bits pos []) :
    ∃ hlt : pos < bits.length, bits[pos]'hlt = false := by
  obtain ⟨pref, suf, hEq, rfl⟩ := h
  have hNil : BitCodec.encode ([] : Bytes) = [false] := rfl
  refine ⟨by rw [hEq, hNil]; simp, ?_⟩
  subst hEq
  simp only [hNil, List.append_assoc, List.singleton_append,
    List.getElem_append_right (le_refl pref.length), Nat.sub_self, List.getElem_cons_zero]

private theorem bytesAt_cons {bits : List Bool} {pos : ℕ} {b : BitVec 8} {rest : Bytes}
    (h : bytesAt bits pos (b :: rest)) :
    (∃ hlt : pos < bits.length, bits[pos]'hlt = true) ∧ bytesAt bits (pos + 9) rest := by
  obtain ⟨pref, suf, hEq, rfl⟩ := h
  have hEnc : BitCodec.encode (b :: rest) =
      (true :: BitCodec.encode b) ++ BitCodec.encode rest := rfl
  have hBLen : (true :: BitCodec.encode b).length = 9 := by simp [encode_bitVec_length]
  refine ⟨⟨by rw [hEq, hEnc]; simp, ?_⟩,
    ⟨pref ++ (true :: BitCodec.encode b), suf, ?_, by simp [hBLen]⟩⟩
  · subst hEq
    simp only [hEnc, List.append_assoc, List.cons_append,
      List.getElem_append_right (le_refl pref.length), Nat.sub_self, List.getElem_cons_zero]
  · rw [hEq, hEnc]; simp [List.append_assoc]

private theorem bytesAt_drop {bits : List Bool} :
    ∀ (k : ℕ) {pos : ℕ} {bs : Bytes}, k ≤ bs.length → bytesAt bits pos bs →
      (∀ j < k, ∃ hlt : pos + 9 * j < bits.length, bits[pos + 9 * j]'hlt = true) ∧
      bytesAt bits (pos + 9 * k) (bs.drop k)
  | 0, _, _, _, hB => ⟨fun _ hj => by omega, by simpa using hB⟩
  | _ + 1, _, [], hk, _ => by simp at hk
  | k + 1, pos, _ :: _, hk, hB => by
      obtain ⟨h0, hNext⟩ := bytesAt_cons hB
      obtain ⟨hRest, hDrop⟩ := bytesAt_drop k (Nat.le_of_succ_le_succ hk) hNext
      refine ⟨fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simpa using h0
        | succ j' =>
            obtain ⟨hlt, hEq⟩ := hRest j' (Nat.lt_of_succ_lt_succ hj)
            have hIdx : pos + 9 * (j' + 1) = pos + 9 + 9 * j' := by omega
            exact ⟨by omega, by simpa [hIdx] using hEq⟩
      · rw [List.drop_succ_cons]
        have hIdx : pos + 9 * (k + 1) = pos + 9 + 9 * k := by omega
        rwa [hIdx]

structure GuardMemInv {r_A : ℕ} (w o : ℕ) (bits : List Bool) (m₀ : ℕ → ℕ) (t₀ : Finset ℕ)
    (c : RAMCfg (linkRegs rChain (r_A + 16))) : Prop where
  hZero : c.data.regs regZero = 0
  hOne : c.data.regs regOne = 1
  hTmp2 : c.data.regs regTmp2 = o
  hOutLen : c.data.regs regOutLen = bits.length
  hMemEq : c.data.mem = m₀
  hWords : ∀ wi (hwi : wi < (packBits w bits).length), m₀ (o + wi) = (packBits w bits)[wi]
  hFitBits : Fits w bits.length
  hFitOut : Fits w (o + (packBits w bits).length)
  hIcoSub : Finset.Ico o (o + (packBits w bits).length) ⊆ t₀
  hTouched : c.touched = t₀

private theorem guardMemInv_of_frame {r_A w o : ℕ} {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    {c c' : RAMCfg (linkRegs rChain (r_A + 16))} (hInv : GuardMemInv w o bits m₀ t₀ c)
    (hCast : ∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg))
    (hMem : c'.data.mem = c.data.mem := by rfl) (hTch : c'.touched = t₀ := by rfl) :
    GuardMemInv w o bits m₀ t₀ c' :=
  { hZero := (hCast regZero).trans hInv.hZero, hOne := (hCast regOne).trans hInv.hOne
    hTmp2 := (hCast regTmp2).trans hInv.hTmp2, hOutLen := (hCast regOutLen).trans hInv.hOutLen
    hMemEq := hMem.trans hInv.hMemEq, hWords := hInv.hWords
    hFitBits := hInv.hFitBits, hFitOut := hInv.hFitOut
    hIcoSub := hInv.hIcoSub, hTouched := hTch }

private theorem guardMemInv_set_gReg {r_A w o u v pc' time' : ℕ} {hu : u < 16}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    {c : RAMCfg (linkRegs rChain (r_A + 16))}
    (hInv : GuardMemInv w o bits m₀ t₀ c) (hTch : t₀ = t₀ := rfl) :
    GuardMemInv w o bits m₀ t₀
      { c with pc := pc', data := c.data.set (gReg u hu) v, time := time', touched := t₀ } :=
  guardMemInv_of_frame hInv (fun rg => by simp [RAMData.set]) rfl hTch

private theorem bitVal_shift_and_eq {w pos : ℕ} {bits : List Bool} (hw0 : 0 < w)
    (hPosLt : pos < bits.length) :
    let hOffLt : pos % w < w := Nat.mod_lt pos hw0
    let hDivAdd : pos / w * w + pos % w = pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod pos w
    let hWiLt := (packBits_word_testBit hw0 bits (pos / w) (pos % w) hOffLt (by rw [hDivAdd]; exact hPosLt)).1
    (((packBits w bits)[pos / w]'hWiLt) >>> (pos % w)) &&& 1 = if bits[pos]'hPosLt then 1 else 0 := by
  intro hOffLt hDivAdd hWiLt
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have htb : ((packBits w bits)[pos / w]'hWiLt).testBit (pos % w) = bits[pos]'hPosLt := by
    simpa [hDivAdd] using (packBits_word_testBit hw0 bits (pos / w) (pos % w) hOffLt (by rw [hDivAdd]; exact hPosLt)).2
  rw [Nat.testBit_eq_decide_div_mod_eq] at htb
  have hMod2 : ((packBits w bits)[pos / w]'hWiLt) / 2 ^ (pos % w) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hbp : bits[pos]'hPosLt <;> simp [hbp] at htb ⊢ <;> omega

private abbrev readBit6Code {r_A : ℕ} : RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .bin .div rGTmp rGPos rGW, .bin .mod rGOff rGPos rGW,
    .bin .add rGAddr regTmp2 rGTmp, .load rGWord rGAddr,
    .bin .shiftRight rGTmp rGWord rGOff, .bin .and rGTmp rGTmp regOne ]

/-- 6-step bit read `[div, mod, add, load, shiftRight, and]` starting at `pc₀`, returning
`rGTmp = if bits[pos] then 1 else 0` and preserving `GuardMemInv` and `castReg16` registers! -/
private theorem readBit6_detSteps {r_A w o pc₀ pos : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w)
    (hProg : ProgAt p pc₀ (readBit6Code (r_A := r_A)))
    (c : RAMCfg (linkRegs rChain (r_A + 16)))
    (hInv : GuardMemInv w o bits m₀ t₀ c)
    (hRW : c.data.regs rGW = w) (hRPos : c.data.regs rGPos = pos)
    (hPosLt : pos < bits.length) (hpc : c.pc = pc₀) (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p 6 c c' ∧
      c'.pc = pc₀ + 6 ∧
      c'.time = c.time + 6 ∧
      GuardMemInv w o bits m₀ t₀ c' ∧
      c'.data.regs rGTmp = (if bits[pos]'hPosLt then 1 else 0) ∧
      c'.data.regs rGOff = pos % w ∧
      c'.data.regs rGAddr = o + pos / w ∧
      (∀ (u : ℕ) (hu : u < 16), u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 13 →
        c'.data.regs (gReg u hu) = c.data.regs (gReg u hu)) ∧
      (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  have hw0 : 0 < w := by omega
  have hOneLtPow : 1 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  have hFitPos : pos < 2 ^ w := lt_trans hPosLt hInv.hFitBits
  have hOffLt : pos % w < w := Nat.mod_lt pos hw0
  have hDivAdd : pos / w * w + pos % w = pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod pos w
  have hWiLt := (packBits_word_testBit hw0 bits (pos / w) (pos % w) hOffLt (by rw [hDivAdd]; exact hPosLt)).1
  have hAddrLt : o + pos / w < 2 ^ w := lt_trans (Nat.add_lt_add_left hWiLt o) hInv.hFitOut
  have hTchIns : insert (o + pos / w) t₀ = t₀ :=
    Finset.insert_eq_of_mem (hInv.hIcoSub
      (Finset.mem_Ico.2 ⟨Nat.le_add_right o (pos / w), Nat.add_lt_add_left hWiLt o⟩))
  have hWordFits : (packBits w bits)[pos / w]'hWiLt < 2 ^ w := packBits_mem_lt bits (List.getElem_mem hWiLt)
  have hMemW : c.data.mem (o + pos / w) = (packBits w bits)[pos / w]'hWiLt := by
    rw [hInv.hMemEq, hInv.hWords (pos / w) hWiLt]
  have hSafe : runSegSafeDet w pc₀ (readBit6Code (r_A := r_A)) 6 pc₀ c.data := by
    simp only [runSegSafeDet, readBit6Code, traceStepPC, traceStepSafeDet, stepData, RAMData.set,
      RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, update_gReg_gReg, update_gReg_sysReg,
      hRW, hRPos, hInv.hTmp2, hInv.hOne, hMemW, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.sub_self, le_refl, Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
    exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hFitPos, lt_trans hOffLt Nat.lt_two_pow_self,
      hAddrLt, hAddrLt, Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hWordFits,
      lt_of_le_of_lt Nat.and_le_right hOneLtPow⟩
  have hDet := detSteps_runSeg_at maxTime hProg 6 c hpc hSafe hTime
  set res := runSeg pc₀ (readBit6Code (r_A := r_A)) 6 pc₀ c.data c.touched
  have hCast : ∀ rg : Fin (linkRegs rChain r_A), res.2.1.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
    fun rg => runSeg_regs_of_forall pc₀ _ _
      (by intro i hi; simp only [readBit6Code, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [instrWritesReg, (castReg16_ne_gReg rg _).symm]) 6 pc₀ c.data c.touched
  have hMem : res.2.1.mem = c.data.mem := runSeg_mem_of_no_store pc₀ _ rfl 6 pc₀ c.data c.touched
  have hEval : res.1 = pc₀ + 6 ∧ res.2.2 = t₀ ∧
      res.2.1.regs rGTmp = (if bits[pos]'hPosLt then 1 else 0) ∧
      res.2.1.regs rGOff = pos % w ∧ res.2.1.regs rGAddr = o + pos / w := by
    simp only [res, runSeg, readBit6Code, traceStepPC, stepData, stepTouched, RAMData.set,
      RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, update_gReg_gReg, update_gReg_sysReg,
      hRW, hRPos, hInv.hTmp2, hInv.hOne, hInv.hTouched, hMemW, hTchIns, Nat.add_assoc,
      Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ↓reduceIte, Nat.reduceEqDiff, bitVal_shift_and_eq hw0 hPosLt, and_self]
  refine ⟨_, hDet, hEval.1, rfl, guardMemInv_of_frame hInv hCast hMem hEval.2.1,
    hEval.2.2.1, hEval.2.2.2.1, hEval.2.2.2.2, fun u hu h9 h10 h11 h13 => ?_, hCast⟩
  exact runSeg_regs_of_forall pc₀ _ (gReg u hu)
    (by intro i hi; simp only [readBit6Code, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [instrWritesReg, decide_eq_false_iff_not]; exact gReg_ne_gReg (by omega))) 6 pc₀ c.data c.touched

private theorem scanByteTailLoop_detSteps {r_A w o tailInitPC : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w)
    (hProg : ProgAt p tailInitPC
      (scanByteTailCode (r_A := r_A) (tailInitPC + 3) (tailInitPC + 12)))
    (remBs : Bytes) :
    ∀ (pos : ℕ) (c : RAMCfg (linkRegs rChain (r_A + 16))),
      GuardMemInv w o bits m₀ t₀ c →
      c.data.regs rGW = w → c.data.regs rGNine = 9 → c.data.regs rGPos = pos →
      bytesAt bits pos remBs → c.pc = tailInitPC + 3 →
      c.time + 9 * remBs.length + 8 ≤ maxTime →
      ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
        k ≤ 9 * remBs.length + 8 ∧
        DetSteps w maxTime p k c c' ∧
        c'.pc = tailInitPC + 13 ∧
        c'.time ≤ c.time + 9 * remBs.length + 8 ∧
        c'.data.regs rGPos = pos + 9 * remBs.length + 1 ∧
        GuardMemInv w o bits m₀ t₀ c' ∧
        (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  have hRB : ProgAt p (tailInitPC + 3) (readBit6Code (r_A := r_A)) :=
    progAt_slice hProg 3 6 (by simp)
  induction remBs with
  | nil =>
      intro pos c hInv hRW hR9 hRPos hBA hpc hTime
      have hPosBound := bytesAt_len_le hBA
      obtain ⟨c6, s06, hpc6, ht6, hInv6, hBV6, _, _, hPres6, hCast6⟩ :=
        readBit6_detSteps maxTime hw hRB c hInv hRW hRPos (by omega) hpc (by simp at hTime; omega)
      have hP6 := (hPres6 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRPos
      obtain ⟨_, hFalse⟩ := bytesAt_nil_getElem hBA
      rw [hFalse] at hBV6; simp only [Bool.false_eq_true, ↓reduceIte] at hBV6
      have hSafe : runSegSafeDet w tailInitPC
          (scanByteTailCode (r_A := r_A) (tailInitPC + 3) (tailInitPC + 12)) 2 (tailInitPC + 9) c6.data := by
        simp only [runSegSafeDet, scanByteTailCode, traceStepPC, traceStepSafeDet, stepData,
          RAMBinOp.eval, hBV6, hInv6.hZero, hInv6.hOne, hP6, Nat.add_sub_cancel_left,
          Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte,
          true_and, and_true]
        exact lt_of_le_of_lt (by omega) hInv.hFitBits
      have s78 := detSteps_runSeg_at maxTime hProg 2 c6 (by omega) hSafe (by simp at hTime; omega)
      set res := runSeg tailInitPC (scanByteTailCode (r_A := r_A) (tailInitPC + 3) (tailInitPC + 12))
        2 (tailInitPC + 9) c6.data c6.touched
      have hEv : res.1 = tailInitPC + 13 ∧ res.2.1.regs rGPos = pos + 1 ∧
          res.2.1.mem = c6.data.mem ∧ res.2.2 = t₀ ∧
          (∀ rg : Fin (linkRegs rChain r_A), res.2.1.regs (castReg16 rg) = c6.data.regs (castReg16 rg)) := by
        simp only [res, runSeg, scanByteTailCode, traceStepPC, stepData, stepTouched, RAMData.set,
          RAMBinOp.eval, hBV6, hInv6.hZero, hInv6.hOne, hInv6.hTouched, hP6, update_gReg_gReg,
          update_gReg_castReg16, Nat.add_assoc, Nat.add_sub_cancel_left, List.getElem?_cons_zero,
          List.getElem?_cons_succ, ↓reduceIte, and_self, implies_true]
      exact ⟨8, _, by decide, s06.trans s78, hEv.1, by simp [ht6], hEv.2.1,
        guardMemInv_of_frame hInv6 hEv.2.2.2.2 hEv.2.2.1 hEv.2.2.2.1,
        fun rg => (hEv.2.2.2.2 rg).trans (hCast6 rg)⟩
  | cons b rest ih =>
      intro pos c hInv hRW hR9 hRPos hBA hpc hTime
      have hPosBound := bytesAt_len_le hBA
      obtain ⟨c6, s06, hpc6, ht6, hInv6, hBV6, _, _, hPres6, hCast6⟩ :=
        readBit6_detSteps maxTime hw hRB c hInv hRW hRPos (by omega) hpc (by simp at hTime; omega)
      have hP6 := (hPres6 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRPos
      have hN6 := (hPres6 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR9
      have hW6 := (hPres6 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRW
      obtain ⟨⟨_, hTrue⟩, hNextBA⟩ := bytesAt_cons hBA
      rw [hTrue] at hBV6; simp only [↓reduceIte] at hBV6
      have hSafe : runSegSafeDet w tailInitPC
          (scanByteTailCode (r_A := r_A) (tailInitPC + 3) (tailInitPC + 12)) 3 (tailInitPC + 9) c6.data := by
        simp only [runSegSafeDet, scanByteTailCode, traceStepPC, traceStepSafeDet, stepData,
          RAMBinOp.eval, hBV6, hInv6.hZero, hP6, hN6, Nat.add_assoc,
          Nat.add_sub_cancel_left, Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ,
          show ¬ (1 = 0) by decide, ↓reduceIte, true_and, and_true]
        exact lt_of_le_of_lt (by have := bytesAt_len_le hNextBA; omega) hInv.hFitBits
      have s79 := detSteps_runSeg_at maxTime hProg 3 c6 (by omega) hSafe (by simp at hTime; omega)
      set res := runSeg tailInitPC (scanByteTailCode (r_A := r_A) (tailInitPC + 3) (tailInitPC + 12))
        3 (tailInitPC + 9) c6.data c6.touched
      let c9 : RAMCfg (linkRegs rChain (r_A + 16)) :=
        { c6 with pc := res.1, data := res.2.1, time := c6.time + 3, touched := res.2.2 }
      have hEv : c9.pc = tailInitPC + 3 ∧ c9.data.regs rGPos = pos + 9 ∧
          c9.data.regs rGW = w ∧ c9.data.regs rGNine = 9 ∧
          c9.data.mem = c6.data.mem ∧ c9.touched = t₀ ∧
          (∀ rg : Fin (linkRegs rChain r_A), c9.data.regs (castReg16 rg) = c6.data.regs (castReg16 rg)) := by
        simp only [c9, res, runSeg, scanByteTailCode, traceStepPC, stepData, stepTouched, RAMData.set,
          RAMBinOp.eval, rGPos, rGW, rGNine, hBV6, hInv6.hZero, hInv6.hTouched, hP6, hN6, hW6,
          update_gReg_gReg, update_gReg_castReg16, Nat.add_assoc, Nat.add_sub_cancel_left,
          List.getElem?_cons_zero, List.getElem?_cons_succ, show ¬ (1 = 0) by decide, ↓reduceIte,
          Nat.reduceEqDiff, and_self, implies_true]
      obtain ⟨kR, cF, hkR, hsR, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
        ih (pos + 9) c9 (guardMemInv_of_frame hInv6 hEv.2.2.2.2.2.2 hEv.2.2.2.2.1 hEv.2.2.2.2.2.1)
          hEv.2.2.1 hEv.2.2.2.1 hEv.2.1 hNextBA hEv.1 (by dsimp [c9]; simp at hTime; omega)
      exact ⟨9 + kR, cF, by simp; omega,
        DetSteps.congr_k (s06.trans (s79.trans hsR)) (by omega),
        hpcF, by dsimp [c9] at htF; simp; omega, by rw [hPosF]; simp; omega, hInvF,
        fun rg => (hCastF rg).trans ((hEv.2.2.2.2.2.2 rg).trans (hCast6 rg))⟩

private theorem progAt_wordStateOne {r_A w stateBase exitBase : ℕ}
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    (hAll : ProgAt p stateBase (wordStatesAll (r_A := r_A) w stateBase exitBase))
    (r : ℕ) (hr9 : r < 9) :
    ∃ hr16 : r < 16,
      ProgAt p (stateBase + 5 * r) (wordStateOne (r_A := r_A) w stateBase exitBase r hr16) := by
  refine ⟨by omega, ?_⟩
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
    exact progAt_slice hAll _ 5 (by simp)

private theorem progAt_wordExitStub {r_A exitBase tailInitPC : ℕ}
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    (hEx : ProgAt p exitBase (wordExitStubs (r_A := r_A) tailInitPC))
    (r : ℕ) (hr9 : r < 9) :
    ProgAt p (exitBase + 2 * r) [ .const rGOff r, .jump tailInitPC ] := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
    exact progAt_slice hEx _ 2 (by simp)

private theorem wordStates_detSteps {r_A w o stateBase : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w) (hwHi : w ≤ 192)
    (hStates : ProgAt p stateBase (wordStatesAll (r_A := r_A) w stateBase (stateBase + 45)))
    (hExits : ProgAt p (stateBase + 45) (wordExitStubs (r_A := r_A) (stateBase + 63)))
    (hTail : ProgAt p (stateBase + 63)
      (scanByteTailCode (r_A := r_A) (stateBase + 66) (stateBase + 75)))
    (remBs : Bytes) :
    ∀ (wi r : ℕ) (c : RAMCfg (linkRegs rChain (r_A + 16))),
      r < 9 →
      GuardMemInv w o bits m₀ t₀ c →
      c.data.regs rGW = w → c.data.regs rGNine = 9 →
      (∀ (u : ℕ) (hu : u < 16), u < 9 → c.data.regs (gReg u hu) = stride9Mask w u) →
      c.data.regs rGAddr = o + wi →
      bytesAt bits (wi * w + r) remBs → c.pc = stateBase + 5 * r →
      c.time + 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ≤ maxTime →
      ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
        k ≤ 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ∧
        DetSteps w maxTime p k c c' ∧
        c'.pc = stateBase + 76 ∧
        c'.time ≤ c.time + 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ∧
        c'.data.regs rGPos = wi * w + r + 9 * remBs.length + 1 ∧
        GuardMemInv w o bits m₀ t₀ c' ∧
        (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  suffices hGen : ∀ (n : ℕ) (remBs : Bytes), remBs.length ≤ n →
    ∀ (wi r : ℕ) (c : RAMCfg (linkRegs rChain (r_A + 16))),
      r < 9 → GuardMemInv w o bits m₀ t₀ c → c.data.regs rGW = w → c.data.regs rGNine = 9 →
      (∀ (u : ℕ) (hu : u < 16), u < 9 → c.data.regs (gReg u hu) = stride9Mask w u) →
      c.data.regs rGAddr = o + wi → bytesAt bits (wi * w + r) remBs → c.pc = stateBase + 5 * r →
      c.time + 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ≤ maxTime →
      ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
        k ≤ 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ∧ DetSteps w maxTime p k c c' ∧
        c'.pc = stateBase + 76 ∧ c'.time ≤ c.time + 5 * ((wi * w + r + 9 * remBs.length) / w - wi) + 230 ∧
        c'.data.regs rGPos = wi * w + r + 9 * remBs.length + 1 ∧ GuardMemInv w o bits m₀ t₀ c' ∧
        (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) from
    hGen remBs.length remBs le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro remBs hLenLe wi r c hr9 hInv hRW hR9 hMasks hRAddr hBA hpc hTime
      have hw0 : 0 < w := by omega
      have hPosBound := bytesAt_len_le hBA
      obtain ⟨hr16, hS⟩ := progAt_wordStateOne hStates r hr9
      have hWiLt : wi < (packBits w bits).length := by
        rw [packBits_length hw0]; unfold wordsFor
        simp only [show ¬ w = 0 by omega, ↓reduceIte]
        exact (Nat.lt_div_iff_mul_lt hw0).2 (by omega)
      have hAddrLt : o + wi < 2 ^ w := lt_trans (Nat.add_lt_add_left hWiLt o) hInv.hFitOut
      have hTchIns : insert (o + wi) t₀ = t₀ :=
        Finset.insert_eq_of_mem (hInv.hIcoSub (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
      let wv := (packBits w bits)[wi]
      have hWordVal : c.data.mem (o + wi) = wv := by rw [hInv.hMemEq, hInv.hWords wi hWiLt]
      let mVal := stride9Mask w r
      have hMValFit : Fits w mVal := stride9Mask_lt_two_pow (by omega) hr9
      let kr := stride9Count w r
      have hkrPos : 7 ≤ kr := by dsimp only [kr, stride9Count]; omega
      have hkrLe22 : kr ≤ 22 := by dsimp only [kr, stride9Count]; omega
      obtain ⟨hrNextLt, hrNextEq⟩ := nextRem9_spec w r (by omega) hr9
      have hRNe10 : r ≠ 10 := by omega
      have hRNe11 : r ≠ 11 := by omega
      have hMaskR : c.data.regs (gReg r hr16) = mVal := hMasks r hr16 hr9
      by_cases hLt : wv &&& mVal < mVal
      · have hRemLt : remBs.length < kr := by
          by_contra hGe
          obtain ⟨hAllTrue, _⟩ := bytesAt_drop kr (by omega) hBA
          have hEqM : wv &&& mVal = mVal := by
            rw [and_mask_eq_iff_forall_testBit]
            intro b hb
            dsimp only [mVal, stride9Mask] at hb
            rw [testBit_stride9MaskAux] at hb
            obtain ⟨j, hj, rfl⟩ := hb
            obtain ⟨_, hBTrue⟩ := hAllTrue j hj
            obtain ⟨_, hTB⟩ := packBits_word_testBit hw0 bits wi (r + 9 * j)
              (by dsimp only [kr, stride9Count] at hj; omega) (by omega)
            dsimp only [wv]; rw [hTB]; simpa [Nat.add_assoc] using hBTrue
          omega
        set sBase := stateBase + 5 * r
        have hSafe3 : runSegSafeDet w sBase
            (wordStateOne (r_A := r_A) w stateBase (stateBase + 45) r hr16) 3 sBase c.data := by
          simp only [runSegSafeDet, wordStateOne, traceStepPC, traceStepSafeDet, stepData,
            RAMData.set, RAMBinOp.eval, rGAddr, rGWord, rGTmp, update_gReg_gReg, hRAddr, hWordVal,
            hMaskR, hRNe10, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self, le_refl,
            Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ,
            ↓reduceIte, true_and, and_true]
          exact ⟨hAddrLt, lt_of_le_of_lt Nat.and_le_right hMValFit⟩
        have s02 := detSteps_runSeg_at maxTime hS 3 c hpc hSafe3 (by omega)
        set res3 := runSeg sBase
          (wordStateOne (r_A := r_A) w stateBase (stateBase + 45) r hr16) 3 sBase c.data c.touched
        let c3 : RAMCfg (linkRegs rChain (r_A + 16)) :=
          { c with pc := res3.1, data := res3.2.1, time := c.time + 3, touched := res3.2.2 }
        have hEv3 : c3.pc = stateBase + 45 + 2 * r ∧ c3.data.regs rGAddr = o + wi ∧
            c3.data.regs rGW = w ∧ c3.data.regs rGNine = 9 ∧ c3.data.mem = c.data.mem ∧
            c3.touched = t₀ ∧
            (∀ rg : Fin (linkRegs rChain r_A), c3.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
          simp only [c3, res3, runSeg, wordStateOne, traceStepPC, stepData, stepTouched, RAMData.set,
            RAMBinOp.eval, rGAddr, rGWord, rGTmp, rGW, rGNine, update_gReg_gReg, update_gReg_castReg16,
            hRAddr, hWordVal, hMaskR, hRNe10, hRNe11, hRW, hR9, hInv.hTouched, hTchIns, hLt,
            Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff, and_self, implies_true]
        set eBase := stateBase + 45 + 2 * r
        have hSafeEx : runSegSafeDet w eBase
            [ .const rGOff r, .jump (stateBase + 63) ] 2 eBase c3.data := by
          simp only [runSegSafeDet, traceStepPC, traceStepSafeDet, Nat.sub_self, le_refl,
            Nat.add_sub_cancel_left, Nat.le_add_right, List.getElem?_cons_zero,
            List.getElem?_cons_succ, true_and, and_true]
          exact lt_of_lt_of_le (by omega : r < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ w))
        have s34 := detSteps_runSeg_at maxTime (progAt_wordExitStub hExits r hr9) 2 c3 hEv3.1 hSafeEx
          (by dsimp [c3]; omega)
        set res5 := runSeg eBase
          [ .const (rGOff (r_A := r_A)) r, .jump (stateBase + 63) ] 2 eBase c3.data c3.touched
        let c5 : RAMCfg (linkRegs rChain (r_A + 16)) :=
          { c3 with pc := res5.1, data := res5.2.1, time := c3.time + 2, touched := res5.2.2 }
        have hEv5 : c5.pc = stateBase + 63 ∧ c5.data.regs rGOff = r ∧
            c5.data.regs rGAddr = o + wi ∧ c5.data.regs rGW = w ∧ c5.data.regs rGNine = 9 ∧
            c5.data.mem = c.data.mem ∧ c5.touched = t₀ ∧
            (∀ rg : Fin (linkRegs rChain r_A), c5.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
          simp only [c5, res5, runSeg, traceStepPC, stepData, stepTouched, RAMData.set, rGOff,
            rGAddr, rGW, rGNine, update_gReg_gReg, update_gReg_castReg16, hEv3.2.1, hEv3.2.2.1,
            hEv3.2.2.2.1, hEv3.2.2.2.2.1, hEv3.2.2.2.2.2.1, hEv3.2.2.2.2.2.2, Nat.sub_self,
            Nat.add_sub_cancel_left, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte,
            Nat.reduceEqDiff, and_self, implies_true]
        have hInv5 := guardMemInv_of_frame hInv hEv5.2.2.2.2.2.2.2 hEv5.2.2.2.2.2.1 hEv5.2.2.2.2.2.2.1
        have hWiLeMul : wi ≤ wi * w := Nat.le_mul_of_pos_right wi hw0
        set tBase := stateBase + 63
        have hSafeT : runSegSafeDet w tBase
            (scanByteTailCode (r_A := r_A) (stateBase + 66) (stateBase + 75)) 3 tBase c5.data := by
          simp only [runSegSafeDet, scanByteTailCode, traceStepPC, traceStepSafeDet, stepData,
            RAMData.set, RAMBinOp.eval, rGAddr, rGTmp, rGPos, rGOff, rGW, update_gReg_gReg,
            hEv5.2.1, hEv5.2.2.1, hEv5.2.2.2.1, hInv5.hTmp2,
            show o + wi - o = wi by omega, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
            le_refl, Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte,
            true_and, and_true, Nat.reduceEqDiff]
          exact ⟨lt_of_le_of_lt (by omega) hInv.hFitBits, lt_of_le_of_lt (by omega) hInv.hFitBits,
            lt_of_lt_of_le (by omega) (Nat.le_of_lt hInv.hFitBits)⟩
        have s57 := detSteps_runSeg_at maxTime hTail 3 c5 hEv5.1 hSafeT (by dsimp [c5, c3]; omega)
        set res8 := runSeg tBase
          (scanByteTailCode (r_A := r_A) (stateBase + 66) (stateBase + 75)) 3 tBase c5.data c5.touched
        let c8 : RAMCfg (linkRegs rChain (r_A + 16)) :=
          { c5 with pc := res8.1, data := res8.2.1, time := c5.time + 3, touched := res8.2.2 }
        have hEv8 : c8.pc = tBase + 3 ∧ c8.data.regs rGPos = wi * w + r ∧
            c8.data.regs rGW = w ∧ c8.data.regs rGNine = 9 ∧ c8.data.mem = c.data.mem ∧
            c8.touched = t₀ ∧
            (∀ rg : Fin (linkRegs rChain r_A), c8.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
          simp only [c8, res8, runSeg, scanByteTailCode, traceStepPC, stepData, stepTouched,
            RAMData.set, RAMBinOp.eval, rGAddr, rGTmp, rGPos, rGOff, rGW, rGNine, update_gReg_gReg,
            update_gReg_castReg16, hEv5.2.1, hEv5.2.2.1, hEv5.2.2.2.1,
            hEv5.2.2.2.2.1, hEv5.2.2.2.2.2.1, hEv5.2.2.2.2.2.2.1, hEv5.2.2.2.2.2.2.2, hInv5.hTmp2,
            show o + wi - o = wi by omega, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff,
            and_self, implies_true]
        obtain ⟨kT, cF, hkT, hsT, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
          scanByteTailLoop_detSteps maxTime hw hTail remBs (wi * w + r) c8
            (guardMemInv_of_frame hInv hEv8.2.2.2.2.2.2 hEv8.2.2.2.2.1 hEv8.2.2.2.2.2.1)
            hEv8.2.2.1 hEv8.2.2.2.1 hEv8.2.1 hBA (by dsimp [tBase] at hEv8; omega) (by dsimp [c8, c5, c3]; omega)
        exact ⟨8 + kT, cF, by omega, DetSteps.congr_k (s02.trans (s34.trans (s57.trans hsT))) (by omega),
          hpcF, by dsimp [c8, c5, c3] at htF; omega, hPosF, hInvF,
          fun rg => (hCastF rg).trans (hEv8.2.2.2.2.2.2 rg)⟩
      · have hEqM : wv &&& mVal = mVal := le_antisymm Nat.and_le_right (Nat.le_of_not_lt hLt)
        have hGeKr : kr ≤ remBs.length := by
          by_contra hLtKr
          obtain ⟨_, hDropEnd⟩ := bytesAt_drop remBs.length le_rfl hBA
          rw [List.drop_length] at hDropEnd
          obtain ⟨_, hFalse⟩ := bytesAt_nil_getElem hDropEnd
          have hAll := (and_mask_eq_iff_forall_testBit wv mVal).1 hEqM
          have hMaskB : mVal.testBit (r + 9 * remBs.length) = true := by
            dsimp only [mVal, stride9Mask]; rw [testBit_stride9MaskAux]; exact ⟨remBs.length, by omega, rfl⟩
          obtain ⟨_, hTB⟩ := packBits_word_testBit hw0 bits wi (r + 9 * remBs.length)
            (by dsimp only [kr, stride9Count] at hLtKr; omega) (by omega)
          have h1 := hAll _ hMaskB; dsimp only [wv] at h1; rw [hTB] at h1
          have hIdxEq : wi * w + (r + 9 * remBs.length) = wi * w + r + 9 * remBs.length := by omega
          simp only [hIdxEq, hFalse] at h1; cases h1
        obtain ⟨_, hNextBA0⟩ := bytesAt_drop kr hGeKr hBA
        have hPosNextEq : (wi + 1) * w + nextRem9 w r = wi * w + r + 9 * kr := by
          rw [Nat.succ_mul, Nat.add_assoc, hrNextEq, ← Nat.add_assoc]
        have hNextBA : bytesAt bits ((wi + 1) * w + nextRem9 w r) (remBs.drop kr) := by rwa [hPosNextEq]
        have hEndSame : (wi + 1) * w + nextRem9 w r + 9 * (remBs.drop kr).length =
            wi * w + r + 9 * remBs.length := by rw [hPosNextEq, List.length_drop]; omega
        have hWi1LtDiv : wi + 1 ≤ (wi * w + r + 9 * remBs.length) / w :=
          (Nat.le_div_iff_mul_le hw0).2 (by omega)
        have hWi1LtLen : wi + 1 < (packBits w bits).length := by
          rw [packBits_length hw0]; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
          have := bytesAt_len_le hNextBA; exact (Nat.lt_div_iff_mul_lt hw0).2 (by omega)
        set sBase := stateBase + 5 * r
        have hSafe5 : runSegSafeDet w sBase
            (wordStateOne (r_A := r_A) w stateBase (stateBase + 45) r hr16) 5 sBase c.data := by
          simp only [runSegSafeDet, wordStateOne, traceStepPC, traceStepSafeDet, stepData,
            RAMData.set, RAMBinOp.eval, rGAddr, rGWord, rGTmp, update_gReg_gReg, update_gReg_sysReg,
            hRAddr, hWordVal, hMaskR, hRNe10, hRNe11, hInv.hOne, hLt, Nat.add_assoc,
            Nat.add_sub_cancel_left, Nat.sub_self, le_refl, Nat.le_add_right,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte,
            true_and, and_true, Nat.reduceEqDiff]
          exact ⟨hAddrLt, lt_of_le_of_lt Nat.and_le_right hMValFit,
            lt_trans (Nat.add_lt_add_left hWi1LtLen o) hInv.hFitOut⟩
        have s04 := detSteps_runSeg_at maxTime hS 5 c hpc hSafe5 (by omega)
        set res5 := runSeg sBase
          (wordStateOne (r_A := r_A) w stateBase (stateBase + 45) r hr16) 5 sBase c.data c.touched
        let c5 : RAMCfg (linkRegs rChain (r_A + 16)) :=
          { c with pc := res5.1, data := res5.2.1, time := c.time + 5, touched := res5.2.2 }
        have hEv5 : c5.pc = stateBase + 5 * nextRem9 w r ∧ c5.data.regs rGAddr = o + (wi + 1) ∧
            c5.data.regs rGW = w ∧ c5.data.regs rGNine = 9 ∧ c5.data.mem = c.data.mem ∧
            c5.touched = t₀ ∧
            (∀ (u : ℕ) (hu : u < 16), u < 9 → c5.data.regs (gReg u hu) = stride9Mask w u) ∧
            (∀ rg : Fin (linkRegs rChain r_A), c5.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u hu hu9 => ?_, fun rg => ?_⟩
          all_goals
            simp only [c5, res5, runSeg, wordStateOne, traceStepPC, stepData, stepTouched,
              RAMData.set, RAMBinOp.eval, rGAddr, rGWord, rGTmp, rGW, rGNine, update_gReg_gReg,
              update_gReg_castReg16, update_gReg_sysReg, hRAddr, hWordVal, hMaskR, hRNe10, hRNe11,
              hRW, hR9, hInv.hOne, hInv.hTouched, hTchIns, hLt, Nat.add_assoc,
              Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero,
              List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff]
          simp only [show u ≠ 9 by omega, show u ≠ 10 by omega, show u ≠ 11 by omega, ↓reduceIte,
            hMasks u hu hu9]
        obtain ⟨kR, cF, hkR, hsR, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
          ih (remBs.drop kr).length (by rw [List.length_drop]; omega) (remBs.drop kr) le_rfl
            (wi + 1) (nextRem9 w r) c5 hrNextLt
            (guardMemInv_of_frame hInv hEv5.2.2.2.2.2.2.2 hEv5.2.2.2.2.1 hEv5.2.2.2.2.2.1)
            hEv5.2.2.1 hEv5.2.2.2.1 hEv5.2.2.2.2.2.2.1 hEv5.2.1 hNextBA hEv5.1
            (by rw [hEndSame]; dsimp [c5]; omega)
        exact ⟨5 + kR, cF, by rw [hEndSame] at hkR; omega,
          DetSteps.congr_k (s04.trans hsR) (by omega), hpcF,
          by rw [hEndSame] at htF; dsimp [c5] at htF; omega, by rw [hPosF, hEndSame], hInvF,
          fun rg => (hCastF rg).trans (hEv5.2.2.2.2.2.2.2 rg)⟩

private theorem idxTable9_detSteps {r_A w dispPC stateBase doneIncPC idx : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    (hw : 64 ≤ w) (hIdx : idx < 9)
    (hDisp : ProgAt p dispPC
      (idxTableCode (rGOff (r_A := r_A)) rGTmp 0
        [ stateBase + 0, stateBase + 5, stateBase + 10, stateBase + 15, stateBase + 20,
          stateBase + 25, stateBase + 30, stateBase + 35, stateBase + 40 ]
        doneIncPC))
    (c : RAMCfg (linkRegs rChain (r_A + 16)))
    (hKey : c.data.regs rGOff = idx) (hpc : c.pc = dispPC) (hTime : c.time + 19 ≤ maxTime) :
    ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
      k ≤ 19 ∧
      DetSteps w maxTime p k c c' ∧
      c'.pc = stateBase + 5 * idx ∧
      c'.time ≤ c.time + 19 ∧
      c'.data.mem = c.data.mem ∧
      c'.touched = c.touched ∧
      (∀ rg, rg ≠ rGTmp → c'.data.regs rg = c.data.regs rg) := by
  have hPairAt : ∀ u < 9, ProgAt p (dispPC + 2 * u)
      [ .const rGTmp u, .branch (.eq rGOff rGTmp) (stateBase + 5 * u) ] := fun u hu => by
    rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
      exact progAt_slice hDisp _ 2 (by simp)
  have hStep : ∀ (u : ℕ) (cu : RAMCfg (linkRegs rChain (r_A + 16))),
      u < 9 → cu.pc = dispPC + 2 * u → cu.data.regs rGOff = idx → cu.time + 2 ≤ maxTime →
      DetSteps w maxTime p 2 cu
        { cu with pc := if idx = u then stateBase + 5 * u else dispPC + 2 * (u + 1),
                  data := cu.data.set rGTmp u, time := cu.time + 2 } := fun u cu hu hpcu hku htu => by
    set dBase := dispPC + 2 * u
    have hPairD : ProgAt p dBase [ .const rGTmp u, .branch (.eq rGOff rGTmp) (stateBase + 5 * u) ] :=
      hPairAt u hu
    have hSafe : runSegSafeDet w dBase
        [ .const rGTmp u, .branch (.eq rGOff rGTmp) (stateBase + 5 * u) ] 2 dBase cu.data := by
      simp only [runSegSafeDet, traceStepPC, traceStepSafeDet, Nat.sub_self, le_refl,
        Nat.add_sub_cancel_left, Nat.le_add_right, List.getElem?_cons_zero,
        List.getElem?_cons_succ, true_and, and_true]
      exact lt_of_lt_of_le (by omega : u < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ w))
    have hD := detSteps_runSeg_at maxTime hPairD 2 cu hpcu hSafe htu
    have hD' : DetSteps w maxTime p 2 cu
        { cu with pc := if idx = u then stateBase + 5 * u else dBase + 2,
                  data := cu.data.set rGTmp u, time := cu.time + 2 } := by
      simpa only [runSeg, traceStepPC, stepData, stepTouched, RAMData.set, rGOff, rGTmp,
        update_gReg_gReg, hku, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceAdd,
        Nat.reduceEqDiff] using hD
    have hEqPC : dBase + 2 = dispPC + 2 * (u + 1) := by dsimp [dBase]; omega
    rwa [hEqPC] at hD'
  have hChain : ∀ (m : ℕ), m ≤ idx →
      ∃ cm : RAMCfg (linkRegs rChain (r_A + 16)),
        DetSteps w maxTime p (2 * m) c cm ∧ cm.pc = dispPC + 2 * m ∧ cm.time = c.time + 2 * m ∧
        cm.data.mem = c.data.mem ∧ cm.touched = c.touched ∧
        (∀ rg, rg ≠ rGTmp → cm.data.regs rg = c.data.regs rg) := by
    intro m hm
    induction m with
    | zero => exact ⟨c, DetSteps.refl c, hpc, by simp, rfl, rfl, fun _ _ => rfl⟩
    | succ m' ih =>
        obtain ⟨cm, hsM, hpcM, htM, hMemM, hTchM, hFrM⟩ := ih (by omega)
        have sNext := hStep m' cm (by omega) hpcM
          ((hFrM rGOff (gReg_ne_gReg (by decide))).trans hKey) (by omega)
        simp only [show ¬ (idx = m') by omega, ↓reduceIte] at sNext
        exact ⟨_, DetSteps.congr_k (hsM.trans sNext) (by omega), rfl, by dsimp; omega, hMemM, hTchM,
          fun rg hne => by dsimp [RAMData.set]; rw [Function.update_of_ne hne]; exact hFrM rg hne⟩
  obtain ⟨ci, hsI, hpcI, htI, hMemI, hTchI, hFrI⟩ := hChain idx le_rfl
  have sHit := hStep idx ci hIdx hpcI ((hFrI rGOff (gReg_ne_gReg (by decide))).trans hKey) (by omega)
  simp only [↓reduceIte] at sHit
  exact ⟨2 * idx + 2, _, by omega, hsI.trans sHit, rfl, by dsimp; omega, hMemI, hTchI,
    fun rg hne => by simp [RAMData.set, Function.update_of_ne hne, hFrI rg hne]⟩

private theorem scanAlignLoop_detSteps {r_A w o basePC : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w) (hwHi : w ≤ 192)
    (hAlign : ProgAt p (basePC + 11)
      (scanAlignLoopCode (r_A := r_A) (basePC + 11) (basePC + 21) (basePC + 115)))
    (hDisp : ProgAt p (basePC + 21)
      (idxTableCode (rGOff (r_A := r_A)) rGTmp 0
        [ basePC + 40 + 0, basePC + 40 + 5, basePC + 40 + 10, basePC + 40 + 15, basePC + 40 + 20,
          basePC + 40 + 25, basePC + 40 + 30, basePC + 40 + 35, basePC + 40 + 40 ]
        (basePC + 115)))
    (hStates : ProgAt p (basePC + 40) (wordStatesAll (r_A := r_A) w (basePC + 40) (basePC + 85)))
    (hExits : ProgAt p (basePC + 85) (wordExitStubs (r_A := r_A) (basePC + 103)))
    (hTail : ProgAt p (basePC + 103)
      (scanByteTailCode (r_A := r_A) (basePC + 106) (basePC + 115)))
    (fuel : ℕ) :
    ∀ (remBs : Bytes) (pos : ℕ) (c : RAMCfg (linkRegs rChain (r_A + 16))),
      (pos % w < 9 → 1 ≤ fuel) →
      (9 ≤ pos % w → (w - pos % w + 8) / 9 < fuel) →
      GuardMemInv w o bits m₀ t₀ c →
      c.data.regs rGW = w → c.data.regs rGNine = 9 →
      (∀ (u : ℕ) (hu : u < 16), u < 9 → c.data.regs (gReg u hu) = stride9Mask w u) →
      c.data.regs rGPos = pos → bytesAt bits pos remBs → c.pc = basePC + 11 →
      c.time + 10 * fuel + 5 * ((pos + 9 * remBs.length) / w - pos / w) + 255 ≤ maxTime →
      ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
        k ≤ 10 * fuel + 5 * ((pos + 9 * remBs.length) / w - pos / w) + 255 ∧
        DetSteps w maxTime p k c c' ∧
        c'.pc = basePC + 116 ∧
        c'.time ≤ c.time + 10 * fuel + 5 * ((pos + 9 * remBs.length) / w - pos / w) + 255 ∧
        c'.data.regs rGPos = pos + 9 * remBs.length + 1 ∧
        GuardMemInv w o bits m₀ t₀ c' ∧
        (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  induction fuel with
  | zero =>
      intro _ pos _ hF1 hF2 _ _ _ _ _ _ _ _
      by_cases h9 : pos % w < 9
      · have := hF1 h9; omega
      · have := hF2 (by omega); omega
  | succ fuel ih =>
      intro remBs pos c _ hF2 hInv hRW hR9 hMasks hRPos hBA hpc hTime
      have hw0 : 0 < w := by omega
      have hOneLtPow : 1 < 2 ^ w :=
        lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
      have hPosBound := bytesAt_len_le hBA
      have hFitPos : pos < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.le_of_lt hInv.hFitBits)
      have hOffLtW : pos % w < w := Nat.mod_lt pos hw0
      have hDivAdd : pos / w * w + pos % w = pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod pos w
      have hWiLt : pos / w < (packBits w bits).length := by
        rw [packBits_length hw0]; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
        exact (Nat.lt_div_iff_mul_lt hw0).2 (by omega)
      have hAddrLt : o + pos / w < 2 ^ w := lt_trans (Nat.add_lt_add_left hWiLt o) hInv.hFitOut
      set aBase := basePC + 11
      let alignSeg := scanAlignLoopCode (r_A := r_A) aBase (basePC + 21) (basePC + 115)
      by_cases hLt9 : pos % w < 9
      · have hSafe4 : runSegSafeDet w aBase alignSeg 4 aBase c.data := by
          simp only [alignSeg, runSegSafeDet, scanAlignLoopCode, traceStepPC, traceStepSafeDet, stepData,
            RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGNine, update_gReg_gReg,
            update_gReg_sysReg, hRPos, hRW, hInv.hTmp2, Nat.add_assoc, Nat.add_sub_cancel_left,
            Nat.sub_self, le_refl, Nat.le_add_right, List.getElem?_cons_zero,
            List.getElem?_cons_succ, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hFitPos,
            lt_trans hOffLtW Nat.lt_two_pow_self, hAddrLt⟩
        have s03 := detSteps_runSeg_at maxTime hAlign 4 c hpc hSafe4 (by omega)
        set res4 := runSeg aBase alignSeg 4 aBase c.data c.touched
        let c4 : RAMCfg (linkRegs rChain (r_A + 16)) :=
          { c with pc := res4.1, data := res4.2.1, time := c.time + 4, touched := res4.2.2 }
        have hEv4 : c4.pc = basePC + 21 ∧ c4.data.regs rGOff = pos % w ∧
            c4.data.regs rGAddr = o + pos / w ∧ c4.data.regs rGW = w ∧ c4.data.regs rGNine = 9 ∧
            c4.data.mem = c.data.mem ∧ c4.touched = t₀ ∧
            (∀ (u : ℕ) (hu : u < 16), u < 9 → c4.data.regs (gReg u hu) = stride9Mask w u) ∧
            (∀ rg : Fin (linkRegs rChain r_A), c4.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu hu9 => ?_, fun rg => ?_⟩
          all_goals
            simp only [c4, res4, alignSeg, runSeg, scanAlignLoopCode, traceStepPC, stepData, stepTouched,
              RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGNine,
              update_gReg_gReg, update_gReg_castReg16, update_gReg_sysReg, hRPos, hRW, hR9,
              hInv.hTmp2, hInv.hTouched, hLt9, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
              List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff]
          simp only [show u ≠ 9 by omega, show u ≠ 11 by omega, show u ≠ 13 by omega, ↓reduceIte,
            hMasks u hu hu9]
        obtain ⟨kD, c5, hkD, hsD, hpc5, ht5, hMem5, hTch5, hFr5⟩ :=
          idxTable9_detSteps maxTime hw hLt9 hDisp c4 hEv4.2.1 hEv4.1 (by dsimp [c4]; omega)
        have hCast5 : ∀ rg : Fin (linkRegs rChain r_A),
            c5.data.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
          fun rg => (hFr5 _ (castReg16_ne_gReg rg (by decide))).trans (hEv4.2.2.2.2.2.2.2.2 rg)
        obtain ⟨kW, cF, hkW, hsW, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
          wordStates_detSteps maxTime hw hwHi hStates hExits hTail remBs (pos / w) (pos % w) c5 hLt9
            (guardMemInv_of_frame hInv hCast5 (hMem5.trans hEv4.2.2.2.2.2.1) (hTch5.trans hEv4.2.2.2.2.2.2.1))
            ((hFr5 rGW (gReg_ne_gReg (by decide))).trans hEv4.2.2.2.1)
            ((hFr5 rGNine (gReg_ne_gReg (by decide))).trans hEv4.2.2.2.2.1)
            (fun u hu hu9 => (hFr5 (gReg u hu) (gReg_ne_gReg (by omega))).trans (hEv4.2.2.2.2.2.2.2.1 u hu hu9))
            ((hFr5 rGAddr (gReg_ne_gReg (by decide))).trans hEv4.2.2.1)
            (by rwa [hDivAdd]) hpc5 (by rw [hDivAdd]; dsimp [c4] at ht5; omega)
        exact ⟨4 + kD + kW, cF, by rw [hDivAdd] at hkW; omega,
          DetSteps.congr_k (s03.trans (hsD.trans hsW)) (by omega), by omega,
          by rw [hDivAdd] at htF; dsimp [c4] at ht5; omega, by rwa [hDivAdd] at hPosF, hInvF,
          fun rg => (hCastF rg).trans (hCast5 rg)⟩
      · have hFuelStep := hF2 (by omega)
        have hWordFits : (packBits w bits)[pos / w]'hWiLt < 2 ^ w := packBits_mem_lt bits (List.getElem_mem hWiLt)
        have hTchIns : insert (o + pos / w) t₀ = t₀ :=
          Finset.insert_eq_of_mem (hInv.hIcoSub
            (Finset.mem_Ico.2 ⟨Nat.le_add_right o (pos / w), Nat.add_lt_add_left hWiLt o⟩))
        have hMemW : c.data.mem (o + pos / w) = (packBits w bits)[pos / w]'hWiLt := by
          rw [hInv.hMemEq, hInv.hWords (pos / w) hWiLt]
        have hBitEq := bitVal_shift_and_eq hw0 (by omega : pos < bits.length)
        cases remBs with
        | nil =>
            obtain ⟨_, hFalse⟩ := bytesAt_nil_getElem hBA
            rw [hFalse] at hBitEq; simp only [Bool.false_eq_true, ↓reduceIte] at hBitEq
            have hSafe8 : runSegSafeDet w aBase alignSeg 8 aBase c.data := by
              simp only [alignSeg, runSegSafeDet, scanAlignLoopCode, traceStepPC, traceStepSafeDet, stepData,
                RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, rGNine,
                update_gReg_gReg, update_gReg_sysReg, hRPos, hRW, hR9, hInv.hTmp2, hInv.hOne,
                hMemW, hLt9, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
                le_refl, Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ,
                ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
              exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hFitPos,
                lt_trans hOffLtW Nat.lt_two_pow_self, hAddrLt, hAddrLt,
                Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hWordFits,
                lt_of_le_of_lt Nat.and_le_right hOneLtPow⟩
            have s07 := detSteps_runSeg_at maxTime hAlign 8 c hpc hSafe8 (by omega)
            set res8 := runSeg aBase alignSeg 8 aBase c.data c.touched
            let c8 : RAMCfg (linkRegs rChain (r_A + 16)) :=
              { c with pc := res8.1, data := res8.2.1, time := c.time + 8, touched := res8.2.2 }
            have hEv8 : c8.pc = basePC + 115 ∧ c8.data.regs rGPos = pos ∧
                c8.data.mem = c.data.mem ∧ c8.touched = t₀ ∧
                (∀ rg : Fin (linkRegs rChain r_A), c8.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
              simp only [c8, res8, alignSeg, runSeg, scanAlignLoopCode, traceStepPC, stepData, stepTouched,
                RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, rGNine,
                update_gReg_gReg, update_gReg_castReg16, update_gReg_sysReg, hRPos, hRW, hR9,
                hInv.hTmp2, hInv.hOne, hInv.hZero, hInv.hTouched, hMemW, hTchIns, hLt9, hBitEq,
                Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero,
                List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff, and_self, implies_true]
            have hInv8 := guardMemInv_of_frame hInv hEv8.2.2.2.2 hEv8.2.2.1 hEv8.2.2.2.1
            have s8 := detStep_bin maxTime (c := c8)
              (by rw [hEv8.1]; simpa [scanByteTailCode, Nat.add_assoc] using hTail 12 (by simp))
              (by rw [RAMBinOp.eval, hEv8.2.1, hInv8.hOne]; exact lt_of_le_of_lt (by omega) hInv.hFitBits)
              (by dsimp [c8]; omega)
            rw [RAMBinOp.eval, hEv8.2.1, hInv8.hOne] at s8
            exact ⟨9, _, by omega, s07.trans s8, by simp [hEv8.1], by dsimp [c8]; omega,
              by simp [RAMData.set],
              guardMemInv_of_frame hInv8 (fun rg => by simp [RAMData.set]) rfl hInv8.hTouched,
              fun rg => by simp [RAMData.set, hEv8.2.2.2.2]⟩
        | cons b rest =>
            rw [List.length_cons] at hTime hPosBound ⊢
            obtain ⟨⟨_, hTrue⟩, hNextBA⟩ := bytesAt_cons hBA
            rw [hTrue] at hBitEq; simp only [↓reduceIte] at hBitEq
            have hSafe10 : runSegSafeDet w aBase alignSeg 10 aBase c.data := by
              simp only [alignSeg, runSegSafeDet, scanAlignLoopCode, traceStepPC, traceStepSafeDet, stepData,
                RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, rGNine,
                update_gReg_gReg, update_gReg_sysReg, hRPos, hRW, hR9, hInv.hTmp2, hInv.hOne,
                hInv.hZero, hMemW, hLt9, hBitEq, show ¬ (1 = 0) by decide, Nat.add_assoc,
                Nat.add_sub_cancel_left, Nat.sub_self, le_refl, Nat.le_add_right,
                List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, true_and, and_true,
                Nat.reduceEqDiff]
              exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hFitPos,
                lt_trans hOffLtW Nat.lt_two_pow_self, hAddrLt, hAddrLt,
                Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hWordFits,
                hOneLtPow,
                lt_of_le_of_lt (by have := bytesAt_len_le hNextBA; omega) hInv.hFitBits⟩
            have s09 := detSteps_runSeg_at maxTime hAlign 10 c hpc hSafe10 (by omega)
            set res10 := runSeg aBase alignSeg 10 aBase c.data c.touched
            let c10 : RAMCfg (linkRegs rChain (r_A + 16)) :=
              { c with pc := res10.1, data := res10.2.1, time := c.time + 10, touched := res10.2.2 }
            have hEv10 : c10.pc = aBase ∧ c10.data.regs rGPos = pos + 9 ∧
                c10.data.regs rGW = w ∧ c10.data.regs rGNine = 9 ∧
                c10.data.mem = c.data.mem ∧ c10.touched = t₀ ∧
                (∀ (u : ℕ) (hu : u < 16), u < 9 → c10.data.regs (gReg u hu) = stride9Mask w u) ∧
                (∀ rg : Fin (linkRegs rChain r_A), c10.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u hu hu9 => ?_, fun rg => ?_⟩
              all_goals
                simp only [c10, res10, alignSeg, runSeg, scanAlignLoopCode, traceStepPC, stepData, stepTouched,
                  RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGW, rGOff, rGAddr, rGWord, rGNine,
                  update_gReg_gReg, update_gReg_castReg16, update_gReg_sysReg, hRPos, hRW, hR9,
                  hInv.hTmp2, hInv.hOne, hInv.hZero, hInv.hTouched, hMemW, hTchIns, hLt9, hBitEq,
                  show ¬ (1 = 0) by decide, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff]
              simp only [show u ≠ 9 by omega, show u ≠ 10 by omega, show u ≠ 11 by omega,
                show u ≠ 12 by omega, show u ≠ 13 by omega, ↓reduceIte, hMasks u hu hu9]
            have hModGe9 : 9 ≤ (pos + 9) % w → (w - (pos + 9) % w + 8) / 9 < fuel := fun hGe' => by
              have hSameDiv : pos % w + 9 < w := by
                by_contra hCross
                have h1 : pos + 9 = (pos / w + 1) * w + (pos % w + 9 - w) := by rw [Nat.add_mul, Nat.one_mul]; omega
                have hEqMod : (pos + 9) % w = pos % w + 9 - w := by
                  rw [h1, Nat.mul_comm (pos / w + 1) w, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              have hEqMod : (pos + 9) % w = pos % w + 9 := by
                rw [show pos + 9 = pos / w * w + (pos % w + 9) by omega, Nat.mul_comm (pos / w) w,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hSameDiv]
              rw [hEqMod]; omega
            have hDivLe : pos / w ≤ (pos + 9) / w := Nat.div_le_div_right (by omega)
            have hEndSame : pos + 9 + 9 * rest.length = pos + 9 * (rest.length + 1) := by omega
            obtain ⟨kR, cF, hkR, hsR, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
              ih rest (pos + 9) c10 (fun _ => by omega) hModGe9
                (guardMemInv_of_frame hInv hEv10.2.2.2.2.2.2.2 hEv10.2.2.2.2.1 hEv10.2.2.2.2.2.1)
                hEv10.2.2.1 hEv10.2.2.2.1 hEv10.2.2.2.2.2.2.1 hEv10.2.1 hNextBA hEv10.1
                (by rw [hEndSame]; dsimp only [c10]; omega)
            exact ⟨10 + kR, cF, by rw [hEndSame] at hkR; omega,
              DetSteps.congr_k (s09.trans hsR) (by omega), hpcF,
              by rw [hEndSame] at htF; dsimp only [c10] at htF; omega,
              by rw [hPosF, hEndSame], hInvF, fun rg => (hCastF rg).trans (hEv10.2.2.2.2.2.2.2 rg)⟩

theorem scanBytesCode_detSteps {r_A w o basePC : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w) (hwHi : w ≤ 192)
    (hProg : ProgAt p basePC (scanBytesCode (r_A := r_A) w basePC))
    (bs : Bytes) (pos₀ : ℕ) (c : RAMCfg (linkRegs rChain (r_A + 16)))
    (hInv : GuardMemInv w o bits m₀ t₀ c)
    (hRPos : c.data.regs rGPos = pos₀)
    (hBA : bytesAt bits pos₀ bs)
    (hpc : c.pc = basePC)
    (hTime : c.time + 5 * ((pos₀ + 9 * bs.length) / w - pos₀ / w) + 490 ≤ maxTime) :
    ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
      k ≤ 5 * ((pos₀ + 9 * bs.length) / w - pos₀ / w) + 490 ∧
      DetSteps w maxTime p k c c' ∧
      c'.pc = basePC + 116 ∧
      c'.time ≤ c.time + 5 * ((pos₀ + 9 * bs.length) / w - pos₀ / w) + 490 ∧
      c'.data.regs rGPos = pos₀ + 9 * bs.length + 1 ∧
      GuardMemInv w o bits m₀ t₀ c' ∧
      (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  dsimp only [scanBytesCode] at hProg
  obtain ⟨h01234, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨h0123, hExits0⟩ := ProgAt.split_append h01234
  obtain ⟨h012, hStates0⟩ := ProgAt.split_append h0123
  obtain ⟨h01, hDisp0⟩ := ProgAt.split_append h012
  obtain ⟨hSetup, hAlign0⟩ := ProgAt.split_append h01
  have hAlign := progAt_shift (basePC + 11) hAlign0 (by simp)
  have hDisp := progAt_shift (basePC + 21) hDisp0 (by simp [List.length_append])
  have hStates := progAt_shift (basePC + 40) hStates0 (by simp [List.length_append])
  have hExits := progAt_shift (basePC + 85) hExits0 (by simp [List.length_append])
  have hTail := progAt_shift (basePC + 103) hTail0 (by simp [List.length_append])
  have hPow8 : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ w)
  have hM : ∀ r < 9, Fits w (stride9Mask w r) := fun r hr => stride9Mask_lt_two_pow (by omega) hr
  have hSafe11 : runSegSafeDet w basePC (scanSetupCode (r_A := r_A) w) 11 basePC c.data := by
    simp only [runSegSafeDet, scanSetupCode, traceStepPC, traceStepSafeDet, Nat.add_assoc,
      Nat.add_sub_cancel_left, Nat.sub_self, le_refl, Nat.le_add_right, List.getElem?_cons_zero,
      List.getElem?_cons_succ, true_and, and_true]
    exact ⟨hM 0 (by decide), hM 1 (by decide), hM 2 (by decide), hM 3 (by decide), hM 4 (by decide),
      hM 5 (by decide), hM 6 (by decide), hM 7 (by decide), hM 8 (by decide),
      lt_of_lt_of_le (by decide : 9 < 2 ^ 8) hPow8, lt_of_lt_of_le (by omega : w < 2 ^ 8) hPow8⟩
  have sSetup := detSteps_runSeg_at maxTime hSetup 11 c hpc hSafe11 (by omega)
  set res11 := runSeg basePC (scanSetupCode (r_A := r_A) w) 11 basePC c.data c.touched
  let c11 : RAMCfg (linkRegs rChain (r_A + 16)) :=
    { c with pc := res11.1, data := res11.2.1, time := c.time + 11, touched := res11.2.2 }
  have hCast11 : ∀ rg : Fin (linkRegs rChain r_A), c11.data.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
    fun rg => runSeg_regs_of_forall basePC _ (castReg16 rg)
      (by intro i hi; simp only [scanSetupCode, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [instrWritesReg, rGNine, rGW, (castReg16_ne_gReg rg _).symm]) 11 basePC c.data c.touched
  have hPos11 : c11.data.regs rGPos = pos₀ :=
    (runSeg_regs_of_forall basePC _ rGPos
      (by intro i hi; simp only [scanSetupCode, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [instrWritesReg, decide_eq_false_iff_not]; exact gReg_ne_gReg (by decide))) 11 basePC c.data c.touched).trans hRPos
  have hMem11 : c11.data.mem = c.data.mem := runSeg_mem_of_no_store basePC _ rfl 11 basePC c.data c.touched
  have hTch11 : c11.touched = t₀ := (runSeg_touched_of_no_mem basePC _ rfl 11 basePC c.data c.touched).trans hInv.hTouched
  have hSetupEv : c11.pc = basePC + 11 ∧ c11.data.regs rGW = w ∧ c11.data.regs rGNine = 9 ∧
      (∀ (u : ℕ) (hu : u < 16), u < 9 → c11.data.regs (gReg u hu) = stride9Mask w u) := by
    refine ⟨?_, ?_, ?_, fun u hu hu9 => ?_⟩
    · simp only [c11, res11, runSeg, scanSetupCode, traceStepPC, Nat.add_assoc,
        Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ]
    · simp only [c11, res11, runSeg, scanSetupCode, traceStepPC, stepData, RAMData.set, rGW, rGNine,
        update_gReg_gReg, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte]
    · simp only [c11, res11, runSeg, scanSetupCode, traceStepPC, stepData, RAMData.set, rGW, rGNine,
        update_gReg_gReg, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff]
    · rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
        simp only [c11, res11, runSeg, scanSetupCode, traceStepPC, stepData, RAMData.set, rGW, rGNine,
          update_gReg_gReg, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
          List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff]
  obtain ⟨kA, cF, hkA, hsA, hpcF, htF, hPosF, hInvF, hCastF⟩ :=
    scanAlignLoop_detSteps maxTime hw hwHi hAlign hDisp hStates hExits hTail 22 bs pos₀ c11
      (fun _ => by decide) (fun _ => by have : pos₀ % w < w := Nat.mod_lt _ (by omega); omega)
      (guardMemInv_of_frame hInv hCast11 hMem11 hTch11)
      hSetupEv.2.1 hSetupEv.2.2.1 hSetupEv.2.2.2 hPos11 hBA hSetupEv.1 (by dsimp [c11]; omega)
  exact ⟨11 + kA, cF, by omega, sSetup.trans hsA, hpcF, by dsimp [c11] at htF; omega,
    hPosF, hInvF, fun rg => (hCastF rg).trans (hCast11 rg)⟩

private theorem guardPrefixIfMatchCode_detSteps {r_A w o base skipPC : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {bits pref : List Bool} {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w) (hPrefLen : pref.length ≤ 16)
    (hProg : ProgAt p base (guardPrefixIfMatchCode (r_A := r_A) pref skipPC))
    (c : RAMCfg (linkRegs rChain (r_A + 16)))
    (hInv : GuardMemInv w o bits m₀ t₀ c)
    (hW0 : c.data.regs rGWord = bitsToNat (bits.take w))
    (hpc : c.pc = base) (hTime : c.time + 7 ≤ maxTime) :
    ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
      k ≤ 7 ∧
      DetSteps w maxTime p k c c' ∧
      c'.pc = (if pref.length ≤ bits.length ∧ bits.take pref.length = pref then base + 7 else skipPC) ∧
      c'.time ≤ c.time + 7 ∧
      c'.data.regs rGWord = bitsToNat (bits.take w) ∧
      GuardMemInv w o bits m₀ t₀ c' ∧
      (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  have hPow16 : 2 ^ 16 < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hFitPref : Fits w pref.length := lt_trans (by omega : pref.length < 2 ^ 16) hPow16
  let maskV := 2 ^ pref.length - 1
  have hMaskFit : Fits w maskV :=
    lt_of_le_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hPrefLen; dsimp [maskV]; omega) hPow16
  have hTgtFit : Fits w (bitsToNat pref) :=
    lt_trans (lt_of_lt_of_le (bitsToNat_lt_two_pow_len pref) (Nat.pow_le_pow_right (by decide) hPrefLen)) hPow16
  let prefSeg := guardPrefixIfMatchCode (r_A := r_A) pref skipPC
  have mkRes : ∀ (n : ℕ), n ≤ 7 →
      runSegSafeDet w base prefSeg n base c.data →
      (runSeg base prefSeg n base c.data c.touched).1 =
        (if pref.length ≤ bits.length ∧ bits.take pref.length = pref then base + 7 else skipPC) →
      ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
        k ≤ 7 ∧ DetSteps w maxTime p k c c' ∧
        c'.pc = (if pref.length ≤ bits.length ∧ bits.take pref.length = pref then base + 7 else skipPC) ∧
        c'.time ≤ c.time + 7 ∧ c'.data.regs rGWord = bitsToNat (bits.take w) ∧
        GuardMemInv w o bits m₀ t₀ c' ∧
        (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
    intro n hn hSafe hPC
    have hD := detSteps_runSeg_at maxTime hProg n c hpc hSafe (by omega)
    have hCast : ∀ rg : Fin (linkRegs rChain r_A),
        (runSeg base prefSeg n base c.data c.touched).2.1.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
      fun rg => runSeg_regs_of_forall base prefSeg (castReg16 rg)
        (by intro i hi; simp only [prefSeg, guardPrefixIfMatchCode, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [instrWritesReg, rGTmp, rGOff, (castReg16_ne_gReg rg _).symm]) n base c.data c.touched
    have hW : (runSeg base prefSeg n base c.data c.touched).2.1.regs rGWord = bitsToNat (bits.take w) :=
      (runSeg_regs_of_forall base prefSeg rGWord
        (by intro i hi; simp only [prefSeg, guardPrefixIfMatchCode, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [instrWritesReg, decide_eq_false_iff_not]; try exact gReg_ne_gReg (by decide))) n base c.data c.touched).trans hW0
    exact ⟨n, _, hn, hD, hPC, by dsimp only; omega, hW,
      guardMemInv_of_frame hInv hCast (runSeg_mem_of_no_store base prefSeg rfl n base c.data c.touched)
        ((runSeg_touched_of_no_mem base prefSeg rfl n base c.data c.touched).trans hInv.hTouched), hCast⟩
  by_cases hLtLen : bits.length < pref.length
  · refine mkRes 2 (by decide) ?_ ?_
    · simp only [prefSeg, runSegSafeDet, guardPrefixIfMatchCode, traceStepPC, traceStepSafeDet,
        Nat.add_sub_cancel_left, Nat.sub_self, le_refl, Nat.le_add_right, List.getElem?_cons_zero,
        List.getElem?_cons_succ, true_and, and_true]; exact hFitPref
    · have hNot : ¬ (pref.length ≤ bits.length ∧ bits.take pref.length = pref) := fun ⟨h, _⟩ => by omega
      simp only [prefSeg, runSeg, guardPrefixIfMatchCode, traceStepPC, stepData, RAMData.set, rGTmp,
        update_gReg_gReg, update_gReg_sysReg, hInv.hOutLen, hLtLen, hNot, Nat.add_sub_cancel_left,
        Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte]
  · have hGeLen : pref.length ≤ bits.length := by omega
    have hIff := word0_and_mask_eq_iff (w := w) bits pref (by omega) hGeLen
    by_cases hLt1 : bitsToNat (bits.take w) &&& maskV < bitsToNat pref
    · refine mkRes 6 (by decide) ?_ ?_
      · simp only [prefSeg, runSegSafeDet, guardPrefixIfMatchCode, traceStepPC, traceStepSafeDet, stepData,
          RAMData.set, RAMBinOp.eval, rGTmp, rGOff, rGWord, update_gReg_gReg, update_gReg_sysReg,
          hInv.hOutLen, hW0, hLtLen, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self, le_refl,
          Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, true_and,
          and_true, Nat.reduceEqDiff]
        exact ⟨hFitPref, hMaskFit, lt_of_le_of_lt Nat.and_le_right hMaskFit, hTgtFit⟩
      · have hNe : bits.take pref.length ≠ pref := fun h => by have := hIff.2 h; dsimp [maskV] at hLt1; omega
        simp only [prefSeg, runSeg, guardPrefixIfMatchCode, traceStepPC, stepData, RAMData.set, RAMBinOp.eval,
          rGTmp, rGOff, rGWord, update_gReg_gReg, update_gReg_sysReg, hInv.hOutLen, hW0, hLtLen,
          hLt1, hGeLen, hNe, maskV, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
          List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff, and_false]
    · refine mkRes 7 le_rfl ?_ ?_
      · simp only [prefSeg, runSegSafeDet, guardPrefixIfMatchCode, traceStepPC, traceStepSafeDet, stepData,
          RAMData.set, RAMBinOp.eval, rGTmp, rGOff, rGWord, update_gReg_gReg, update_gReg_sysReg,
          hInv.hOutLen, hW0, hLtLen, hLt1, maskV, Nat.add_assoc, Nat.add_sub_cancel_left,
          Nat.sub_self, le_refl, Nat.le_add_right, List.getElem?_cons_zero, List.getElem?_cons_succ,
          ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
        exact ⟨hFitPref, hMaskFit, lt_of_le_of_lt Nat.and_le_right hMaskFit, hTgtFit⟩
      · by_cases hLt2 : bitsToNat pref < bitsToNat (bits.take w) &&& maskV
        · have hNe : bits.take pref.length ≠ pref := fun h => by have := hIff.2 h; dsimp [maskV] at hLt2; omega
          simp only [prefSeg, runSeg, guardPrefixIfMatchCode, traceStepPC, stepData, RAMData.set, RAMBinOp.eval,
            rGTmp, rGOff, rGWord, update_gReg_gReg, update_gReg_sysReg, hInv.hOutLen, hW0, hLtLen,
            hLt1, hLt2, hGeLen, hNe, maskV, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff, and_false]
        · have hEqTake : bits.take pref.length = pref := hIff.1 (by dsimp [maskV] at hLt1 hLt2; omega)
          simp only [prefSeg, runSeg, guardPrefixIfMatchCode, traceStepPC, stepData, RAMData.set, RAMBinOp.eval,
            rGTmp, rGOff, rGWord, update_gReg_gReg, update_gReg_sysReg, hInv.hOutLen, hW0, hLtLen,
            hLt1, hLt2, hGeLen, hEqTake, maskV, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte, Nat.reduceEqDiff, and_self]

private theorem ite_true_of {α : Sort _} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort _} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  simp [h]

structure GuardClass0Spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (bCap bHeadline : spec.Domain → ℕ) (kind : GuardKind) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (cls0Pred isScanned : spec.Domain → Bool) : Prop where
  bCap_le_bHeadline :
    ∀ (q : spec.Domain), bCap q ≤ bHeadline q
  bHeadline_eq_of_not_cls0 :
    ∀ (q : spec.Domain), cls0Pred q = false → bHeadline q = bCap q
  nonempty_bits :
    ∀ (q : spec.Domain) (ans : spec.Range q), cls0Pred q = true →
      1 ≤ (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length
  headline_pair_len_le :
    ∀ (q : spec.Domain) (ans : spec.Range q), cls0Pred q = true →
      ShortAnsAt spec bHeadline q ans →
      (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length ≤
        3 * (BitCodec.encode q).length + 9 * ℓ + 2 ^ 23 + 8
  decompose :
    ∀ (q : spec.Domain) (ans : spec.Range q), cls0Pred q = true →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
      ( isScanned q = false ∧
        (∀ o_tgt : SessOp,
          ¬ (kind.tagPrefix.length + (BitCodec.encode o_tgt).length ≤ bits.length ∧
             bits.take (kind.tagPrefix.length + (BitCodec.encode o_tgt).length) =
               kind.tagPrefix ++ BitCodec.encode o_tgt)) ∧
        (ShortAnsAt spec bHeadline q ans → ShortAnsAt spec bCap q ans) ) ∨
      ( ∃ (pq : (sessPrimSpec ℓ Pt).Domain) (sAns : (sessPrimSpec ℓ Pt).Range pq),
          isScanned q = isScannedSessOp pq.1 ∧
          bits = kind.tagPrefix ++ BitCodec.encode pq ++
            (instBitCodecSessCod ℓ Pt pq.1).encode sAns ∧
          (BitCodec.encode q).length = kind.tagPrefix.length + (BitCodec.encode pq).length ∧
          (ShortAnsAt spec bHeadline q ans ↔
            ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) pq sAns) ∧
          (ShortAnsAt spec bCap q ans ↔
            ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) pq sAns) )

private theorem min_le_iff_of_le_right {x a b : ℕ} (hb : x ≤ b) : x ≤ min a b ↔ x ≤ a :=
  ⟨fun h => le_trans h (Nat.min_le_left _ _), fun h => le_min h hb⟩

private theorem scan_time_ok {t₀ t₁ a b m c₁ c₂ : ℕ}
    (h1 : t₁ ≤ t₀ + 5 * a + c₁) (h2 : a ≤ b) (h3 : t₀ + (5 * b + 1600) ≤ m) (hc : c₁ + c₂ ≤ 1600) :
    t₁ + c₂ ≤ m := by
  have h5 := Nat.mul_le_mul_left 5 h2; omega

private theorem scan_step_ok {t₀ t₁ a₁ a₂ b m c₁ : ℕ}
    (h1 : t₁ ≤ t₀ + 5 * a₁ + c₁) (h2 : a₁ + a₂ ≤ b) (h3 : t₀ + (5 * b + 1600) ≤ m) (hc : c₁ + 490 ≤ 1600) :
    t₁ + 5 * a₂ + 490 ≤ m := by
  calc t₁ + 5 * a₂ + 490
      ≤ t₀ + 5 * a₁ + c₁ + 5 * a₂ + 490 := Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    _ = t₀ + (5 * (a₁ + a₂) + (c₁ + 490)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ t₀ + (5 * b + 1600) := Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 5 h2) hc) _
    _ ≤ m := h3

theorem guardTailCode_detSteps {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bCap bHeadline : spec.Domain → ℕ} {kind : GuardKind} {ℓ kPt : ℕ} {Pt : Type} [BitCodec Pt]
    {cls0Pred isScanned : spec.Domain → Bool}
    (hSpec : GuardClass0Spec spec bCap bHeadline kind ℓ Pt cls0Pred isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {r_A w o guardPC afterDPC abortPC : ℕ} (maxTime : ℕ)
    {p : RAMProgram (linkRegs rChain (r_A + 16))}
    {m₀ : ℕ → ℕ} {t₀ : Finset ℕ}
    (hw : 64 ≤ w) (hwHi : w ≤ 192)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProg : ProgAt p guardPC
      (guardTailCode (r_A := r_A) kind w ℓ kPt guardPC afterDPC abortPC))
    (q : spec.Domain) (ans : spec.Range q)
    (hCls0 : cls0Pred q = true)
    (hHead : ShortAnsAt spec bHeadline q ans)
    (c : RAMCfg (linkRegs rChain (r_A + 16)))
    (hInv : GuardMemInv w o (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')) m₀ t₀ c)
    (hpc : c.pc = guardPC)
    (hTime : c.time + guardStepCost isScanned w q ≤ maxTime) :
    let ok := Classical.propDecidable (ShortAnsAt spec bCap q ans)
    ∃ (k : ℕ) (c' : RAMCfg (linkRegs rChain (r_A + 16))),
      k ≤ guardStepCost isScanned w q ∧
      DetSteps w maxTime p k c c' ∧
      c'.pc = (if @decide (ShortAnsAt spec bCap q ans) ok then afterDPC else abortPC) ∧
      c'.time ≤ c.time + guardStepCost isScanned w q ∧
      GuardMemInv w o (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')) m₀ t₀ c' ∧
      (∀ rg : Fin (linkRegs rChain r_A), c'.data.regs (castReg16 rg) = c.data.regs (castReg16 rg)) := by
  let ok := Classical.propDecidable (ShortAnsAt spec bCap q ans)
  let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
  have hw0 : 0 < w := by omega
  have hCostGe32 : 32 ≤ guardStepCost isScanned w q := by unfold guardStepCost; split_ifs <;> omega
  have hBitsPos : 1 ≤ bits.length := hSpec.nonempty_bits q ans hCls0
  have hW0Lt : 0 < (packBits w bits).length := by
    rw [packBits_length hw0]; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.div_pos (by omega) hw0
  have hW0Eq : (packBits w bits)[0]'hW0Lt = bitsToNat (bits.take w) := by simpa using packBits_getElem bits 0 hW0Lt
  have hTchIns0 : insert o t₀ = t₀ :=
    Finset.insert_eq_of_mem (hInv.hIcoSub (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_add_of_pos_right hW0Lt⟩))
  have hOLt : o < 2 ^ w := lt_trans (Nat.lt_add_of_pos_right hW0Lt) hInv.hFitOut
  dsimp only [guardTailCode] at hProg
  obtain ⟨hPrePass, hPass0⟩ := ProgAt.split_append hProg
  obtain ⟨hPreOp4, hOp4Done0⟩ := ProgAt.split_append hPrePass
  obtain ⟨hPreOp4Opt, hOp4Sc3_0⟩ := ProgAt.split_append hPreOp4
  obtain ⟨hPreOp4Sc2, hOp4Mid0⟩ := ProgAt.split_append hPreOp4Opt
  obtain ⟨hPreOp4Sc1, hOp4Sc2_0⟩ := ProgAt.split_append hPreOp4Sc2
  obtain ⟨hPreOp4Init, hOp4Sc1_0⟩ := ProgAt.split_append hPreOp4Sc1
  obtain ⟨hPreOp4Pref, hOp4Init0⟩ := ProgAt.split_append hPreOp4Init
  obtain ⟨hPreOp3End, hOp4Pref0⟩ := ProgAt.split_append hPreOp4Pref
  obtain ⟨hPreOp3Sc, hOp3End0⟩ := ProgAt.split_append hPreOp3End
  obtain ⟨hPreOp3Init, hOp3Sc0⟩ := ProgAt.split_append hPreOp3Sc
  obtain ⟨hPreOp3Pref, hOp3Init0⟩ := ProgAt.split_append hPreOp3Init
  obtain ⟨hPreOp2End, hOp3Pref0⟩ := ProgAt.split_append hPreOp3Pref
  obtain ⟨hPreOp2Pref, hOp2End0⟩ := ProgAt.split_append hPreOp2End
  obtain ⟨hPreOp1End, hOp2Pref0⟩ := ProgAt.split_append hPreOp2Pref
  obtain ⟨hPreOp1Pref, hOp1End0⟩ := ProgAt.split_append hPreOp1End
  obtain ⟨hLoad0, hOp1Pref0⟩ := ProgAt.split_append hPreOp1Pref
  have hOp1Pref := progAt_shift (guardPC + 1) hOp1Pref0 (by simp)
  have hOp1End := progAt_shift (guardPC + 8) hOp1End0 (by simp)
  have hOp2Pref := progAt_shift (guardPC + 11) hOp2Pref0 (by simp [List.length_append])
  have hOp2End := progAt_shift (guardPC + 18) hOp2End0 (by simp [List.length_append])
  have hOp3Pref := progAt_shift (guardPC + 21) hOp3Pref0 (by simp [List.length_append])
  have hOp3Init := progAt_shift (guardPC + 28) hOp3Init0 (by simp [List.length_append])
  have hOp3Sc := progAt_shift (guardPC + 1 + 10 + 10 + 8) hOp3Sc0 (by simp [List.length_append])
  have hOp3End := progAt_shift (guardPC + 145) hOp3End0 (by simp [List.length_append])
  have hOp4Pref := progAt_shift (guardPC + 149) hOp4Pref0 (by simp [List.length_append])
  have hOp4Init := progAt_shift (guardPC + 156) hOp4Init0 (by simp [List.length_append])
  have hOp4Sc1 := progAt_shift (guardPC + 1 + 10 + 10 + 8 + 116 + 4 + 8) hOp4Sc1_0 (by simp [List.length_append])
  have hOp4Sc2 := progAt_shift (guardPC + 1 + 10 + 10 + 8 + 116 + 4 + 8 + 116) hOp4Sc2_0 (by simp [List.length_append])
  have hOp4Opt := progAt_shift (guardPC + 389) hOp4Mid0 (by simp [List.length_append])
  have hOp4Sc3 := progAt_shift (guardPC + 1 + 10 + 10 + 8 + 116 + 4 + 8 + 116 + 116 + 10) hOp4Sc3_0 (by simp [List.length_append])
  have hOp4Done := progAt_shift (guardPC + 515) hOp4Done0 (by simp [List.length_append])
  have hPass := progAt_shift (guardPC + 519) hPass0 (by simp [List.length_append])
  clear hProg hPrePass hPass0 hPreOp4 hOp4Done0 hPreOp4Opt hOp4Sc3_0 hPreOp4Sc2 hOp4Mid0
    hPreOp4Sc1 hOp4Sc2_0 hPreOp4Init hOp4Sc1_0 hPreOp4Pref hOp4Init0 hPreOp3End hOp4Pref0
    hPreOp3Sc hOp3End0 hPreOp3Init hOp3Sc0 hPreOp3Pref hOp3Init0 hPreOp2End hOp3Pref0
    hPreOp2Pref hOp2End0 hPreOp1End hOp2Pref0 hPreOp1Pref hOp1End0 hOp1Pref0
  subst hpc
  have s0 := detStep_load (w := w) maxTime (c := c) (hLoad0 0 (by simp))
    (by rw [hInv.hTmp2]; exact hOLt) (by clear * - hCostGe32 hTime; omega)
  clear hLoad0
  have hm0 : c.data.mem (c.data.regs regTmp2) = bitsToNat (bits.take w) := by
    rw [hInv.hTmp2, hInv.hMemEq, ← hW0Eq]; simpa using hInv.hWords 0 hW0Lt
  rw [hm0] at s0
  let c0 := { c with pc := c.pc + 1, data := c.data.set rGWord (bitsToNat (bits.take w)),
                     time := c.time + 1, touched := t₀ }
  have ht0 : c0.time = c.time + 1 := rfl
  have s0' : DetSteps w maxTime p 1 c c0 := by
    have ht0' := hInv.hTouched; simpa [c0, ht0', hInv.hTmp2, hTchIns0] using s0
  have hCast0 : ∀ rg : Fin (linkRegs rChain r_A), c0.data.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
    fun rg => by simp [c0, RAMData.set]
  have hInv0 : GuardMemInv w o bits m₀ t₀ c0 := guardMemInv_set_gReg (pc' := c.pc + 1) (time' := c.time + 1) hInv
  have hTp := kind.tagPrefix_len_le
  have hPL1 : (kind.tagPrefix ++ BitCodec.encode (SessOp.sym .aes256CbcEnc)).length ≤ 16 := by
    rw [List.length_append, encode_aes256CbcEnc_tag_len]; omega
  have hPL2 : (kind.tagPrefix ++ BitCodec.encode (SessOp.grp .ptEncBytes)).length ≤ 16 := by
    rw [List.length_append, encode_ptEncBytes_tag_len]; omega
  have hPL3 : (kind.tagPrefix ++ BitCodec.encode (SessOp.spqr .spqrChainNextKey)).length ≤ 16 := by
    rw [List.length_append, encode_spqrChainNextKey_tag_len]; omega
  have hPL4 : (kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode)).length ≤ 16 := by
    rw [List.length_append, encode_signalMsgEncode_tag_len]; omega
  have execSegEnd : ∀ {pcB nBound : ℕ} (segB : RAMProgram (linkRegs rChain (r_A + 16)))
      (cb : RAMCfg (linkRegs rChain (r_A + 16))) (n : ℕ),
      ProgAt p pcB segB → blkNoStore segB = true → blkNoMem segB = true →
      GuardMemInv w o bits m₀ t₀ cb → cb.pc = pcB → n ≤ nBound → cb.time + nBound ≤ maxTime →
      runSegSafeDet w pcB segB n pcB cb.data →
      (runSeg pcB segB n pcB cb.data cb.touched).1 =
        (if @decide (ShortAnsAt spec bCap q ans) ok then afterDPC else abortPC) →
      (∀ rg : Fin (linkRegs rChain r_A),
        (runSeg pcB segB n pcB cb.data cb.touched).2.1.regs (castReg16 rg) = cb.data.regs (castReg16 rg)) →
      ∃ (kB : ℕ) (cF : RAMCfg (linkRegs rChain (r_A + 16))),
        kB ≤ nBound ∧ DetSteps w maxTime p kB cb cF ∧
        cF.pc = (if @decide (ShortAnsAt spec bCap q ans) ok then afterDPC else abortPC) ∧
        cF.time ≤ cb.time + nBound ∧ GuardMemInv w o bits m₀ t₀ cF ∧
        (∀ rg, cF.data.regs (castReg16 rg) = cb.data.regs (castReg16 rg)) :=
    fun {pcB _} segB cb n hPB hNS hNM hIB hpcb hn hTB hSafe hPC hCast =>
      ⟨n, _, hn, detSteps_runSeg_at maxTime hPB n cb hpcb hSafe (by omega), hPC, by dsimp only; omega,
        guardMemInv_of_frame hIB hCast (runSeg_mem_of_no_store pcB segB hNS n pcB cb.data cb.touched)
          ((runSeg_touched_of_no_mem pcB segB hNM n pcB cb.data cb.touched).trans hIB.hTouched), hCast⟩
  have execThrOutLen : ∀ {pcB thr : ℕ} (cb : RAMCfg (linkRegs rChain (r_A + 16))),
      ProgAt p pcB [ .const rGTmp thr, .branch (.lt rGTmp regOutLen) abortPC, .jump afterDPC ] →
      GuardMemInv w o bits m₀ t₀ cb → cb.pc = pcB → Fits w thr → cb.time + 3 ≤ maxTime →
      (ShortAnsAt spec bCap q ans ↔ bits.length ≤ thr) →
      ∃ (kB : ℕ) (cF : RAMCfg (linkRegs rChain (r_A + 16))),
        kB ≤ 3 ∧ DetSteps w maxTime p kB cb cF ∧
        cF.pc = (if @decide (ShortAnsAt spec bCap q ans) ok then afterDPC else abortPC) ∧
        cF.time ≤ cb.time + 3 ∧ GuardMemInv w o bits m₀ t₀ cF ∧
        (∀ rg, cF.data.regs (castReg16 rg) = cb.data.regs (castReg16 rg)) := by
    intro pcB thr cb hPB hIB hpcb hFThr hTB hCapIff
    let segB : RAMProgram (linkRegs rChain (r_A + 16)) :=
      [ .const rGTmp thr, .branch (.lt rGTmp regOutLen) abortPC, .jump afterDPC ]
    by_cases hGt : thr < bits.length
    · have hNotCap : ¬ ShortAnsAt spec bCap q ans := fun hc => by have := hCapIff.1 hc; omega
      exact execSegEnd segB cb 2 hPB rfl rfl hIB hpcb (by decide) hTB
        (by simp [segB, runSegSafeDet, traceStepPC, traceStepSafeDet, hFThr])
        (by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, hIB.hOutLen, hGt, hNotCap])
        (fun rg => by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, hIB.hOutLen, hGt])
    · have hCap : ShortAnsAt spec bCap q ans := hCapIff.2 (by omega)
      exact execSegEnd segB cb 3 hPB rfl rfl hIB hpcb le_rfl hTB
        (by simp [segB, runSegSafeDet, traceStepPC, traceStepSafeDet, stepData, RAMData.set, hIB.hOutLen, hGt, Nat.add_assoc, hFThr])
        (by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, hIB.hOutLen, hGt, hCap, Nat.add_assoc])
        (fun rg => by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, hIB.hOutLen, hGt, Nat.add_assoc])
  have execSubThr : ∀ {pcB posEnd thr : ℕ} (cb : RAMCfg (linkRegs rChain (r_A + 16))),
      ProgAt p pcB [ .bin .sub rGTmp regOutLen rGPos, .const rGOff thr,
                     .branch (.lt rGOff rGTmp) abortPC, .jump afterDPC ] →
      GuardMemInv w o bits m₀ t₀ cb → cb.data.regs rGPos = posEnd →
      cb.pc = pcB → Fits w thr → cb.time + 4 ≤ maxTime →
      (ShortAnsAt spec bCap q ans ↔ bits.length - posEnd ≤ thr) →
      ∃ (kB : ℕ) (cF : RAMCfg (linkRegs rChain (r_A + 16))),
        kB ≤ 4 ∧ DetSteps w maxTime p kB cb cF ∧
        cF.pc = (if @decide (ShortAnsAt spec bCap q ans) ok then afterDPC else abortPC) ∧
        cF.time ≤ cb.time + 4 ∧ GuardMemInv w o bits m₀ t₀ cF ∧
        (∀ rg, cF.data.regs (castReg16 rg) = cb.data.regs (castReg16 rg)) := by
    intro pcB posEnd thr cb hPB hIB hPosB hpcb hFThr hTB hCapIff
    let segB : RAMProgram (linkRegs rChain (r_A + 16)) :=
      [ .bin .sub rGTmp regOutLen rGPos, .const rGOff thr, .branch (.lt rGOff rGTmp) abortPC, .jump afterDPC ]
    have hFSub : Fits w (bits.length - posEnd) := lt_of_le_of_lt (Nat.sub_le _ _) hIB.hFitBits
    by_cases hGt : thr < bits.length - posEnd
    · have hNotCap : ¬ ShortAnsAt spec bCap q ans := fun hc => by have := hCapIff.1 hc; omega
      exact execSegEnd segB cb 3 hPB rfl rfl hIB hpcb (by decide) hTB
        (by simp [segB, runSegSafeDet, traceStepPC, traceStepSafeDet, RAMBinOp.eval, rGTmp, rGPos, rGOff, hIB.hOutLen, hPosB, Nat.add_assoc, hFSub, hFThr])
        (by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, RAMBinOp.eval, rGTmp, rGOff, hIB.hOutLen, hPosB, hGt, hNotCap, Nat.add_assoc])
        (fun rg => by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, RAMBinOp.eval, rGTmp, rGOff, hIB.hOutLen, hPosB, hGt, Nat.add_assoc])
    · have hCap : ShortAnsAt spec bCap q ans := hCapIff.2 (by omega)
      exact execSegEnd segB cb 4 hPB rfl rfl hIB hpcb le_rfl hTB
        (by simp [segB, runSegSafeDet, traceStepPC, traceStepSafeDet, stepData, RAMData.set, RAMBinOp.eval, rGTmp, rGPos, rGOff, hIB.hOutLen, hPosB, hGt, Nat.add_assoc, hFSub, hFThr])
        (by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, RAMBinOp.eval, rGTmp, rGOff, hIB.hOutLen, hPosB, hGt, hCap, Nat.add_assoc])
        (fun rg => by simp [segB, runSeg, traceStepPC, stepData, RAMData.set, RAMBinOp.eval, rGTmp, rGOff, hIB.hOutLen, hPosB, hGt, Nat.add_assoc])
  rcases hSpec.decompose q ans hCls0 with ⟨_, hNoMatch, hAutoCap⟩ |
    ⟨pq, sAns, hScanEq, hBitsEq, hQLenEq, hHeadIffS, hCapIffS⟩
  · obtain ⟨k1, c1, hk1, sp1, hpc1, ht1, hW1, hI1, hC1⟩ :=
      guardPrefixIfMatchCode_detSteps maxTime hw hPL1 hOp1Pref c0 hInv0 (by simp [c0, RAMData.set]) rfl (by omega)
    rw [ite_false_of (by rw [List.length_append]; exact hNoMatch _)] at hpc1
    obtain ⟨k2, c2, hk2, sp2, hpc2, ht2, hW2, hI2, hC2⟩ :=
      guardPrefixIfMatchCode_detSteps maxTime hw hPL2 hOp2Pref c1 hI1 hW1 (by omega) (by omega)
    rw [ite_false_of (by rw [List.length_append]; exact hNoMatch _)] at hpc2
    obtain ⟨k3, c3, hk3, sp3, hpc3, ht3, hW3, hI3, hC3⟩ :=
      guardPrefixIfMatchCode_detSteps maxTime hw hPL3 hOp3Pref c2 hI2 hW2 (by omega) (by omega)
    rw [ite_false_of (by rw [List.length_append]; exact hNoMatch _)] at hpc3
    obtain ⟨k4, c4, hk4, sp4, hpc4, ht4, _, hI4, hC4⟩ :=
      guardPrefixIfMatchCode_detSteps maxTime hw hPL4 hOp4Pref c3 hI3 hW3 (by omega) (by omega)
    rw [ite_false_of (by rw [List.length_append]; exact hNoMatch _)] at hpc4
    have sp5 := detStep_jump w maxTime (c := c4) (by rw [show c4.pc = c.pc + 519 by omega]; exact hPass 0 (by simp)) (by omega)
    have hCap := hAutoCap hHead
    exact ⟨1 + k1 + k2 + k3 + k4 + 1, { c4 with pc := afterDPC, time := c4.time + 1 },
      by omega, DetSteps.congr_k ((s0'.trans (sp1.trans sp2)).trans ((sp3.trans sp4).trans sp5)) (by omega),
      by simp [hCap], by dsimp only; omega, { hI4 with hZero := hI4.hZero },
      fun rg => (hC4 rg).trans ((hC3 rg).trans ((hC2 rg).trans ((hC1 rg).trans (hCast0 rg))))⟩
  · rcases pq with ⟨o_op, x_dom⟩
    change bits = kind.tagPrefix ++ BitCodec.encode (⟨o_op, x_dom⟩ : (sessPrimSpec ℓ Pt).Domain) ++
      (instBitCodecSessCod ℓ Pt o_op).encode sAns at hBitsEq
    have hSHead : ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) ⟨o_op, x_dom⟩ sAns := hHeadIffS.1 hHead
    let ansBits := (instBitCodecSessCod ℓ Pt o_op).encode sAns
    have hBitsFull : bits = kind.tagPrefix ++ BitCodec.encode o_op ++ (BitCodec.encode x_dom ++ ansBits) := by
      dsimp only [ansBits]; rw [hBitsEq]
      change kind.tagPrefix ++ (BitCodec.encode o_op ++ BitCodec.encode x_dom) ++ _ = _
      simp only [List.append_assoc]
    have hCapBase : ShortAnsAt spec bCap q ans ↔ ansBits.length ≤ sessAllPrimCap ℓ o_op := by
      have hH := hSHead; rw [shortAnsAt_sessPrimSigma_iff] at hH
      rw [hCapIffS, shortAnsAt_sessPrimSigma_iff, sessPrimAllCapBudget, min_le_iff_of_le_right hH]
    have hMatchIff : ∀ o_tgt : SessOp,
        ((kind.tagPrefix ++ BitCodec.encode o_tgt).length ≤ bits.length ∧
          bits.take (kind.tagPrefix ++ BitCodec.encode o_tgt).length =
            kind.tagPrefix ++ BitCodec.encode o_tgt) ↔ o_op = o_tgt := fun o_tgt => by
      rw [List.length_append, hBitsFull, sessOp_eq_iff_take_eq]
      exact ⟨fun h => h.2, fun h => ⟨by subst h; simp [List.length_append], h⟩⟩
    have hProdEq : ∀ {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β),
        BitCodec.encode (a, b) = BitCodec.encode a ++ BitCodec.encode b := fun _ _ => rfl
    have hOptNone : BitCodec.encode (none : Option Bytes) = [false] := rfl
    have hOptSome : ∀ bs : Bytes, BitCodec.encode (some bs : Option Bytes) = true :: BitCodec.encode bs := fun _ => rfl
    obtain ⟨k1, c1, hk1, sp1, hpc1, ht1, hW1, hI1, hC1⟩ :=
      guardPrefixIfMatchCode_detSteps maxTime hw hPL1 hOp1Pref c0 hInv0 (by simp [c0, RAMData.set]) rfl (by omega)
    have ht1' : c1.time ≤ c.time + 8 := by omega
    by_cases hE1 : o_op = .sym .aes256CbcEnc
    · subst hE1; rw [ite_true_of ((hMatchIff _).2 rfl)] at hpc1
      have hBLen : bits.length = kind.tagPrefix.length + (394 + 8 * ℓ) + ansBits.length := by
        rw [hBitsEq, List.length_append, List.length_append, encode_aes256CbcEnc_query_len ℓ (Pt := Pt) x_dom]
      obtain ⟨kB, cF, hkB, sb, hpcF, htF, hIF, hCF⟩ :=
        execThrOutLen c1 hOp1End hI1 (by omega) (by unfold Fits; omega) (by omega)
          (by rw [hCapBase]; dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)
      exact ⟨1 + k1 + kB, cF, by omega, DetSteps.congr_k (s0'.trans (sp1.trans sb)) (by omega),
        hpcF, by omega, hIF, fun rg => (hCF rg).trans ((hC1 rg).trans (hCast0 rg))⟩
    · rw [ite_false_of (fun h => hE1 ((hMatchIff _).1 h))] at hpc1
      obtain ⟨k2, c2, hk2, sp2, hpc2, ht2, hW2, hI2, hC2⟩ :=
        guardPrefixIfMatchCode_detSteps maxTime hw hPL2 hOp2Pref c1 hI1 hW1 (by omega) (by omega)
      have ht2' : c2.time ≤ c.time + 15 := by omega
      by_cases hE2 : o_op = .grp .ptEncBytes
      · subst hE2; rw [ite_true_of ((hMatchIff _).2 rfl)] at hpc2
        have hBLen : bits.length = kind.tagPrefix.length + (12 + kPt) + ansBits.length := by
          rw [hBitsEq, List.length_append, List.length_append, encode_ptEncBytes_query_len ℓ hPtEq x_dom]
        obtain ⟨kB, cF, hkB, sb, hpcF, htF, hIF, hCF⟩ :=
          execThrOutLen c2 hOp2End hI2 (by omega) (by unfold Fits; omega) (by omega)
            (by rw [hCapBase]; dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)
        exact ⟨1 + k1 + k2 + kB, cF, by omega, DetSteps.congr_k ((s0'.trans sp1).trans (sp2.trans sb)) (by omega),
          hpcF, by omega, hIF, fun rg => (hCF rg).trans ((hC2 rg).trans ((hC1 rg).trans (hCast0 rg)))⟩
      · rw [ite_false_of (fun h => hE2 ((hMatchIff _).1 h))] at hpc2
        obtain ⟨k3, c3, hk3, sp3, hpc3, ht3, hW3, hI3, hC3⟩ :=
          guardPrefixIfMatchCode_detSteps maxTime hw hPL3 hOp3Pref c2 hI2 hW2 (by omega) (by omega)
        have ht3' : c3.time ≤ c.time + 22 := by omega
        have sPre3 := (s0'.trans sp1).trans (sp2.trans sp3)
        by_cases hE3 : o_op = .spqr .spqrChainNextKey
        · subst hE3
          have hCostEq : guardStepCost isScanned w q = 5 * wordsFor w (BitCodec.encode q).length + 1600 := by
            unfold guardStepCost; simp [hScanEq, isScannedSessOp]
          rw [hCostEq] at hTime ⊢; rw [ite_true_of ((hMatchIff _).2 rfl)] at hpc3
          rcases x_dom with ⟨nextBs, ctrBv⟩
          let pos0 := kind.tagPrefix.length + 14
          have hBA3 : bytesAt bits pos0 nextBs :=
            ⟨kind.tagPrefix ++ BitCodec.encode (SessOp.spqr .spqrChainNextKey), BitCodec.encode ctrBv ++ ansBits,
              by rw [hBitsFull, hProdEq]; simp only [List.append_assoc],
              by rw [List.length_append, encode_spqrChainNextKey_tag_len]⟩
          have sI3 := detStep_const (w := w) maxTime (c := c3)
            (by rw [show c3.pc = c.pc + 28 by omega]; exact hOp3Init 0 (by simp))
            (by unfold Fits; omega) (by omega)
          let c3a := { c3 with pc := c3.pc + 1, data := c3.data.set rGPos pos0, time := c3.time + 1 }
          have hI3a : GuardMemInv w o bits m₀ t₀ c3a := by
            simpa [c3a, hI3.hTouched] using guardMemInv_set_gReg (pc' := c3.pc + 1) (time' := c3.time + 1) hI3
          have hSpan3 : (pos0 + 9 * nextBs.length) / w - pos0 / w ≤ wordsFor w (BitCodec.encode q).length := by
            have hQGe : pos0 + 9 * nextBs.length < (BitCodec.encode q).length := by
              rw [hQLenEq]
              change _ < kind.tagPrefix.length + (BitCodec.encode (SessOp.spqr .spqrChainNextKey) ++
                (BitCodec.encode nextBs ++ BitCodec.encode ctrBv)).length
              rw [List.length_append, List.length_append, encode_spqrChainNextKey_tag_len,
                encode_bv8_list_len, encode_bitVec_length]; dsimp only [pos0]; omega
            unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
            exact le_trans (Nat.sub_le _ _) (Nat.div_le_div_right (by omega))
          obtain ⟨kSc, c3b, hkSc, hsSc, hpcSc, htSc, hPosSc, hISc, hCSc⟩ :=
            scanBytesCode_detSteps maxTime hw hwHi hOp3Sc nextBs pos0 c3a hI3a
              (by simp [c3a, RAMData.set]) hBA3 (by dsimp only [c3a]; omega)
              (scan_step_ok (a₁ := 0) (c₁ := 30) (by dsimp [c3a]; omega) (by simpa using hSpan3) hTime (by decide))
          have hBLen3 : bits.length = (pos0 + 9 * nextBs.length + 1) + 32 + ansBits.length := by
            rw [hBitsFull]
            change (kind.tagPrefix ++ BitCodec.encode (SessOp.spqr .spqrChainNextKey) ++
              ((BitCodec.encode nextBs ++ BitCodec.encode ctrBv) ++ ansBits)).length = _
            simp only [List.length_append, encode_spqrChainNextKey_tag_len, encode_bv8_list_len,
              encode_bitVec_length, pos0]; omega
          have hPost3T : c3b.time + 20 ≤ maxTime :=
            scan_time_ok (c₁ := 520) (by dsimp [c3a] at htSc; omega) hSpan3 hTime (by decide)
          obtain ⟨kB, cF, hkB, sb, hpcF, htF, hIF, hCF⟩ :=
            execSubThr c3b hOp3End hISc hPosSc (by omega) (by unfold Fits; omega) (by omega)
              (by rw [hCapBase]; dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)
          exact ⟨1 + k1 + k2 + k3 + 1 + kSc + kB, cF, by omega,
            DetSteps.congr_k (sPre3.trans (sI3.trans (hsSc.trans sb))) (by omega),
            hpcF, by dsimp [c3a] at htSc; omega, hIF,
            fun rg => (hCF rg).trans ((hCSc rg).trans (by
              simp [c3a, RAMData.set]; exact (hC3 rg).trans ((hC2 rg).trans ((hC1 rg).trans (hCast0 rg)))))⟩
        · rw [ite_false_of (fun h => hE3 ((hMatchIff _).1 h))] at hpc3
          obtain ⟨k4, c4, hk4, sp4, hpc4, ht4, _, hI4, hC4⟩ :=
            guardPrefixIfMatchCode_detSteps maxTime hw hPL4 hOp4Pref c3 hI3 hW3 (by omega) (by omega)
          have ht4' : c4.time ≤ c.time + 29 := by omega
          have sPre4 := sPre3.trans sp4
          by_cases hE4 : o_op = .sym .signalMsgEncode
          · subst hE4
            have hCostEq : guardStepCost isScanned w q = 5 * wordsFor w (BitCodec.encode q).length + 1600 := by
              unfold guardStepCost; simp [hScanEq, isScannedSessOp]
            rw [hCostEq] at hTime ⊢; rw [ite_true_of ((hMatchIff _).2 rfl)] at hpc4
            rcases x_dom with ⟨⟨mv, srk, ctr, pctr⟩, ct, pqMsg, addr?, idS, idR, macK⟩
            let hdrBits := BitCodec.encode (mv, srk, ctr, pctr)
            have hHdrLen : hdrBits.length = 328 := by
              dsimp only [hdrBits]
              rw [encode_prod_length, encode_prod_length, encode_prod_length,
                encode_bitVec_length, encode_publicKey_len, encode_bitVec_length, encode_bitVec_length]
            let trlBits := BitCodec.encode (idS, idR, macK)
            have hTrlLen : trlBits.length = 768 := by
              dsimp only [trlBits]
              rw [encode_prod_length, encode_prod_length,
                encode_identityKey_len, encode_identityKey_len, encode_bitVec_length]
            let pos0 := kind.tagPrefix.length + 338
            let pos1 := pos0 + 9 * ct.length + 1
            let pos2 := pos1 + 9 * pqMsg.length + 1
            have hBits4 : bits = kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                hdrBits ++ BitCodec.encode ct ++ BitCodec.encode pqMsg ++
                BitCodec.encode addr? ++ trlBits ++ ansBits := by
              rw [hBitsFull, hProdEq (mv, srk, ctr, pctr), hProdEq ct, hProdEq pqMsg, hProdEq addr?]
              dsimp only [hdrBits, trlBits]; simp only [List.append_assoc]
            have hBA_ct : bytesAt bits pos0 ct :=
              ⟨kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++ hdrBits,
                BitCodec.encode pqMsg ++ BitCodec.encode addr? ++ trlBits ++ ansBits,
                by rw [hBits4]; simp only [List.append_assoc],
                by simp [List.length_append, encode_signalMsgEncode_tag_len, hHdrLen, pos0]⟩
            have hBA_pq : bytesAt bits pos1 pqMsg :=
              ⟨kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++ hdrBits ++ BitCodec.encode ct,
                BitCodec.encode addr? ++ trlBits ++ ansBits,
                by rw [hBits4]; simp only [List.append_assoc],
                by simp only [List.length_append, encode_signalMsgEncode_tag_len, hHdrLen,
                    encode_bv8_list_len, pos1, pos0]; omega⟩
            have sI4 := detStep_const (w := w) maxTime (c := c4)
              (by rw [show c4.pc = c.pc + 156 by omega]; exact hOp4Init 0 (by simp))
              (by unfold Fits; omega) (by omega)
            let c4a := { c4 with pc := c4.pc + 1, data := c4.data.set rGPos pos0, time := c4.time + 1 }
            have hI4a : GuardMemInv w o bits m₀ t₀ c4a := by
              simpa [c4a, hI4.hTouched] using guardMemInv_set_gReg (pc' := c4.pc + 1) (time' := c4.time + 1) hI4
            have hQLen4 : (BitCodec.encode q).length = pos2 + (BitCodec.encode addr?).length + 768 := by
              rw [hQLenEq]
              have hDomEq : BitCodec.encode (⟨SessOp.sym .signalMsgEncode,
                  ((mv, srk, ctr, pctr), ct, pqMsg, addr?, idS, idR, macK)⟩ : (sessPrimSpec ℓ Pt).Domain) =
                  BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                    (hdrBits ++ (BitCodec.encode ct ++ (BitCodec.encode pqMsg ++ (BitCodec.encode addr? ++ trlBits)))) := by
                change BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                  BitCodec.encode ((mv, srk, ctr, pctr), ct, pqMsg, addr?, idS, idR, macK) = _
                rw [hProdEq (mv, srk, ctr, pctr), hProdEq ct, hProdEq pqMsg, hProdEq addr?]
              rw [hDomEq]; simp only [List.length_append, encode_signalMsgEncode_tag_len, hHdrLen,
                encode_bv8_list_len, hTrlLen, pos2, pos1, pos0]; omega
            have hSpan12 : ((pos0 + 9 * ct.length) / w - pos0 / w) +
                ((pos1 + 9 * pqMsg.length) / w - pos1 / w) ≤ (pos2 / w - pos0 / w) := by
              have h01 := Nat.div_le_div_right (c := w) (Nat.le_add_right pos0 (9 * ct.length))
              have h1 : (pos0 + 9 * ct.length) / w ≤ pos1 / w :=
                Nat.div_le_div_right (Nat.le_succ (pos0 + 9 * ct.length))
              have h12 := Nat.div_le_div_right (c := w) (Nat.le_add_right pos1 (9 * pqMsg.length))
              have h2 : (pos1 + 9 * pqMsg.length) / w ≤ pos2 / w :=
                Nat.div_le_div_right (Nat.le_succ (pos1 + 9 * pqMsg.length))
              omega
            have hSpan12W : ((pos0 + 9 * ct.length) / w - pos0 / w) +
                ((pos1 + 9 * pqMsg.length) / w - pos1 / w) ≤ wordsFor w (BitCodec.encode q).length := by
              refine le_trans (le_trans hSpan12 (Nat.sub_le _ _)) ?_
              unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
              exact Nat.div_le_div_right (by omega)
            obtain ⟨kS1, c4b, hkS1, hsS1, hpcS1, htS1, hPosS1, hIS1, hCS1⟩ :=
              scanBytesCode_detSteps maxTime hw hwHi hOp4Sc1 ct pos0 c4a hI4a
                (by simp [c4a, RAMData.set]) hBA_ct (by dsimp only [c4a]; omega)
                (scan_step_ok (a₁ := 0) (c₁ := 30) (by dsimp [c4a]; omega)
                  (by simpa using le_trans (Nat.le_add_right _ _) hSpan12W) hTime (by decide))
            have ht4bLe : c4b.time ≤ c.time + 5 * ((pos0 + 9 * ct.length) / w - pos0 / w) + 520 := by
              dsimp [c4a] at htS1; omega
            obtain ⟨kS2, c4c, hkS2, hsS2, hpcS2, htS2, hPosS2, hIS2, hCS2⟩ :=
              scanBytesCode_detSteps maxTime hw hwHi hOp4Sc2 pqMsg pos1 c4b hIS1 hPosS1 hBA_pq (by omega)
                (scan_step_ok ht4bLe hSpan12W hTime (by decide))
            have ht4cPost : c4c.time + 20 ≤ maxTime :=
              scan_time_ok (by omega : c4c.time ≤ c.time + 5 * (((pos0 + 9 * ct.length) / w - pos0 / w) +
                ((pos1 + 9 * pqMsg.length) / w - pos1 / w)) + 1030) hSpan12W hTime (by decide)
            have sOpt0 := detStep_const (w := w) maxTime (c := c4c)
              (by rw [show c4c.pc = c.pc + 389 by omega]; exact hOp4Opt 0 (by simp))
              (lt_of_lt_of_le (by omega : w < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ w)))
              (by omega)
            let cOpt1 := { c4c with pc := c4c.pc + 1, data := c4c.data.set rGW w, time := c4c.time + 1 }
            have hIOpt1 : GuardMemInv w o bits m₀ t₀ cOpt1 := by
              simpa [cOpt1, hIS2.hTouched] using guardMemInv_set_gReg (pc' := c4c.pc + 1) (time' := c4c.time + 1) hIS2
            have hPos2Lt : pos2 < bits.length := by
              rw [hBits4]; simp only [List.length_append, encode_signalMsgEncode_tag_len, hHdrLen,
                encode_bv8_list_len, hTrlLen, pos2, pos1, pos0]
              cases addr? <;> simp [BitCodec.encode] <;> omega
            obtain ⟨cOpt7, sOpt16, hpcOpt7, htOpt7, hIOpt7, hBVOpt, _, _, hPresOpt, hCastOpt⟩ :=
              readBit6_detSteps maxTime hw (progAt_slice hOp4Opt 1 6 (by simp))
                cOpt1 hIOpt1 (by simp [cOpt1, RAMData.set])
                (by simp [cOpt1, RAMData.set, hPosS2, pos2]) hPos2Lt (by dsimp only [cOpt1]; omega) (by dsimp [cOpt1]; omega)
            have hPOpt7 : cOpt7.data.regs rGPos = pos2 :=
              (hPresOpt 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simp [cOpt1, RAMData.set, hPosS2, pos2])
            have sOpt7 := detStep_bin (w := w) maxTime (c := cOpt7)
              (by rw [hpcOpt7]; simpa [Nat.add_assoc] using hOp4Opt 7 (by simp))
              (by rw [RAMBinOp.eval, hPOpt7, hIOpt7.hOne]; exact lt_of_le_of_lt (Nat.succ_le_of_lt hPos2Lt) hInv.hFitBits)
              (by dsimp [cOpt1] at htOpt7; omega)
            rw [RAMBinOp.eval, hPOpt7, hIOpt7.hOne] at sOpt7
            let cOpt8 := { cOpt7 with pc := cOpt7.pc + 1, data := cOpt7.data.set rGPos (pos2 + 1),
                                      time := cOpt7.time + 1 }
            have ht8Bound : cOpt8.time ≤ c.time + 5 * ((pos0 + 9 * ct.length) / w - pos0 / w) +
                5 * ((pos1 + 9 * pqMsg.length) / w - pos1 / w) + 1018 := by
              dsimp [cOpt8, cOpt1] at htOpt7 ⊢; omega
            have ht8Post : cOpt8.time + 10 ≤ maxTime := by dsimp [cOpt8, cOpt1] at htOpt7 ⊢; omega
            have sToOpt8 := sPre4.trans ((sI4.trans (hsS1.trans hsS2)).trans (sOpt0.trans (sOpt16.trans sOpt7)))
            have hIOpt8 : GuardMemInv w o bits m₀ t₀ cOpt8 := by
              simpa [cOpt8, hIOpt7.hTouched] using guardMemInv_set_gReg (pc' := cOpt7.pc + 1) (time' := cOpt7.time + 1) hIOpt7
            have hBVOpt8 : cOpt8.data.regs rGTmp = (if bits[pos2]'hPos2Lt then 1 else 0) := by
              simp [cOpt8, RAMData.set, hBVOpt]
            have hCastOpt8 : ∀ rg : Fin (linkRegs rChain r_A), cOpt8.data.regs (castReg16 rg) = c.data.regs (castReg16 rg) :=
              fun rg => by
                simp only [cOpt8, RAMData.set, update_gReg_castReg16]
                exact (hCastOpt rg).trans (by
                  simp only [cOpt1, RAMData.set, update_gReg_castReg16]
                  exact (hCS2 rg).trans ((hCS1 rg).trans (by
                    simp only [c4a, RAMData.set, update_gReg_castReg16]
                    exact (hC4 rg).trans ((hC3 rg).trans ((hC2 rg).trans ((hC1 rg).trans (hCast0 rg)))))))
            have hPfxLen : (kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                hdrBits ++ BitCodec.encode ct ++ BitCodec.encode pqMsg).length = pos2 := by
              simp only [List.length_append, encode_signalMsgEncode_tag_len, hHdrLen,
                encode_bv8_list_len, pos2, pos1, pos0]; omega
            cases addr? with
            | none =>
                have hBitFalse : bits[pos2]'hPos2Lt = false := by
                  have hEqBits : bits = (kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                      hdrBits ++ BitCodec.encode ct ++ BitCodec.encode pqMsg) ++ (false :: (trlBits ++ ansBits)) := by
                    rw [hBits4, hOptNone]; simp only [List.append_assoc, List.cons_append, List.nil_append]
                  revert hPos2Lt; rw [hEqBits, ← hPfxLen]; intro _; rw [List.getElem_append_right le_rfl]; simp
                rw [hBitFalse] at hBVOpt8; simp only [Bool.false_eq_true, ↓reduceIte] at hBVOpt8
                have sOpt8 := detStep_branch_eq w maxTime (c := cOpt8)
                  (by dsimp only [cOpt8]; rw [hpcOpt7]; simpa [Nat.add_assoc] using hOp4Opt 8 (by simp)) (by omega)
                simp only [hBVOpt8, hIOpt8.hZero, decide_true, ↓reduceIte] at sOpt8
                let cDone4 := { cOpt8 with pc := c.pc + 515, time := cOpt8.time + 1 }
                have hBLen4 : bits.length = (pos2 + 1) + 768 + ansBits.length := by
                  rw [hBits4, hOptNone]; simp only [List.length_append, encode_signalMsgEncode_tag_len,
                    hHdrLen, encode_bv8_list_len, List.length_singleton, hTrlLen, pos2, pos1, pos0]; omega
                obtain ⟨kB, cF, hkB, sb, hpcF, htF, hIF, hCF⟩ :=
                  execSubThr (posEnd := pos2 + 1) cDone4 hOp4Done { hIOpt8 with hZero := hIOpt8.hZero }
                    (by simp [cDone4, cOpt8, RAMData.set]) rfl (by unfold Fits; omega) (by dsimp [cDone4]; omega)
                    (by rw [hCapBase]; dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)
                exact ⟨1 + k1 + k2 + k3 + k4 + 1 + kS1 + kS2 + 1 + 6 + 1 + 1 + kB, cF, by omega,
                  DetSteps.congr_k (sToOpt8.trans (sOpt8.trans sb)) (by omega),
                  hpcF, by dsimp [cDone4] at htF; omega, hIF, fun rg => (hCF rg).trans (hCastOpt8 rg)⟩
            | some addrBs =>
                have hBA_addr : bytesAt bits (pos2 + 1) addrBs :=
                  ⟨(kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                      hdrBits ++ BitCodec.encode ct ++ BitCodec.encode pqMsg) ++ [true], trlBits ++ ansBits,
                    by rw [hBits4, hOptSome]; simp only [List.cons_append, List.nil_append, List.append_assoc],
                    by rw [List.length_append, hPfxLen]; rfl⟩
                have hBitTrue : bits[pos2]'hPos2Lt = true := by
                  have hEqBits : bits = (kind.tagPrefix ++ BitCodec.encode (SessOp.sym .signalMsgEncode) ++
                      hdrBits ++ BitCodec.encode ct ++ BitCodec.encode pqMsg) ++
                      (true :: (BitCodec.encode addrBs ++ trlBits ++ ansBits)) := by
                    rw [hBits4, hOptSome]; simp only [List.cons_append, List.append_assoc]
                  revert hPos2Lt; rw [hEqBits, ← hPfxLen]; intro _; rw [List.getElem_append_right le_rfl]; simp
                rw [hBitTrue] at hBVOpt8; simp only [↓reduceIte] at hBVOpt8
                have sOpt8 := detStep_branch_eq w maxTime (c := cOpt8)
                  (by dsimp only [cOpt8]; rw [hpcOpt7]; simpa [Nat.add_assoc] using hOp4Opt 8 (by simp)) (by omega)
                simp only [hBVOpt8, hIOpt8.hZero, show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at sOpt8
                let cOpt9 := { cOpt8 with pc := cOpt8.pc + 1, time := cOpt8.time + 1 }
                have sOpt9 := detStep_jump w maxTime (c := cOpt9)
                  (by dsimp only [cOpt9, cOpt8]; rw [hpcOpt7]; simpa [Nat.add_assoc] using hOp4Opt 9 (by simp)) (by dsimp [cOpt9]; omega)
                let cSc3 := { cOpt9 with pc := c.pc + 399, time := cOpt8.time + 2 }
                have hSpan123 : ((pos0 + 9 * ct.length) / w - pos0 / w) +
                    ((pos1 + 9 * pqMsg.length) / w - pos1 / w) +
                    ((pos2 + 1 + 9 * addrBs.length) / w - (pos2 + 1) / w) ≤ wordsFor w (BitCodec.encode q).length := by
                  have h12Le := le_trans hSpan12 (Nat.sub_le _ _)
                  have h23 : pos2 / w ≤ (pos2 + 1) / w := Nat.div_le_div_right (Nat.le_succ pos2)
                  have h23' := Nat.div_le_div_right (c := w) (Nat.le_add_right (pos2 + 1) (9 * addrBs.length))
                  have h3End : (pos2 + 1 + 9 * addrBs.length) / w ≤ wordsFor w (BitCodec.encode q).length := by
                    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
                    rw [hOptSome, List.length_cons, encode_bv8_list_len] at hQLen4
                    exact Nat.div_le_div_right (by omega)
                  omega
                obtain ⟨kS3, cDone4, hkS3, hsS3, hpcS3, htS3, hPosS3, hIS3, hCS3⟩ :=
                  scanBytesCode_detSteps maxTime hw hwHi hOp4Sc3 addrBs (pos2 + 1) cSc3
                    { hIOpt8 with hZero := hIOpt8.hZero } (by simp [cSc3, cOpt9, cOpt8, RAMData.set])
                    hBA_addr rfl (scan_step_ok (a₁ := ((pos0 + 9 * ct.length) / w - pos0 / w) +
                      ((pos1 + 9 * pqMsg.length) / w - pos1 / w)) (c₁ := 1020)
                      (by dsimp [cSc3]; omega) hSpan123 hTime (by decide))
                have htDone4Post : cDone4.time + 20 ≤ maxTime :=
                  scan_time_ok (by dsimp [cSc3] at htS3; omega : cDone4.time ≤ c.time +
                    5 * (((pos0 + 9 * ct.length) / w - pos0 / w) + ((pos1 + 9 * pqMsg.length) / w - pos1 / w) +
                      ((pos2 + 1 + 9 * addrBs.length) / w - (pos2 + 1) / w)) + 1520) hSpan123 hTime (by decide)
                let pos3 := pos2 + 1 + 9 * addrBs.length + 1
                have hBLen4 : bits.length = pos3 + 768 + ansBits.length := by
                  rw [hBits4, hOptSome]; simp only [List.length_append, List.length_cons,
                    encode_signalMsgEncode_tag_len, hHdrLen, encode_bv8_list_len, hTrlLen, pos3, pos2, pos1, pos0]; omega
                obtain ⟨kB, cF, hkB, sb, hpcF, htF, hIF, hCF⟩ :=
                  execSubThr cDone4 hOp4Done hIS3 hPosS3 (by omega) (by unfold Fits; omega) (by omega)
                    (by rw [hCapBase]; dsimp only [sessAllPrimCap, sessOpAnsCap]; omega)
                exact ⟨1 + k1 + k2 + k3 + k4 + 1 + kS1 + kS2 + 1 + 6 + 1 + 2 + kS3 + kB, cF, by omega,
                  DetSteps.congr_k (sToOpt8.trans (sOpt8.trans (sOpt9.trans (hsS3.trans sb)))) (by omega),
                  hpcF, by dsimp [cSc3] at htS3; omega, hIF, fun rg => (hCF rg).trans ((hCS3 rg).trans (hCastOpt8 rg))⟩
          · rw [ite_false_of (fun h => hE4 ((hMatchIff _).1 h))] at hpc4
            have hNotG : isGuardedSessOp o_op = false := by
              rcases o_op with sOp | gOp | spOp | _ | _ | cOp | _
              · cases sOp <;> simp [isGuardedSessOp] at hE1 hE4 ⊢
              · cases gOp <;> simp [isGuardedSessOp] at hE2 ⊢
              · cases spOp <;> simp [isGuardedSessOp] at hE3 ⊢
              all_goals rfl
            have hCap : ShortAnsAt spec bCap q ans :=
              hCapIffS.2 (sessPrimAllCap_of_not_guarded (fun p => by rw [hPtEq p]; exact hkPt) ⟨o_op, x_dom⟩ sAns hNotG hSHead)
            have sp5 := detStep_jump w maxTime (c := c4)
              (by rw [show c4.pc = c.pc + 519 by omega]; exact hPass 0 (by simp)) (by omega)
            exact ⟨1 + k1 + k2 + k3 + k4 + 1, { c4 with pc := afterDPC, time := c4.time + 1 },
              by omega, DetSteps.congr_k (sPre4.trans sp5) (by omega), by simp [hCap],
              by dsimp only; omega, { hI4 with hZero := hI4.hZero },
              fun rg => (hC4 rg).trans ((hC3 rg).trans ((hC2 rg).trans ((hC1 rg).trans (hCast0 rg))))⟩

end GuardExec

/-! ## §3. `GuardClass0Spec` Instances, Syntactic `IsQueryBoundP`, & Master Upgrade Theorem -/

section GuardUpgrade

/--Scanned-query predicate on `sessPrimSpec ℓ Pt`. -/
@[expose] def isScannedL2Coin (ℓ : ℕ) {Pt : Type} (pq : (sessPrimSpec ℓ Pt).Domain) : Bool :=
  isScannedSessOp pq.1

/--Scanned-query predicate on `sessPrimSpec ℓ Pt + W_leaf`. -/
@[expose] def isScannedL2Adv (ℓ : ℕ) {Pt ιW : Type} {W_leaf : OracleSpec ιW} :
    (sessPrimSpec ℓ Pt + W_leaf).Domain → Bool
  | .inl pq => isScannedSessOp pq.1
  | .inr _ => false

/--Scanned-query predicate on `MPrimGA ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
@[expose] def isScannedL3Coin (ℓ : ℕ) {Pt : Type} : (MPrimGA ℓ Pt).Domain → Bool
  | .inl _ => false
  | .inr pq => isScannedSessOp pq.1

/--Scanned-query predicate on `MPrimGA ℓ Pt + W_leaf`. -/
@[expose] def isScannedL3Adv (ℓ : ℕ) {Pt ιW : Type} {W_leaf : OracleSpec ιW} :
    (MPrimGA ℓ Pt + W_leaf).Domain → Bool
  | .inl (.inr pq) => isScannedSessOp pq.1
  | _ => false

private theorem encode_sessPrimPair_len_pos {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) (ans : (sessPrimSpec ℓ Pt).Range pq) :
    2 ≤ (BitCodec.encode (⟨pq, ans⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length := by
  rcases pq with ⟨o, x⟩
  change 2 ≤ ((BitCodec.encode o ++ BitCodec.encode x) ++
    (instBitCodecSessCod ℓ Pt o).encode ans).length
  rw [List.length_append, List.length_append]
  have := encode_sessOp_len_pos o
  omega

theorem guardClass0Spec_l2Coin (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    GuardClass0Spec (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) (sessPrimAnsBudget ℓ)
      .l2Coin ℓ Pt (clsPredOne 0) (isScannedL2Coin ℓ) where
  bCap_le_bHeadline pq := sessPrimAllCapBudget_le_sessPrimAnsBudget ℓ pq
  bHeadline_eq_of_not_cls0 _ h := by simp [clsPredOne] at h
  nonempty_bits pq ans _ := le_trans (by decide : 1 ≤ 2) (encode_sessPrimPair_len_pos pq ans)
  headline_pair_len_le pq ans _ hHead := by
    unfold ShortAnsAt at hHead
    have hB := sessPrimAnsBudget_le ℓ pq
    omega
  decompose pq ans _ :=
    Or.inr ⟨pq, ans, rfl, by simp [GuardKind.tagPrefix]; rfl,
      by simp [GuardKind.tagPrefix], Iff.rfl, Iff.rfl⟩

theorem guardClass0Spec_l2Adv (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    GuardClass0Spec (sessPrimSpec ℓ Pt + W_leaf)
      (ansBudgetSum (sessPrimAllCapBudget ℓ) bChal)
      (ansBudgetSum (sessPrimAnsBudget ℓ) bChal)
      .l2Adv ℓ Pt (clsPredTwoSum 0) (isScannedL2Adv ℓ) where
  bCap_le_bHeadline := fun
    | .inl pq => sessPrimAllCapBudget_le_sessPrimAnsBudget ℓ pq
    | .inr _ => le_rfl
  bHeadline_eq_of_not_cls0 q h := by
    rcases q with pq | wq
    · simp [clsPredTwoSum] at h
    · rfl
  nonempty_bits q ans hCls := by
    rcases q with pq | _
    · change 1 ≤ (false :: BitCodec.encode (⟨pq, ans⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length
      simp
    · simp [clsPredTwoSum] at hCls
  headline_pair_len_le q ans hCls hHead := by
    rcases q with pq | _
    · have hHead' := (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W_leaf
        (sessPrimAnsBudget ℓ) bChal pq ans).1 hHead
      unfold ShortAnsAt at hHead'
      have hB := sessPrimAnsBudget_le ℓ pq
      have hQL := encode_sum_inl_len (β := W_leaf.Domain) pq
      change (false :: BitCodec.encode (⟨pq, ans⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length ≤ _
      rw [List.length_cons, hQL]
      omega
    · simp [clsPredTwoSum] at hCls
  decompose q ans hCls := by
    rcases q with pq | _
    · refine Or.inr ⟨pq, ans, rfl, ?_, ?_, ?_, ?_⟩
      · change false :: (BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans) =
          [false] ++ BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans
        simp
      · simpa [GuardKind.tagPrefix] using encode_sum_inl_len (β := W_leaf.Domain) pq
      · exact shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W_leaf (sessPrimAnsBudget ℓ) bChal pq ans
      · exact shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W_leaf (sessPrimAllCapBudget ℓ) bChal pq ans
    · simp [clsPredTwoSum] at hCls

theorem guardClass0Spec_l3Coin (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      .l3Coin ℓ Pt (clsPredOne 0) (isScannedL3Coin ℓ) where
  bCap_le_bHeadline q := mprimAllCapBudget_le_mprimAnsBudget ℓ q
  bHeadline_eq_of_not_cls0 _ h := by simp [clsPredOne] at h
  nonempty_bits q ans _ := by
    rcases q with pq₀ | pq
    · change 1 ≤ (false :: BitCodec.encode (⟨pq₀, ans⟩ : Σ q', primSpec.Range q')).length
      simp
    · change 1 ≤ (true :: BitCodec.encode (⟨pq, ans⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length
      simp
  headline_pair_len_le q ans _ hHead := by
    unfold ShortAnsAt at hHead
    have hB := mprimAnsBudget_le ℓ q
    omega
  decompose q ans _ := by
    rcases q with pq₀ | pq
    · refine Or.inl ⟨rfl, fun o_tgt ⟨_, hTake⟩ => ?_, fun hH => ?_⟩
      · change (false :: BitCodec.encode (⟨pq₀, ans⟩ : Σ q', primSpec.Range q')).take
            (1 + (BitCodec.encode o_tgt).length) = true :: BitCodec.encode o_tgt at hTake
        rw [Nat.add_comm 1, List.take_succ_cons] at hTake
        cases hTake
      · exact hH
    · refine Or.inr ⟨pq, ans, rfl, ?_, ?_, ?_, ?_⟩
      · change true :: (BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans) =
          [true] ++ BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans
        simp
      · simpa [GuardKind.tagPrefix] using encode_sum_inr_len (α := primSpec.Domain) pq
      · exact shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) primAnsBudget
          (sessPrimAnsBudget ℓ) pq ans
      · exact shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) primAnsBudget
          (sessPrimAllCapBudget ℓ) pq ans

theorem guardClass0Spec_l3Adv (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    GuardClass0Spec (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (ansBudgetSum (mprimAnsBudget ℓ) bChal)
      .l3Adv ℓ Pt (clsPredTwoSum 0) (isScannedL3Adv ℓ) where
  bCap_le_bHeadline := fun
    | .inl mpq => mprimAllCapBudget_le_mprimAnsBudget ℓ mpq
    | .inr _ => le_rfl
  bHeadline_eq_of_not_cls0 q h := by
    rcases q with mpq | wq
    · simp [clsPredTwoSum] at h
    · rfl
  nonempty_bits q ans hCls := by
    rcases q with mpq | _
    · change 1 ≤ (false :: BitCodec.encode (⟨mpq, ans⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length
      simp
    · simp [clsPredTwoSum] at hCls
  headline_pair_len_le q ans hCls hHead := by
    rcases q with mpq | _
    · have hHead' := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf
        (mprimAnsBudget ℓ) bChal mpq ans).1 hHead
      unfold ShortAnsAt at hHead'
      have hB := mprimAnsBudget_le ℓ mpq
      have hQL := encode_sum_inl_len (β := W_leaf.Domain) mpq
      change (false :: BitCodec.encode (⟨mpq, ans⟩ : Σ q', (MPrimGA ℓ Pt).Range q')).length ≤ _
      rw [List.length_cons, hQL]
      omega
    · simp [clsPredTwoSum] at hCls
  decompose q ans hCls := by
    rcases q with (pq₀ | pq) | _
    · refine Or.inl ⟨rfl, fun o_tgt ⟨_, hTake⟩ => ?_, fun hH => ?_⟩
      · change (false :: false :: BitCodec.encode (⟨pq₀, ans⟩ : Σ q', primSpec.Range q')).take
            (2 + (BitCodec.encode o_tgt).length) = false :: true :: BitCodec.encode o_tgt at hTake
        rw [show 2 + (BitCodec.encode o_tgt).length =
          ((BitCodec.encode o_tgt).length + 1) + 1 by omega,
          List.take_succ_cons, List.take_succ_cons] at hTake
        cases hTake
      · have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf
          (mprimAnsBudget ℓ) bChal (.inl pq₀) ans).1 hH
        exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf
          (mprimAllCapBudget ℓ) bChal (.inl pq₀) ans).2 h1
    · refine Or.inr ⟨pq, ans, rfl, ?_, ?_, ?_, ?_⟩
      · change false :: true :: (BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans) =
          [false, true] ++ BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode ans
        simp
      · have h1 := encode_sum_inl_len (β := W_leaf.Domain) (Sum.inr pq : (MPrimGA ℓ Pt).Domain)
        have h2 := encode_sum_inr_len (α := primSpec.Domain) pq
        dsimp [GuardKind.tagPrefix]; omega
      · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal
          (.inr pq) ans).trans
          (shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) primAnsBudget
            (sessPrimAnsBudget ℓ) pq ans)
      · exact (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal
          (.inr pq) ans).trans
          (shortAnsAt_sum_inr_iff primSpec (sessPrimSpec ℓ Pt) primAnsBudget
            (sessPrimAllCapBudget ℓ) pq ans)
    · simp [clsPredTwoSum] at hCls

/-! ### §3.2 Syntactic `CfgQueryBudget` & `IsQueryBoundP` on `guardSingleHubProg` -/

private theorem ramStepWithin_congr_pc {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p₁ p₂ : RAMProgram r} {c : RAMCfg r}
    (h : p₁[c.pc]? = p₂[c.pc]?) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p₁ c =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p₂ c := by
  unfold ramStepWithin ramStep
  rw [h]

private theorem next_of_jump_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime tgt : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hp : p[c.pc]? = some (.jump tgt))
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = tgt ∧ c'.data = c.data := by
  unfold ramStepWithin ramStep at hst
  simp only [hp, ramInstrPreCost] at hst
  split_ifs at hst with h1
  · simp only [pure_bind, h1, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst
    subst hst; exact ⟨rfl, rfl⟩
  · simp at hst

theorem guardSingleHub_cfgQueryBudget {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred : Fin 4 → spec.Domain → Bool} (cls : Fin 4)
    (hMode : mode = .one ∨ mode = .twoSum)
    (hModeSpec : ModeSpec mode spec w clsPred)
    (hClsLt : cls.val < modeNumClasses mode)
    (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postBody
    let p' := guardSingleHubProg kind mode w ℓ kPt abortPC p₀
    let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
    let dBlocks := [(8, regALen (r_R := rChain) (r_A := r_A + 16), regOutLen, abortPC)]
    CfgQueryBudget spec w p' T (clsPred cls)
      (CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)))
      (CapCfgB mode 6 dBlocks cls (caps cls)) ∧
    ∀ c₀ : RAMCfg (linkRegs rChain (r_A + 16)), c₀.pc = 0 →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c₀ ∧
      CapCfgB mode 6 dBlocks cls (caps cls) c₀ ≤ caps cls := by
  intro p₀ p' caps dBlocks
  have h6Pre : 6 + (preBody.map (mapInstr castReg16)).length = 8 := by simp [hPreLen]
  have h6Pre0 : 6 + preBody.length = 8 := by omega
  have hPLenGe : 8 + queryDispatchLen mode ≤ p₀.length := by
    simp [p₀, constBootHeader_length, hPreLen, queryDispatchCode_length]; omega
  have hClsJumpLt : class0JumpPC mode < p₀.length := by
    rcases hMode with rfl | rfl <;>
      (dsimp [class0JumpPC, queryDispatchLen] at hPLenGe ⊢; omega)
  have hClsJumpGe6 : 6 ≤ class0JumpPC mode := by
    rcases hMode with rfl | rfl <;> decide
  let tgtOK := ValidCapTarget 6 (queryDispatchLen mode)
    [6 + (preBody.map (mapInstr castReg16)).length]
  have hTgtGe : ∀ t, 8 + queryDispatchLen mode ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [List.mem_singleton, h6Pre] at hs; omega⟩
  have hGuardAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK (guardTailCode kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC) :=
    guardTailCode_progAllowed kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC
      (hTgtGe _ (by unfold modeAfterDPC; omega))
      (hTgtGe _ hAbortGe)
      (fun t h1 _ => hTgtGe t (by omega))
  let postUn := postBody.map (mapInstr castReg16) ++
    guardTailCode kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC
  let p_un : RAMProgram (linkRegs rChain (r_A + 16)) :=
    constBootHeader w cap0 cap1 0 0 ++ preBody.map (mapInstr castReg16) ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postUn
  have hpUnEq : p₀.map (mapInstr castReg16) ++
      guardTailCode kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC = p_un := by
    have hBootMap : (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0).map
        (mapInstr castReg16) = constBootHeader w cap0 cap1 0 0 := rfl
    have hDispMap : (queryDispatchCode (r_R := rChain) (r_A := r_A) w (2 ^ w - 1) mode
        regALen regOutLen abortPC 8).map (mapInstr castReg16) =
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 := by
      rcases hMode with rfl | rfl <;> rfl
    dsimp only [p₀, p_un, postUn]
    simp only [List.map_append, hBootMap, hDispMap, List.append_assoc]
  have hBootUn : ProgAt p_un 0 (constBootHeader w (caps 0) (caps 1) (caps 2) (caps 3)) := by
    have hAll : ProgAt p_un 0 p_un := fun i hi => by
      rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h012, _⟩ := ProgAt.split_append hAll
    obtain ⟨h01, _⟩ := ProgAt.split_append h012
    simpa [caps] using (ProgAt.split_append h01).1
  have hWFUn : WellFormedDispatchProg w (2 ^ w - 1) mode p_un 6 dBlocks := by
    have h := wellFormedDispatchProg_singleHub (r_R := rChain) (r_A := r_A + 16)
      w cap0 cap1 abortPC mode (preBody.map (mapInstr castReg16)) postUn
      (by rw [h6Pre]; exact hAbortGe)
      (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPreAllow)
      (progAllowed_append
        (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPostAllow)
        hGuardAllow)
    simpa [p_un, dBlocks, h6Pre, h6Pre0] using h
  have hCapUn : WellFormedCapProg spec w (2 ^ w - 1) T mode p_un 6 dBlocks clsPred cls (caps cls)
      (ConstBootInv cls (caps cls)) :=
    { wf_dispatch := hWFUn
      boot_ok := bootPrefixOK_const spec w T p_un caps cls hBootUn
      mode_ok := hModeSpec
      cls_lt := hClsLt }
  obtain ⟨hBUn, hInitUn⟩ := wellFormedCapProg_cfgQueryBudget hCapUn
  have hPPrimeAtJump : p'[class0JumpPC mode]? = some (.jump p₀.length) := by
    dsimp only [p', guardSingleHubProg]
    rw [List.getElem?_append_left (by simp [hClsJumpLt]),
      List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPPrimeAtOther : ∀ pc, pc ≠ class0JumpPC mode → p'[pc]? = p_un[pc]? := by
    intro pc hne
    rw [← hpUnEq]
    dsimp only [p', guardSingleHubProg]
    by_cases hlt : pc < p₀.length
    · rw [List.getElem?_append_left (by simp [hlt]),
        List.getElem?_append_left (by simp [hlt]),
        List.getElem?_set_ne (Ne.symm hne)]
    · rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp
  refine ⟨{
    inv_next := fun {c c'} hInv hst => by
      by_cases hpc : c.pc = class0JumpPC mode
      · obtain ⟨hpc', hd'⟩ := next_of_jump_step (hpc ▸ hPPrimeAtJump) hst
        have hnb0 : ¬ (c.pc < 6) := by omega
        have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
          have h := hInv; simp only [CapCfgInv, hnb0, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
        have hnb' : ¬ (c'.pc < 6) := by omega
        have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by
          simp [findDBlock, dBlocks]; omega
        simp [CapCfgInv, hnb', hd', hPost.1, hPost.2, hf']
      · rw [ramStepWithin_congr_pc (hPPrimeAtOther c.pc hpc)] at hst
        exact hBUn.inv_next hInv hst
    budget_mono := fun {c c'} hInv hst => by
      by_cases hpc : c.pc = class0JumpPC mode
      · obtain ⟨hpc', hd'⟩ := next_of_jump_step (hpc ▸ hPPrimeAtJump) hst
        have hnb0 : ¬ (c.pc < 6) := by omega
        have hnb' : ¬ (c'.pc < 6) := by omega
        have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by
          simp [findDBlock, dBlocks]; omega
        simp only [CapCfgB, hnb0, hnb', ↓reduceIte, hd', hf']
        omega
      · rw [ramStepWithin_congr_pc (hPPrimeAtOther c.pc hpc)] at hst
        exact hBUn.budget_mono hInv hst
    query_dec := fun {c ptr len outR outLen q rem} hInv hp ht hf hdec hP => by
      have hpc : c.pc ≠ class0JumpPC mode := by
        intro heq; rw [heq, hPPrimeAtJump] at hp; cases hp
      have hpUn : p_un[c.pc]? = some (.query ptr len outR outLen) := by
        rwa [← hPPrimeAtOther c.pc hpc]
      obtain ⟨h1, h2⟩ := hBUn.query_dec hInv hpUn ht hf hdec hP
      refine ⟨h1, fun {c'} hst => ?_⟩
      rw [ramStepWithin_congr_pc (hPPrimeAtOther c.pc hpc)] at hst
      exact h2 hst
  }, hInitUn⟩

private theorem guardSingleHub_isQueryBoundP_aux {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred : Fin 4 → spec.Domain → Bool} (cls : Fin 4)
    (P : (unifSpec + spec).Domain → Prop) [DecidablePred P]
    (hMode : mode = .one ∨ mode = .twoSum) (hModeSpec : ModeSpec mode spec w clsPred)
    (hClsLt : cls.val < modeNumClasses mode) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody)
    (hPred : ∀ q, P q → liftPred (clsPred cls) q = true)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postBody
    let p' := guardSingleHubProg kind mode w ℓ kPt abortPC p₀
    let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p' dOut T x) P (caps cls) := by
  intro p₀ p' caps
  obtain ⟨hB, hInit⟩ := guardSingleHub_cfgQueryBudget spec (cap0 := cap0) (cap1 := cap1)
    (abortPC := abortPC) (T := T) (ℓ := ℓ) (kPt := kPt) kind mode cls
    hMode hModeSpec hClsLt hPreLen hAbortGe hPreAllow hPostAllow
  have hQB := isQueryBoundP_evalOracleRAM_of_cfgBudget (dOut := dOut) (x := x) hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl)
  exact isQueryBoundP_mono_pred hQB hPred le_rfl

theorem guardSingleHub_isQueryBoundP_one {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .one ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 0 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++ postBody
    let p' := guardSingleHubProg kind .one w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p' dOut T x)
      (fun q => q.isRight = true) cap0 :=
  guardSingleHub_isQueryBoundP_aux spec (cap0 := cap0) (cap1 := 0) (abortPC := abortPC) (T := T)
    (ℓ := ℓ) (kPt := kPt) kind .one 0 _ (Or.inl rfl) (modeSpec_one spec hw) (by decide)
    hPreLen hAbortGe hPreAllow hPostAllow
    (by
      rintro (_ | _) h
      · exact nomatch h
      · simp [liftPred, clsPredOne]) dOut x

theorem guardSingleHub_isQueryBoundP_twoSum_inl {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    let p' := guardSingleHubProg kind .twoSum w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p' dOut T x)
      (fun q => q matches .inr (.inl _)) cap0 :=
  guardSingleHub_isQueryBoundP_aux (S₀ + S₁) (cap0 := cap0) (cap1 := cap1) (abortPC := abortPC) (T := T)
    (ℓ := ℓ) (kPt := kPt) kind .twoSum 0 _ (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw) (by decide)
    hPreLen hAbortGe hPreAllow hPostAllow
    (by
      rintro (_ | (_ | _)) h
      · exact nomatch h
      · rfl
      · exact nomatch h) dOut x

theorem guardSingleHub_isQueryBoundP_twoSum_inr {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    let p' := guardSingleHubProg kind .twoSum w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p' dOut T x)
      (fun q => q matches .inr (.inr _)) cap1 :=
  guardSingleHub_isQueryBoundP_aux (S₀ + S₁) (cap0 := cap0) (cap1 := cap1) (abortPC := abortPC) (T := T)
    (ℓ := ℓ) (kPt := kPt) kind .twoSum 1 _ (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw) (by decide)
    hPreLen hAbortGe hPreAllow hPostAllow
    (by
      rintro (_ | (_ | _)) h
      · exact nomatch h
      · exact nomatch h
      · rfl) dOut x

/-! ### §3.3 `CompGuardBudget`, Abort-Headline Fit, & Master Lockstep Upgrade -/

/-- Tree-level Class-0 query-length + cumulative `guardStepCost` budget on `OracleComp (unifSpec + S)`. -/
@[expose] def CompGuardBudget {ι : Type} {S : OracleSpec ι} [BitCodec ι]
    (cls0Pred isScanned : ι → Bool) (qLenMax w : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + S) α) : ℕ → Prop :=
  OracleComp.construct (C := fun _ => ℕ → Prop)
    (fun _ _ => True)
    (fun t _ r B => match t with
      | .inl _ => ∀ u, r u B
      | .inr q =>
          if cls0Pred q = true then
            (BitCodec.encode q).length ≤ qLenMax ∧
            guardStepCost isScanned w q ≤ B ∧
            ∀ a, r a (B - guardStepCost isScanned w q)
          else
            ∀ a, r a B)
    oa

theorem compGuardBudget_mono {ι : Type} {S : OracleSpec ι} [BitCodec ι]
    {cls0Pred isScanned : ι → Bool} {qLenMax w B₁ B₂ : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + S) α}
    (hle : B₁ ≤ B₂) (h : CompGuardBudget cls0Pred isScanned qLenMax w oa B₁) :
    CompGuardBudget cls0Pred isScanned qLenMax w oa B₂ := by
  induction oa using OracleComp.inductionOn generalizing B₁ B₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
      simp only [CompGuardBudget, OracleComp.construct_query_bind] at h ⊢
      rcases t with u | q
      · exact fun v => ih v hle (h v)
      · by_cases hc : cls0Pred q = true
        · simp only [hc, ↓reduceIte] at h ⊢
          exact ⟨h.1, by omega, fun a => ih a (by omega) (h.2.2 a)⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact fun a => ih a hle (h a)

theorem compGuardBudget_map_iff {ι : Type} {S : OracleSpec ι} [BitCodec ι]
    (cls0Pred isScanned : ι → Bool) (qLenMax w : ℕ) {α β : Type}
    (f : α → β) (oa : OracleComp (unifSpec + S) α) (B : ℕ) :
    CompGuardBudget cls0Pred isScanned qLenMax w (f <$> oa) B ↔
      CompGuardBudget cls0Pred isScanned qLenMax w oa B := by
  induction oa using OracleComp.inductionOn generalizing B with
  | pure _ => simp [CompGuardBudget]
  | query_bind t mx ih =>
      rw [map_bind]
      simp only [CompGuardBudget, OracleComp.construct_query_bind]
      rcases t with u | q
      · exact forall_congr' fun v => ih v B
      · by_cases hc : cls0Pred q = true
        · simp only [hc, ↓reduceIte]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            forall_congr' fun a => ih a _
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact forall_congr' fun a => ih a B

/-- One-time step allowance covering an over-cap `bHeadline` answer write + `.jump` + `guardTailCode` +
`abortHaltCode`. -/
@[expose] def abortOnceCost (w ℓ qLenMax : ℕ) : ℕ :=
  wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) + 5 * wordsFor w qLenMax + 1605

theorem wordsFor_le_div64_add_two {w : ℕ} (hw : 64 ≤ w) (x : ℕ) :
    wordsFor w x ≤ x / 64 + 2 := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  have h64 : x ≤ 64 * (x / 64) + 63 := by
    have := Nat.div_add_mod x 64
    have := Nat.mod_lt x (by decide : 0 < 64)
    omega
  have hwMul : 64 * (x / 64) ≤ w * (x / 64) := Nat.mul_le_mul_right _ hw
  calc x + w - 1 ≤ 64 * (x / 64) + 63 + w - 1 := by omega
    _ < w * (x / 64) + 2 * w + w := by omega
    _ = (x / 64 + 2 + 1) * w := by ring

theorem DetSteps.ramExec_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime k : ℕ} {p : RAMProgram r} {c₁ c₂ : RAMCfg r}
    (h : DetSteps w maxTime p k c₁ c₂) :
    ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
  induction h with
  | refl => rfl
  | @step _ c c_mid _ _ _ _ _ hst _ ih =>
      have hlt : c.time < maxTime := by
        by_contra hge
        have hstep := hst (spec := spec)
        unfold ramStepWithin at hstep
        cases hp : p[c.pc]? with
        | none => rw [hp] at hstep; cases hstep
        | some instr =>
            rw [hp] at hstep; dsimp only at hstep
            have hpcPos : 1 ≤ ramInstrPreCost w RAMMacros.none instr c.data.regs := by
              (cases instr <;> simp [ramInstrPreCost]); omega
            rw [ite_false_of (by omega)] at hstep; cases hstep
      rw [ramExec_step w p maxTime c hlt, hst, pure_bind]; exact ih

private theorem abortHaltCode_exec_lt_pow {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime abortPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p abortPC (abortHaltCode w slotWords))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = abortPC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hTch : ∀ a ∈ c.touched, a < 2 ^ w) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 2 ^ w) ∧
      BitCodec.decode (α := Bool) ([false] : List Bool) = some (false, []) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hBoolEnd : topBoolSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold topBoolSlot slotBase; omega
  have hFitBool : Fits w (topBoolSlot w slotWords) := by unfold Fits; omega
  have hFitEnd1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits; omega
  have hWf1 : wordsFor w 1 = 1 := by unfold wordsFor; simp [show w ≠ 0 by omega, Nat.div_self hw0]
  have hSafe2 : runSegSafeDet w abortPC (abortHaltCode (r_A := r_A) w slotWords) 2 abortPC c.data := by
    simp only [runSegSafeDet, abortHaltCode, traceStepPC, traceStepSafeDet, stepData, RAMData.set,
      Function.update_self, Nat.add_sub_cancel_left, Nat.sub_self, le_refl, Nat.le_add_right,
      List.getElem?_cons_zero, List.getElem?_cons_succ, true_and, and_true]; exact ⟨hFitBool, hFitBool⟩
  have hs12 := detSteps_runSeg_at maxTime hProg 2 c hpc hSafe2 (by omega)
  set res2 := runSeg abortPC (abortHaltCode (r_A := r_A) w slotWords) 2 abortPC c.data c.touched
  let c₂ : RAMCfg (linkRegs rChain r_A) := { c with pc := res2.1, data := res2.2.1, time := c.time + 2, touched := res2.2.2 }
  have hC2Ev : c₂.pc = abortPC + 2 ∧ c₂.data.regs regAPtr = topBoolSlot w slotWords ∧
      c₂.data.regs regOne = 1 ∧ c₂.data.mem = Function.update c.data.mem (topBoolSlot w slotWords) 0 ∧
      c₂.touched = insert (topBoolSlot w slotWords) c.touched := by
    simp only [c₂, res2, runSeg, abortHaltCode, traceStepPC, stepData, stepTouched, RAMData.set,
      Function.update_self, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regAPtr),
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hZero, hOne, Nat.add_assoc,
      Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ, and_self]
  let c_end := RAMCfg.mk c₂.pc c₂.data (c₂.time + 1 + 1) c₂.queries
    (c₂.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1))
  have hs3 : ramExec (spec := spec) w p maxTime c₂ =
      pure (some (unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1, c_end)) := by
    rw [ramExec_step w p maxTime c₂ (by dsimp [c₂]; omega)]
    have hp3 : p[c₂.pc]? = some (.halt regAPtr regOne) := hC2Ev.1 ▸ hProg 2 (by simp)
    unfold ramStepWithin ramStep
    simp only [hp3, ramInstrPreCost, hC2Ev.2.1, hC2Ev.2.2.1, hWf1, show c₂.time + (1 + 1) ≤ maxTime by dsimp [c₂]; omega,
      hFitEnd1, ↓reduceIte, pure_bind]; rfl
  have hOutEq : unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1 = [false] := by
    have hWriteEq : c₂.data.mem = writeWords c.data.mem (topBoolSlot w slotWords) (packBits w [false]) := by
      rw [hC2Ev.2.2.2.1, packBits_singleton_bool hw0 false]; funext x
      by_cases hx : x = topBoolSlot w slotWords
      · subst hx; simp [writeWords]
      · rw [Function.update_of_ne hx, writeWords_out _ _ _ x (by simp; omega)]
    rw [hWriteEq]; exact unpackWords_writeWords_packBits hw0 _ _ [false]
  refine ⟨c_end, (DetSteps.ramExec_eq hs12).trans (by rw [hOutEq] at hs3; exact hs3),
    by dsimp [c_end, c₂]; omega, rfl, fun a ha => ?_, rfl⟩
  dsimp [c_end] at ha; rw [hC2Ev.2.2.2.2] at ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
  rcases ha with (rfl | ha0) | ⟨_, haHi⟩
  · exact hFitBool
  · exact hTch a ha0
  · unfold Fits at hFitEnd1; omega

private theorem update_castReg16_apply {r_R r_A : ℕ}
    (f : Fin (linkRegs r_R (r_A + 16)) → ℕ) (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ) :
    Function.update f (castReg16 dst) v (castReg16 rg) =
      if rg = dst then v else f (castReg16 rg) := by
  by_cases h : rg = dst
  · subst h; simp
  · simp [Function.update_of_ne (fun heq => h (castReg16_injective heq)), h]

private theorem set_castReg16_regs {r_R r_A : ℕ}
    (dt : RAMData (linkRegs r_R (r_A + 16))) (dt₀ : RAMData (linkRegs r_R r_A))
    (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ)
    (hR : ∀ r, dt.regs (castReg16 r) = dt₀.regs r) :
    (dt.set (castReg16 dst) v).regs (castReg16 rg) = (dt₀.set dst v).regs rg := by
  dsimp only [RAMData.set]
  rw [update_castReg16_apply, Function.update_apply, hR]

private def decodeBoolOpt {α : Type} (o : Option (List Bool × α)) : Bool :=
  match o with
  | some (out, _) => decodeOrDefault false out
  | none => false

private theorem evalOracleRAM_eq_map_ramRunWithin {ι : Type} {spec : OracleSpec ι}
    {In : Type} [BitCodec In] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p false T x =
      decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
  unfold evalOracleRAM ramRunPhase
  rw [hLoad, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => simp [decodeBoolOpt]
  | some oc =>
      dsimp only [Function.comp, decodeBoolOpt, decodeOrDefault]
      cases BitCodec.decode (α := Bool) oc.1 <;> simp

private structure LockstepCfg {r_A : ℕ} (w cap0 abortPC B_used : ℕ) (mode : CapMode)
    (c : RAMCfg (linkRegs rChain r_A)) (d : RAMCfg (linkRegs rChain (r_A + 16))) : Prop where
  hpc_eq : d.pc = c.pc
  hpc_ne : c.pc ≠ class0JumpPC mode
  hCapInv : CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) c
  hMem : d.data.mem = c.data.mem
  hRegs : ∀ rg : Fin (linkRegs rChain r_A), d.data.regs (castReg16 rg) = c.data.regs rg
  hQueries : d.queries = c.queries
  hTime : d.time ≤ c.time + B_used
  hTouched : ∀ a ∈ d.touched, a < 2 ^ w

private theorem pc_lt_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S fuel : ℕ} {ansB : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansB memOK post (fuel + 1) c) :
    c.pc < p.length ∧ RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
  have hNF : RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := fun hf =>
    h.2.2.2.2.2 .fault hf
  refine ⟨?_, hNF⟩
  by_contra hge
  have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  apply hNF
  unfold ramStepWithin
  rw [hNone]
  simp [supportAnsAt]

private theorem preCost_le_of_noFault {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {ansB : spec.Domain → ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNF : RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime := by
  by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp]; simp [h1]

private theorem next_pc_data_of_nonquery {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNonQ : ∀ p' l' o' n', instr ≠ .query p' l' o' n')
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = c.pc + 1 ∨
    (∃ t, instr = .jump t ∧ c'.pc = t) ∨
    (∃ cnd t, instr = .branch cnd t ∧ (c'.pc = t ∨ c'.pc = c.pc + 1)) := by
  have postNext : ∀ (st : RAMStep r),
      RAMStep.next c' ∈ support (match st with
        | .next d => if d.time ≤ maxTime then
            (pure (.next d) : OracleComp (unifSpec + spec) (RAMStep r)) else pure .fault
        | .halt out d => if d.time ≤ maxTime then pure (.halt out d) else pure .fault
        | .fault => pure .fault) →
      st = .next c' := by
    rintro (d | ⟨out, d⟩ | _) h
    · dsimp only at h
      split_ifs at h <;> simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
      exact h.symm
    · dsimp only at h
      split_ifs at h <;> simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
    · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
  unfold ramStepWithin at hst
  rw [hp] at hst
  dsimp only at hst
  by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime
  · rw [ite_true_of hPre] at hst
    obtain ⟨st, hstStep, hstPost⟩ := (mem_support_bind_iff _ _ _).1 hst
    obtain rfl := postNext st hstPost
    unfold ramStep at hstStep
    rw [hp] at hstStep
    cases instr with
    | query p' l' o' n' => exact False.elim (hNonQ p' l' o' n' rfl)
    | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hstStep
    | halt _ _ =>
        dsimp only at hstStep
        split_ifs at hstStep <;>
          simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hstStep
    | const _ _ | bin _ _ _ _ =>
        dsimp only at hstStep
        split_ifs at hstStep <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | copy _ _ | load _ _ | store _ _ =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | jump t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
    | branch cnd t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep
        refine Or.inr (Or.inr ⟨cnd, t, rfl, ?_⟩)
        split_ifs <;> simp
    | rand _ _ =>
        dsimp only at hstStep
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hstStep
        split_ifs at hv <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hv
        subst hv; exact Or.inl rfl
  · rw [ite_false_of hPre] at hst
    simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

/-- **Master Post-Link Guard Upgrade Theorem (`guardSingleHubProg_upgrade`):**
upgrades any single-hub linked program `p₀` that halts at `bCap` within `15 * bankSz w` and agrees
at `bCap` with `f` into `p' := guardSingleHubProg kind mode w ℓ kPt abortPC p₀`, proving:
1. `TargetRAMWithin spec w n_in bHeadline T' Q₀ D' g'` at the **headline** answer budget `bHeadline`!
2. `eqOnAnsAt (spec := spec) bCap (g' x) (f x)` at the **tight** answer budget `bCap`! -/
theorem guardSingleHubProg_upgrade {ι : Type} (spec : OracleSpec.{0, 0} ι)
    {In : Type} [BitCodec In]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {bCap bHeadline : spec.Domain → ℕ}
    {r_A w slotWords cap0 cap1 abortPC n_in T₀ T' Q₀ D₀ D' ℓ kPt qLenMax B₀ : ℕ}
    {preBody postPrefix : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred : Fin 4 → spec.Domain → Bool} {isScanned : spec.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    (G_geom : BankGeom w slotWords)
    (hSpec : GuardClass0Spec spec bCap bHeadline kind ℓ Pt (clsPred 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap : ShortAnsNonemptyAt spec bCap)
    (hNE_head : ShortAnsNonemptyAt spec bHeadline)
    (hMode : mode = .one ∨ mode = .twoSum)
    (hModeSpec : ModeSpec mode spec w clsPred)
    (hPreLen : preBody.length = 2)
    (hAbortEq : 8 + queryDispatchLen mode + postPrefix.length = abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length])
      (postPrefix ++ abortHaltCode w slotWords))
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hPLenSmall : abortPC + 540 < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (f : In → OracleComp (unifSpec + spec) Bool)
    (hBits₀ : ramProgramBits
      (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)) +
      (BitCodec.encode false).length ≤ D₀)
    (hD' : D₀ + 1050000 ≤ D')
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax ≤ T')
    (hRun₀ : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)
      RAMPhaseHaltsStepAt spec w p₀ T₀ Q₀ (15 * bankSz w) bCap
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec) bCap
        (evalOracleRAM (spec := spec) w RAMMacros.none p₀ false T₀ x) (f x) ∧
      CompGuardBudget (clsPred 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := spec) bCap) (f x)) B₀) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords)
    let p' := guardSingleHubProg kind mode w ℓ kPt abortPC p₀
    let g' : In → OracleComp (unifSpec + spec) Bool :=
      fun x => evalOracleRAM (spec := spec) w RAMMacros.none p' false T' x
    TargetRAMWithin spec w n_in bHeadline T' Q₀ D' g' ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      eqOnAnsAt (spec := spec) bCap (g' x) (f x) := by
  intro p₀ p' g'
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hw192 : w ≤ 192 := G_geom.hw_hi
  have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq
  have hPowImm : 2 ^ w ≤ immCapC := by
    unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans hw192 (by decide))
  have hAbortGe : 8 + queryDispatchLen mode ≤ abortPC := by omega
  have h6Pre0 : 6 + preBody.length = 8 := by omega
  have hp₀Len : p₀.length = abortPC + 3 := by
    dsimp only [p₀]
    simp only [List.length_append, constBootHeader_length, hPreLen,
      queryDispatchCode_length, abortHaltCode_length]
    omega
  have hClsJumpLt : class0JumpPC mode < p₀.length := by
    rcases hMode with rfl | rfl <;>
      (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe hp₀Len ⊢; omega)
  have hClsJumpLtAb : class0JumpPC mode < abortPC := by
    rcases hMode with rfl | rfl <;>
      (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe ⊢; omega)
  -- Description-length bound on `p'`
  have hBits' : ramProgramBits p' + (BitCodec.encode false).length ≤ D' := by
    have hG := guardSingleHubProg_ramProgramBits_le (r_A := r_A) (w := w) (ℓ := ℓ) (kPt := kPt)
      (abortPC := abortPC) kind mode p₀ hw64 hw192 hrA
      (lt_of_lt_of_le hEllFit hPowImm) hkPt (by rw [hp₀Len]; omega) (by omega)
    dsimp only [p', p₀] at hG ⊢
    omega
  -- Program structure of `p₀` and `p'`
  let dBlocks₀ : List (ℕ × Fin (linkRegs rChain r_A) × Fin (linkRegs rChain r_A) × ℕ) :=
    [(8, regALen, regOutLen, abortPC)]
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hP0All : ProgAt p₀ 0 p₀ := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨hP0_012, hP0Post0⟩ := ProgAt.split_append hP0All
  obtain ⟨hP0_01, hP0Disp0⟩ := ProgAt.split_append hP0_012
  obtain ⟨hP0Boot, _⟩ := ProgAt.split_append hP0_01
  have hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8) := by
    simpa [constBootHeader_length, hPreLen] using hP0Disp0
  have hWF₀ : WellFormedDispatchProg w (2 ^ w - 1) mode p₀ 6 dBlocks₀ := by
    simpa [p₀, dBlocks₀, h6Pre0] using
      wellFormedDispatchProg_singleHub (r_R := rChain) (r_A := r_A) w cap0 cap1 abortPC mode
        preBody (postPrefix ++ abortHaltCode w slotWords) (by rw [h6Pre0]; exact hAbortGe)
        hPreAllow hPostAllow
  have hClsLt0 : (0 : Fin 4).val < modeNumClasses mode := by
    rcases hMode with rfl | rfl <;> decide
  have hCap₀ : WellFormedCapProg spec w (2 ^ w - 1) T₀ mode p₀ 6 dBlocks₀ clsPred 0 (caps 0)
      (ConstBootInv 0 (caps 0)) :=
    { wf_dispatch := hWF₀
      boot_ok := bootPrefixOK_const spec w T₀ p₀ caps 0 (by simpa [caps] using hP0Boot)
      mode_ok := hModeSpec
      cls_lt := hClsLt0 }
  obtain ⟨hB₀, hInitCap₀⟩ := wellFormedCapProg_cfgQueryBudget hCap₀
  have hPPrimeAtJump : p'[class0JumpPC mode]? = some (.jump p₀.length) := by
    dsimp only [p', guardSingleHubProg]
    rw [List.getElem?_append_left (by simp [hClsJumpLt]),
      List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ class0JumpPC mode →
      p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]? := by
    intro pc hlt hne
    dsimp only [p', guardSingleHubProg]
    rw [List.getElem?_append_left (by simp [hlt]),
      List.getElem?_set_ne (Ne.symm hne), List.getElem?_map]
  have hPPrimeGuard : ProgAt p' p₀.length
      (guardTailCode (r_A := r_A) kind w ℓ kPt p₀.length (modeAfterDPC mode) abortPC) := by
    intro i hi
    dsimp only [p', guardSingleHubProg]
    have hSub : p₀.length + i -
        ((p₀.map (mapInstr castReg16)).set (class0JumpPC mode) (.jump p₀.length)).length = i := by
      simp
    rw [List.getElem?_append_right (by simp), hSub, List.getElem?_eq_getElem hi]
  have hP0Abort : ProgAt p₀ abortPC (abortHaltCode w slotWords) := by
    have hP0Post : ProgAt p₀ (8 + queryDispatchLen mode)
        (postPrefix ++ abortHaltCode w slotWords) := by
      have hOff : 0 + (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
          queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8).length =
          8 + queryDispatchLen mode := by
        simp [constBootHeader_length, hPreLen, queryDispatchCode_length]; omega
      exact hOff ▸ hP0Post0
    obtain ⟨_, hAb0⟩ := ProgAt.split_append hP0Post
    exact hAbortEq ▸ hAb0
  have hPPrimeAbort : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords) := by
    intro i hi
    have hi3 : i < 3 := by simpa using hi
    have hpcLt : abortPC + i < p₀.length := by omega
    have hpcNe : abortPC + i ≠ class0JumpPC mode := by omega
    rw [hPPrimeMap (abortPC + i) hpcLt hpcNe, hP0Abort i (by simp [hi3])]
    rcases i with _ | _ | _ | _ <;> (try omega) <;> rfl
  -- PC non-collision on non-`.query` transitions of `p₀`
  have hNonQueryNeJump : ∀ {c c' : RAMCfg (linkRegs rChain r_A)} {instr : RAMInstr (linkRegs rChain r_A)},
      c.pc < p₀.length → c.pc ≠ class0JumpPC mode →
      p₀[c.pc]? = some instr →
      (∀ p l o n, instr ≠ .query p l o n) →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) →
      c'.pc ≠ class0JumpPC mode := by
    intro c c' instr hpcLt hpcNe hp hNonQ hst
    have hStepCases := next_pc_data_of_nonquery hp hNonQ hst
    by_cases hlt6 : c.pc < 6
    · obtain ⟨k, hk_eq, hk6⟩ : ∃ k, c.pc = k ∧ k < 6 := ⟨c.pc, rfl, hlt6⟩
      have hAt := hP0Boot k (by rw [constBootHeader_length]; exact hk6)
      rw [show p₀[0 + k]? = some instr by rw [Nat.zero_add, ← hk_eq]; exact hp] at hAt
      rcases k with _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;> (
        simp only [constBootHeader, List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
        subst hAt; rcases hStepCases with h1 | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩ <;> (try cases h2)
        rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC]; omega))
    · by_cases hInD : 8 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode
      · rcases hMode with rfl | rfl
        · dsimp only [queryDispatchLen, class0JumpPC] at hInD hpcNe hAbortGe ⊢
          obtain ⟨k, hk_eq, hk⟩ : ∃ k, c.pc = 8 + k ∧ k < 6 := ⟨c.pc - 8, by omega, by omega⟩
          have hAt := hP0Disp k (by rw [queryDispatchCode_length]; exact hk)
          rw [show p₀[8 + k]? = some instr from hk_eq ▸ hp] at hAt
          rcases k with _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;> (
            simp only [queryDispatchCode, capLeafCode, List.cons_append, List.nil_append,
              List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
            first
            | exact False.elim (hNonQ _ _ _ _ hAt)
            | (subst hAt; rcases hStepCases with h1 | ⟨_, h2, h3⟩ | ⟨_, _, h2, h3⟩ <;> (try cases h2) <;>
                (try rcases h3 with h3 | h3) <;> omega))
        · dsimp only [queryDispatchLen, class0JumpPC] at hInD hpcNe hAbortGe ⊢
          obtain ⟨k, hk_eq, hk⟩ : ∃ k, c.pc = 8 + k ∧ k < 13 := ⟨c.pc - 8, by omega, by omega⟩
          have hAt := hP0Disp k (by rw [queryDispatchCode_length]; exact hk)
          rw [show p₀[8 + k]? = some instr from hk_eq ▸ hp] at hAt
          rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;> (
            simp only [queryDispatchCode, capLeafCode, List.cons_append, List.nil_append,
              List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
            first
            | exact False.elim (hNonQ _ _ _ _ hAt)
            | (subst hAt; rcases hStepCases with h1 | ⟨_, h2, h3⟩ | ⟨_, _, h2, h3⟩ <;> (try cases h2) <;>
                (try rcases h3 with h3 | h3) <;> omega))
      · have hInert := hWF₀.inert_outside c.pc hpcLt (by omega) (by
          simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]; rintro _ rfl; exact hInD)
        rw [List.getElem?_eq_getElem hpcLt] at hp; rw [Option.some.inj hp] at hInert
        have hSuccNe : c.pc + 1 ≠ class0JumpPC mode := by
          rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hInD ⊢; omega)
        have hValidNe : ∀ t, ValidCapTarget 6 (queryDispatchLen mode) (dBlocks₀.map Prod.fst) t →
            t ≠ class0JumpPC mode := fun t hv => by
          have hOut8 := hv.2 8 (by simp [dBlocks₀])
          rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hOut8 ⊢; omega)
        rcases hStepCases with h1 | ⟨t, rfl, hpc'⟩ | ⟨cnd, t, rfl, hpc' | hpc'⟩ <;>
          (rw [‹c'.pc = _›]; first | exact hSuccNe | exact hValidNe t hInert)
  -- `.query` site classification on `p₀`
  have hClassifyQuery : ∀ {c : RAMCfg (linkRegs rChain r_A)}
      {ptr len outR outLen : Fin (linkRegs rChain r_A)} {q : spec.Domain} {rem : List Bool},
      c.pc < p₀.length →
      CapCfgInv mode 6 dBlocks₀ (ConstBootInv 0 (caps 0)) c →
      p₀[c.pc]? = some (.query ptr len outR outLen) →
      BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      ptr = regTmp1 ∧ len = regALen ∧ outR = regTmp2 ∧ outLen = regOutLen ∧
      ( (mode = .twoSum ∧ c.pc = 15 ∧ clsPred 0 q = false) ∨
        (c.pc + 1 = class0JumpPC mode ∧
         p₀[class0JumpPC mode]? = some (.jump (modeAfterDPC mode)) ∧
         clsPred 0 q = true) ) := by
    intro c ptr len outR outLen q rem hpcLt hCapC hp hDec
    have hGe6 : 6 ≤ c.pc := by
      by_contra hlt6
      exact hWF₀.no_boot_query c.pc (by omega) ptr len outR outLen hp
    have hInD : 8 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode := by
      by_contra hNotIn
      have hInert := hWF₀.inert_outside c.pc hpcLt hGe6 (by
        simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]
        rintro _ rfl; exact hNotIn)
      rw [List.getElem?_eq_getElem hpcLt] at hp
      rw [Option.some.inj hp] at hInert
      exact hInert
    have hnb : ¬ (c.pc < 6) := by omega
    have hfSome : findDBlock (queryDispatchLen mode) c.pc dBlocks₀ =
        some (8, regALen, regOutLen, abortPC) := by
      simp [findDBlock, dBlocks₀, hInD]
    have hTag : DispatchTagInv mode (c.pc - 8) c := by
      have h := hCapC; simp only [CapCfgInv, hnb, ↓reduceIte, hfSome] at h; exact h.2.2
    rcases hMode with rfl | rfl
    · dsimp only [queryDispatchLen, class0JumpPC, modeAfterDPC] at hInD ⊢
      obtain ⟨k, hk_eq, hk⟩ : ∃ k, c.pc = 8 + k ∧ k < 6 := ⟨c.pc - 8, by omega, by omega⟩
      have hp_k : p₀[8 + k]? = some (.query ptr len outR outLen) := hk_eq ▸ hp
      have hAt := hP0Disp k (by rw [queryDispatchCode_length]; exact hk)
      rw [hp_k] at hAt
      rcases k with _ | _ | _ | _ | _ | _ | _
      any_goals omega
      all_goals
        simp only [queryDispatchCode, capLeafCode, List.cons_append, List.nil_append,
          List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
        cases hAt
      -- `k = 4` (`c.pc = 12`)
      obtain ⟨j, hjLt, hjTrue, _⟩ := hModeSpec.complete_tag q (by decide)
      have hj0 : j = 0 := Fin.ext (by dsimp [modeNumClasses] at hjLt; omega)
      subst hj0
      have hJump13 : p₀[13]? = some (.jump 14) := by
        simpa [queryDispatchCode, capLeafCode] using
          hP0Disp 5 (by simp [queryDispatchCode_length, queryDispatchLen])
      exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by omega, hJump13, hjTrue⟩⟩
    · dsimp only [queryDispatchLen, class0JumpPC, modeAfterDPC] at hInD ⊢
      obtain ⟨k, hk_eq, hk⟩ : ∃ k, c.pc = 8 + k ∧ k < 13 := ⟨c.pc - 8, by omega, by omega⟩
      have hp_k : p₀[8 + k]? = some (.query ptr len outR outLen) := hk_eq ▸ hp
      have hAt := hP0Disp k (by rw [queryDispatchCode_length]; exact hk)
      rw [hp_k] at hAt
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      any_goals omega
      all_goals
        simp only [queryDispatchCode, capLeafCode, List.cons_append, List.nil_append,
          List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
        cases hAt
      · -- `k = 7` (`c.pc = 15`, leaf 1)
        rw [show c.pc - 8 = 7 by omega] at hTag
        have hLeaf1 : leafBitTag .twoSum 1 (c.data.mem (c.data.regs regTmp1)) :=
          (hTag.2.2.1 (Or.inr (Or.inr rfl))).1
        have hClsFalse : clsPred 0 q = false := by
          cases h0 : clsPred 0 q
          · rfl
          · have hLeaf0 := hModeSpec.decode_tag (j := 0) (by decide) hDec h0
            exact False.elim (leafBitTag_disjoint (by decide : (0 : Fin 4) ≠ 1) hLeaf0 hLeaf1)
        exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, by omega, hClsFalse⟩⟩
      · -- `k = 11` (`c.pc = 19`, leaf 0)
        rw [show c.pc - 8 = 11 by omega] at hTag
        have hLeaf0 : leafBitTag .twoSum 0 (c.data.mem (c.data.regs regTmp1)) :=
          (hTag.2.2.2 (Or.inr (Or.inr rfl))).1
        obtain ⟨j, hjLt, hjTrue, _⟩ := hModeSpec.complete_tag q (by decide)
        have hj0 : j = 0 := by
          rcases j with ⟨_ | _ | _, hj⟩
          · rfl
          · have hLeaf1 := hModeSpec.decode_tag (j := ⟨1, hj⟩)
              (by dsimp [modeNumClasses]; omega) hDec hjTrue
            exact False.elim (leafBitTag_disjoint
              (fun h => absurd (congrArg Fin.val h) (by decide : 0 ≠ 1)) hLeaf0 hLeaf1)
          · dsimp [modeNumClasses] at hjLt; omega
        subst hj0
        have hJump20 : p₀[20]? = some (.jump 21) := by
          simpa [queryDispatchCode, capLeafCode] using
            hP0Disp 12 (by simp [queryDispatchCode_length, queryDispatchLen])
        exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by omega, hJump20, hjTrue⟩⟩
  -- Core fuel induction proving BOTH `bHeadline` halting of `ramExec w p' T' d` AND `bCap` equality!
  have hLockstep : ∀ (fuel₀ : ℕ) (c : RAMCfg (linkRegs rChain r_A))
      (d : RAMCfg (linkRegs rChain (r_A + 16))) (B_used B_rem : ℕ),
      LockstepCfg w cap0 abortPC B_used mode c d →
      B_used + B_rem ≤ B₀ →
      ramRunHaltsAt spec w p₀ T₀ Q₀ (15 * bankSz w) bCap
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        fuel₀ c →
      CompGuardBudget (clsPred 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := spec) bCap)
          (ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₀ c)) B_rem →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec) bHeadline)
          (ramExec (spec := spec) w p' T' d)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec) bCap)
        (decodeBoolOpt <$> ramExec (spec := spec) w p' T' d) =
      simulateQ (restrictAnsAt (spec := spec) bCap)
        (decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₀ c) := by
    intro fuel₀
    induction fuel₀ using Nat.strong_induction_on with
    | h fuel₀ ih =>
    cases fuel₀ with
    | zero => intro _ _ _ _ _ _ hH _; exact False.elim hH
    | succ fuel₁ =>
        intro c d B_used B_rem hLS hBSum hHalts hCB
        obtain ⟨hpcLt, hNoFault₀⟩ := pc_lt_of_halts hHalts
        have hCTime : c.time ≤ T₀ := hHalts.1
        have hCQ : c.queries ≤ Q₀ := hHalts.2.1
        have hp₀Eq : p₀[c.pc]? = some p₀[c.pc] := List.getElem?_eq_getElem hpcLt
        obtain ⟨instr, hp₀⟩ : ∃ instr, p₀[c.pc]? = some instr := ⟨p₀[c.pc], hp₀Eq⟩
        have hp' : p'[d.pc]? = some (mapInstr castReg16 instr) := by
          rw [hLS.hpc_eq, hPPrimeMap c.pc hpcLt hLS.hpc_ne, hp₀]; rfl
        have hMem15LtPow : ∀ {x : ℕ}, x < 15 * bankSz w → x < 2 ^ w := by omega
        -- Helper for deterministic 1-step non-query `.next` instructions
        have stepDet1 : ∀ {c' : RAMCfg (linkRegs rChain r_A)} {d' : RAMCfg (linkRegs rChain (r_A + 16))},
            (∀ p l o n, instr ≠ .query p l o n) →
            ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c = pure (.next c') →
            DetSteps w T' p' 1 d d' →
            d'.pc = c'.pc →
            c'.queries = c.queries →
            d'.data.mem = c'.data.mem →
            (∀ rg, d'.data.regs (castReg16 rg) = c'.data.regs rg) →
            d'.time ≤ c'.time + B_used →
            (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec) bHeadline)
                (ramExec (spec := spec) w p' T' d)),
              ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
                d_end.touched.card ≤ 2 ^ w ∧
                (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
            simulateQ (restrictAnsAt (spec := spec) bCap)
              (decodeBoolOpt <$> ramExec (spec := spec) w p' T' d) =
            simulateQ (restrictAnsAt (spec := spec) bCap)
              (decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c) := by
          intro c' d' hNonQ hStep₀ hDetD hpcEq' hQueries' hMem' hRegs' hTime'
          have hstSupp : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) := by
            rw [hStep₀]; simp
          have hstAns : RAMStep.next c' ∈ supportAnsAt (spec := spec) bCap
              (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) := by
            dsimp [supportAnsAt]; rw [hStep₀]; simp
          have hHalts' := hHalts.2.2.2.2.2 (.next c') hstAns
          have hCap' : CapCfgInv mode 6 dBlocks₀ (ConstBootInv 0 (caps 0)) c' :=
            hB₀.inv_next hLS.hCapInv hstSupp
          have hNe' : c'.pc ≠ class0JumpPC mode :=
            hNonQueryNeJump hpcLt hLS.hpc_ne hp₀ hNonQ hstSupp
          have hRunEq₀ : ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
              ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₁ c' := by
            simp [ramRunWithin, hStep₀]
          rw [DetSteps.ramExec_eq hDetD, hRunEq₀]
          rw [hRunEq₀] at hCB
          exact ih fuel₁ (Nat.lt_succ_self fuel₁) c' d' B_used B_rem
            { hpc_eq := hpcEq'
              hpc_ne := hNe'
              hCapInv := hCap'
              hMem := hMem'
              hRegs := hRegs'
              hQueries := ((DetSteps.queries_eq hDetD).trans hLS.hQueries).trans hQueries'.symm
              hTime := hTime'
              hTouched := DetSteps.touched_lt hDetD hLS.hTouched }
            hBSum hHalts' hCB
        have hPreOk := preCost_le_of_noFault hp₀ hNoFault₀
        have hTimeD1 : c.time + 1 ≤ T₀ → d.time + 1 ≤ T' := fun _ => by
          have := hLS.hTime; unfold abortOnceCost at hT'; omega
        cases instr with
        | const dst val =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            have hFitV : Fits w val := by
              by_contra h2; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
              rw [hp₀]; simp [ramInstrPreCost, hT1, h2]
            exact stepDet1 (c' := { c with pc := c.pc + 1, data := c.data.set dst val, time := c.time + 1 })
              (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, hFitV])
              (detStep_const (w := w) T' hp' hFitV (hTimeD1 hT1))
              (by simp [hLS.hpc_eq]) rfl hLS.hMem
              (fun rg => set_castReg16_regs d.data c.data dst rg val hLS.hRegs)
              (by have := hLS.hTime; dsimp; omega)
        | copy dst src =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            exact stepDet1 (c' := { c with pc := c.pc + 1, data := c.data.set dst (c.data.regs src), time := c.time + 1 })
              (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1])
              (detStep_copy (w := w) T' hp' (hTimeD1 hT1))
              (by simp [hLS.hpc_eq]) rfl hLS.hMem
              (fun rg => by rw [hLS.hRegs src]; exact set_castReg16_regs d.data c.data dst rg _ hLS.hRegs)
              (by have := hLS.hTime; dsimp; omega)
        | bin op dst i j =>
            let res := op.eval (c.data.regs i) (c.data.regs j)
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            have hFitR : Fits w res := by
              by_contra h2; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
              rw [hp₀]; simp [ramInstrPreCost, hT1, h2, res]
            have hResD : op.eval (d.data.regs (castReg16 i)) (d.data.regs (castReg16 j)) = res := by simp [res, hLS.hRegs]
            have hDetD := detStep_bin (w := w) T' hp' (by rw [hResD]; exact hFitR) (hTimeD1 hT1)
            rw [hResD] at hDetD
            exact stepDet1 (c' := { c with pc := c.pc + 1, data := c.data.set dst res, time := c.time + 1 })
              (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, hFitR, res])
              hDetD (by simp [hLS.hpc_eq]) rfl hLS.hMem
              (fun rg => set_castReg16_regs d.data c.data dst rg res hLS.hRegs)
              (by have := hLS.hTime; dsimp; omega)
        | load dst addr =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            let c' := { c with pc := c.pc + 1, data := c.data.set dst (c.data.mem (c.data.regs addr)),
                               time := c.time + 1, touched := insert (c.data.regs addr) c.touched }
            have hStep₀ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c = pure (.next c') := by
              unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, c']
            have hHalts' := hHalts.2.2.2.2.2 (.next c') (by dsimp [supportAnsAt]; rw [hStep₀]; simp)
            have hAddrLt : c.data.regs addr < 2 ^ w := by
              cases fuel₁ with
              | zero => exact False.elim hHalts'
              | succ _ => exact hMem15LtPow (hHalts'.2.2.2.1 (c.data.regs addr) (Finset.mem_insert_self _ _))
            exact stepDet1 (by simp) hStep₀ (detStep_load (w := w) T' hp' (by rw [hLS.hRegs]; exact hAddrLt) (hTimeD1 hT1))
              (by simp [c', hLS.hpc_eq]) rfl hLS.hMem
              (fun rg => by dsimp only [c']; rw [hLS.hRegs addr, hLS.hMem]; exact set_castReg16_regs d.data c.data dst rg _ hLS.hRegs)
              (by have := hLS.hTime; dsimp [c']; omega)
        | store addr src =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            let c' : RAMCfg (linkRegs rChain r_A) :=
              { c with pc := c.pc + 1,
                       data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs addr) (c.data.regs src)⟩,
                       time := c.time + 1, touched := insert (c.data.regs addr) c.touched }
            have hStep₀ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c = pure (.next c') := by
              unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, c']
            have hHalts' := hHalts.2.2.2.2.2 (.next c') (by dsimp [supportAnsAt]; rw [hStep₀]; simp)
            have hAddrLt : c.data.regs addr < 2 ^ w := by
              cases fuel₁ with
              | zero => exact False.elim hHalts'
              | succ _ => exact hMem15LtPow (hHalts'.2.2.2.1 (c.data.regs addr) (Finset.mem_insert_self _ _))
            exact stepDet1 (by simp) hStep₀ (detStep_store (w := w) T' hp' (by rw [hLS.hRegs]; exact hAddrLt) (hTimeD1 hT1))
              (by simp [c', hLS.hpc_eq]) rfl (by simp [c', hLS.hMem, hLS.hRegs])
              (fun rg => by simp [c', hLS.hRegs]) (by have := hLS.hTime; dsimp [c']; omega)
        | jump tgt =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            exact stepDet1 (c' := { c with pc := tgt, time := c.time + 1 })
              (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1])
              (detStep_jump w T' hp' (hTimeD1 hT1)) rfl rfl hLS.hMem hLS.hRegs (by have := hLS.hTime; dsimp; omega)
        | branch cnd tgt =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            cases cnd with
            | eq i j =>
                exact stepDet1 (c' := { c with pc := if c.data.regs i = c.data.regs j then tgt else c.pc + 1, time := c.time + 1 })
                  (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1])
                  (detStep_branch_eq w T' hp' (hTimeD1 hT1))
                  (by simp [hLS.hpc_eq, hLS.hRegs]) rfl hLS.hMem hLS.hRegs (by have := hLS.hTime; dsimp; omega)
            | lt i j =>
                exact stepDet1 (c' := { c with pc := if c.data.regs i < c.data.regs j then tgt else c.pc + 1, time := c.time + 1 })
                  (by simp) (by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1])
                  (detStep_branch_lt w T' hp' (hTimeD1 hT1))
                  (by simp [hLS.hpc_eq, hLS.hRegs]) rfl hLS.hMem hLS.hRegs (by have := hLS.hTime; dsimp; omega)
        | «macro» m dst p1 l1 p2 =>
            exfalso; apply hNoFault₀; dsimp only [supportAnsAt, ramStepWithin, ramStep]
            rw [hp₀]; dsimp only [ramInstrPreCost, RAMMacros.none]; split_ifs <;> simp
        | halt ptr len =>
            let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n
            have hT1 : c.time + 1 + nw ≤ T₀ := by dsimp only [ramInstrPreCost, a, n, nw] at hPreOk ⊢; omega
            have hFitH : Fits w (a + nw) := by
              by_contra h2; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
              rw [hp₀]; simp [ramInstrPreCost, show c.time + (1 + nw) ≤ T₀ by omega, h2, a, n, nw]
            let out := unpackWords w c.data.mem a n
            let c_end := { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
            have hStep₀ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c = pure (.halt out c_end) := by
              unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, a, n, nw, out, c_end,
                show c.time + (1 + nw) ≤ T₀ by omega, hT1, hFitH]
            have hPost₀ := (hHalts.2.2.2.2.2 (.halt out c_end) (by dsimp [supportAnsAt]; rw [hStep₀]; simp)).2.2.2.2
            have hTD : d.time + 1 + nw ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
            let d_end := { d with time := d.time + 1 + nw, touched := d.touched ∪ Finset.Ico a (a + nw) }
            have hExecD : ramExec (spec := spec) w p' T' d = pure (some (out, d_end)) := by
              rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
              simp only [hp', mapInstr, ramInstrPreCost, hLS.hRegs ptr, hLS.hRegs len, hLS.hMem,
                show c.data.regs ptr = a from rfl, show c.data.regs len = n from rfl,
                show wordsFor w n = nw from rfl, show d.time + (1 + nw) ≤ T' by omega, hFitH, ↓reduceIte, pure_bind, hTD]; rfl
            have hRun₀Eq : ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c = pure (some (out, c_end)) := by
              simp [ramRunWithin, hStep₀]
            refine ⟨fun o ho => ?_, by rw [hExecD, hRun₀Eq]; rfl⟩
            rw [hExecD, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
            refine ⟨out, d_end, rfl, hTD, by dsimp [d_end]; rw [hLS.hQueries]; exact hCQ,
              card_le_two_pow_of_lt fun x hx => ?_, hPost₀⟩
            rcases Finset.mem_union.1 hx with hx1 | hx2
            · exact hLS.hTouched x hx1
            · have := (Finset.mem_Ico.1 hx2).2; unfold Fits at hFitH; omega
        | rand dst src =>
            have hT1 : c.time + 1 ≤ T₀ := hPreOk
            let sVal := c.data.regs src
            let cNext (v : Fin (sVal + 1)) := { c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 }
            let dNext (v : Fin (sVal + 1)) := { d with pc := d.pc + 1, data := d.data.set (castReg16 dst) v.val, time := d.time + 1 }
            have hStepRaw : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c =
                ((OracleSpec.query (spec := unifSpec + spec) (.inl sVal) :
                  OracleComp (unifSpec + spec) (Fin (sVal + 1))) >>= fun v =>
                  if Fits w v.val then pure (.next (cNext v)) else pure .fault) := by
              unfold ramStepWithin ramStep; simp only [hp₀, ramInstrPreCost, hT1, ↓reduceIte, bind_assoc, sVal]
              exact congrArg _ (funext fun v => by by_cases hFv : Fits w v.val <;> simp [hFv, hT1, cNext])
            have hFitRand : ∀ v : Fin (sVal + 1), Fits w v.val := fun v => by
              by_contra hNFv; apply hNoFault₀; dsimp [supportAnsAt]
              rw [hStepRaw, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
              rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp [hNFv]⟩
            have hStep₀ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c =
                ((OracleSpec.query (spec := unifSpec + spec) (.inl sVal) :
                  OracleComp (unifSpec + spec) (Fin (sVal + 1))) >>= fun v => pure (.next (cNext v))) :=
              hStepRaw.trans (congrArg _ (funext fun v => by simp [hFitRand v]))
            have hTD := hTimeD1 hT1
            have hExecD : ramExec (spec := spec) w p' T' d =
                ((OracleSpec.query (spec := unifSpec + spec) (.inl sVal) :
                  OracleComp (unifSpec + spec) (Fin (sVal + 1))) >>= fun v => ramExec (spec := spec) w p' T' (dNext v)) := by
              rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep; rw [hp']; dsimp only [mapInstr]
              rw [hLS.hRegs src]; simp only [ramInstrPreCost, hTD, ↓reduceIte, bind_assoc, pure_bind, sVal]
              exact congrArg _ (funext fun v => by simp [hFitRand v, hTD, dNext])
            have hRun₀Eq : ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
                ((OracleSpec.query (spec := unifSpec + spec) (.inl sVal) :
                  OracleComp (unifSpec + spec) (Fin (sVal + 1))) >>=
                  fun v => ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₁ (cNext v)) := by
              simp only [ramRunWithin, hStep₀, bind_assoc, pure_bind]
            rw [hRun₀Eq, simulateQ_bind, simulateQ_spec_query] at hCB; dsimp only [restrictAnsAt] at hCB
            simp only [CompGuardBudget] at hCB
            have hIHAll := fun v : Fin (sVal + 1) =>
              have hstSupp : RAMStep.next (cNext v) ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) := by
                rw [hStep₀, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
              have hstAns : RAMStep.next (cNext v) ∈ supportAnsAt (spec := spec) bCap
                  (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) := by
                dsimp [supportAnsAt]; rw [hStep₀, simulateQ_bind, mem_support_bind_iff]
                exact ⟨v, by simp [restrictAnsAt], by simp⟩
              ih fuel₁ (Nat.lt_succ_self fuel₁) (cNext v) (dNext v) B_used B_rem
                { hpc_eq := by simp [cNext, dNext, hLS.hpc_eq]
                  hpc_ne := hNonQueryNeJump hpcLt hLS.hpc_ne hp₀ (by simp) hstSupp
                  hCapInv := hB₀.inv_next hLS.hCapInv hstSupp, hMem := hLS.hMem
                  hRegs := fun rg => set_castReg16_regs d.data c.data dst rg v.val hLS.hRegs
                  hQueries := hLS.hQueries, hTime := by have := hLS.hTime; dsimp [cNext, dNext]; omega
                  hTouched := hLS.hTouched }
                hBSum (hHalts.2.2.2.2.2 (.next (cNext v)) hstAns) (hCB v)
            refine ⟨fun o ho => ?_, ?_⟩
            · rw [hExecD, simulateQ_bind, mem_support_bind_iff] at ho
              obtain ⟨v, _, hv⟩ := ho; exact (hIHAll v).1 o hv
            · rw [hExecD, hRun₀Eq, map_bind, map_bind, simulateQ_bind, simulateQ_bind]
              exact congrArg _ (funext fun v => (hIHAll v).2)
        | query ptr len outR outLen =>
            let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n; let o := c.data.regs outR
            have hPreT₀ : c.time + (1 + nw) ≤ T₀ := hPreOk
            have hFitIn : Fits w (a + nw) := by
              by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
              rw [hp₀]; simp [ramInstrPreCost, hPreT₀, h1, a, n, nw]
            obtain ⟨⟨q, rem⟩, hDec⟩ : ∃ qr, BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem a n) = some qr := by
              cases hD : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem a n) with
              | none =>
                  exfalso; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
                  simp [hp₀, ramInstrPreCost, hPreT₀, hFitIn, hD, a, n, nw]
              | some qr => exact ⟨qr, rfl⟩
            obtain ⟨rfl, rfl, rfl, rfl, hQCase⟩ := hClassifyQuery hpcLt hLS.hCapInv hp₀ hDec
            let cNext₀ (ans : spec.Range q) : RAMCfg (linkRegs rChain r_A) :=
              let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
              let ws := packBits w bits
              { pc := c.pc + 1
                data := ⟨Function.update c.data.regs regOutLen bits.length, writeWords c.data.mem o ws⟩
                time := c.time + 1 + nw + ws.length, queries := c.queries + 1
                touched := c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) }
            have hStep₀ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c =
                ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
                  OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans =>
                  let b' := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
                  let w' := packBits w b'
                  if Fits w b'.length ∧ Fits w (o + w'.length) then
                    if c.time + 1 + nw + w'.length ≤ T₀ then pure (.next (cNext₀ ans)) else pure .fault
                  else pure .fault) := by
              unfold ramStepWithin ramStep
              simp only [hp₀, ramInstrPreCost, hPreT₀, hFitIn, hDec, ↓reduceIte, bind_assoc,
                show c.data.regs regTmp1 = a from rfl, show c.data.regs regALen = n from rfl,
                show wordsFor w n = nw from rfl, show c.data.regs regTmp2 = o from rfl]
              refine congrArg _ (funext fun ans => ?_)
              by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length ∧
                  Fits w (o + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length)
              · simp only [hF, and_self, ↓reduceIte, pure_bind]
                by_cases hT2 : c.time + 1 + nw +
                    (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length ≤ T₀ <;> simp [hT2, cNext₀]
              · simp [hF]
            have hStepCap : simulateQ (restrictAnsAt (spec := spec) bCap)
                (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt spec bCap) (.inr q) :
                  OracleComp (unifSpec + specAnsAt spec bCap) _) >>= fun u =>
                  let b' := BitCodec.encode (⟨q, u.1⟩ : Σ q', spec.Range q')
                  let w' := packBits w b'
                  if Fits w b'.length ∧ Fits w (o + w'.length) then
                    if c.time + 1 + nw + w'.length ≤ T₀ then pure (.next (cNext₀ u.1)) else pure .fault
                  else pure .fault) := by
              rw [hStep₀, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
              rw [map_eq_bind_pure_comp, bind_assoc]
              refine congrArg _ (funext fun u => ?_); simp only [Function.comp_apply, pure_bind]
              by_cases hF : Fits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec.Range q')).length ∧
                  Fits w (o + (packBits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec.Range q'))).length)
              · simp only [hF, and_self, ↓reduceIte]
                by_cases hT2 : c.time + 1 + nw +
                    (packBits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec.Range q'))).length ≤ T₀ <;> simp [hT2]
              · simp [hF]
            have hCapAnsOK : ∀ (ans : spec.Range q), ShortAnsAt spec bCap q ans →
                let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
                let ws := packBits w bits
                Fits w bits.length ∧ Fits w (o + ws.length) ∧ c.time + 1 + nw + ws.length ≤ T₀ ∧
                RAMStep.next (cNext₀ ans) ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) ∧
                RAMStep.next (cNext₀ ans) ∈ supportAnsAt (spec := spec) bCap
                  (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c) := by
              intro ans hSh bits ws
              have hNF : Fits w bits.length ∧ Fits w (o + ws.length) ∧ c.time + 1 + nw + ws.length ≤ T₀ := by
                by_contra hBad; apply hNoFault₀; dsimp [supportAnsAt]; rw [hStepCap, mem_support_bind_iff]
                refine ⟨⟨ans, hSh⟩, by simp, ?_⟩; dsimp only
                by_cases hF : Fits w bits.length ∧ Fits w (o + ws.length)
                · have hNT : ¬ (c.time + 1 + nw + ws.length ≤ T₀) := fun ht => hBad ⟨hF.1, hF.2, ht⟩
                  dsimp only [bits, ws] at hF hNT; simp [hF, hNT]
                · dsimp only [bits, ws] at hF; simp [hF]
              obtain ⟨h1, h2, h3⟩ := hNF
              refine ⟨h1, h2, h3, ?_, ?_⟩
              · rw [hStep₀, mem_support_bind_iff]; refine ⟨ans, by simp, ?_⟩
                dsimp only [bits, ws] at h1 h2 h3; simp [h1, h2, h3]
              · dsimp [supportAnsAt]; rw [hStepCap, mem_support_bind_iff]; refine ⟨⟨ans, hSh⟩, by simp, ?_⟩
                dsimp only [bits, ws] at h1 h2 h3; simp [h1, h2, h3]
            have hSimRun₀ : simulateQ (restrictAnsAt (spec := spec) bCap)
                (ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt spec bCap) (.inr q) :
                  OracleComp (unifSpec + specAnsAt spec bCap) _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := spec) bCap)
                    (ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₁ (cNext₀ u.1))) := by
              rw [ramRunWithin, simulateQ_bind, hStepCap, bind_assoc]
              exact congrArg _ (funext fun u => by
                obtain ⟨hF1, hF2, hT0_u, -, -⟩ := hCapAnsOK u.1 u.2; simp only [hF1, hF2, hT0_u, and_self, ↓reduceIte, pure_bind])
            have hMapR : simulateQ (restrictAnsAt (spec := spec) bCap)
                (decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c) =
                ((OracleSpec.query (spec := unifSpec + specAnsAt spec bCap) (.inr q) :
                  OracleComp (unifSpec + specAnsAt spec bCap) _) >>= fun u =>
                  simulateQ (restrictAnsAt (spec := spec) bCap)
                    (decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₁ (cNext₀ u.1))) := by
              rw [simulateQ_map, hSimRun₀, map_bind]
              exact congrArg _ (funext fun u => (simulateQ_map _ _ _).symm)
            have hPreTD : d.time + (1 + nw) ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
            let dNext₁ (ans : spec.Range q) : RAMCfg (linkRegs rChain (r_A + 16)) :=
              let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
              let ws := packBits w bits
              { pc := d.pc + 1
                data := ⟨Function.update d.data.regs regOutLen bits.length, writeWords d.data.mem o ws⟩
                time := d.time + 1 + nw + ws.length, queries := d.queries + 1
                touched := d.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) }
            have hExecD : ramExec (spec := spec) w p' T' d =
                ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
                  OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans =>
                  let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
                  let ws := packBits w bits
                  if Fits w bits.length ∧ Fits w (o + ws.length) then
                    if d.time + 1 + nw + ws.length ≤ T' then ramExec (spec := spec) w p' T' (dNext₁ ans) else pure none
                  else pure none) := by
              rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
              simp only [hp', mapInstr, ramInstrPreCost, hLS.hRegs regTmp1, hLS.hRegs regALen,
                hLS.hRegs regTmp2, hLS.hMem, show c.data.regs regTmp1 = a from rfl,
                show c.data.regs regALen = n from rfl, show wordsFor w n = nw from rfl,
                show c.data.regs regTmp2 = o from rfl, hPreTD, hFitIn, hDec, ↓reduceIte, bind_assoc]
              refine congrArg _ (funext fun ans => ?_)
              by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length ∧
                  Fits w (o + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length)
              · simp only [hF, and_self, ↓reduceIte]
                by_cases hT2 : d.time + 1 + nw +
                    (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length ≤ T' <;> simp [hT2, dNext₁, hLS.hMem]
              · simp [hF]
            rw [hSimRun₀] at hCB; simp only [CompGuardBudget, OracleComp.construct_query_bind] at hCB
            rcases hQCase with ⟨hModeTwo, hpc15, hClsFalse⟩ | ⟨hpcJump, hp₀Jump, hClsTrue⟩
            · simp only [hClsFalse, Bool.false_eq_true, ↓reduceIte] at hCB
              have hBudEq : bHeadline q = bCap q := hSpec.bHeadline_eq_of_not_cls0 q hClsFalse
              have hIH₁ := fun (ans : spec.Range q) (hSh : ShortAnsAt spec bCap q ans) =>
                have ⟨hF1, hF2, _, hSupp₀, hAns₀⟩ := hCapAnsOK ans hSh
                ih fuel₁ (Nat.lt_succ_self fuel₁) (cNext₀ ans) (dNext₁ ans) B_used B_rem
                  { hpc_eq := by simp [cNext₀, dNext₁, hLS.hpc_eq]
                    hpc_ne := by rw [hModeTwo]; dsimp [cNext₀, class0JumpPC]; omega
                    hCapInv := hB₀.inv_next hLS.hCapInv hSupp₀, hMem := by simp [cNext₀, dNext₁, hLS.hMem]
                    hRegs := fun rg => by
                      dsimp [cNext₀, dNext₁]
                      simpa [Function.update_apply, hLS.hRegs] using update_castReg16_apply d.data.regs
                        (regOutLen (r_R := rChain) (r_A := r_A)) rg (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')).length
                    hQueries := by simp [cNext₀, dNext₁, hLS.hQueries]
                    hTime := by have := hLS.hTime; dsimp [cNext₀, dNext₁]; omega
                    hTouched := fun x hx => by
                      dsimp [dNext₁] at hx; rcases Finset.mem_union.1 hx with hx12 | hx3
                      · rcases Finset.mem_union.1 hx12 with hx1 | hx2
                        · exact hLS.hTouched x hx1
                        · have := (Finset.mem_Ico.1 hx2).2; unfold Fits at hFitIn; omega
                      · have := (Finset.mem_Ico.1 hx3).2; unfold Fits at hF2; omega }
                  hBSum (hHalts.2.2.2.2.2 (.next (cNext₀ ans)) hAns₀) (hCB ⟨ans, hSh⟩)
              refine ⟨fun o' ho' => ?_, ?_⟩
              · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'; dsimp only [restrictAnsAt] at ho'
                rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
                obtain ⟨⟨ans, hHead⟩, _, hCont'⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hCont'
                have hSh : ShortAnsAt spec bCap q ans := by unfold ShortAnsAt at hHead ⊢; rwa [← hBudEq]
                obtain ⟨hF1, hF2, hT0_a, -, -⟩ := hCapAnsOK ans hSh
                have hTD_a : d.time + 1 + nw + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length ≤ T' := by
                  have := hLS.hTime; unfold abortOnceCost at hT'; omega
                simp only [hF1, hF2, hTD_a, and_self, ↓reduceIte] at hCont'
                exact (hIH₁ ans hSh).1 o' hCont'
              · rw [hMapR, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
                rw [map_eq_bind_pure_comp, bind_assoc]; refine congrArg _ (funext fun u => ?_)
                simp only [Function.comp_apply, pure_bind]
                obtain ⟨hF1, hF2, hT0_u, -, -⟩ := hCapAnsOK u.1 u.2
                have hTD_u : d.time + 1 + nw + (packBits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec.Range q'))).length ≤ T' := by
                  have := hLS.hTime; unfold abortOnceCost at hT'; omega
                simp only [hF1, hF2, hTD_u, and_self, ↓reduceIte]; exact (hIH₁ u.1 u.2).2
            · simp only [hClsTrue, ↓reduceIte] at hCB
              obtain ⟨hQLenLe, hGCostLe, hCBCont⟩ := hCB
              obtain ⟨ans₀, hSh₀⟩ := hNE_cap q
              obtain ⟨_, _, _, _, hAns₀⟩ := hCapAnsOK ans₀ hSh₀
              have hHalts₁_0 := hHalts.2.2.2.2.2 (.next (cNext₀ ans₀)) hAns₀
              have hQ1Le : c.queries + 1 ≤ Q₀ ∧ o < 15 * bankSz w := by
                cases fuel₁ with
                | zero => exact False.elim hHalts₁_0
                | succ _ =>
                    have hPos0 : 1 ≤ (packBits w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec.Range q'))).length := by
                      rw [packBits_length hw0]; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
                      have := hSpec.nonempty_bits q ans₀ hClsTrue; exact Nat.div_pos (by omega) hw0
                    exact ⟨hHalts₁_0.2.1, hHalts₁_0.2.2.2.1 o (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))⟩
              obtain ⟨hFitHeadMax, hFitOutMax⟩ := hAbortFit o hQ1Le.2
              have hZeroOneC : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
                have hnb : ¬ (c.pc < 6) := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC] at hpcJump; omega)
                have h := hLS.hCapInv; simp only [CapCfgInv, hnb, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
              have hdNextPC : ∀ ans, (dNext₁ ans).pc = class0JumpPC mode := fun _ => by dsimp [dNext₁]; rw [hLS.hpc_eq, hpcJump]
              have hGuardOnHead : ∀ (ans : spec.Range q), ShortAnsAt spec bHeadline q ans →
                  let ok := Classical.propDecidable (ShortAnsAt spec bCap q ans)
                  let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
                  let ws := packBits w bits
                  Fits w bits.length ∧ Fits w (o + ws.length) ∧ d.time + 1 + nw + ws.length ≤ T' ∧
                  ∃ (d₃ : RAMCfg (linkRegs rChain (r_A + 16))),
                    ramExec (spec := spec) w p' T' (dNext₁ ans) = ramExec (spec := spec) w p' T' d₃ ∧
                    d₃.pc = (if @decide (ShortAnsAt spec bCap q ans) ok then modeAfterDPC mode else abortPC) ∧
                    d₃.time ≤ d.time + 1 + nw + ws.length + 1 + guardStepCost isScanned w q ∧
                    d₃.time + 4 ≤ T' ∧ d₃.queries = d.queries + 1 ∧ d₃.data.mem = writeWords c.data.mem o ws ∧
                    (∀ rg : Fin (linkRegs rChain r_A), d₃.data.regs (castReg16 rg) = (cNext₀ ans).data.regs rg) ∧
                    (∀ x ∈ d₃.touched, x < 2 ^ w) := by
                intro ans hHead ok bits ws
                have hPairLe := hSpec.headline_pair_len_le q ans hClsTrue hHead
                have hBitsMax : bits.length ≤ 3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8 := by dsimp only [bits]; clear * - hPairLe hQLenLe; omega
                have hWsMax : ws.length ≤ wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) := by
                  dsimp [ws]; rw [packBits_length hw0]; exact wordsFor_mono w hBitsMax
                have hFBits : Fits w bits.length := lt_of_le_of_lt hBitsMax hFitHeadMax
                have hFOut : Fits w (o + ws.length) := lt_of_le_of_lt (Nat.add_le_add_left hWsMax o) hFitOutMax
                have hGCostMax : guardStepCost isScanned w q ≤ 5 * wordsFor w qLenMax + 1600 := by
                  unfold guardStepCost; split_ifs
                  · have hWM := wordsFor_mono w hQLenLe; clear * - hWM; omega
                  · clear * -; omega
                have hTimeBudgetAll : (d.time + 1 + nw + ws.length) + 1 + guardStepCost isScanned w q + 4 ≤ T' := by
                  have hLT := hLS.hTime; have hTA := hT'; unfold abortOnceCost at hTA
                  clear * - hLT hPreT₀ hBSum hWsMax hGCostMax hTA; omega
                let d₂ := { dNext₁ ans with pc := p₀.length, time := (dNext₁ ans).time + 1 }
                have hd1Time : (dNext₁ ans).time = d.time + 1 + nw + ws.length := rfl
                have sJump : DetSteps w T' p' 1 (dNext₁ ans) d₂ :=
                  detStep_jump w T' (c := dNext₁ ans) (by rw [hdNextPC]; exact hPPrimeAtJump)
                    (by rw [hd1Time]; clear * - hTimeBudgetAll; omega)
                have hTch₁ : ∀ x ∈ (dNext₁ ans).touched, x < 2 ^ w := fun x hx => by
                  dsimp [dNext₁] at hx; rcases Finset.mem_union.1 hx with hx12 | hx3
                  · rcases Finset.mem_union.1 hx12 with hx1 | hx2
                    · exact hLS.hTouched x hx1
                    · exact lt_trans (Finset.mem_Ico.1 hx2).2 hFitIn
                  · exact lt_trans (Finset.mem_Ico.1 hx3).2 hFOut
                have hInv₂ : GuardMemInv w o bits (writeWords d.data.mem o ws) (dNext₁ ans).touched d₂ :=
                  { hZero := by dsimp [d₂, dNext₁]; rw [Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutLen)]; exact (hLS.hRegs regZero).trans hZeroOneC.1
                    hOne := by dsimp [d₂, dNext₁]; rw [Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen)]; exact (hLS.hRegs regOne).trans hZeroOneC.2
                    hTmp2 := by dsimp [d₂, dNext₁]; rw [Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regOutLen)]; exact hLS.hRegs regTmp2
                    hOutLen := by dsimp only [d₂, dNext₁, bits]; simp
                    hMemEq := rfl, hWords := fun wi hwi => writeWords_in d.data.mem o ws wi hwi
                    hFitBits := hFBits, hFitOut := hFOut, hIcoSub := Finset.subset_union_right, hTouched := rfl }
                obtain ⟨kG, d₃, hkG, sG, hpc₃, ht₃, hInv₃, hCast₃⟩ :=
                  guardTailCode_detSteps hSpec hPtEq hkPt T' hw64 hw192 hEllFit hPPrimeGuard q ans hClsTrue hHead d₂ hInv₂ rfl
                    (by dsimp only [d₂]; rw [hd1Time]; clear * - hTimeBudgetAll; omega)
                refine ⟨hFBits, hFOut, by clear * - hTimeBudgetAll; omega, d₃, DetSteps.ramExec_eq (sJump.trans sG), hpc₃,
                  by dsimp only [d₂] at ht₃; rw [hd1Time] at ht₃; clear * - ht₃; omega,
                  by dsimp only [d₂] at ht₃; rw [hd1Time] at ht₃; clear * - ht₃ hTimeBudgetAll; omega,
                  DetSteps.queries_eq (sJump.trans sG), by rw [hInv₃.hMemEq, hLS.hMem],
                  fun rg => (hCast₃ rg).trans (by
                    dsimp [d₂, dNext₁, cNext₀]
                    simpa [Function.update_apply, hLS.hRegs] using update_castReg16_apply d.data.regs
                      (regOutLen (r_R := rChain) (r_A := r_A)) rg bits.length),
                  DetSteps.touched_lt (sJump.trans sG) hTch₁⟩
              have hOnCapAns : ∀ (ans : spec.Range q) (hSh : ShortAnsAt spec bCap q ans)
                  (d₃ : RAMCfg (linkRegs rChain (r_A + 16))),
                  d₃.pc = modeAfterDPC mode →
                  d₃.time ≤ d.time + 1 + nw + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length +
                    1 + guardStepCost isScanned w q →
                  d₃.queries = d.queries + 1 →
                  d₃.data.mem = writeWords c.data.mem o (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))) →
                  (∀ rg : Fin (linkRegs rChain r_A), d₃.data.regs (castReg16 rg) = (cNext₀ ans).data.regs rg) →
                  (∀ x ∈ d₃.touched, x < 2 ^ w) →
                  (∀ o' ∈ support (simulateQ (restrictAnsAt (spec := spec) bHeadline) (ramExec (spec := spec) w p' T' d₃)),
                    ∃ out d_end, o' = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
                      d_end.touched.card ≤ 2 ^ w ∧ (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
                  simulateQ (restrictAnsAt (spec := spec) bCap) (decodeBoolOpt <$> ramExec (spec := spec) w p' T' d₃) =
                  simulateQ (restrictAnsAt (spec := spec) bCap)
                    (decodeBoolOpt <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₁ (cNext₀ ans)) := by
                intro ans hSh d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃
                obtain ⟨_, _, _, hSupp₀, hAns₀_u⟩ := hCapAnsOK ans hSh
                have hHalts₁ := hHalts.2.2.2.2.2 (.next (cNext₀ ans)) hAns₀_u
                have hCap₁ := hB₀.inv_next hLS.hCapInv hSupp₀
                cases fuel₁ with
                | zero => exact False.elim hHalts₁
                | succ fuel₂ =>
                    obtain ⟨_, hNF₁⟩ := pc_lt_of_halts hHalts₁
                    have hpJump₁ : p₀[(cNext₀ ans).pc]? = some (.jump (modeAfterDPC mode)) := by dsimp [cNext₀]; rwa [hpcJump]
                    have hTJump₁ : (cNext₀ ans).time + 1 ≤ T₀ := preCost_le_of_noFault hpJump₁ hNF₁
                    let c₂ := { cNext₀ ans with pc := modeAfterDPC mode, time := (cNext₀ ans).time + 1 }
                    have hStepJump₁ : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ (cNext₀ ans) = pure (.next c₂) := by
                      unfold ramStepWithin ramStep; simp [hpJump₁, ramInstrPreCost, hTJump₁, c₂]
                    have hRun₁Eq : ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ (fuel₂ + 1) (cNext₀ ans) =
                        ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel₂ c₂ := by simp [ramRunWithin, hStepJump₁]
                    have hCB₂ := hCBCont ⟨ans, hSh⟩; rw [hRun₁Eq] at hCB₂ ⊢
                    exact ih fuel₂ (by omega) c₂ d₃ (B_used + guardStepCost isScanned w q) (B_rem - guardStepCost isScanned w q)
                      { hpc_eq := hpc₃, hpc_ne := by dsimp only [c₂, modeAfterDPC, class0JumpPC]; rcases hMode with rfl | rfl <;> decide
                        hCapInv := hB₀.inv_next hCap₁ (by rw [hStepJump₁]; simp)
                        hMem := hMem₃, hRegs := hRegs₃, hQueries := by dsimp [c₂, cNext₀]; rw [hq₃, hLS.hQueries]
                        hTime := by have := hLS.hTime; dsimp [c₂, cNext₀]; omega, hTouched := hTch₃ }
                      (by omega) (hHalts₁.2.2.2.2.2 (.next c₂) (by dsimp [supportAnsAt]; rw [hStepJump₁]; simp)) hCB₂
              refine ⟨fun o' ho' => ?_, ?_⟩
              · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'; dsimp only [restrictAnsAt] at ho'
                rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
                obtain ⟨⟨ans, hHead⟩, _, hCont'⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hCont'
                obtain ⟨hFBits, hFOut, hTD₁, d₃, hEx₁₃, hpc₃, ht₃, ht₃Ab, hq₃, hMem₃, hRegs₃, hTch₃⟩ := hGuardOnHead ans hHead
                simp only [hFBits, hFOut, hTD₁, and_self, ↓reduceIte, hEx₁₃] at hCont'
                by_cases hSh : ShortAnsAt spec bCap q ans
                · simp only [hSh, decide_true, ↓reduceIte] at hpc₃
                  exact (hOnCapAns ans hSh d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃).1 o' hCont'
                · simp only [hSh, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc₃
                  have hZero₃ : d₃.data.regs regZero = 0 := by
                    change d₃.data.regs (castReg16 regZero) = 0; rw [hRegs₃ regZero]; dsimp [cNext₀]
                    rw [Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutLen)]; exact hZeroOneC.1
                  have hOne₃ : d₃.data.regs regOne = 1 := by
                    change d₃.data.regs (castReg16 regOne) = 1; rw [hRegs₃ regOne]; dsimp [cNext₀]
                    rw [Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen)]; exact hZeroOneC.2
                  obtain ⟨d_end, hAbEx, htEnd, hqEnd, hTchEnd, hDecEnd⟩ :=
                    abortHaltCode_exec_lt_pow (spec := spec) G_geom hPPrimeAbort d₃ hpc₃ hZero₃ hOne₃ hTch₃ ht₃Ab
                  rw [hAbEx, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont'; subst hCont'
                  exact ⟨[false], d_end, rfl, by omega, by rw [hqEnd, hq₃, hLS.hQueries]; exact hQ1Le.1,
                    card_le_two_pow_of_lt hTchEnd, ⟨false, [], hDecEnd⟩⟩
              · rw [hMapR, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
                rw [map_eq_bind_pure_comp, bind_assoc]; refine congrArg _ (funext fun ⟨ans, hSh⟩ => ?_)
                simp only [Function.comp_apply, pure_bind]
                have hHead : ShortAnsAt spec bHeadline q ans := by
                  unfold ShortAnsAt at hSh ⊢; have := hSpec.bCap_le_bHeadline q; omega
                obtain ⟨hFBits, hFOut, hTD₁, d₃, hEx₁₃, hpc₃, ht₃, _, hq₃, hMem₃, hRegs₃, hTch₃⟩ := hGuardOnHead ans hHead
                simp only [hSh, decide_true, ↓reduceIte] at hpc₃
                simp only [hFBits, hFOut, hTD₁, and_self, ↓reduceIte, hEx₁₃]
                exact (hOnCapAns ans hSh d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃).2
  -- Assemble `TargetRAMWithin spec w n_in bHeadline T' Q₀ D' g'` and `eqOnAnsAt bCap (g' x) (f x)`!
  have hMainPerX : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec w p' T' Q₀ (2 ^ w) bHeadline (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec) bCap (g' x) (f x) := by
    intro x hx
    obtain ⟨⟨c₀, hLoad₀, hHalts₀⟩, hEq₀, hCB_f⟩ := hRun₀ x hx
    let bs := BitCodec.encode x
    let ws_in := packBits w bs
    have hFitLoad : Fits w bs.length ∧ Fits w (ws_in.length + 1) := by
      unfold ramLoad at hLoad₀; dsimp only at hLoad₀
      split_ifs at hLoad₀ with hF
      exact hF
    have hc₀Eq : c₀ =
        { pc := 0
          data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩
          time := 0
          queries := 0
          touched := ∅ ∪ Finset.range (ws_in.length + 1) } := by
      unfold ramLoad at hLoad₀; dsimp only at hLoad₀
      rw [ite_true_of hFitLoad] at hLoad₀
      exact (Option.some.inj hLoad₀).symm
    let d₀ : RAMCfg (linkRegs rChain (r_A + 16)) :=
      { pc := 0
        data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩
        time := 0
        queries := 0
        touched := ∅ ∪ Finset.range (ws_in.length + 1) }
    have hLoad' : ramLoad w (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) bs = some d₀ := by
      unfold ramLoad; dsimp only
      rw [ite_true_of hFitLoad]; rfl
    have hLS₀ : LockstepCfg w cap0 abortPC 0 mode c₀ d₀ :=
      { hpc_eq := by simp [hc₀Eq, d₀]
        hpc_ne := by
          rw [hc₀Eq]; dsimp only; rcases hMode with rfl | rfl <;> decide
        hCapInv := (hInitCap₀ c₀ (by simp [hc₀Eq])).1
        hMem := by simp [hc₀Eq, d₀]
        hRegs := fun _ => by simp [hc₀Eq, d₀]
        hQueries := by simp [hc₀Eq, d₀]
        hTime := by simp [hc₀Eq, d₀]
        hTouched := fun a ha => by
          dsimp [d₀] at ha; simp only [Finset.empty_union, Finset.mem_range] at ha
          unfold Fits at hFitLoad; omega }
    -- Transport `CompGuardBudget` from `f x` to `ramRunWithin ... p₀ T₀ T₀ c₀` via `hEq₀`!
    have hCB_c₀ : CompGuardBudget (clsPred 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := spec) bCap)
          (ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ T₀ c₀)) B₀ := by
      have hEval₀ := evalOracleRAM_eq_map_ramRunWithin (spec := spec) (p := p₀) (T := T₀) hLoad₀
      unfold eqOnAnsAt at hEq₀
      rw [← hEq₀, hEval₀, simulateQ_map] at hCB_f
      exact (compGuardBudget_map_iff (clsPred 0) isScanned qLenMax w decodeBoolOpt _ B₀).1 hCB_f
    obtain ⟨hSuppHead, hSimEqCap⟩ := hLockstep T₀ c₀ d₀ 0 B₀ hLS₀ (by omega) hHalts₀ hCB_c₀
    -- 1. `RAMPhaseHaltsStepAt` at `bHeadline` on `p'`!
    have hHalts' : RAMPhaseHaltsStepAt spec w p' T' Q₀ (2 ^ w) bHeadline (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) bs := by
      refine ⟨d₀, hLoad', ?_⟩
      rw [← np_ramRunHaltsAt_iff]
      refine Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt
        spec hNE_head (fun _ _ => trivial) fun o ho => ?_
      dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt] at ho
      rw [ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀])] at ho
      obtain ⟨out, d_end, rfl, ht, hq, hCard, hDec⟩ := hSuppHead o ho
      exact ⟨out, d_end, rfl, ht, hq, hCard, hDec, trivial⟩
    -- 2. `eqOnAnsAt` at `bCap` between `g' x` and `f x`!
    have hEqCap' : eqOnAnsAt (spec := spec) bCap (g' x)
        (evalOracleRAM (spec := spec) w RAMMacros.none p₀ false T₀ x) := by
      unfold eqOnAnsAt
      dsimp only [g']
      rw [evalOracleRAM_eq_map_ramRunWithin (spec := spec) (p := p') (T := T') hLoad',
        evalOracleRAM_eq_map_ramRunWithin (spec := spec) (p := p₀) (T := T₀) hLoad₀,
        ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀])]
      exact hSimEqCap
    exact ⟨hHalts', hEqCap'.trans hEq₀⟩
  exact ⟨⟨2 ^ w, linkRegs rChain (r_A + 16), p', false, hBits',
    fun x hx => ⟨(hMainPerX x hx).1, rfl⟩⟩,
    fun x hx => (hMainPerX x hx).2⟩

end GuardUpgrade

/-! ## §4. Concrete Guarded Closer Bridges (`guardCloseAdvSub`, `guardCloseCoin1`, `guardCloseCoin2`)
& L2 / L3 Leaf Closers -/

section CloserBridges

private theorem validCapTarget_boot_ge {r_A w prolPC t : ℕ} {m : CapMode}
    (ht : 8 + queryDispatchLen m ≤ t) :
    ValidCapTarget 6 (queryDispatchLen m) [6 + (bootPreBody (r_A := r_A) w prolPC).length] t :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

private theorem validCapTarget_boot_8 {r_A w prolPC : ℕ} {m : CapMode} :
    ValidCapTarget 6 (queryDispatchLen m) [6 + (bootPreBody (r_A := r_A) w prolPC).length] 8 :=
  ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩

private theorem guardCloseCoin_finish {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ bS₀_head : S₀.Domain → ℕ}
    (kind : GuardKind) {ℓ kPt qLenMax B₀ r_A w slotWords prolPC abortPC T₀ D₀ q_prim : ℕ}
    {Pt : Type} [BitCodec Pt] {isScanned : S₀.Domain → Bool}
    (G_geom : BankGeom w slotWords)
    (hSpec : GuardClass0Spec S₀ bS₀ bS₀_head kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap : ShortAnsNonemptyAt S₀ bS₀) (hNE_head : ShortAnsNonemptyAt S₀ bS₀_head)
    (prog postPrefix : RAMProgram (linkRegs rChain r_A))
    (hpEq : prog = constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords))
    (hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC)
    (hGeAb : 14 ≤ abortPC) (hAbSmall : abortPC + 540 < immCapC)
    (hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length])
      (bootPreBody w prolPC))
    (hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length])
      (postPrefix ++ abortHaltCode w slotWords))
    (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (f_sem : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (hBits₀ : ramProgramBits prog + (BitCodec.encode false).length ≤ D₀)
    (hMain₀ : ∀ rc : BitVec 256 × BitVec 256,
      RAMPhaseHaltsStepAt S₀ w prog T₀ q_prim (15 * bankSz w) bS₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := S₀) bS₀ (evalOracleRAM (spec := S₀) w RAMMacros.none prog false T₀ rc) (f_sem rc))
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      CompGuardBudget (clsPredOne 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (f_sem rc)) B₀) :
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀_head (T₀ + B₀ + abortOnceCost w ℓ qLenMax) q_prim
        (D₀ + 1050000) g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g' rc) (f_sem rc) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  rw [hpEq] at hBits₀ hMain₀
  have hUpg := guardSingleHubProg_upgrade S₀ (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin)
    (cap0 := q_prim) (cap1 := 0) (abortPC := abortPC) (T₀ := T₀)
    (T' := T₀ + B₀ + abortOnceCost w ℓ qLenMax) (Q₀ := q_prim) (D₀ := D₀) (D' := D₀ + 1050000)
    (B₀ := B₀) (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .one G_geom hSpec hPtEq hkPt hNE_cap hNE_head (Or.inl rfl)
    (modeSpec_one S₀ hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit hAbSmall hAbortFit f_sem hBits₀ le_rfl le_rfl
    (fun rc hrc => ⟨(hMain₀ rc).1, (hMain₀ rc).2, hGuardB rc hrc⟩)
  have hQBAll : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (evalOracleRAM (spec := S₀) w RAMMacros.none
          (guardSingleHubProg kind .one w ℓ kPt abortPC
            (constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
              queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
              (postPrefix ++ abortHaltCode w slotWords)))
          false (T₀ + B₀ + abortOnceCost w ℓ qLenMax) rc)
        (fun q => q.isRight = true) q_prim := fun rc =>
    guardSingleHub_isQueryBoundP_one S₀ (cap0 := q_prim) (abortPC := abortPC)
      (T := T₀ + B₀ + abortOnceCost w ℓ qLenMax) (ℓ := ℓ) (kPt := kPt)
      (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreAllow hPostAllow false rc
  exact ⟨_, hQBAll, hUpg.1, hUpg.2⟩

/-- **Guarded `closeAdvSub` (`guardCloseAdvSub`):**
upgrades `BankedChainLinkers.closeAdvSub_prog_at15` from `ansBudgetSum bS₀ bChal` to
`TargetRAMWithin` at `ansBudgetSum bS₀_head bChal`, preserving syntactic `IsQueryBoundP` on both
`.inr (.inr _)` (`q_chal`) and `.inr (.inl _)` (`q_prim`) and `eqOnAnsAt` at `ansBudgetSum bS₀ bChal`. -/
theorem guardCloseAdvSub {ι₀ ιP₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀} {Prim : OracleSpec.{0, 0} ιP₀}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ bS₀_head : S₀.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ} {Pt : Type} [BitCodec Pt]
    {isScanned : (S₀ + W_leaf).Domain → Bool}
    (hSpec : GuardClass0Spec (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) (ansBudgetSum bS₀_head bChal)
      kind ℓ Pt (clsPredTwoSum 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (AE : AmbEnv Prim bPrim S₀ bS₀ (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum)
    (hSimAmbEq : AE.simAmb = (primEnv_l2Adv S₀ W_leaf bS₀ bChal).simPrim)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE_cap : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
    (hNE_head : ShortAnsNonemptyAt (S₀ + W_leaf) (ansBudgetSum bS₀_head bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (S₀ + W_leaf) (ansBudgetSum bS₀ bChal) .twoSum clsPredTwoSum
      Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) AE bChal n_W (fun _ => True) Unit r_A w slotWords
      (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1100 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hProlNoChal : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim)
    (hGuardB : CompGuardBudget (clsPredTwoSum 0) isScanned qLenMax w
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) B₀) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10) + B₀ + abortOnceCost w ℓ qLenMax
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800 + 1050000
    ∃ g' : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool,
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal ∧
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim ∧
      TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀_head bChal)
        T_linked (q_chal + q_prim) D_linked g' ∧
      eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)
        (g' ()) (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ())) := by
  intro topCallerID T_linked D_linked
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, _, hBits₀, hHalts₀, hEq₀⟩ :=
    closeAdvSub_prog_at15 AE hSimAmbEq G_geom hd hLawW hNE_cap hSigmaW hAnsWLe
      hSlotQA hSlotAns hBufQA hFitQA prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      q_prim q_chal hFitQPrim hFitQChal hCallersFit (by omega) hProlNoChal hQBPrim
  let hubTailLen := 448 + 2 * (topCallerID + 1)
  let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen
  let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7
  let topHDonePC := topQRetPC + 26
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  let postPrefix :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
    prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
    skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++
    topChalUpCode w slotWords topCallerID abortPC ++
    (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
      [ .jump (subBasePC + skel.qRetOff) ]) ++
    canonBoolHaltCode w slotWords topHDonePC
  have hpEq : closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal =
      constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    dsimp only [closeAdvSubProg, postPrefix, topCallerID, hubTailLen, prolPC, subBasePC,
      topQUpPC, topQRetPC, topHDonePC, abortPC, retTargets]
    simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .twoSum + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = topCallerID + 1 := by
      simp [retTargets, skel.hRetLen, prol.hRetLen, topCallerID]; omega
    dsimp only [postPrefix, queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen, skel.hCodeLen,
      topChalUpCode_length, dropPrefixPackCode_length, canonBoolHaltCode_length,
      List.length_cons, List.length_nil]
    dsimp only [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]
    omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  let tg (t : ℕ) (h : 21 ≤ t := by omega) : tgtOK t := validCapTarget_boot_ge (m := .twoSum) h
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC (by dsimp [queryDispatchLen, prolPC, hubTailLen]; omega)
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    dsimp only [postPrefix]; simp only [progAllowed_append_iff, and_assoc]
    refine ⟨primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
        8 21 retTargets abortPC (validCapTarget_boot_8 (m := .twoSum)) (tg abortPC)
        (fun t ht _ => tg t ht) (fun t ht => by
          dsimp [retTargets] at ht; rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact tg t (by have := (skel.hRetBounds subBasePC t ht1).1; omega)
            · exact tg t (by have := (prol.hRetBounds prolPC t ht2).1; omega)
          · simp only [List.mem_singleton] at ht3; subst ht3; exact tg topQRetPC),
      prol.hProgAllowed prolPC (subBasePC + skel.entryOff) 21 abortPC (tg _)
        (fun _ _ => tg _ (by omega)) (tg abortPC) (fun t ht _ => tg t (by omega)),
      skel.hProgAllowed subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC (tg _) (tg _)
        (tg _ (AE.PE.hMidHubOff 21).1) (tg abortPC) (fun t ht => tg t (by omega)) (fun t ht => tg t (by omega)),
      topChalUpCode_progAllowed (r_A := r_A) w slotWords topCallerID abortPC
        (tg _ (by unfold hubLiftInrRawEntryPC; omega)) (tg abortPC),
      dropPrefixPackCode_progAllowed _ _ topQRetPC (fun t ht _ => tg t (by omega)),
      by have hJ := tg (subBasePC + skel.qRetOff); simp [ProgAllowed, InstrAllowed, hJ],
      canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (tg _),
      abortHaltCode_progAllowed w slotWords⟩
  rw [hpEq] at hBits₀ hHalts₀ hEq₀
  have hUpg := guardSingleHubProg_upgrade (S₀ + W_leaf) (In := Unit) (n_in := 0)
    (cap0 := q_prim) (cap1 := q_chal) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10))
    (T' := T_linked) (Q₀ := q_chal + q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound + 500 * (515 + 2 * topCallerID) + 800)
    (D' := D_linked) (B₀ := B₀)
    (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .twoSum G_geom hSpec hPtEq hkPt hNE_cap hNE_head (Or.inr rfl)
    (modeSpec_twoSum S₀ W_leaf hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit (by omega) hAbortFit
    (fun () => prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))
    hBits₀ le_rfl le_rfl (fun () _ => ⟨hHalts₀, hEq₀, hGuardB⟩)
  exact ⟨_,
    guardSingleHub_isQueryBoundP_twoSum_inr S₀ W_leaf (cap0 := q_prim) (cap1 := q_chal)
      (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
      (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false (),
    guardSingleHub_isQueryBoundP_twoSum_inl S₀ W_leaf (cap0 := q_prim) (cap1 := q_chal)
      (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
      (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false (),
    hUpg.1, hUpg.2 () (by simp [BitCodec.encode])⟩

/-- **Guarded `closeCoin1` (`guardCloseCoin1`):**
upgrades `BankedChainLinkers.closeCoin1_prog_at15` from `bS₀` to `TargetRAMWithin` at `bS₀_head`,
preserving syntactic `IsQueryBoundP` (`q_prim`) and `eqOnAnsAt` at `bS₀`. -/
theorem guardCloseCoin1 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ bS₀_head : S₀.Domain → ℕ}
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ} {Pt : Type} [BitCodec Pt]
    {isScanned : S₀.Domain → Bool}
    (hSpec : GuardClass0Spec S₀ bS₀ bS₀_head kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap : ShortAnsNonemptyAt S₀ bS₀)
    (hNE_head : ShortAnsNonemptyAt S₀ bS₀_head)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1100 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      CompGuardBudget (clsPredOne 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35) + B₀ + abortOnceCost w ℓ qLenMax
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000 + 1050000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀_head T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g' rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := by
  intro cBase cInit cStep cFin T_linked D_linked
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, hBits₀, hMain₀⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE_cap prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit
      (by clear * - hProgLenSmall; omega) hQBPrim
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  obtain ⟨uHandle, huHandle⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handleP := ⟨_, rfl⟩
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .jump loadFinPC,
        .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, cBase, hubTailLen, prolPC, entryPC, initUnitPC,
      subBasePC, handleEntryPC, handleUnitPC, childHaltPC, fuelZeroPC, loadFinPC, finUnitPC,
      initCallPC, handleCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huHandle, ← huFin]
    simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 3 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]
    dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, List.length_cons, List.length_nil]
    rw [← huInit, ← huHandle, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC,
      loadFinPC, childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC,
      entryPC, prolPC, hubTailLen]
    omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  let tg (t : ℕ) (h : 14 ≤ t := by omega) : tgtOK t := validCapTarget_boot_ge (m := .one) h
  have hGeAb : 14 ≤ abortPC := by omega
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC (by dsimp [queryDispatchLen, prolPC, hubTailLen]; omega)
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]; simp only [progAllowed_append_iff, and_assoc]
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    let aU (uPc cPc rPc : ℕ) (P : RAMProgram R.r)
        (hc : 14 ≤ cPc := by omega) (hr : 14 ≤ rPc := by omega) (hu : 14 ≤ uPc := by omega) :=
      relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        uPc cPc rPc abortPC P (tg _ hc) (tg _ hr) (tg _ hGeAb) (fun t ht => tg t (by omega))
    let aQ (i : ℕ) := coinQCallCode_progAllowed (r_A := r_A) (cBase + i) (CE.rawPrimHubPC 14)
      (tg _ (CE.hRawHubOff 14).1)
    refine ⟨primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
        8 14 retTargets abortPC (validCapTarget_boot_8 (m := .one)) (tg _ hGeAb)
        (fun t ht _ => tg t ht) (fun t ht => by
          rw [hretTargets] at ht; rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact tg t (by have := (skel.hRetBounds subBasePC t ht1).1; omega)
            · exact tg t (by have := (prol.hRetBounds prolPC t ht2).1; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1; omega)),
      prol.hProgAllowed prolPC entryPC 14 abortPC (tg _) (fun _ _ => tg _ (by omega))
        (tg _ hGeAb) (fun t ht _ => tg t (by omega)),
      by simp [ProgAllowed, InstrAllowed, pF1],
      stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 1) inMode (fun t ht _ => tg t (by omega)),
      aU initUnitPC initCallPC (subBasePC + skel.entryOff) R.initP,
      skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        (tg _) (tg _) (tg _ (CE.AE.PE.hMidHubOff 14).1) (tg _ hGeAb)
        (fun t ht => tg t (by omega)) (fun t ht => tg t (by omega)),
      by have hFZ := tg fuelZeroPC; simp [ProgAllowed, InstrAllowed, pF1, hFZ],
      loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 2) (fun t ht _ => tg t (by omega)),
      aU handleUnitPC handleCallPC (subBasePC + skel.qRetOff) R.handleP,
      extractBoolBitCode_progAllowed (sBit j) childHaltPC (by rw [pBit]; rfl) (tg (childHaltPC + 5)),
      by have hLF := tg loadFinPC; simp [ProgAllowed, InstrAllowed, pBit, hLF],
      loadBoolForStageCode_progAllowed w j,
      aU finUnitPC finCallPC topHDonePC R.finishP,
      aQ 0, aQ 1, aQ 2,
      canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (tg (topHDonePC + 5)),
      abortHaltCode_progAllowed w slotWords⟩
  exact guardCloseCoin_finish kind G_geom hSpec hPtEq hkPt hNE_cap hNE_head _ postPrefix
    hpEq hAbortEq hGeAb
    (by
      rw [← huInit, ← huHandle, ← huFin] at hProgLenSmall; rw [habortPC]
      dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC, childHaltPC,
        handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen, cBase]
      generalize immCapC = C at hProgLenSmall ⊢; clear * - hProgLenSmall; omega)
    hPreAllow hPostAllow hrA hEllFit hAbortFit _ hBits₀ hMain₀ hGuardB

private theorem closeCoin2Prog_structure {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {Ctx : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ q_prim : ℕ)
    (hProgLenSmall : 1200 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let prolPC := 14 + (448 + 2 * (skel.numCallers + prol.numCallers + 6))
    let tgtOK := ValidCapTarget 6 (queryDispatchLen .one)
      [6 + (bootPreBody (r_A := r_A) w prolPC).length]
    ∃ (abortPC : ℕ) (postPrefix : RAMProgram (linkRegs rChain r_A)),
      closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
        constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
        queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords) ∧
      8 + queryDispatchLen .one + postPrefix.length = abortPC ∧
      14 ≤ abortPC ∧
      abortPC + 540 < immCapC ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (bootPreBody w prolPC) ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
  intro prolPC_out tgtOK_out
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  obtain ⟨uPre, huPre⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePreP := ⟨_, rfl⟩
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  obtain ⟨uRes, huRes⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.resumeP := ⟨_, rfl⟩
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  obtain ⟨uPost, huPost⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePostP := ⟨_, rfl⟩
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  obtain ⟨uCD, huCD⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.chDoneP := ⟨_, rfl⟩
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC preUnitPC R.handlePreP,
      relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP,
      relocCallDispPC cdUnitPC R.chDoneP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel₁,
       .const (sFuel2 j) qFuel₂,
       .const (sMode j) 0 ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sMode j) regOne) postCheckPC,
       .branch (.eq (sFuel1 j) regZero) preZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 3)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      preUnitPC preCallPC preExitPC abortPC R.handlePreP ++
    preExitCode w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC ++
    ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP ++
    ([ .branch (.eq (sFuel2 j) regZero) postZeroPC,
       .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
      loadGQAtStageBankCode w j (postCheckPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .branch (.eq (sMode j) regOne) loadFinPC,
        .jump loadCDPC,
        .const (sBit j) 0,
        .jump loadFinPC,
        .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin2Prog, closeCoin2ProgBody, closeCoin2PostBody, cBase, hubTailLen, prolPC,
      entryPC, initUnitPC, subBasePC, handleEntryPC, preUnitPC, preExitPC, resEntryPC, resUnitPC,
      postCheckPC, postUnitPC, childHaltPC, postZeroPC, preZeroPC, loadCDPC, cdUnitPC, loadFinPC,
      finUnitPC, initCallPC, preCallPC, resCallPC, postCallPC, cdCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 6 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]
    dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      preExitCode_length, loadEmptyAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length,
      List.length_cons, List.length_nil]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC,
      postUnitPC, postCheckPC, resUnitPC, resEntryPC, preExitPC, preUnitPC,
      handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen]
    omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  let tg (t : ℕ) (h : 14 ≤ t := by omega) : tgtOK t := validCapTarget_boot_ge (m := .one) h
  have hGeAb : 14 ≤ abortPC := by omega
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC (by dsimp [queryDispatchLen, prolPC, hubTailLen]; omega)
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]; simp only [progAllowed_append_iff, and_assoc]
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    let aU (uPc cPc rPc : ℕ) (P : RAMProgram R.r)
        (hc : 14 ≤ cPc := by omega) (hr : 14 ≤ rPc := by omega) (hu : 14 ≤ uPc := by omega) :=
      relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
        uPc cPc rPc abortPC P (tg _ hc) (tg _ hr) (tg _ hGeAb) (fun t ht => tg t (by omega))
    let aQ (i : ℕ) := coinQCallCode_progAllowed (r_A := r_A) (cBase + i) (CE.rawPrimHubPC 14)
      (tg _ (CE.hRawHubOff 14).1)
    refine ⟨primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
        8 14 retTargets abortPC (validCapTarget_boot_8 (m := .one)) (tg _ hGeAb)
        (fun t ht _ => tg t ht) (fun t ht => by
          rw [hretTargets] at ht; rcases List.mem_append.1 ht with ht12 | ht3
          · rcases List.mem_append.1 ht12 with ht1 | ht2
            · exact tg t (by have := (skel.hRetBounds subBasePC t ht1).1; omega)
            · exact tg t (by have := (prol.hRetBounds prolPC t ht2).1; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
            rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP).1; omega)
            · exact tg _ (by have := (relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP).1; omega)),
      prol.hProgAllowed prolPC entryPC 14 abortPC (tg _) (fun _ _ => tg _ (by omega))
        (tg _ hGeAb) (fun t ht _ => tg t (by omega)),
      by simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd],
      stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 3) inMode (fun t ht _ => tg t (by omega)),
      aU initUnitPC initCallPC (subBasePC + skel.entryOff) R.initP,
      skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
        (tg _) (tg _) (tg _ (CE.AE.PE.hMidHubOff 14).1) (tg _ hGeAb)
        (fun t ht => tg t (by omega)) (fun t ht => tg t (by omega)),
      by have t1 := tg postCheckPC; have t2 := tg preZeroPC; simp [ProgAllowed, InstrAllowed, pF1, t1, t2],
      loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 3) (fun t ht _ => tg t (by omega)),
      aU preUnitPC preCallPC preExitPC R.handlePreP,
      preExitCode_progAllowed (r_A := r_A) w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC
        (tg _) (tg _) (fun t ht _ => tg t (by omega)),
      by simp [ProgAllowed, InstrAllowed, pMd],
      loadEmptyAtStageBankCode_progAllowed w j,
      aU resUnitPC resCallPC (subBasePC + skel.qRetOff) R.resumeP,
      by have t1 := tg postZeroPC; simp [ProgAllowed, InstrAllowed, pF2, t1],
      loadGQAtStageBankCode_progAllowed w j (postCheckPC + 2) (fun t ht _ => tg t (by omega)),
      aU postUnitPC postCallPC (subBasePC + skel.qRetOff) R.handlePostP,
      extractBoolBitCode_progAllowed (sBit j) childHaltPC (by rw [pBit]; rfl) (tg (childHaltPC + 5)),
      by have t1 := tg loadFinPC; have t2 := tg loadCDPC; simp [ProgAllowed, InstrAllowed, pBit, t1, t2],
      loadBoolForStageCode_progAllowed w j,
      aU cdUnitPC cdCallPC loadFinPC R.chDoneP,
      loadBoolForStageCode_progAllowed w j,
      aU finUnitPC finCallPC topHDonePC R.finishP,
      aQ 0, aQ 1, aQ 2, aQ 3, aQ 4, aQ 5,
      canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (tg (topHDonePC + 5)),
      abortHaltCode_progAllowed w slotWords⟩
  have hAbSmall : abortPC + 540 < immCapC := by
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin] at hProgLenSmall; rw [habortPC]
    dsimp only [topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC, initCallPC,
      finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC, postUnitPC, postCheckPC, resUnitPC,
      resEntryPC, preExitPC, preUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC,
      hubTailLen, cBase]
    refine lt_of_le_of_lt ?_ hProgLenSmall
    linarith
  exact ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩

/-- **Guarded `closeCoin2` (`guardCloseCoin2`):**
upgrades `BankedChainLinkers.closeCoin2_prog_at15` from `bS₀` to `TargetRAMWithin` at `bS₀_head`,
preserving syntactic `IsQueryBoundP` (`q_prim`) and `eqOnAnsAt` at `bS₀`. -/
theorem guardCloseCoin2 {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ bS₀_head : S₀.Domain → ℕ}
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ} {Pt : Type} [BitCodec Pt]
    {isScanned : S₀.Domain → Bool}
    (hSpec : GuardClass0Spec S₀ bS₀ bS₀_head kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap : ShortAnsNonemptyAt S₀ bS₀)
    (hNE_head : ShortAnsNonemptyAt S₀ bS₀_head)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1200 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      CompGuardBudget (clsPredOne 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20) + B₀ + abortOnceCost w ℓ qLenMax
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000 + 1050000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀_head T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g' rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
              qFuel₁ qFuel₂) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked
  obtain ⟨_, hBits₀, hMain₀⟩ :=
    closeCoin2_prog_at15 CE j G_geom hNE_cap prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S
      q_prim hFitQPrim hCallersFit
      (lt_of_le_of_lt (by linarith) hProgLenSmall) hQBPrim
  obtain ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩ :=
    closeCoin2Prog_structure (slotWords := slotWords) CE j prol skel R hr₀ inMode
      qFuel₁ qFuel₂ q_prim hProgLenSmall
  exact guardCloseCoin_finish kind G_geom hSpec hPtEq hkPt hNE_cap hNE_head _ postPrefix
    hpEq hAbortEq hGeAb hAbSmall hPreAllow hPostAllow hrA hEllFit hAbortFit _ hBits₀ hMain₀ hGuardB

/-! ### §4.2 Guarded Oracle / Coin Leaf Certificates & Ready-to-Wire L2 / L3 Closers -/

/-- Split-budget oracle-leaf certificate: `TargetRAMWithin` at `bS₀_head` + `eqOnAnsAt` at `bS₀_cap`. -/
@[expose] def GuardedOracleLeafWitness {ι₀ ιW Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀_cap bS₀_head : S₀.Domain → ℕ)
    (W_leaf : OracleSpec.{0, 0} ιW) (bChal : W_leaf.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolComp : OracleComp (unifSpec + (S₀ + W_leaf)) Ctx)
    (w T_H D_H q_chal_max c_H : ℕ)
    (D_sem : Y → OracleComp (unifSpec + W_leaf) Bool) : Prop :=
  ∃ (G_ctx : Ctx → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (g : Unit → OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (T_linked D_linked q_chal q_prim : ℕ),
    q_chal ≤ q_chal_max ∧
    T_linked ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked ≤ D_H ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) q_chal ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_prim ∧
    TargetRAMWithin (S₀ + W_leaf) w 0 (ansBudgetSum bS₀_head bChal)
      T_linked (q_chal + q_prim) D_linked g ∧
    eqOnAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀_cap bChal) (g ()) (prolComp >>= G_ctx) ∧
    ∀ y ∈ support oa_ext,
      eqOnAnsAt (spec := W_leaf) bChal
        (simulateQ (simPrimAdv ambImpl W_leaf) (G_ctx (f_ctx y)))
        (D_sem y)

/-- Split-budget 64-byte PRG leaf certificate: `TargetRAMWithin` at `bS₀_head` + `eqOnAnsAt` at `bS₀_cap`. -/
@[expose] def GuardedCoinLeafWitness {ι₀ Y Ctx : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (bS₀_cap bS₀_head : S₀.Domain → ℕ)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    (ambImpl : QueryImpl S₀ ProbComp)
    (oa_ext : ProbComp Y) (f_ctx : Y → Ctx)
    (prolCoinComp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Ctx)
    (w T_H D_H c_H : ℕ)
    (D_sem : Y → PRGAdversary (BitVec 256 × BitVec 256)) : Prop :=
  ∃ (G_ctx : Ctx → (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool)
    (T_linked D_linked q_prim : ℕ),
    T_linked ≤ T_H ∧
    q_prim ≤ c_H ∧
    D_linked ≤ D_H ∧
    (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
    TargetRAMWithin S₀ w sessionWireMin bS₀_head T_linked q_prim D_linked g ∧
    (∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := S₀) bS₀_cap (g rc) (prolCoinComp rc >>= fun o => G_ctx o rc)) ∧
    ∀ y ∈ support oa_ext, ∀ rc : BitVec 256 × BitVec 256,
      simulateQ (simPrimCoin ambImpl) (G_ctx (f_ctx y) rc) = D_sem y rc

private theorem isQueryBoundP_simPrimAdv_inr' {ιA ιW : Type} {Prim_amb : OracleSpec.{0, 0} ιA}
    {W : OracleSpec.{0, 0} ιW} (ambImpl : QueryImpl Prim_amb ProbComp)
    {α : Type} {oa : OracleComp (unifSpec + (Prim_amb + W)) α} {Q : ℕ}
    (h : IsQueryBoundP oa (fun q => q matches .inr (.inr _)) Q) :
    IsQueryBoundP (simulateQ (simPrimAdv ambImpl W) oa) (fun q => q.isRight = true) Q := by
  have hProb0 : ∀ {β} (c : ProbComp β),
      IsQueryBoundP (liftM c : OracleComp (unifSpec + W) β) (fun q => q.isRight = true) 0 := by
    intro β c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change IsQueryBoundP
          ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + W) β)) _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun v => ih v⟩
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases q with u | (pq | wq)
      · rw [simulateQ_bind, simulateQ_spec_query]
        dsimp [simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl (by simp), fun v => ?_⟩
        rw [ite_false_of (by simp)]
        exact ih v (by have h2 := h.2 v; rwa [ite_false_of (by simp)] at h2)
      · rw [simulateQ_bind, simulateQ_spec_query]
        dsimp [simPrimAdv]
        simpa using isQueryBoundP_bind (n := 0) (m := Q) (hProb0 (ambImpl pq))
          fun v _ => ih v (by have h2 := h.2 v; rwa [ite_false_of (by simp)] at h2)
      · rw [simulateQ_bind, simulateQ_spec_query]
        dsimp [simPrimAdv]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr (h.1.resolve_left (by simp)), fun v => ?_⟩
        rw [ite_true_of (by simp)]
        exact ih v (by have h2 := h.2 v; rwa [ite_true_of (by simp)] at h2)

/-- **L2 Guarded Oracle Leaf Closer** (all `ℓ`): combines `GuardedOracleLeafWitness` at
`(sessPrimAllCapBudget ℓ, sessPrimAnsBudget ℓ)` with `SessPrimCapDeadBranch.simSessAdv_eqOnAnsAt_of_allCap`. -/
theorem l2_guardOracleLeaf_close {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H q_chal_max c_H : ℕ}
    {D_sem : Unit → OracleComp (unifSpec + W_leaf) Bool}
    (hWit : GuardedOracleLeafWitness (sessPrimSpec ℓ Pt)
      (sessPrimAllCapBudget ℓ) (sessPrimAnsBudget ℓ) W_leaf bChal
      (SessionPrim.sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
      (pure ()) id (pure ()) w T_H D_H q_chal_max c_H D_sem) :
    ∃ B_ram : OracleComp (unifSpec + W_leaf) Bool,
      IsQueryBoundP B_ram (fun q => q.isRight = true) q_chal_max ∧
      SessOracleAdvRAMWithin ℓ Pt W_leaf bChal sP w T_H D_H q_chal_max c_H B_ram ∧
      eqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg (pure ()) D_sem) B_ram := by
  let impl := SessionPrim.sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  have hSimAdvEq : simSessAdv ℓ Pt sP W_leaf = simPrimAdv impl W_leaf := by
    funext q'; rcases q' with u | (pq | wq) <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_chal, q_prim, hq_le, hT_le, hQ_le, hD_le,
      hQChal, hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram := simulateQ (simSessAdv ℓ Pt sP W_leaf) (g ())
  have hQB_B : IsQueryBoundP B_ram (fun q => q.isRight = true) q_chal_max := by
    dsimp only [B_ram]; rw [hSimAdvEq]
    exact isQueryBoundP_mono_nat (isQueryBoundP_simPrimAdv_inr' impl hQChal) hq_le
  have hWithin : SessOracleAdvRAMWithin ℓ Pt W_leaf bChal sP w T_H D_H q_chal_max c_H B_ram :=
    ⟨g, isQueryBoundP_mono_pred hQChal (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hq_le,
      isQueryBoundP_mono_pred hQPrim (by rintro (_ | (_ | _)) h <;> simp at h ⊢) hQ_le,
      targetRAMWithin_mono hTgt hT_le (Nat.add_le_add hq_le hQ_le) hD_le, rfl⟩
  have hEqB : eqOnAnsAt (spec := W_leaf) bChal (prefixAdvAvg (pure ()) D_sem) B_ram := by
    have hPfx : prefixAdvAvg (pure ()) D_sem = D_sem () := by simp [prefixAdvAvg]
    rw [hPfx]
    have h1 := simSessAdv_eqOnAnsAt_of_allCap hPtLe sP W_leaf bChal hEqG
    simp only [pure_bind] at h1
    have h2 := hLeafEq () (by simp)
    rw [← hSimAdvEq] at h2
    exact h2.symm.trans h1.symm
  exact ⟨B_ram, hQB_B, hWithin, hEqB⟩

/-- **L2 Guarded Coin Leaf Closer** (all `ℓ`): combines `GuardedCoinLeafWitness` at
`(sessPrimAllCapBudget ℓ, sessPrimAnsBudget ℓ)` with `SessPrimCapDeadBranch.simSessCoin_eq_of_eqOnAnsAt_allCap`. -/
theorem l2_guardCoinLeaf_close {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt)
    {w T_H D_H c_H : ℕ}
    {D_sem : Unit → PRGAdversary (BitVec 256 × BitVec 256)}
    (hWit : GuardedCoinLeafWitness (sessPrimSpec ℓ Pt)
      (sessPrimAllCapBudget ℓ) (sessPrimAnsBudget ℓ)
      (SessionPrim.sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam)
      (pure ()) id (fun _ => pure ()) w T_H D_H c_H D_sem) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessPrgAdvRAMWithin ℓ Pt sP w T_H D_H c_H B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg (pure ()) D_sem rc =ᵈ B_ram rc := by
  let impl := SessionPrim.sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  have hSimCoinEq : simSessCoin ℓ Pt sP = simPrimCoin impl := by
    funext q'; rcases q' with u | pq <;> rfl
  obtain ⟨G_ctx, g, T_linked, D_linked, q_prim, hT_le, hQ_le, hD_le,
      hQPrim, hTgt, hEqG, hLeafEq⟩ := hWit
  let B_ram : PRGAdversary (BitVec 256 × BitVec 256) :=
    fun rc => simulateQ (simSessCoin ℓ Pt sP) (g rc)
  refine ⟨B_ram,
    ⟨g, fun rc => isQueryBoundP_mono_nat (hQPrim rc) hQ_le,
      targetRAMWithin_mono hTgt hT_le hQ_le hD_le, fun _ _ => rfl⟩,
    fun rc hrc => ?_⟩
  have hPfx : prefixPrgAvg (pure ()) D_sem rc = D_sem () rc := by simp [prefixPrgAvg]
  rw [hPfx]
  have h1 := simSessCoin_eq_of_eqOnAnsAt_allCap hPtLe sP (hEqG rc hrc)
  simp only [pure_bind] at h1
  have h2 := hLeafEq () (by simp) rc
  have hEqProb : D_sem () rc = B_ram rc := by
    dsimp only [B_ram]
    rw [← h2, ← hSimCoinEq, h1]
  rw [hEqProb]

end CloserBridges

end Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard

