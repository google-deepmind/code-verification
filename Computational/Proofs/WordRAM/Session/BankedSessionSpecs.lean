/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers  -- proof-setup: allow-public-import Step1Spec/Step2Spec/Coin1Spec/Coin2Spec appear in public Session spec converters
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import encode_idKey_length/encode_pair_length appear in PrefixCtx encoding lemmas
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import RefuseParams/SessHonestAns/refuseCorrB0Transducer appear in public specs
public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import restrictHonest/specHonest appear in eqOnHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# DSL-Free Session Phase Specs, Witness-First Real-Hook Bundles, & `Step*Spec` / `Coin*Spec` Bridges (`BankedSessionSpecs`)

**Not trusted; `0` `ReductionDsl` imports.** Provides the reusable DSL-free specification and bridge
layer between `(idA, idB)`-independent `SessionRAMReds` bundles (`DynIdsTransducers.dynSessionRAMReds`)
and the banked coroutine linkers (`BankedChainStages` + `BankedChainLinkers`):

1. **Unified `sessAllPrimCap`, Per-Tag Session Game Caps, `qPred` Ladder, Tight-Fuel Phase Specs,
   & Witness-First Real-Hook Bundles (`§1`)**:
   * Defines `sessAllPrimCap ℓ : SessOp → ℕ` (`rfl`-identical to `SessionAllPrimCap.sessAllPrimCap`,
     with `0` `ReductionDsl` imports), per-tag Session game answer caps (`sessFig8AnsCap`,
     `sessFig8DFAnsCap`, `sessFsAnsCap`, `sessPubAnsCap`, `sessSlotAnsCap`), DSL-free intermediate
     query predicates (`sessFig8QPred`, `sessFig8DFQPred`, `sessFsQPred`, `sessPubQPred`,
     `sessSlotQPred`), per-layer phase time budgets (`sessPhaseTimeStd`, `sessPhaseTimePub`,
     `sessPhaseTimeMulti`, `sessPhaseTimeSlot`, `sessPhaseTimePrg2`), tight-fuel transducer
     projections (`tighten1`, `tighten2`), per-transducer phase specifications (`SessAdv1Spec`,
     `SessAdv2Spec`, `SessCoin1Spec`, `SessCoin2Spec`), and the full 34-reduction bundle
     `SessionRedsPhaseSpecs`.
   * **Witness-first**: immediately constructs a real-hook `X25519Pt` `SessionRAMReds` witness
     inhabiting `SessionRedsPhaseSpecs` across **both** Regime A (`w = 64, n = 2 ^ 20, ℓ = 1024`)
     and Regime B (`w = 192, n = 2 ^ 130, ℓ = 999999`, `ramWireMax < 2 ^ 130`, **no** `n ≤ ramWireMax`).
2. **Unified `768`-Bit `PrefixCtx` (`(idA, (idB, s))`) & `StageInMode` Bridges (`§2`)**:
   * Proves `StageInFits`, `StageInSmall`, and `stageInBits = BitCodec.encode ...` across all 6
     Session input shapes (`()`, `((idA, idB), ())`, `((idA, idB), s)`, `((idA, idB), x_slot)`,
     `((idA, idB), rc)`, and `((idA, idB), (s, rc))`) under `ctxExtendedInitP0` storing
     `BitCodec.encode (idA, (idB, s))` at `ctxSlotAddr w slotWords`.
3. **Tight-Fuel `eqOnAnsAt` Congruence, `SplitQWithin`/`CoinQWithin` → `IsQueryBoundP`, Semantic
   `capQ`/`capInrChal` Stripping, & `Step1Spec`/`Step2Spec`/`Coin1Spec`/`Coin2Spec` Converters (`§3`)**:
   * Proves `eqOnAnsAt` equivalence between `R` and `tighten1 R` / `tighten2 R`, clamps child
     adversaries along `restrictHonest` via `clampGameAdv`, strips `capQ` and `capInrChal` from
     semantic `IsQueryBoundP`, and converts `Sess*Spec` into `Step1Spec`, `Step2Spec`, `Coin1Spec`,
     and `Coin2Spec`.
4. **Unconditional `Step1Spec` for `refuseCorrB0Transducer` (`§4`)**:
   * Packages `RefuseCorrB0Compile`'s phase-halting and canonical-query theorems directly into
     `Step1Spec`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ckaAnsBudget instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessPrimAnsBudget
  sessionAnsSlack sessionGameAnsBound wireAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG FsPubG FsRAMReds PrefixCtx
  PrngG PtPrfG SaltPrfG SessG SessPrimArgs SessionRAMReds SlotG SpkRAMReds WireG advCls advDflt
  advWire advWire2 coinCls coinDflt coinWire coinWire2 fsQ gameOf runAdv runAdv2 runCoin runCoin2)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMTransducerMid ShortAnsAt TargetWireBridge
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum bitsToNat capQ
  decodeOrDefault eqOnAnsAt evalRAMPhase instBitCodecBitVec natFieldBits nativeGameCodecR packBits
  ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLoad ramProgramBits ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax
  restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel unpackWords wordBits wordsFor
  writeWords)
open MainSecurity.RAMBound (nativeGameCodec nativeWire unifBridge)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow decodeBitVec
  encode_bitVec_length encode_unit_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len
  encode_bool_len encode_bv8_list_len encode_option_none_len encode_prod_len encode_publicKey_len
  sessPrimImpl_tightShortAnsAt sessPrimTightAnsBudget
  shortAnsAt_sessPrimSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_eq
  run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain
  lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode ambEnv_l2Adv ambEnv_l2Coin ambEnv_l3Adv ambEnv_l3Coin bankGeom_regimeB
  stageInBits upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec SplitQWithin StageInSmall StagePhaseQBound Step1Spec Step2Spec ambEval1
  ambEval1_id_eq_liftEval1 ambEval2 ambEval2Shared ambEval2_id_eq_liftEval2 ambHandleLoop
  ambPostCont ambStage1Loop ambStage1LoopShared ambStage2Cont shortAnsAt_of_pair_encode_append
  simulateQ_simPrimAdv_ambEval1_l3 simulateQ_simPrimAdv_ambEval2_l3 stageQBufOK stageQBufOKWhere
  step1AdvSub step2AdvSub step2AdvSubShared support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQBound
  CoinPhaseQSpec CoinQWithin CoinTopEnv ambCoinEval1 ambCoinEval1_id_eq_liftCoin1 ambCoinEval2
  ambCoinEval2Cont ambCoinEval2_id_eq_liftCoin2 ambCoinHandleLoop ambCoinStage1Loop
  bankGeom_session_regimeA capInrChal coinTopEnv_l2 coinTopEnv_l3 ctxExtendedInitP0
  eqOnAnsAt_simPrimAdv_of_short eq_simPrimCoin_of_eqOnAnsAt
  evalRAMPhase_restrictAnsAt_eq_of_halts_le ramPhaseHaltsStepAt_mono
  simulateQ_simPrimCoin_ambCoinEval1_l3 simulateQ_simPrimCoin_ambCoinEval2_l3 topSlot28)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt clsPredOne
  clsPredTwoSum linkRegs packBits_length packBits_nil supportAnsAt_subset_support
  unpackWords_length wordsFor_le_self wordsFor_mono wordsFor_zero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftCoin1 liftCoin2 liftEval1 liftEval2
  liftPrimInrAdv liftPrimInrCoin simPrimAdv simPrimCoin simulateQ_simPrimAdv_liftEval1
  simulateQ_simPrimAdv_liftEval2 simulateQ_simPrimCoin_liftCoin1 simulateQ_simPrimCoin_liftCoin2)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (narrowHonest restrictHonest
  simulateQ_narrowHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKey_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (LoopInv RefuseParams SessHonestAns
  evalKernel_eq_lift_refuseCorrB0 finProg finProg_canonQueries finProg_eval_pure finProg_haltsStep
  finProg_length handleProg handleProg_canonQueries handleProg_haltsStep_and_eval handleProg_length
  initProg initProg_canonQueries initProg_eval_pure initProg_haltsStep initProg_length
  liftSessToPrim rRefuse refuseCorrB0Transducer refuseCorrB0Transducer_descBits_lt refuseHonestOnly
  refuseWire)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecs

/-! ## §1. Unified `sessAllPrimCap`, Session Game Caps, `qPred` Ladder, Tight-Fuel Phase Specs,
& Witness-First Real-Hook Bundles -/

/-- Unified per-`SessOp` primitive answer bit-length cap (`rfl`-identical to
`SessionAllPrimCap.sessAllPrimCap`, with `0` `ReductionDsl` imports):
* `.sym .aes256CbcDec` ↦ `9 * ℓ + 2 ^ 12`
* `.sym (.aes256CbcEnc | .signalMsgEncode)` ↦ `18 * ℓ + 2 ^ 14`
* `.spqr .spqrChainNextKey` ↦ `1024`
* `.spqr (.spqrNegotiateInit | .spqrBraidSend | .spqrBraidRecv)` ↦ `2 ^ 20`
* `.spqr (.spqrChainFromVn | .spqrChainAddEpoch)` ↦ `2 ^ 23`
* All other `.spqr` ops ↦ `2 ^ 17`
* All other `SessOp`s ↦ `1024`. -/
@[expose] def sessAllPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | .sym .aes256CbcEnc | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
  | .spqr .spqrChainNextKey => 1024
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch => 2 ^ 23
  | .spqr _ => 2 ^ 17
  | _ => 1024

theorem sessAllPrimCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessAllPrimCap] <;> omega
  · cases grpOp <;> dsimp only [sessAllPrimCap] <;> omega
  · cases spqrOp <;> dsimp only [sessAllPrimCap] <;> omega
  all_goals dsimp only [sessAllPrimCap]; omega

private theorem sessPrimTightAnsBudget_le_sessAllPrimCap (ℓ : ℕ) {Pt : Type} (pq : SessPrimQuery ℓ Pt) :
    sessPrimTightAnsBudget ℓ pq ≤ sessAllPrimCap ℓ pq.1 := by
  rcases pq with ⟨o, _⟩
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · cases grpOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · cases spqrOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega
  · cases curveOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega

/-- **DSL-free `ShortAnsAt` bound for `sessPrimImpl` at `fun pq => sessAllPrimCap ℓ pq.1`.** -/
theorem sessPrimImpl_shortAnsAt_allCap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ pq a, a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) pq a := by
  intro pq a ha
  have hTight := sessPrimImpl_tightShortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam pq a ha
  have hLe := sessPrimTightAnsBudget_le_sessAllPrimCap ℓ pq
  unfold ShortAnsAt at hTight ⊢
  dsimp only at hTight ⊢
  omega

/-- Every `default` fallback value of `instBitCodecSessCod ℓ Pt o` encodes in `≤ 1024` bits
whenever `Pt` encodes in `≤ 512` bits (`0` `ReductionDsl` imports). -/
theorem sessPrimDefault_encode_le_1024 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ 1024 := by
  cases o with
  | sym symOp =>
      cases symOp with
      | sessionKeyPairGen =>
          change (BitCodec.encode (default : PublicKey × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; decide
      | sessionRootCreateChain =>
          change (BitCodec.encode (none : Option (BitVec 256 × BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | chainStep =>
          change (BitCodec.encode (none : Option ((BitVec 256 × BitVec 32) × BitVec 256))).length ≤
            1024
          rw [encode_option_none_len]; decide
      | deriveMsgKeys =>
          change (BitCodec.encode
            (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32)).length ≤ 1024
          rw [encode_prod_len, encode_prod_len, encode_prod_len,
            encode_bitvec_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]
          decide
      | aes256CbcEnc | signalMsgEncode =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | aes256CbcDec =>
          change (BitCodec.encode (none : Option _)).length ≤ 1024
          rw [encode_option_none_len]; decide
      | signalMsgVerifyMac =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
      | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
          change (BitCodec.encode (default : BitVec _)).length ≤ 1024
          rw [encode_bitvec_len]; decide
  | grp grpOp =>
      cases grpOp with
      | ptBase | ptLam | ptDh => exact (hPt default).trans (by decide)
      | ptIsZero | ptEq =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
      | ptEncBytes =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | extractPrfTag =>
          change (BitCodec.encode (default : BitVec 256)).length ≤ 1024
          rw [encode_bitvec_len]; decide
      | rootExpandPrg =>
          change (BitCodec.encode (default : BitVec 256 × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  | spqr spqrOp =>
      cases spqrOp with
      | spqrV1InitOp =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | spqrNegotiateInit =>
          change (BitCodec.encode (false, (none : Option (Option Bytes)))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrBraidSend =>
          change (BitCodec.encode
            (false, (none : Option (Bytes × BitVec 64 × Option (BitVec 64 × BitVec 256) × Bytes)))).length ≤
            1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrBraidRecv =>
          change ([false, false, false] : List Bool).length ≤ 1024
          decide
      | spqrChainFromVn =>
          change (BitCodec.encode (none : Option _)).length ≤ 1024
          rw [encode_option_none_len]; decide
      | spqrChainAddEpoch =>
          change (BitCodec.encode (false, (none : Option _))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrChainNextKey =>
          change (BitCodec.encode
            (false, (none : Option (Bytes × BitVec 32 × BitVec 256)))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | kem768FromSeed =>
          change (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))).length ≤ 1024
          rw [encode_prod_len, encode_prod_len]
          dsimp only
          rw [encode_bv8_list_len]; decide
      | kem768Encaps1 =>
          change (BitCodec.encode (none : Option (Bytes × Bytes × BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768Encaps2 =>
          change (BitCodec.encode (none : Option Bytes)).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768Decaps =>
          change (BitCodec.encode (none : Option (BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768ValidPk =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
  | ptEnc =>
      change (BitCodec.encode (default : PublicKey)).length ≤ 1024
      rw [encode_publicKey_len]; decide
  | ptDec =>
      change (BitCodec.encode (none : Option Pt)).length ≤ 1024
      rw [encode_option_none_len]; decide
  | curve curveOp =>
      cases curveOp <;>
        (change (BitCodec.encode false).length ≤ 1024
         rw [encode_bool_len]; decide)
  | samplePt => exact (hPt default).trans (by decide)

/-- **Unconditional `ShortAnsNonemptyAt` on `sessPrimSpec ℓ Pt`** for any `bPrim ≥ 1024`. -/
theorem shortAnsNonemptyAt_sessPrim_of_ge_1024 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, 1024 ≤ bPrim pq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim := by
  rintro ⟨o, x⟩
  refine ⟨default, ?_⟩
  change ShortAnsAt (sessPrimSpec ℓ Pt) bPrim ⟨o, x⟩ default
  rw [shortAnsAt_sessPrimSigma_iff]
  exact (sessPrimDefault_encode_le_1024 hPt o).trans (hb ⟨o, x⟩)

/-- **Unconditional `ShortAnsNonemptyAt` on `sessPrimSpec ℓ Pt` at `sessAllPrimCap`.** -/
theorem shortAnsNonemptyAt_sessAllPrimCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) :=
  shortAnsNonemptyAt_sessPrim_of_ge_1024 hPt (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)

/-- Scalar answer bit-cap ceiling on `Fig8G Pt ℓ` and `Fig8DFG Pt ℓ` along `q` queries at `n_red`. -/
@[expose] def sessFig8AnsMax (ℓ q n_red : ℕ) : ℕ :=
  2 * n_red + 48 * ℓ + 2 ^ 28 * (q + 2) + 2 ^ 26

/-- Scalar answer bit-cap ceiling on `FsG Pt ℓ` along `q` queries at `n_red`. -/
@[expose] def sessFsAnsMax (ℓ q n_red : ℕ) : ℕ :=
  2 * n_red + 48 * ℓ + 2 ^ 26 * (q + 2) + 2 ^ 26

/-- `n`-independent scalar answer bit-cap ceiling on `FsPubG Pt ℓ` along `q` queries. -/
@[expose] def sessPubAnsMax (ℓ q : ℕ) : ℕ :=
  48 * ℓ + 2 ^ 26 * (q + 2) + 2 ^ 25

/-- `n`-independent scalar answer bit-cap ceiling on `SlotG Pt ℓ`. -/
@[expose] def sessSlotAnsMax (ℓ : ℕ) : ℕ :=
  48 * ℓ + 2 ^ 24

/-- Per-tag encoded answer bit-length cap on `Fig8G Pt ℓ` (`rfl`-matching `LinkSlices.fig8AnsCap`):
`.tr`/`.ch` are `n`-independent `48 * ℓ + 2 ^ 25 + 2 ^ 16`, `.dl`/`.ij` are
`2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16`, and `.cr` is `2 ^ 28 * (q + 2)`. -/
@[expose] def sessFig8AnsCap (ℓ q n_red : ℕ) {Pt : Type} : (Fig8G Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl _)) => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inl (.inl (.inr _)) | .inl (.inr _) => 2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inr _ => 2 ^ 28 * (q + 2)

/-- Per-tag encoded answer bit-length cap on `Fig8DFG Pt ℓ` (`rfl`-matching `LinkSlices.fig8DFAnsCap`):
`.tr`/`.ch` are `48 * ℓ + 2 ^ 25 + 2 ^ 16`, `.dl`/`.ij`/`.df` are
`2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16`, and `.cr` is `2 ^ 28 * (q + 2)`. -/
@[expose] def sessFig8DFAnsCap (ℓ q n_red : ℕ) {Pt : Type} : (Fig8DFG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inl (.inr _) => 2 ^ 28 * (q + 2)
  | _ => 2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16

/-- Per-tag encoded answer bit-length cap on `FsG Pt ℓ` (`rfl`-matching `LinkSlices.fsAnsCap`):
`.tr`/`.ch` are `48 * ℓ + 2 ^ 25`, `.cs` is `2 ^ 12`, `.cr` is `2 ^ 25 * (fsQ q + 1)`, and
`.dl`/`.ij` are `2 * n_red + 48 * ℓ + 2 ^ 25`. -/
@[expose] def sessFsAnsCap (ℓ q n_red : ℕ) {Pt : Type} : (FsG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 25
  | .inl (.inl (.inl (.inr _))) => 2 ^ 12
  | .inl (.inl (.inr _)) => 2 ^ 25 * (fsQ q + 1)
  | _ => 2 * n_red + 48 * ℓ + 2 ^ 25

/-- Per-tag `n`-independent encoded answer bit-length cap on `FsPubG Pt ℓ`, matching
`FsCodeDefs.fsPubAnsCap` (`48 * ℓ + 2 ^ 24` on `.tr`/`.ch`, `2 ^ 12` on `.cs`,
`2 ^ 25 * (fsQ q + 1)` on `.cr`, and `9 * ℓ + 2 ^ 12` on `.dl`/`.ij`). -/
@[expose] def sessPubAnsCap (ℓ q : ℕ) {Pt : Type} : (FsPubG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 24
  | .inl (.inl (.inl (.inr _))) => 2 ^ 12
  | .inl (.inl (.inr _)) => 2 ^ 25 * (fsQ q + 1)
  | _ => 9 * ℓ + 2 ^ 12

/-- Per-tag `n`-independent encoded answer bit-length cap on `SlotG Pt ℓ`, matching
`FsCodeDefs.fsSlotAnsCap` (`48 * ℓ + 2 ^ 23` on `.inl`, `9 * ℓ + 2 ^ 12` on `.inr`). -/
@[expose] def sessSlotAnsCap (ℓ : ℕ) {Pt : Type} : (SlotG Pt ℓ).Domain → ℕ
  | .inl _ => 48 * ℓ + 2 ^ 23
  | .inr _ => 9 * ℓ + 2 ^ 12

theorem sessFig8AnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8G Pt ℓ).Domain) :
    sessFig8AnsCap ℓ q n_red gq ≤ sessFig8AnsMax ℓ q n_red := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessFig8AnsCap, sessFig8AnsMax]; omega)

theorem sessFig8DFAnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8DFG Pt ℓ).Domain) :
    sessFig8DFAnsCap ℓ q n_red gq ≤ sessFig8AnsMax ℓ q n_red := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFig8DFAnsCap, sessFig8AnsMax]; omega)

theorem sessFsAnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (FsG Pt ℓ).Domain) :
    sessFsAnsCap ℓ q n_red gq ≤ sessFsAnsMax ℓ q n_red := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFsAnsCap, sessFsAnsMax]; omega)

theorem sessPubAnsCap_le_max (ℓ q : ℕ) {Pt : Type} (gq : (FsPubG Pt ℓ).Domain) :
    sessPubAnsCap ℓ q gq ≤ sessPubAnsMax ℓ q := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessPubAnsCap, sessPubAnsMax]; omega)

theorem sessSlotAnsCap_le_max (ℓ : ℕ) {Pt : Type} (gq : (SlotG Pt ℓ).Domain) :
    sessSlotAnsCap ℓ gq ≤ sessSlotAnsMax ℓ := by
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap, sessSlotAnsMax]; omega)

theorem sessFig8AnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8G Pt ℓ).Domain) :
    1 ≤ sessFig8AnsCap ℓ q n_red gq := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessFig8AnsCap]; omega)

theorem sessFig8DFAnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8DFG Pt ℓ).Domain) :
    1 ≤ sessFig8DFAnsCap ℓ q n_red gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFig8DFAnsCap]; omega)

theorem sessFsAnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (FsG Pt ℓ).Domain) :
    1 ≤ sessFsAnsCap ℓ q n_red gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFsAnsCap]; omega)

theorem sessPubAnsCap_pos (ℓ q : ℕ) {Pt : Type} (gq : (FsPubG Pt ℓ).Domain) :
    1 ≤ sessPubAnsCap ℓ q gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessPubAnsCap]; omega)

theorem sessSlotAnsCap_pos (ℓ : ℕ) {Pt : Type} (gq : (SlotG Pt ℓ).Domain) :
    1 ≤ sessSlotAnsCap ℓ gq := by
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap]; omega)

/-- `n`-independent honest `.transmit`/`.chall` ciphertext bit-cap (`128 * ℓ + 2 ^ 27`, definitionally
equal to `ChainLink.sessionRefuseCtCap ℓ`). -/
@[expose] def sessRefuseCtCap (ℓ : ℕ) : ℕ :=
  128 * ℓ + 2 ^ 27

/-- `n`-independent send-query (`.tr`/`.ch`/`.enc`) bit-caps (`rfl`-matching `LinkSlices`). -/
@[expose] def sessSendMaxF8 (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20
@[expose] def sessSendMaxFs (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 ^ 16
@[expose] def sessSendMaxPub (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 * 2 ^ 16
@[expose] def sessSendMaxSlot (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16

/-- Intermediate and leaf game query bit-caps at Session wire bound `n_red` (`n` in L2, `nIO` in L3). -/
@[expose] def sessQueryMaxF8 (ℓ n_red : ℕ) : ℕ := 2 * n_red + 36 * ℓ + 2 ^ 22
@[expose] def sessQueryMaxFs (ℓ n_red : ℕ) : ℕ := 2 * n_red + 36 * ℓ + 2 ^ 22 + 2 ^ 16
@[expose] def sessQueryMaxPub (ℓ n_red : ℕ) : ℕ := 4 * n_red + 72 * ℓ + 2 ^ 24
@[expose] def sessQueryMaxSlot (ℓ n_red : ℕ) : ℕ := 4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16
@[expose] def sessQueryMaxWire (ℓ n_red : ℕ) : ℕ := 4 * n_red + 80 * ℓ + 2 ^ 25
@[expose] def sessQueryMaxPtPrf : ℕ := 512
@[expose] def sessQueryMaxCka : ℕ := 516
@[expose] def sessQueryMaxPrng : ℕ := 1024
@[expose] def sessQueryMaxSaltPrf : ℕ := 512

/-! ### DSL-Free Intermediate Game Query Predicates (`sess*QPred`) & FS Hybrid Hop Bound -/

@[expose] def fig8QueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (Fig8G Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl _))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n_red

@[expose] def fig8EqualPubChall {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => m0.1 = m1.1
  | _ => True

@[expose] def fig8NatFit60 {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inr (_, c))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inl (.inr (_, c)) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | _ => True

/-- DSL-free `Fig8G` query predicate (`fig8QueryFit` ∧ `fig8EqualPubChall` ∧ `fig8NatFit60`). -/
@[expose] def sessFig8QPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (Fig8G Pt ℓ).Domain) : Prop :=
  fig8QueryFit ℓ n_red q ∧ fig8EqualPubChall q ∧ fig8NatFit60 q

@[expose] def fig8DFQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (Fig8DFG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n_red

@[expose] def fig8DFNatFit60 {Pt : Type} {ℓ : ℕ} : (Fig8DFG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, c)))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inl (.inl (.inr (_, c))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inr (_, c1, c2) => (c1.1.1 < 2 ^ 60 ∧ c1.2.1 < 2 ^ 60) ∧ (c2.1.1 < 2 ^ 60 ∧ c2.2.1 < 2 ^ 60)
  | _ => True

/-- DSL-free `Fig8DFG` query predicate (`fig8DFQueryFit` ∧ `fig8DFNatFit60`). -/
@[expose] def sessFig8DFQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (Fig8DFG Pt ℓ).Domain) : Prop :=
  fig8DFQueryFit ℓ n_red q ∧ fig8DFNatFit60 q

@[expose] def fsQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxFs ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxFs ℓ n_red

@[expose] def fsNatFit60 {Pt : Type} {ℓ : ℕ} : (FsG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (h, _))))) => h.1 < 2 ^ 60
  | .inl (.inl (.inl (.inl (.inr (h, _))))) => h.1 < 2 ^ 60
  | .inl (.inr (h, c)) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | .inr (h, c) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | _ => True

/-- DSL-free `FsG` query predicate (`fsQueryFit` ∧ `fsNatFit60`). -/
@[expose] def sessFsQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (FsG Pt ℓ).Domain) : Prop :=
  fsQueryFit ℓ n_red q ∧ fsNatFit60 q

@[expose] def pubQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsPubG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxPub ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxPub ℓ n_red

@[expose] def pubNatFit60 {Pt : Type} {ℓ : ℕ} : (FsPubG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (a, _))))) => a.1.1 < 2 ^ 60
  | .inl (.inl (.inl (.inl (.inr (a, _))))) => a.1.1 < 2 ^ 60
  | .inl (.inr (a, c)) => a.1.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | .inr (a, c) => a.1.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | _ => True

/-- Component-pair length bound on `FsPubG` `.dl`/`.ij` queries `(a, c)`: since `pubRed` extracts
`a.2 = lPubOf c.2` from incoming `FsG` queries of length `≤ sessQueryMaxFs ℓ n_red`, `a` and `c`
each stay `≤ 2 * n_red + ...` individually (avoiding `4 * n_red` blowup in downstream `multiRed`). -/
@[expose] def pubPairFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsPubG Pt ℓ).Domain → Prop
  | .inl (.inr (a, c)) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | .inr (a, c) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | _ => True

/-- DSL-free `FsPubG` query predicate (`pubQueryFit` ∧ `pubNatFit60` ∧ `pubPairFit`). -/
@[expose] def sessPubQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (FsPubG Pt ℓ).Domain) : Prop :=
  pubQueryFit ℓ n_red q ∧ pubNatFit60 q ∧ pubPairFit ℓ n_red q

@[expose] def slotQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (SlotG Pt ℓ).Domain → Prop
  | q@(.inl _) => (BitCodec.encode q).length ≤ sessSendMaxSlot ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxSlot ℓ n_red

@[expose] def slotNatFit60 {Pt : Type} {ℓ : ℕ} : (SlotG Pt ℓ).Domain → Prop
  | .inl (a, _) => a.1 < 2 ^ 60 ∧ a.2.1.1 < 2 ^ 60
  | .inr (a, _) => a.1 < 2 ^ 60 ∧ a.2.1.1 < 2 ^ 60

/-- Component-pair length bound on `SlotG` `.dec (a, c)` queries: `a` and `c` each stay
`≤ 2 * n_red + ...` individually (propagated from `pubPairFit` by `multiRed` and preserved by
`slotSaltRed` / `slotWireRed`). -/
@[expose] def slotPairFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (SlotG Pt ℓ).Domain → Prop
  | .inr (a, c) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | .inl _ => True

/-- DSL-free `SlotG` query predicate (`slotQueryFit` ∧ `slotNatFit60` ∧ `slotPairFit`). -/
@[expose] def sessSlotQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (SlotG Pt ℓ).Domain) : Prop :=
  slotQueryFit ℓ n_red q ∧ slotNatFit60 q ∧ slotPairFit ℓ n_red q

theorem sessFsQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (FsG Pt ℓ).Domain} (h : sessFsQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxFs ℓ n_red := by
  have h1 := h.1
  rcases q with ((((_ | _) | _) | _) | _) | _ <;>
    (simp only [fsQueryFit, sessSendMaxFs, sessQueryMaxFs] at h1 ⊢; omega)

theorem sessPubQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (FsPubG Pt ℓ).Domain} (h : sessPubQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxPub ℓ n_red := by
  have h1 := h.1
  rcases q with ((((_ | _) | _) | _) | _) | _ <;>
    (simp only [pubQueryFit, sessSendMaxPub, sessQueryMaxPub] at h1 ⊢; omega)

theorem sessSlotQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (SlotG Pt ℓ).Domain} (h : sessSlotQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxSlot ℓ n_red := by
  have h1 := h.1
  rcases q with _ | _ <;>
    (simp only [slotQueryFit, sessSendMaxSlot, sessQueryMaxSlot] at h1 ⊢; omega)

/-- Every FS-AEAD hybrid hop index `slotToHybridHopIndex qR j` (`j < fsSlotCount qR`) satisfies
`< 2 * (qR + maxForwardJumps + 2)`. -/
theorem slotToHybridHopIndex_lt_fsHopBound {qR j : ℕ} (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j < 2 * (qR + maxForwardJumps + 2) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold fsSlotCount slotToHybridHopIndex at *
  split_ifs at * <;> omega

/-! ### Per-Layer Phase Time Budgets (`sessPhaseTime*`) -/

/-- Parametric 1-stage Session phase time budget with linear wire slope
`k_io * (qF + 1) * (n_red + 1)`. -/
@[expose] def sessPhaseTimeK (k_io ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    k_io * (qF + 1) * (n_red + 1) + 1024

/-- Standard 1-stage Session phase time budget (`s1`, `s3`, `s4`: `1024 * (qF + 1) * (n_red + 1)`
linear wire slope, `8 * 2 ^ 40 * (q + 3) ^ 2` state-scan quadratic slack, and
`2 ^ 24 * (q + 2) * (ℓ + 1)` SPQR/message-length slack). -/
@[expose] def sessPhaseTimeStd (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1024 * (qF + 1) * (n_red + 1) + 1024

/-- `pubRed` (`s2`) 1-stage phase time budget (`830 * (qF + 1) * (n_red + 1)` linear wire slope). -/
@[expose] def sessPhaseTimePub (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    830 * (qF + 1) * (n_red + 1) + 1024

/-- `multiRed` / `multiRedAuth` (`s2`) shared-fuel 2-stage phase time budget
(`1100 * (qF + 1) * (n_red + 1)` linear wire slope on `tInit + qF * max tPre tPost + tRes + tCD + tFin`). -/
@[expose] def sessPhaseTimeMulti (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1100 * (qF + 1) * (n_red + 1) + 1024

/-- `slotSaltRed` / `lSaltRed` / `slotWireRed` / `lWireRed` (`s2`) 1-stage phase time budget
(`1030 * (qF + 1) * (n_red + 1)` linear wire slope, strictly above `ramQueryIOK = 1024`). -/
@[expose] def sessPhaseTimeSlot (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1030 * (qF + 1) * (n_red + 1) + 1024

/-- `prgRedZero` / `prgRedAuth` (`s2` leaf at depth 6) 2-stage phase time budget
(`2048 * (qF + 1) * (n_red + 1)` linear wire slope). -/
@[expose] def sessPhaseTimePrg2 (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    2048 * (qF + 1) * (n_red + 1) + 2048

/-- Every game query emitted by `oa : OracleComp (unifSpec + G) α` satisfies `qPred` and encodes in
`≤ n` bits. -/
@[expose] def AllGameQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι} [BitCodec G.Domain]
    (n : ℕ) (qPred : G.Domain → Prop) {α : Type} (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ rec => match q with
      | .inl _ => ∀ r, rec r
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n ∧ ∀ a, rec a)
    oa

/-- Replace a 1-stage transducer's outer fuel fields with tight constant fuels `(tInit, tStep, tFin)`
(`tStepK = []`), keeping `(r, initP, handleP, finishP)` identical. -/
@[expose] def tighten1 (R : OracleRAMTransducer) (tInit tStep tFin : ℕ) : OracleRAMTransducer where
  r := R.r
  initP := R.initP
  handleP := R.handleP
  finishP := R.finishP
  tInit := tInit
  tStep := tStep
  tFin := tFin
  tStepK := []

/-- Replace a 2-stage transducer's outer fuel fields with tight constant fuels
`(tInit, tPre, tRes, tPost, tCD, tFin)` (`tPreK = []`, `tPostK = []`). -/
@[expose] def tighten2 (R : TwoStageRAMTransducer)
    (tInit tPre tRes tPost tCD tFin : ℕ) : TwoStageRAMTransducer where
  r := R.r
  initP := R.initP
  handlePreP := R.handlePreP
  chDoneP := R.chDoneP
  resumeP := R.resumeP
  handlePostP := R.handlePostP
  finishP := R.finishP
  tInit := tInit
  tPre := tPre
  tCD := tCD
  tRes := tRes
  tPost := tPost
  tFin := tFin
  tPreK := []
  tPostK := []

/-- Validated Session phase specification for a 1-stage assumption transducer `R` (`runAdv`) from
source game `G_in` (`ansG_in`, query cap `n_in`, query predicate `qPredIn`) into
`sessPrimSpec ℓ Pt + G_out` (`ansG_out`, query cap `n_out`, query predicate `qPredOut`). -/
structure SessAdv1Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (In aIn : Type) [BitCodec In] [BitCodec aIn]
    (dA : aIn) (paMode : PassAInMode)
    (w n_red qF qOut c_map tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : OracleRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (qPredOut : G_out.Domain → Prop := fun _ => True)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop := fun _ _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen : R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42
  hQOutSem :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : aIn → OracleComp (unifSpec + G_in) Bool),
      (∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qF) →
      (∀ a, AllGameQueriesWhere n_in qPredIn (A a)) →
      ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
            (simulateQ (simPrimAdv primImpl G_out)
              (R.evalKernel w RAMMacros.none (advWire ℓ Pt G_out (gameOf G_in) dIn dA) A x qF)))
          (fun q => q.isRight = true) qOut
  hPhases :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
      (Inv : In → ℕ → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tStep ≤ stepFuel w R.tStep R.tStepK (gameOf G_in) gq) ∧
      tFin ≤ R.tFin ∧
      tInit + qF * tStep + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.initP tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ =>
            (match paMode with
              | .unitAIn => BitCodec.encode ((nativeWire dA).decodeOut aBits) = []
              | .slotAIn aLen =>
                  aBits.length = aLen ∧ aBits = BitCodec.encode ((nativeWire dA).decodeOut aBits)) ∧
            Inv x qF snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
           (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.initP tInit
           (ansBudgetSum bPrim ansG_out)
           (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
           R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
          Inv x (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handleP tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
                Inv x fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handleP tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
          Inv x fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.finishP tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.finishP tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.finishP tFin Q_fin snap [b]))

/-- Validated Session phase specification for a 2-stage assumption transducer `R` (`runAdv2`:
`multiRed`, `multiRedAuth`), using shared pre/post fuel `tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget`. -/
structure SessAdv2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF qOut c_map tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : TwoStageRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (qPredOut : G_out.Domain → Prop := fun _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits :
    ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
      ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen :
    R.initP.length + R.handlePreP.length + R.resumeP.length +
      R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ 2 ^ 42
  hQOutSem :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP (A ()) (fun q => q.isRight = true) qF →
      AllGameQueriesWhere n_in qPredIn (A ()) →
      ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
        let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
            (simulateQ (simPrimAdv primImpl G_out)
              (R.eval1Kernel w RAMMacros.none ws A x qF >>=
                fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
          (fun q => q.isRight = true) qOut
  hPhases :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
      (InvPre : In → ℕ → RAMSnapshot R.r → Prop)
      (InvPost : In → ℕ → RAMSnapshot R.r → Prop)
      (InvFin : In → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq) ∧
      tRes ≤ R.tRes ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq) ∧
      tCD ≤ R.tCD ∧
      tFin ≤ R.tFin ∧
      tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.qGame ≤ 4 ∧ Q_pre.qGame ≤ 2 ∧ Q_res.qGame ≤ 2 ∧
      Q_post.qGame ≤ 2 ∧ Q_cd.qGame ≤ 4 ∧ Q_fin.qGame ≤ 4 ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
      Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.initP tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap₀ => InvPre x qF snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
           (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.initP tInit
           (ansBudgetSum bPrim ansG_out)
           (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
           R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
        (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
          InvPre x (fuel₁' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePreP tPre Q_pre.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                match outBits with
                | true :: _ =>
                    RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.resumeP tRes Q_res.qTotal
                      (bankSz w) (ansBudgetSum bPrim ansG_out)
                      (fun s => ∀ a ∈ s, a < bankSz w)
                      (fun respBits snap₁ =>
                        respBits.length ≤ ansG_in gq ∧
                        BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                          BitCodec.encode gq ++ respBits ∧
                        InvPost x qF snap₁)
                      snap' [] ∧
                    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
                      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.resumeP tRes
                      (ansBudgetSum bPrim ansG_out) snap' [] ∧
                    StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
                      R.resumeP tRes Q_res snap' []
                | false :: respBits =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPre x fuel₁' snap'
                | [] =>
                    ([] : List Bool).length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ∧
                    InvPre x fuel₁' snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handlePreP tPre
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
        (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
          InvPost x (fuel₂' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePostP tPost Q_post.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                InvPost x fuel₂' snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.handlePostP tPost
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
        (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
          InvPre x fuel₁ snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.chDoneP tCD Q_cd.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ snap' => InvFin x snap') snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.chDoneP tCD
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.chDoneP tCD Q_cd snap [b]) ∧
        (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
        (∀ (snap : RAMSnapshot R.r),
          InvFin x snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.finishP tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) R.finishP tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
              R.finishP tFin Q_fin snap [b]))

/-- Validated Session phase specification for a 1-stage PRG distinguisher `R` (`runCoin`:
`hop2PrgRedK`, `epoch0Red`, `uniformStartRed`). -/
structure SessCoin1Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF c_map tBudget : ℕ) (R : OracleRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop := fun _ _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen : R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42
  hPhases :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
      (Inv : In → ℕ → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tStep ≤ stepFuel w R.tStep R.tStepK (gameOf G_in) gq) ∧
      tFin ≤ R.tFin ∧
      tInit + qF * tStep + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.initP tInit Q_init.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap₀ => Inv x qF snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
           (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
             qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
           R.initP tInit bPrim (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
           R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
          Inv x (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handleP tStep Q_step.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
                Inv x fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.handleP tStep bPrim snap (BitCodec.encode gq) ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
          Inv x fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.finishP tFin Q_fin.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.finishP tFin bPrim snap [b] ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.finishP tFin Q_fin snap [b]))

/-- Validated Session phase specification for a 2-stage PRG distinguisher `R` (`runCoin2`:
`prgRedZero`, `prgRedAuth`). -/
structure SessCoin2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF c_map tBudget : ℕ) (R : TwoStageRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits :
    ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
      ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen :
    R.initP.length + R.handlePreP.length + R.resumeP.length +
      R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ 2 ^ 42
  hPhases :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
      (InvPre : In → ℕ → RAMSnapshot R.r → Prop)
      (InvPost : In → ℕ → RAMSnapshot R.r → Prop)
      (InvFin : In → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq) ∧
      tRes ≤ R.tRes ∧
      (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq) ∧
      tCD ≤ R.tCD ∧
      tFin ≤ R.tFin ∧
      tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
      Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.initP tInit Q_init.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap₀ => InvPre x qF snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
           (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
             qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
           R.initP tInit bPrim (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
         CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
           R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
        (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r),
          InvPre x (fuel₁' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handlePreP tPre Q_pre.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                match outBits with
                | true :: _ =>
                    RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.resumeP tRes Q_res.qPrim
                      (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
                      (fun respBits snap₁ =>
                        respBits.length ≤ ansG_in gq ∧
                        BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                          BitCodec.encode gq ++ respBits ∧
                        InvPost x qF snap₁)
                      snap' [] ∧
                    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
                      (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                        qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
                      R.resumeP tRes bPrim snap' [] ∧
                    CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
                      R.resumeP tRes Q_res snap' []
                | false :: respBits =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPre x fuel₁' snap'
                | [] =>
                    ([] : List Bool).length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ∧
                    InvPre x fuel₁' snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.handlePreP tPre bPrim snap (BitCodec.encode gq) ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
        (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r),
          InvPost x (fuel₂' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handlePostP tPost Q_post.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                InvPost x fuel₂' snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.handlePostP tPost bPrim snap (BitCodec.encode gq) ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
        (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
          InvPre x fuel₁ snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.chDoneP tCD Q_cd.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ snap' => InvFin x snap') snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.chDoneP tCD bPrim snap [b] ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.chDoneP tCD Q_cd snap [b]) ∧
        (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
        (∀ (snap : RAMSnapshot R.r),
          InvFin x snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.finishP tFin Q_fin.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
                qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R.finishP tFin bPrim snap [b] ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
              R.finishP tFin Q_fin snap [b]))

/-- **Complete 34-reduction phase-spec bundle (`SessionRedsPhaseSpecs`)** on an `(idA, idB)`-independent
`D : SessionRAMReds` at `(ℓ, w, n_red, qep, q)` (`n_red = n` in L2, `n_red = nIO` in L3/Main).
Uses per-tag `sess*AnsCap`, DSL-free `sess*QPred`, `sessAllPrimCap ℓ` (via `bPrim`), per-layer
`sessPhaseTime*` budgets, and exact headline index admissibility guards across `s1`–`s4`. -/
structure SessionRedsPhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (D : SessionRAMReds)
    (nAns_sess : ℕ := sessionGameAnsBound ℓ qep n_red)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  spkLeakRedU :
    SessAdv1Spec ℓ Pt (PtPrfG Pt) (PtPrfG Pt)
      ptPrfAnsBudget sessQueryMaxPtPrf
      ptPrfAnsBudget sessQueryMaxPtPrf
      Unit (BitVec 256) (0 : BitVec 256) (.slotAIn 256)
      w n_red (q + 1) (q + 1) (spkLeakRedUBudgetN q)
      (sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red)
      primImpl D.spk.spkLeakRedU (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  challSim :
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.fig8.challSim
      (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True) bPrim
  privRedB : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.privRedB i)
      (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True) bPrim
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redCKAAuth tL)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (PrngG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redPRNGAuth tL t)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      j ≤ q →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redFSAuth stage la j tL t)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redCKAPriv tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redCKAPrivU tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (PrngG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2)))
      (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redPRNGPriv tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redFSPriv : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redFSPriv i)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  redFSPrivCoin : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.fig8.redFSPrivCoin i)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  pubRed :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl D.fs.pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True) bPrim
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      (D.fs.prgRedZero m) (sessPubQPred ℓ n_red) bPrim
  multiRed : ∀ la : Bool,
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (D.fs.multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (D.fs.slotSaltRed m)
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim
  lSaltRed :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl D.fs.lSaltRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (D.fs.slotWireRed m)
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim
  lWireRed :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl D.fs.lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      (D.fs.prgRedAuth m) (sessPubQPred ℓ n_red) bPrim
  multiRedAuth : ∀ la : Bool,
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (D.fs.multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim
  simFig8 :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ)
      (fun _ => nAns_sess) n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  simDeliverForge :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ)
      (fun _ => nAns_sess) n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  epoch0Red :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  uniformStartRed :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  challSimDF :
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (Fig8DFG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.challSimDF
      (sessFig8DFQPred ℓ n_red) (sessFig8DFQPred ℓ n_red) (fun _ _ => True) bPrim
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs stage la j tL t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka_u tL par)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng_u tL par t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      j < q →
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs_u stage la j tL par t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim

/-! ### Witness-First Real-Hook `X25519Pt` Satisfiability for `SessionRedsPhaseSpecs` -/

section PhaseSpecWitnesses

/-- Encode-after-decode round-trip on any `256`-bit list via `BitCodec (BitVec 256)`. -/
theorem encode_decodeOut_bv256 {bs : List Bool} (hbs : bs.length = 256) :
    BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut bs) = bs := by
  have hlt : ¬ bs.length < 256 := by omega
  have htake : bs.take 256 = bs := List.take_of_length_le (by omega)
  have hdrop : bs.drop 256 = [] := List.drop_eq_nil_of_le (by omega)
  dsimp only [nativeWire, MainSecurity.WireCodec.decodeOut, BitCodec.decode, instBitCodecBitVec,
    decodeBitVec]
  simp only [hlt, ↓reduceIte, htake, hdrop]
  let v := BitVec.ofNat 256 (bitsToNat bs)
  have hv_lt : bitsToNat bs < 2 ^ 256 := by
    simpa [hbs] using bitsToNat_lt_two_pow bs
  have hdec := lawfulBitCodec_bitVec 256 v []
  rw [List.append_nil] at hdec
  have hlenV : (BitCodec.encode v).length = 256 := encode_bitVec_length v
  have hltV : ¬ (BitCodec.encode v).length < 256 := by omega
  dsimp only [BitCodec.decode, instBitCodecBitVec] at hdec
  simp only [hltV, ↓reduceIte] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  have hInj : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
      bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hl _; exact (List.length_eq_zero_iff.1 hl.symm).symm
    | cons b₁ t₁ ih =>
        intro l₂ hl heq
        cases l₂ with
        | nil => simp at hl
        | cons b₂ t₂ =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp [bitsToNat] at heq ⊢ <;> omega
            subst hb
            have ht : bitsToNat t₁ = bitsToNat t₂ := by
              cases b₁ <;> simp [bitsToNat] at heq <;> omega
            rw [ih t₂ hl ht]
  apply hInj _ _ (hlenV.trans hbs.symm)
  have hTakeV : (BitCodec.encode v).take 256 = BitCodec.encode v :=
    List.take_of_length_le (by omega)
  rw [hTakeV] at hdec
  have hValEq : (BitVec.ofNat 256 (bitsToNat (BitCodec.encode v))).toNat = v.toNat :=
    congrArg BitVec.toNat hdec.1
  have hv_enc_lt : bitsToNat (BitCodec.encode v) < 2 ^ 256 := by
    simpa [hlenV] using bitsToNat_lt_two_pow (BitCodec.encode v)
  simp only [v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hv_enc_lt] at hValEq
  exact hValEq

/-- Structural `[false] ↦ none` round-trip certificate across `Option`-valued game specs
(`SessG`, `Fig8G`, `Fig8DFG`, `FsG`, `FsPubG`, `SlotG`). -/
class FalseAnsGame {ι : Type} (G : OracleSpec ι) [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G] : Prop where
  sigma_false : ∀ gq : G.Domain,
    BitCodec.encode (⟨gq, (gameOf G).decR gq [false]⟩ : Σ q', G.Range q') =
      BitCodec.encode gq ++ [false]

instance instFalseAnsGameSingle {Q R : Type} [BitCodec Q] [BitCodec R] :
    FalseAnsGame (Q →ₒ Option R) where
  sigma_false _ := rfl

instance instFalseAnsGameAdd {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)] [OracleRangeCodec G₁]
    [BitCodec G₂.Domain] [BitCodec (Σ q : G₂.Domain, G₂.Range q)] [OracleRangeCodec G₂]
    [FalseAnsGame G₁] [FalseAnsGame G₂] :
    FalseAnsGame (G₁ + G₂) where
  sigma_false
    | .inl q₁ => by
        change false :: BitCodec.encode (⟨q₁, (gameOf G₁).decR q₁ [false]⟩ : Σ q', G₁.Range q') =
          (false :: BitCodec.encode q₁) ++ [false]
        rw [FalseAnsGame.sigma_false (G := G₁) q₁]; rfl
    | .inr q₂ => by
        change true :: BitCodec.encode (⟨q₂, (gameOf G₂).decR q₂ [false]⟩ : Σ q', G₂.Range q') =
          (true :: BitCodec.encode q₂) ++ [false]
        rw [FalseAnsGame.sigma_false (G := G₂) q₂]; rfl

private def witEmptyProg : RAMProgram 6 :=
  [ .const 0 0, .const 1 0, .halt 0 1 ]

private def witFalse1Prog : RAMProgram 6 :=
  [ .const 0 0, .const 1 0, .store 0 1, .const 1 1, .halt 0 1 ]

private def witFalse2Prog : RAMProgram 6 :=
  [ .const 0 0, .const 1 0, .store 0 1, .const 1 2, .halt 0 1 ]

private def witBv256Prog : RAMProgram 6 :=
  [ .const 0 0, .const 1 256, .halt 0 1 ]

private def witQSpec0 : PhaseQSpec :=
  { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }

private def witCoinQSpec0 : CoinPhaseQSpec :=
  { qPrim := 0, bPrimWords := 512, wPrimExtra := 0 }

private def witInv (w : ℕ) (snap : RAMSnapshot 6) : Prop :=
  ∀ a ∈ snap.touched, a < bankSz w

private theorem unpackWords_zero_word_1 {w : ℕ} (hw : 64 ≤ w) (m : ℕ → ℕ) (hm0 : m 0 = 0) :
    unpackWords w m 0 1 = [false] := by
  have hw0 : 0 < w := by omega
  have hwf : wordsFor w 1 = 1 := by
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    rw [Nat.add_sub_cancel_left]
    exact Nat.div_self hw0
  unfold unpackWords
  rw [hwf, List.range_one, List.flatMap_singleton, Nat.add_zero, hm0]
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  simp [wordBits]

private theorem unpackWords_zero_word_2 {w : ℕ} (hw : 64 ≤ w) (m : ℕ → ℕ) (hm0 : m 0 = 0) :
    unpackWords w m 0 2 = [false, false] := by
  have hw0 : 0 < w := by omega
  have hwf : wordsFor w 2 = 1 := by
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    have h2 : 2 + w - 1 = 1 + w := by omega
    rw [h2, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
  unfold unpackWords
  rw [hwf, List.range_one, List.flatMap_singleton, Nat.add_zero, hm0]
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
  simp [wordBits]

private theorem witProg_bits_le (p : RAMProgram 6) (hp : p = witEmptyProg ∨ p = witFalse1Prog ∨
    p = witFalse2Prog ∨ p = witBv256Prog) :
    ramProgramBits p ≤ 1024 := by
  have h6 : natFieldBits 6 ≤ 8 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 3) (by decide)) (by decide)
  have h5 : natFieldBits 5 ≤ 8 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 3) (by decide)) (by decide)
  have h3 : natFieldBits 3 ≤ 6 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 2) (by decide)) (by decide)
  have h2 : natFieldBits 2 ≤ 6 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 2) (by decide)) (by decide)
  have h1 : natFieldBits 1 ≤ 4 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 1) (by decide)) (by decide)
  have h0 : natFieldBits 0 ≤ 2 :=
    natFieldBits_le_of_lt_pow (k := 0) (by decide)
  have h256 : natFieldBits 256 ≤ 20 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 9) (by decide)) (by decide)
  rcases hp with rfl | rfl | rfl | rfl <;>
    (simp only [ramProgramBits, witEmptyProg, witFalse1Prog, witFalse2Prog, witBv256Prog,
       ramInstrBits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
       List.length_nil, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd]
     omega)

private theorem witEmptyProg_run {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (ansB : W.Domain → ℕ)
    (qBufP : ℕ → List Bool → Prop)
    (snap : RAMSnapshot 6) (bs : List Bool)
    (hInv : witInv w snap) (hBsWords : 1 + wordsFor w bs.length ≤ bankSz w)
    (hFitBs : Fits w bs.length) :
    RAMPhaseHaltsStepAt W w witEmptyProg 8 0 (bankSz w) ansB
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun out snap' => out = [] ∧ witInv w snap') snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufP witEmptyProg 8 ansB snap bs ∧
    (∃ snap', evalRAMPhase (spec := W) w RAMMacros.none witEmptyProg 8 snap bs =
      pure ([], snap')) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq
  have hB4 := G_geom.bank_ge_four
  have hPackEq : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
  have hFitWords : Fits w ((packBits w bs).length + 1) := by
    rw [hPackEq]; unfold Fits; omega
  let c₀ : RAMCfg 6 :=
    RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩
      0 0 (snap.touched ∪ Finset.range ((packBits w bs).length + 1))
  have hLoad : ramLoad w snap bs = some c₀ := by
    unfold ramLoad; simp [hFitBs, hFitWords, c₀]
  have hTc₀ : ∀ a ∈ c₀.touched, a < bankSz w := by
    intro a ha
    rcases Finset.mem_union.1 ha with haS | haR
    · exact hInv a haS
    · rw [Finset.mem_range, hPackEq] at haR; omega
  have hCard₀ : c₀.touched.card ≤ bankSz w :=
    le_trans (Finset.card_le_card (fun a ha => Finset.mem_range.2 (hTc₀ a ha)))
      (by rw [Finset.card_range])
  let d₁ := c₀.data.set 0 0
  let d₂ := d₁.set 1 0
  let c₁ := RAMCfg.mk 1 d₁ 1 0 c₀.touched
  let c₂ := RAMCfg.mk 2 d₂ 2 0 c₀.touched
  let c₃ := RAMCfg.mk 2 d₂ 3 0 c₀.touched
  have h01 : d₂.regs 0 = 0 := by simp [d₂, d₁, MainSecurity.RAMData.set]
  have h11 : d₂.regs 1 = 0 := by simp [d₂, d₁, MainSecurity.RAMData.set]
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none 8 witEmptyProg c₀ = pure (.next c₁) := by
    simp [ramStepWithin, ramStep, witEmptyProg, c₀, c₁, d₁, ramInstrPreCost, Fits, Nat.two_pow_pos w]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none 8 witEmptyProg c₁ = pure (.next c₂) := by
    simp [ramStepWithin, ramStep, witEmptyProg, c₁, c₂, d₂, ramInstrPreCost, Fits, Nat.two_pow_pos w]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none 8 witEmptyProg c₂ = pure (.halt [] c₃) := by
    simp [ramStepWithin, ramStep, witEmptyProg, c₂, c₃, ramInstrPreCost, h01, h11,
      wordsFor_zero, Fits, Nat.two_pow_pos w, unpackWords]
  refine ⟨⟨c₀, hLoad, ?_⟩, ?_, ⟨⟨d₂, c₀.touched⟩, ?_⟩⟩
  · refine ⟨by dsimp [c₀]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₁]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₂]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by dsimp [c₃]; omega, le_rfl, hCard₀, hTc₀, rfl, hTc₀⟩
  · intro c hL; rw [hLoad] at hL; injection hL with hE; subst hE
    refine ⟨by simp [witEmptyProg, c₀], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [witEmptyProg, c₁], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [witEmptyProg, c₂], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs; trivial
  · unfold evalRAMPhase ramRunPhase; rw [hLoad]
    simp only [ramRunWithin, hs0, hs1, hs2, pure_bind]
    rfl

private theorem witFalseProg_run {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (ansB : W.Domain → ℕ)
    (qBufP : ℕ → List Bool → Prop) (twoBits : Bool)
    (snap : RAMSnapshot 6) (bs : List Bool)
    (hInv : witInv w snap) (hBsWords : 1 + wordsFor w bs.length ≤ bankSz w)
    (hFitBs : Fits w bs.length) :
    let prog := if twoBits then witFalse2Prog else witFalse1Prog
    let outExpected := if twoBits then [false, false] else [false]
    RAMPhaseHaltsStepAt W w prog 8 0 (bankSz w) ansB
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun out snap' => out = outExpected ∧ witInv w snap') snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufP prog 8 ansB snap bs ∧
    (∃ snap', evalRAMPhase (spec := W) w RAMMacros.none prog 8 snap bs =
      pure (outExpected, snap')) := by
  intro prog outExpected
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow := G_geom.pow_eq
  have hB4 := G_geom.bank_ge_four
  have hPackEq : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
  have hFitWords : Fits w ((packBits w bs).length + 1) := by
    rw [hPackEq]; unfold Fits; omega
  let c₀ : RAMCfg 6 :=
    RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩
      0 0 (snap.touched ∪ Finset.range ((packBits w bs).length + 1))
  have hLoad : ramLoad w snap bs = some c₀ := by
    unfold ramLoad; simp [hFitBs, hFitWords, c₀]
  have hTc₀ : ∀ a ∈ c₀.touched, a < bankSz w := by
    intro a ha
    rcases Finset.mem_union.1 ha with haS | haR
    · exact hInv a haS
    · rw [Finset.mem_range, hPackEq] at haR; omega
  have h0Mem : 0 ∈ c₀.touched :=
    Finset.mem_union_right _ (Finset.mem_range.2 (Nat.zero_lt_succ _))
  have hIns0 : insert 0 c₀.touched = c₀.touched := Finset.insert_eq_of_mem h0Mem
  have hCard₀ : c₀.touched.card ≤ bankSz w :=
    le_trans (Finset.card_le_card (fun a ha => Finset.mem_range.2 (hTc₀ a ha)))
      (by rw [Finset.card_range])
  let kLen : ℕ := if twoBits then 2 else 1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFitK : Fits w kLen := by
    cases twoBits <;> (dsimp [kLen]; unfold Fits; omega)
  have hWfK : wordsFor w kLen = 1 := by
    cases twoBits
    · dsimp [kLen]; unfold wordsFor
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      rw [Nat.add_sub_cancel_left]; exact Nat.div_self hw0
    · dsimp [kLen]; unfold wordsFor
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      have h2 : 2 + w - 1 = 1 + w := by omega
      rw [h2, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
  let d₁ := c₀.data.set 0 0
  let d₂ := d₁.set 1 0
  let d₃ : MainSecurity.RAMData 6 := ⟨d₂.regs, Function.update d₂.mem 0 0⟩
  let d₄ := d₃.set 1 kLen
  let c₁ := RAMCfg.mk 1 d₁ 1 0 c₀.touched
  let c₂ := RAMCfg.mk 2 d₂ 2 0 c₀.touched
  let c₃ := RAMCfg.mk 3 d₃ 3 0 c₀.touched
  let c₄ := RAMCfg.mk 4 d₄ 4 0 c₀.touched
  let c₅ := RAMCfg.mk 4 d₄ 6 0 c₀.touched
  have hd2r0 : d₂.regs 0 = 0 := by simp [d₂, d₁, MainSecurity.RAMData.set]
  have hd2r1 : d₂.regs 1 = 0 := by simp [d₂, d₁, MainSecurity.RAMData.set]
  have hd4r0 : d₄.regs 0 = 0 := by simp [d₄, d₃, d₂, d₁, MainSecurity.RAMData.set]
  have hd4r1 : d₄.regs 1 = kLen := by simp [d₄, MainSecurity.RAMData.set]
  have hUnp : unpackWords w d₄.mem 0 kLen = outExpected := by
    cases twoBits
    · exact unpackWords_zero_word_1 hw64 d₄.mem (by simp [d₄, d₃, MainSecurity.RAMData.set])
    · exact unpackWords_zero_word_2 hw64 d₄.mem (by simp [d₄, d₃, MainSecurity.RAMData.set])
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none 8 prog c₀ = pure (.next c₁) := by
    cases twoBits <;>
      simp [prog, ramStepWithin, ramStep, witFalse1Prog, witFalse2Prog, c₀, c₁, d₁,
        ramInstrPreCost, Fits, Nat.two_pow_pos w]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none 8 prog c₁ = pure (.next c₂) := by
    cases twoBits <;>
      simp [prog, ramStepWithin, ramStep, witFalse1Prog, witFalse2Prog, c₁, c₂, d₂,
        ramInstrPreCost, Fits, Nat.two_pow_pos w]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none 8 prog c₂ = pure (.next c₃) := by
    cases twoBits <;>
      simp [prog, ramStepWithin, ramStep, witFalse1Prog, witFalse2Prog, c₂, c₃, d₃,
        ramInstrPreCost, hd2r0, hd2r1, hIns0]
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 4)
    (le_trans hB4 (by omega : bankSz w ≤ 2 ^ w))
  have hs3 : ramStepWithin (spec := W) w RAMMacros.none 8 prog c₃ = pure (.next c₄) := by
    cases twoBits <;>
      (dsimp [kLen] at hFitK
       simp [prog, ramStepWithin, ramStep, witFalse1Prog, witFalse2Prog, c₃, c₄, d₄, kLen,
         ramInstrPreCost, hFitK])
  have hs4 : ramStepWithin (spec := W) w RAMMacros.none 8 prog c₄ =
      pure (.halt outExpected c₅) := by
    cases twoBits <;>
      (dsimp [kLen, outExpected] at hWfK hUnp
       simp [prog, ramStepWithin, ramStep, witFalse1Prog, witFalse2Prog, c₄, c₅,
         ramInstrPreCost, hd4r0, hd4r1, hWfK, hFit1, hUnp, h0Mem, kLen, outExpected])
  refine ⟨⟨c₀, hLoad, ?_⟩, ?_, ⟨⟨d₄, c₀.touched⟩, ?_⟩⟩
  · refine ⟨by dsimp [c₀]; omega, le_rfl, hCard₀, hTc₀,
      by cases twoBits <;> simp [MainSecurity.ramQueryPreOK, prog, witFalse1Prog, witFalse2Prog, c₀],
      fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₁]; omega, le_rfl, hCard₀, hTc₀,
      by cases twoBits <;> simp [MainSecurity.ramQueryPreOK, prog, witFalse1Prog, witFalse2Prog, c₁],
      fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₂]; omega, le_rfl, hCard₀, hTc₀,
      by cases twoBits <;> simp [MainSecurity.ramQueryPreOK, prog, witFalse1Prog, witFalse2Prog, c₂],
      fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₃]; omega, le_rfl, hCard₀, hTc₀,
      by cases twoBits <;> simp [MainSecurity.ramQueryPreOK, prog, witFalse1Prog, witFalse2Prog, c₃],
      fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs3, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₄]; omega, le_rfl, hCard₀, hTc₀,
      by cases twoBits <;> simp [MainSecurity.ramQueryPreOK, prog, witFalse1Prog, witFalse2Prog, c₄],
      fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs4, support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by dsimp [c₅]; omega, le_rfl, hCard₀, hTc₀, rfl, hTc₀⟩
  · intro c hL; rw [hLoad] at hL; injection hL with hE; subst hE
    refine ⟨by cases twoBits <;> simp [prog, witFalse1Prog, witFalse2Prog, c₀], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by cases twoBits <;> simp [prog, witFalse1Prog, witFalse2Prog, c₁], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by cases twoBits <;> simp [prog, witFalse1Prog, witFalse2Prog, c₂], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by cases twoBits <;> simp [prog, witFalse1Prog, witFalse2Prog, c₃], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs3, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by cases twoBits <;> simp [prog, witFalse1Prog, witFalse2Prog, c₄], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs4, support_pure, Set.mem_singleton_iff] at hs; subst hs; trivial
  · unfold evalRAMPhase ramRunPhase; rw [hLoad]
    simp only [ramRunWithin, hs0, hs1, hs2, hs3, hs4, pure_bind]
    rfl

private theorem witBv256Prog_run {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (ansB : W.Domain → ℕ)
    (qBufP : ℕ → List Bool → Prop)
    (snap : RAMSnapshot 6) (bs : List Bool)
    (hInv : witInv w snap) (hBsWords : 1 + wordsFor w bs.length ≤ bankSz w)
    (hFitBs : Fits w bs.length) :
    RAMPhaseHaltsStepAt W w witBv256Prog 8 0 (bankSz w) ansB
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun out snap' => out.length = 256 ∧ witInv w snap') snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufP witBv256Prog 8 ansB snap bs ∧
    (∃ out snap', evalRAMPhase (spec := W) w RAMMacros.none witBv256Prog 8 snap bs =
      pure (out, snap')) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hWf256 : wordsFor w 256 ≤ 4 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 (by omega))
  have hFit256 : Fits w 256 := lt_of_lt_of_le (by decide : 256 < 2 ^ 64) hPow64
  have hFitWf : Fits w (wordsFor w 256) := lt_of_le_of_lt hWf256
    (lt_of_lt_of_le (by decide : 4 < 2 ^ 64) hPow64)
  have hPackEq : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
  have hFitWords : Fits w ((packBits w bs).length + 1) := by
    rw [hPackEq]; unfold Fits; omega
  let c₀ : RAMCfg 6 :=
    RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩
      0 0 (snap.touched ∪ Finset.range ((packBits w bs).length + 1))
  have hLoad : ramLoad w snap bs = some c₀ := by
    unfold ramLoad; simp [hFitBs, hFitWords, c₀]
  have hTc₀ : ∀ a ∈ c₀.touched, a < bankSz w := by
    intro a ha
    rcases Finset.mem_union.1 ha with haS | haR
    · exact hInv a haS
    · rw [Finset.mem_range, hPackEq] at haR; omega
  let d₁ := c₀.data.set 0 0
  let d₂ := d₁.set 1 256
  let tc₂ := c₀.touched ∪ Finset.range (wordsFor w 256)
  have hTc₂ : ∀ a ∈ tc₂, a < bankSz w := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha0 | haI
    · exact hTc₀ a ha0
    · rw [Finset.mem_range] at haI
      have := G_geom.bank_ge_four; omega
  have hCard₀ : c₀.touched.card ≤ bankSz w :=
    le_trans (Finset.card_le_card (fun a ha => Finset.mem_range.2 (hTc₀ a ha)))
      (by rw [Finset.card_range])
  have hCard₂ : tc₂.card ≤ bankSz w :=
    le_trans (Finset.card_le_card (fun a ha => Finset.mem_range.2 (hTc₂ a ha)))
      (by rw [Finset.card_range])
  let outB := unpackWords w d₂.mem 0 256
  have hOutLen : outB.length = 256 := unpackWords_length hw0 d₂.mem 0 256
  let c₁ := RAMCfg.mk 1 d₁ 1 0 c₀.touched
  let c₂ := RAMCfg.mk 2 d₂ 2 0 c₀.touched
  let c₃ := RAMCfg.mk 2 d₂ (3 + wordsFor w 256) 0 tc₂
  have hd2r0 : d₂.regs 0 = 0 := by simp [d₂, d₁, MainSecurity.RAMData.set]
  have hd2r1 : d₂.regs 1 = 256 := by simp [d₂, MainSecurity.RAMData.set]
  have hs0 : ramStepWithin (spec := W) w RAMMacros.none 8 witBv256Prog c₀ = pure (.next c₁) := by
    simp [ramStepWithin, ramStep, witBv256Prog, c₀, c₁, d₁, ramInstrPreCost, Fits, Nat.two_pow_pos w]
  have hs1 : ramStepWithin (spec := W) w RAMMacros.none 8 witBv256Prog c₁ = pure (.next c₂) := by
    simp [ramStepWithin, ramStep, witBv256Prog, c₁, c₂, d₂, ramInstrPreCost, hFit256]
  have hs2 : ramStepWithin (spec := W) w RAMMacros.none 8 witBv256Prog c₂ =
      pure (.halt outB c₃) := by
    have hTLe2 : 3 + wordsFor w 256 ≤ 8 := by omega
    have hTAdd : 2 + (1 + wordsFor w 256) = 3 + wordsFor w 256 := by omega
    simp [ramStepWithin, ramStep, witBv256Prog, c₂, c₃, tc₂, outB, ramInstrPreCost,
      hd2r0, hd2r1, hFitWf, hTLe2, hTAdd]
  refine ⟨⟨c₀, hLoad, ?_⟩, ?_, ⟨outB, ⟨d₂, tc₂⟩, ?_⟩⟩
  · refine ⟨by dsimp [c₀]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₁]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by dsimp [c₂]; omega, le_rfl, hCard₀, hTc₀, trivial, fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by dsimp [c₃]; omega, le_rfl, hCard₂, hTc₂, hOutLen, hTc₂⟩
  · intro c hL; rw [hLoad] at hL; injection hL with hE; subst hE
    refine ⟨by simp [witBv256Prog, c₀], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs0, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [witBv256Prog, c₁], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs1, support_pure, Set.mem_singleton_iff] at hs; subst hs
    refine ⟨by simp [witBv256Prog, c₂], fun st hst => ?_⟩
    have hs := supportAnsAt_subset_support ansB _ hst
    rw [hs2, support_pure, Set.mem_singleton_iff] at hs; subst hs; trivial
  · unfold evalRAMPhase ramRunPhase; rw [hLoad]
    simp only [ramRunWithin, hs0, hs1, hs2, pure_bind]
    rfl

private def witR1Opt : OracleRAMTransducer :=
  { r := 6, initP := witEmptyProg, handleP := witFalse1Prog, finishP := witEmptyProg,
    tInit := 8, tStep := 8, tFin := 8 }

private def witR1Bv256 : OracleRAMTransducer :=
  { r := 6, initP := witBv256Prog, handleP := witBv256Prog, finishP := witEmptyProg,
    tInit := 8, tStep := 8, tFin := 8 }

private def witR2Opt : TwoStageRAMTransducer :=
  { r := 6, initP := witEmptyProg, handlePreP := witFalse2Prog, resumeP := witFalse1Prog,
    handlePostP := witFalse1Prog, chDoneP := witEmptyProg, finishP := witEmptyProg,
    tInit := 8, tPre := 8, tRes := 8, tPost := 8, tCD := 8, tFin := 8 }

private def witSessionRAMReds : SessionRAMReds where
  spk := { spkLeakRed := witR1Opt, spkLeakRedU := witR1Bv256,
           hop2PrgRedK := fun _ => witR1Opt, hop2PrfRedK := fun _ => witR1Opt }
  fig8 := { challSim := witR1Opt, privRedB := fun _ => witR1Opt,
            redCKAAuth := fun _ => witR1Opt, redPRNGAuth := fun _ _ => witR1Opt,
            redFSAuth := fun _ _ _ _ _ => witR1Opt, redCKAPriv := fun _ _ => witR1Opt,
            redCKAPrivU := fun _ _ => witR1Opt, redPRNGPriv := fun _ _ => witR1Opt,
            redFSPriv := fun _ => witR1Opt, redFSPrivCoin := fun _ => witR1Opt }
  fs := { pubRed := witR1Opt, prgRedZero := fun _ => witR2Opt, multiRed := fun _ => witR2Opt,
          slotSaltRed := fun _ => witR1Opt, lSaltRed := witR1Opt,
          slotWireRed := fun _ => witR1Opt, lWireRed := witR1Opt,
          prgRedAuth := fun _ => witR2Opt, multiRedAuth := fun _ => witR2Opt }
  simFig8 := witR1Opt
  simDeliverForge := witR1Opt
  epoch0Red := witR1Opt
  uniformStartRed := witR1Opt
  challSimDF := witR1Opt
  B_cka := fun _ _ => witR1Opt
  B_prng := fun _ _ => witR1Opt
  B_fs := fun _ _ _ _ _ => witR1Opt
  B_cka_u := fun _ _ => witR1Opt
  B_prng_u := fun _ _ _ => witR1Opt
  B_fs_u := fun _ _ _ _ _ _ => witR1Opt


private theorem isQueryBoundP_zero_restrict_simPrimAdv {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (s0Impl : QueryImpl S₀ ProbComp) (ansW : W.Domain → ℕ)
    {α : Type} {X : OracleComp (unifSpec + (S₀ + W)) α}
    (h0 : IsQueryBoundP X (fun q => q.isRight = true) 0) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simPrimAdv s0Impl W) X))
      (fun q => q.isRight = true) 0 := by
  let S_W := unifSpec + specAnsAt W ansW
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      obtain ⟨hP, hN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h0
      rcases q with u | pqwq
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using hN r)⟩
      · exfalso
        cases hP with
        | inl hF => simp at hF
        | inr hPos => omega

private theorem evalRAMPhase_noQuery_zero {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w : ℕ} {p : RAMProgram 6}
    (hp : p = witEmptyProg ∨ p = witFalse1Prog ∨ p = witFalse2Prog ∨ p = witBv256Prog)
    (snap : RAMSnapshot 6) (bs : List Bool) :
    ∀ {α : Type} {k : List Bool × RAMSnapshot 6 → OracleComp (unifSpec + W) α},
      (∀ y, IsQueryBoundP (k y) (fun q => q.isRight = true) 0) →
      IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p 8 snap bs >>= k)
        (fun q => q.isRight = true) 0 := by
  have hMem : ∀ ins ∈ p,
      (∃ d v, ins = .const d v) ∨ (∃ a s, ins = .store a s) ∨ (∃ a l, ins = .halt a l) := by
    rcases hp with rfl | rfl | rfl | rfl
    · rintro ins hins; simp only [witEmptyProg, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl <;> simp
    · rintro ins hins; simp only [witFalse1Prog, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro ins hins; simp only [witFalse2Prog, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro ins hins; simp only [witBv256Prog, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl <;> simp
  have hStep : ∀ (fuel : ℕ) (c : RAMCfg 6),
      ∃ res, ramRunWithin (spec := W) w RAMMacros.none p 8 fuel c = pure res := by
    intro fuel
    induction fuel with
    | zero => intro _; exact ⟨none, rfl⟩
    | succ f ih =>
        intro c
        have hNoQ : ∃ st, ramStepWithin (spec := W) w RAMMacros.none 8 p c = pure st := by
          rcases hpc : p[c.pc]? with _ | ins
          · unfold ramStepWithin; simp only [hpc]; exact ⟨.fault, rfl⟩
          · rcases hMem ins (List.mem_of_getElem? hpc) with ⟨d, v, rfl⟩ | ⟨a, s, rfl⟩ | ⟨a, l, rfl⟩ <;>
              (unfold ramStepWithin ramStep
               simp only [hpc]
               (try split_ifs) <;> (try simp only [pure_bind]) <;> (try split_ifs) <;> exact ⟨_, rfl⟩)
        obtain ⟨st, hst⟩ := hNoQ
        unfold ramRunWithin
        rw [hst, pure_bind]
        cases st with
        | next c' => exact ih c'
        | halt out c' => exact ⟨some (out, c'), rfl⟩
        | fault => exact ⟨none, rfl⟩
  intro α k hk
  unfold evalRAMPhase ramRunPhase
  rcases hLd : ramLoad w snap bs with _ | c₀
  · simp only [pure_bind]; exact hk _
  · obtain ⟨res, hres⟩ := hStep 8 c₀
    simp only [hres, pure_bind]
    cases res <;> simp only [pure_bind] <;> exact hk _

private theorem witR1_evalKernel_zero_queries (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} (G_out : OracleSpec.{0, 0} ιW)
    [BitCodec G_in.Domain] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In aIn : Type} [BitCodec In] [BitCodec aIn]
    {R : OracleRAMTransducer}
    (hR : R = witR1Opt ∨ R = witR1Bv256)
    (w qF : ℕ) (dIn : In) (dA : aIn)
    (A : aIn → OracleComp (unifSpec + G_in) Bool) (x : In) :
    IsQueryBoundP
      (R.evalKernel w RAMMacros.none (advWire ℓ Pt G_out (gameOf G_in) dIn dA) A x qF)
      (fun q => q.isRight = true) 0 := by
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  let S_C := unifSpec + (sessPrimSpec ℓ Pt + G_out)
  have hLoop : ∀ {pH pF : RAMProgram 6}
      (hpH : pH = witEmptyProg ∨ pH = witFalse1Prog ∨ pH = witFalse2Prog ∨ pH = witBv256Prog)
      (hpF : pF = witEmptyProg ∨ pF = witFalse1Prog ∨ pF = witFalse2Prog ∨ pF = witBv256Prog)
      (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (snap : RAMSnapshot 6),
      IsQueryBoundP
        (runRAMHandleLoop (W_chal := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none pH
          (fun _ => 8) ws.game ws.cAOut oa fuel snap >>= fun (b, snap₁) =>
            evalRAMPhase w RAMMacros.none pF 8 snap₁ (ws.cAOut.encode b) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
        (fun q => q.isRight = true) 0 := by
    intro pH pF hpH hpF oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro _ snap
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
        exact evalRAMPhase_noQuery_zero hpF snap _ (fun _ => by simp)
    | query_bind q mx ih =>
        intro fuel snap
        rcases q with u | gq
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc]
          change IsQueryBoundP ((OracleSpec.query (spec := S_C) (.inl u) : OracleComp S_C _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => ih r fuel snap⟩
        · cases fuel with
          | zero =>
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact evalRAMPhase_noQuery_zero hpF snap _ (fun _ => by simp)
          | succ fuel' =>
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc]
              exact evalRAMPhase_noQuery_zero hpH snap _ (fun p => ih _ fuel' p.2)
  have hSF : stepFuel w 8 [] ws.game = fun _ => 8 := by funext _; simp [stepFuel]
  rcases hR with rfl | rfl
  · unfold OracleRAMTransducer.evalKernel; dsimp only [witR1Opt]; rw [hSF]
    exact evalRAMPhase_noQuery_zero (Or.inl rfl) _ _
      (fun p₀ => hLoop (Or.inr (Or.inl rfl)) (Or.inl rfl) _ qF p₀.2)
  · unfold OracleRAMTransducer.evalKernel; dsimp only [witR1Bv256]; rw [hSF]
    exact evalRAMPhase_noQuery_zero (Or.inr (Or.inr (Or.inr rfl))) _ _
      (fun p₀ => hLoop (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) _ qF p₀.2)

private theorem witR2Opt_evalKernel_zero_queries (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} (G_out : OracleSpec.{0, 0} ιW)
    [BitCodec G_in.Domain] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {In : Type} [BitCodec In]
    (w qF : ℕ) (dIn : In)
    (A : Unit → OracleComp (unifSpec + G_in) Bool) (x : In) :
    IsQueryBoundP
      (witR2Opt.eval1Kernel w RAMMacros.none (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) A x qF >>=
        fun r => witR2Opt.eval2Kernel w RAMMacros.none (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) r.2 () qF)
      (fun q => q.isRight = true) 0 := by
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  let S_C := unifSpec + (sessPrimSpec ℓ Pt + G_out)
  change IsQueryBoundP
    (witR2Opt.eval1Kernel w RAMMacros.none ws A x qF >>=
      fun r => witR2Opt.eval2Kernel w RAMMacros.none ws r.2 () qF)
    (fun q => q.isRight = true) 0
  have hSF : stepFuel w 8 [] ws.game = fun _ => 8 := by funext _; simp [stepFuel]
  have hPost : ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₂ : ℕ) (snap : RAMSnapshot 6),
      IsQueryBoundP
        (runRAMHandleLoop (W_chal := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none witFalse1Prog
          (fun _ => 8) ws.game ws.cAOut oa fuel₂ snap >>= fun (b, snap₂) =>
            evalRAMPhase w RAMMacros.none witEmptyProg 8 snap₂
              (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
        (fun q => q.isRight = true) 0 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro _ snap
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
        exact evalRAMPhase_noQuery_zero (Or.inl rfl) snap _ (fun _ => by simp)
    | query_bind q mx ih =>
        intro fuel₂ snap
        rcases q with u | gq
        · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc]
          change IsQueryBoundP ((OracleSpec.query (spec := S_C) (.inl u) : OracleComp S_C _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => ih r fuel₂ snap⟩
        · cases fuel₂ with
          | zero =>
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact evalRAMPhase_noQuery_zero (Or.inl rfl) snap _ (fun _ => by simp)
          | succ fuel₂' =>
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc]
              exact evalRAMPhase_noQuery_zero (Or.inr (Or.inl rfl)) snap _ (fun p => ih _ fuel₂' p.2)
  have hPre : ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₁ : ℕ) (snap : RAMSnapshot witR2Opt.r),
      IsQueryBoundP
        (runRAMStage1Loop (W_chal₁ := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none witFalse2Prog
          (fun _ => 8) witEmptyProg 8 ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
          fun r => witR2Opt.eval2Kernel w RAMMacros.none ws r.2 () qF)
        (fun q => q.isRight = true) 0 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro _ snap
        simp only [runRAMStage1Loop, OracleComp.construct_pure, bind_assoc]
        exact evalRAMPhase_noQuery_zero (Or.inl rfl) snap _ fun p => by
          simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel, witR2Opt]
          exact evalRAMPhase_noQuery_zero (Or.inl rfl) p.2 _ (fun _ => by simp)
    | query_bind q mx ih =>
        intro fuel₁ snap
        rcases q with u | gq
        · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc]
          change IsQueryBoundP ((OracleSpec.query (spec := S_C) (.inl u) : OracleComp S_C _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => ih r fuel₁ snap⟩
        · cases fuel₁ with
          | zero =>
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc]
              exact evalRAMPhase_noQuery_zero (Or.inl rfl) snap _ fun p => by
                simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel, witR2Opt]
                exact evalRAMPhase_noQuery_zero (Or.inl rfl) p.2 _ (fun _ => by simp)
          | succ fuel₁' =>
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc]
              refine evalRAMPhase_noQuery_zero (Or.inr (Or.inr (Or.inl rfl))) snap _ fun p => ?_
              rcases p with ⟨outB, snap'⟩
              rcases outB with _ | ⟨hd, tl⟩
              · exact ih _ fuel₁' snap'
              · cases hd
                · exact ih _ fuel₁' snap'
                · simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel, witR2Opt, hSF]
                  exact evalRAMPhase_noQuery_zero (Or.inr (Or.inl rfl)) snap' _
                    (fun pr => hPost _ qF pr.2)
  unfold TwoStageRAMTransducer.eval1Kernel
  dsimp only [witR2Opt]
  rw [hSF, bind_assoc]
  exact evalRAMPhase_noQuery_zero (Or.inl rfl) _ _ (fun p₀ => hPre _ qF p₀.2)

private theorem sessAdv1Spec_witOptP {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF qOut c_map tBudget : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in)
    (hPredF : ∀ gq, ansPredIn gq ((gameOf G_in).decR gq [false])) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In Unit () .unitAIn
      w n_red qF qOut c_map tBudget primImpl witR1Opt qPredIn qPredOut ansPredIn bPrim := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h4096W : ∀ bs : List Bool, bs.length ≤ 4096 →
      1 + wordsFor w bs.length ≤ bankSz w ∧ Fits w bs.length := by
    intro bs hbs
    have hwF : wordsFor w bs.length ≤ 64 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    exact ⟨by omega, lt_of_le_of_lt hbs (lt_of_lt_of_le (by decide : 4096 < 2 ^ 64) hPow64)⟩
  have hbE := witProg_bits_le witEmptyProg (Or.inl rfl)
  have hbF := witProg_bits_le witFalse1Prog (Or.inr (Or.inl rfl))
  refine
    { hr_lo := le_rfl
      hr_hi := by decide
      hProgBits := by dsimp [witR1Opt]; omega
      hProgLen := by simp [witR1Opt, witEmptyProg, witFalse1Prog]
      hQOutSem := fun _ A _ _ x dIn _ =>
        isQueryBoundP_mono_nat
          (isQueryBoundP_zero_restrict_simPrimAdv primImpl ansG_out
            (witR1_evalKernel_zero_queries ℓ Pt G_out (Or.inl rfl) w qF dIn () A x))
          (Nat.zero_le _)
      hPhases := ⟨8, 8, 8, witQSpec0, witQSpec0, witQSpec0, fun _ _ => witInv w,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, hTBudget,
        by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0],
        fun x hx => ?_⟩ }
  obtain ⟨hxW, hxF⟩ := h4096W _ hx
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut)
      (RAMSnapshot.empty 6) (BitCodec.encode x)
      (fun _ h => by simp [RAMSnapshot.empty] at h) hxW hxF
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ h => ⟨rfl, h.2⟩), hC,
      by dsimp only [StagePhaseQBound, witR1Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) false snap (BitCodec.encode gq)
      hInv hSW hFG
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hPredF gq, hi⟩),
      hC, by dsimp only [StagePhaseQBound, witR1Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ _ => trivial),
      hC, by dsimp only [StagePhaseQBound, witR1Opt]; rw [hEv]; simp [SplitQWithin]⟩

private theorem sessAdv1Spec_witOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF qOut c_map tBudget : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In Unit () .unitAIn
      w n_red qF qOut c_map tBudget primImpl witR1Opt qPredIn qPredOut (fun _ _ => True) bPrim :=
  sessAdv1Spec_witOptP G_in G_out In G_geom hTBudget hAns1 hInWords hInFit (fun _ => trivial)

private theorem sessAdv1Spec_witSpkU {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w slotWords n_red qF qOut c_map tBudget : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 ≤ tBudget) :
    SessAdv1Spec ℓ Pt (PtPrfG Pt) (PtPrfG Pt)
      ptPrfAnsBudget sessQueryMaxPtPrf ptPrfAnsBudget sessQueryMaxPtPrf
      Unit (BitVec 256) (0 : BitVec 256) (.slotAIn 256)
      w n_red qF qOut c_map tBudget primImpl witR1Bv256
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hBsSmall : ∀ bs : List Bool, bs.length ≤ 512 →
      1 + wordsFor w bs.length ≤ bankSz w ∧ Fits w bs.length := by
    intro bs hbs
    have hwF : wordsFor w bs.length ≤ 8 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    exact ⟨by omega, lt_of_le_of_lt hbs (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) hPow64)⟩
  have hbE := witProg_bits_le witEmptyProg (Or.inl rfl)
  have hbB := witProg_bits_le witBv256Prog (Or.inr (Or.inr (Or.inr rfl)))
  refine
    { hr_lo := le_rfl
      hr_hi := by decide
      hProgBits := by dsimp [witR1Bv256]; omega
      hProgLen := by simp [witR1Bv256, witBv256Prog, witEmptyProg]
      hQOutSem := fun _ A _ _ x dIn _ =>
        isQueryBoundP_mono_nat
          (isQueryBoundP_zero_restrict_simPrimAdv primImpl ptPrfAnsBudget
            (witR1_evalKernel_zero_queries ℓ Pt (PtPrfG Pt) (Or.inr rfl) w qF dIn (0 : BitVec 256) A x))
          (Nat.zero_le _)
      hPhases := ⟨8, 8, 8, witQSpec0, witQSpec0, witQSpec0, fun _ _ => witInv w,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, hTBudget,
        by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        fun () _ => ?_⟩ }
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hxW, hxF⟩ := hBsSmall (BitCodec.encode ()) (by simp [encode_unit_length])
    obtain ⟨hH, hC, out, sn, hEv⟩ := witBv256Prog_run (W := sessPrimSpec ℓ Pt + PtPrfG Pt) G_geom
      (ansBudgetSum bPrim ptPrfAnsBudget)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      (RAMSnapshot.empty 6) (BitCodec.encode ())
      (fun _ h => by simp [RAMSnapshot.empty] at h) hxW hxF
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun outB _ h => ⟨⟨h.1, (encode_decodeOut_bv256 h.1).symm⟩, h.2⟩),
      hC, by dsimp only [StagePhaseQBound, witR1Bv256]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel snap hInv gq _ hgq
    obtain ⟨hSW, hFG⟩ := hBsSmall _ hgq
    obtain ⟨hH, hC, out, sn, hEv⟩ := witBv256Prog_run (W := sessPrimSpec ℓ Pt + PtPrfG Pt) G_geom
      (ansBudgetSum bPrim ptPrfAnsBudget)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      snap (BitCodec.encode gq) hInv hSW hFG
    refine ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun outB _ h => ?_),
      hC, by dsimp only [StagePhaseQBound, witR1Bv256]; rw [hEv]; simp [SplitQWithin]⟩
    refine ⟨by rw [h.1]; unfold ptPrfAnsBudget; decide, ?_, trivial, h.2⟩
    change BitCodec.encode gq ++ BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut outB) =
      BitCodec.encode gq ++ outB
    rw [encode_decodeOut_bv256 h.1]
  · intro fuel snap hInv b
    obtain ⟨hwB, hfB⟩ := hBsSmall [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + PtPrfG Pt) G_geom
      (ansBudgetSum bPrim ptPrfAnsBudget)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ _ => trivial),
      hC, by dsimp only [StagePhaseQBound, witR1Bv256]; rw [hEv]; simp [SplitQWithin]⟩

private theorem sessAdv2Spec_witOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF qOut c_map tBudget : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * max 8 8 + 8 + 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in) :
    SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl witR2Opt qPredIn qPredOut bPrim := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h4096W : ∀ bs : List Bool, bs.length ≤ 4096 →
      1 + wordsFor w bs.length ≤ bankSz w ∧ Fits w bs.length := by
    intro bs hbs
    have hwF : wordsFor w bs.length ≤ 64 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    exact ⟨by omega, lt_of_le_of_lt hbs (lt_of_lt_of_le (by decide : 4096 < 2 ^ 64) hPow64)⟩
  have hbE := witProg_bits_le witEmptyProg (Or.inl rfl)
  have hbF1 := witProg_bits_le witFalse1Prog (Or.inr (Or.inl rfl))
  have hbF2 := witProg_bits_le witFalse2Prog (Or.inr (Or.inr (Or.inl rfl)))
  refine
    { hr_lo := le_rfl
      hr_hi := by decide
      hProgBits := by dsimp [witR2Opt]; omega
      hProgLen := by simp [witR2Opt, witEmptyProg, witFalse1Prog, witFalse2Prog]
      hQOutSem := fun _ A _ _ x dIn _ =>
        isQueryBoundP_mono_nat
          (isQueryBoundP_zero_restrict_simPrimAdv primImpl ansG_out
            (witR2Opt_evalKernel_zero_queries ℓ Pt G_out w qF dIn A x))
          (Nat.zero_le _)
      hPhases := ⟨8, 8, 8, 8, 8, 8, witQSpec0, witQSpec0, witQSpec0, witQSpec0, witQSpec0, witQSpec0,
        fun _ _ => witInv w, fun _ _ => witInv w, fun _ => witInv w,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, fun _ _ _ => le_rfl, le_rfl, le_rfl, hTBudget,
        by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0], by simp [witQSpec0], by simp [witQSpec0],
        by simp [witQSpec0],
        fun x hx => ?_⟩ }
  obtain ⟨hxW, hxF⟩ := h4096W _ hx
  refine ⟨?_, ?_, ?_, ?_, fun _ _ h => h, ?_⟩
  · obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut)
      (RAMSnapshot.empty 6) (BitCodec.encode x)
      (fun _ h => by simp [RAMSnapshot.empty] at h) hxW hxF
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ h => h.2),
      hC, by dsimp only [StagePhaseQBound, witR2Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel₁' snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) true snap (BitCodec.encode gq)
      hInv hSW hFG
    simp only [↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hi⟩),
      hC, by dsimp only [StagePhaseQBound, witR2Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel₂' snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) false snap (BitCodec.encode gq)
      hInv hSW hFG
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hi⟩),
      hC, by dsimp only [StagePhaseQBound, witR2Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro fuel₁ snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ h => h.2),
      hC, by dsimp only [StagePhaseQBound, witR2Opt]; rw [hEv]; simp [SplitQWithin]⟩
  · intro snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt + G_out) G_geom
      (ansBudgetSum bPrim ansG_out)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witQSpec0, PhaseQSpec.qTotal]) le_rfl
      (fun _ h => h) (fun _ _ _ => trivial),
      hC, by dsimp only [StagePhaseQBound, witR2Opt]; rw [hEv]; simp [SplitQWithin]⟩

private theorem sessCoin1Spec_witOptP {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF c_map tBudget : ℕ}
    {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in)
    (hPredF : ∀ gq, ansPredIn gq ((gameOf G_in).decR gq [false])) :
    SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget witR1Opt
      qPredIn ansPredIn bPrim := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h4096W : ∀ bs : List Bool, bs.length ≤ 4096 →
      1 + wordsFor w bs.length ≤ bankSz w ∧ Fits w bs.length := by
    intro bs hbs
    have hwF : wordsFor w bs.length ≤ 64 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    exact ⟨by omega, lt_of_le_of_lt hbs (lt_of_lt_of_le (by decide : 4096 < 2 ^ 64) hPow64)⟩
  have hbE := witProg_bits_le witEmptyProg (Or.inl rfl)
  have hbF := witProg_bits_le witFalse1Prog (Or.inr (Or.inl rfl))
  let qBufC : ℕ → List Bool → Prop := fun rawLen qbs =>
    ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length
  refine
    { hr_lo := le_rfl
      hr_hi := by decide
      hProgBits := by dsimp [witR1Opt]; omega
      hProgLen := by simp [witR1Opt, witEmptyProg, witFalse1Prog]
      hPhases := ⟨8, 8, 8, witCoinQSpec0, witCoinQSpec0, witCoinQSpec0, fun _ _ => witInv w,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, hTBudget,
        by simp [witCoinQSpec0], by simp [witCoinQSpec0], by simp [witCoinQSpec0],
        by simp [witCoinQSpec0], by simp [witCoinQSpec0],
        fun x hx => ?_⟩ }
  obtain ⟨hxW, hxF⟩ := h4096W _ hx
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC (RAMSnapshot.empty 6) (BitCodec.encode x)
      (fun _ h => by simp [RAMSnapshot.empty] at h) hxW hxF
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h) (fun _ _ h => h.2),
      hC, by dsimp only [CoinPhaseQBound, witR1Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro fuel snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC false snap (BitCodec.encode gq) hInv hSW hFG
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hPredF gq, hi⟩),
      hC, by dsimp only [CoinPhaseQBound, witR1Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro fuel snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h) (fun _ _ _ => trivial),
      hC, by dsimp only [CoinPhaseQBound, witR1Opt]; rw [hEv]; simp [CoinQWithin]⟩

private theorem sessCoin1Spec_witOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF c_map tBudget : ℕ}
    {qPredIn : G_in.Domain → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in) :
    SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget witR1Opt
      qPredIn (fun _ _ => True) bPrim :=
  sessCoin1Spec_witOptP G_in In G_geom hTBudget hAns1 hInWords hInFit (fun _ => trivial)

private theorem sessCoin2Spec_witOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [FalseAnsGame G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    (In : Type) [BitCodec In]
    {w slotWords n_red qF c_map tBudget : ℕ}
    {qPredIn : G_in.Domain → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hTBudget : 8 + qF * 8 + 8 + qF * 8 + 8 + 8 ≤ tBudget)
    (hAns1 : ∀ gq, 1 ≤ ansG_in gq)
    (hInWords : 1 + wordsFor w n_in ≤ bankSz w)
    (hInFit : Fits w n_in) :
    SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget witR2Opt qPredIn bPrim := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h4096W : ∀ bs : List Bool, bs.length ≤ 4096 →
      1 + wordsFor w bs.length ≤ bankSz w ∧ Fits w bs.length := by
    intro bs hbs
    have hwF : wordsFor w bs.length ≤ 64 := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    exact ⟨by omega, lt_of_le_of_lt hbs (lt_of_lt_of_le (by decide : 4096 < 2 ^ 64) hPow64)⟩
  have hbE := witProg_bits_le witEmptyProg (Or.inl rfl)
  have hbF1 := witProg_bits_le witFalse1Prog (Or.inr (Or.inl rfl))
  have hbF2 := witProg_bits_le witFalse2Prog (Or.inr (Or.inr (Or.inl rfl)))
  let qBufC : ℕ → List Bool → Prop := fun rawLen qbs =>
    ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length
  refine
    { hr_lo := le_rfl
      hr_hi := by decide
      hProgBits := by dsimp [witR2Opt]; omega
      hProgLen := by simp [witR2Opt, witEmptyProg, witFalse1Prog, witFalse2Prog]
      hPhases := ⟨8, 8, 8, 8, 8, 8,
        witCoinQSpec0, witCoinQSpec0, witCoinQSpec0, witCoinQSpec0, witCoinQSpec0, witCoinQSpec0,
        fun _ _ => witInv w, fun _ _ => witInv w, fun _ => witInv w,
        le_rfl, fun _ _ _ => le_rfl, le_rfl, fun _ _ _ => le_rfl, le_rfl, le_rfl, hTBudget,
        by simp [witCoinQSpec0], by simp [witCoinQSpec0], by simp [witCoinQSpec0],
        by simp [witCoinQSpec0], by simp [witCoinQSpec0], by simp [witCoinQSpec0],
        by simp [witCoinQSpec0], by simp [witCoinQSpec0],
        fun x hx => ?_⟩ }
  obtain ⟨hxW, hxF⟩ := h4096W _ hx
  refine ⟨?_, ?_, ?_, ?_, fun _ _ h => h, ?_⟩
  · obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC (RAMSnapshot.empty 6) (BitCodec.encode x)
      (fun _ h => by simp [RAMSnapshot.empty] at h) hxW hxF
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h) (fun _ _ h => h.2),
      hC, by dsimp only [CoinPhaseQBound, witR2Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro fuel₁' snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC true snap (BitCodec.encode gq) hInv hSW hFG
    simp only [↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hi⟩),
      hC, by dsimp only [CoinPhaseQBound, witR2Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro fuel₂' snap hInv gq _ hgq
    have hSW : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w :=
      le_trans (Nat.add_le_add_left (wordsFor_mono w hgq) 1) hInWords
    have hFG : Fits w (BitCodec.encode gq).length := lt_of_le_of_lt hgq hInFit
    obtain ⟨hH, hC, sn, hEv⟩ := witFalseProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC false snap (BitCodec.encode gq) hInv hSW hFG
    simp only [Bool.false_eq_true, ↓reduceIte] at hH hC hEv
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h)
      (by rintro _ _ ⟨rfl, hi⟩; exact ⟨hAns1 gq, FalseAnsGame.sigma_false gq, hi⟩),
      hC, by dsimp only [CoinPhaseQBound, witR2Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro fuel₁ snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h) (fun _ _ h => h.2),
      hC, by dsimp only [CoinPhaseQBound, witR2Opt]; rw [hEv]; simp [CoinQWithin]⟩
  · intro snap hInv b
    obtain ⟨hwB, hfB⟩ := h4096W [b] (by simp)
    obtain ⟨hH, hC, sn, hEv⟩ := witEmptyProg_run (W := sessPrimSpec ℓ Pt) G_geom
      bPrim qBufC snap [b] hInv hwB hfB
    exact ⟨ramPhaseHaltsStepAt_mono hH le_rfl (by simp [witCoinQSpec0]) le_rfl
      (fun _ h => h) (fun _ _ _ => trivial),
      hC, by dsimp only [CoinPhaseQBound, witR2Opt]; rw [hEv]; simp [CoinQWithin]⟩

private theorem wit_le_phaseTimeK {k_io : ℕ} (hk : 8 ≤ k_io) (ℓ q qF c_map n_red : ℕ) :
    8 + qF * 8 + 8 ≤ sessPhaseTimeK k_io ℓ q qF c_map n_red := by
  unfold sessPhaseTimeK
  have : 8 * qF ≤ k_io * (qF + 1) * (n_red + 1) := by
    calc 8 * qF ≤ 8 * (qF + 1) := by omega
      _ ≤ k_io * (qF + 1) := Nat.mul_le_mul_right _ hk
      _ = k_io * (qF + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ k_io * (qF + 1) * (n_red + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem wit_le_phaseTimeStd (ℓ q qF c_map n_red : ℕ) :
    8 + qF * 8 + 8 ≤ sessPhaseTimeStd ℓ q qF c_map n_red :=
  wit_le_phaseTimeK (by decide) ℓ q qF c_map n_red

private theorem wit_le_phaseTimePub (ℓ q qF c_map n_red : ℕ) :
    8 + qF * 8 + 8 ≤ sessPhaseTimePub ℓ q qF c_map n_red := by
  unfold sessPhaseTimePub
  have : 8 * qF ≤ 830 * (qF + 1) * (n_red + 1) := by
    calc 8 * qF ≤ 830 * (qF + 1) * 1 := by omega
      _ ≤ 830 * (qF + 1) * (n_red + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem wit_le_phaseTimeMulti (ℓ q qF c_map n_red : ℕ) :
    8 + qF * max 8 8 + 8 + 8 + 8 ≤ sessPhaseTimeMulti ℓ q qF c_map n_red := by
  unfold sessPhaseTimeMulti
  simp only [Nat.max_self]
  have : 8 * qF ≤ 1100 * (qF + 1) * (n_red + 1) := by
    calc 8 * qF ≤ 1100 * (qF + 1) * 1 := by omega
      _ ≤ 1100 * (qF + 1) * (n_red + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem wit_le_phaseTimeSlot (ℓ q qF c_map n_red : ℕ) :
    8 + qF * 8 + 8 ≤ sessPhaseTimeSlot ℓ q qF c_map n_red := by
  unfold sessPhaseTimeSlot
  have : 8 * qF ≤ 1030 * (qF + 1) * (n_red + 1) := by
    calc 8 * qF ≤ 1030 * (qF + 1) * 1 := by omega
      _ ≤ 1030 * (qF + 1) * (n_red + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem wit_le_phaseTimePrg2 (ℓ q qF c_map n_red : ℕ) :
    8 + qF * 8 + 8 + qF * 8 + 8 + 8 ≤ sessPhaseTimePrg2 ℓ q qF c_map n_red := by
  unfold sessPhaseTimePrg2
  have : 16 * qF ≤ 2048 * (qF + 1) * (n_red + 1) := by
    calc 16 * qF ≤ 2048 * (qF + 1) * 1 := by omega
      _ ≤ 2048 * (qF + 1) * (n_red + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Parametric real-hook `X25519Pt` witness inhabiting all 34 fields of `SessionRedsPhaseSpecs`. -/
theorem sessionRedsPhaseSpecs_real_witness {ℓ w slotWords n_red qep q : ℕ}
    {nAns_sess : ℕ}
    {bPrim : (sessPrimSpec ℓ X25519Pt).Domain → ℕ}
    (G_geom : BankGeom w slotWords)
    (hSlotWords : 1 + wordsFor w (sessQueryMaxSlot ℓ n_red) ≤ bankSz w)
    (hSlotFit : Fits w (sessQueryMaxSlot ℓ n_red))
    (primImpl : QueryImpl (sessPrimSpec ℓ X25519Pt) ProbComp)
    (hAnsSessPos : 1 ≤ nAns_sess := by unfold sessionGameAnsBound sessionAnsSlack; omega) :
    ∃ D : SessionRAMReds,
      SessionRedsPhaseSpecs ℓ X25519Pt w n_red qep q primImpl D nAns_sess bPrim := by
  have hLeSlot1 : n_red ≤ sessQueryMaxSlot ℓ n_red := by unfold sessQueryMaxSlot; omega
  have hLeSlotF8 : sessQueryMaxF8 ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by
    unfold sessQueryMaxF8 sessQueryMaxSlot; omega
  have hLeSlotFs : sessQueryMaxFs ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by
    unfold sessQueryMaxFs sessQueryMaxSlot; omega
  have hLeSlotPub : sessQueryMaxPub ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by
    unfold sessQueryMaxPub sessQueryMaxSlot; omega
  have hWSess : 1 + wordsFor w n_red ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w hLeSlot1) 1) hSlotWords
  have hFSess : Fits w n_red := lt_of_le_of_lt hLeSlot1 hSlotFit
  have hWF8 : 1 + wordsFor w (sessQueryMaxF8 ℓ n_red) ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w hLeSlotF8) 1) hSlotWords
  have hFF8 : Fits w (sessQueryMaxF8 ℓ n_red) := lt_of_le_of_lt hLeSlotF8 hSlotFit
  have hWFs : 1 + wordsFor w (sessQueryMaxFs ℓ n_red) ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w hLeSlotFs) 1) hSlotWords
  have hFFs : Fits w (sessQueryMaxFs ℓ n_red) := lt_of_le_of_lt hLeSlotFs hSlotFit
  have hWPub : 1 + wordsFor w (sessQueryMaxPub ℓ n_red) ≤ bankSz w :=
    le_trans (Nat.add_le_add_left (wordsFor_mono w hLeSlotPub) 1) hSlotWords
  have hFPub : Fits w (sessQueryMaxPub ℓ n_red) := lt_of_le_of_lt hLeSlotPub hSlotFit
  have hA_sess : ∀ _ : (SessG ℓ).Domain, 1 ≤ nAns_sess := fun _ => hAnsSessPos
  have hA_f8 := sessFig8AnsCap_pos ℓ q n_red (Pt := X25519Pt)
  have hA_df := sessFig8DFAnsCap_pos ℓ q n_red (Pt := X25519Pt)
  have hA_fs := sessFsAnsCap_pos ℓ q n_red (Pt := X25519Pt)
  have hA_pub := sessPubAnsCap_pos ℓ q (Pt := X25519Pt)
  have hA_slot := sessSlotAnsCap_pos ℓ (Pt := X25519Pt)
  exact ⟨witSessionRAMReds,
    { spkLeakRed := sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_sess hWSess hFSess
      spkLeakRedU := sessAdv1Spec_witSpkU G_geom (wit_le_phaseTimeStd ..)
      hop2PrgRedK := fun _ _ =>
        sessCoin1Spec_witOpt _ _ G_geom (wit_le_phaseTimeStd ..) hA_sess hWSess hFSess
      hop2PrfRedK := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_sess hWSess hFSess
      challSim := sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_f8 hWF8 hFF8
      privRedB := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_f8 hWF8 hFF8
      redCKAAuth := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_f8 hWF8 hFF8
      redPRNGAuth := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_f8 hWF8 hFF8
      redFSAuth := fun _ _ _ _ _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_f8 hWF8 hFF8
      redCKAPriv := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_f8 hWF8 hFF8
      redCKAPrivU := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_f8 hWF8 hFF8
      redPRNGPriv := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_f8 hWF8 hFF8
      redFSPriv := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_f8 hWF8 hFF8
      redFSPrivCoin := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_f8 hWF8 hFF8
      pubRed := sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimePub ..) hA_fs hWFs hFFs
      prgRedZero := fun _ _ =>
        sessCoin2Spec_witOpt _ _ G_geom (wit_le_phaseTimePrg2 ..) hA_pub hWPub hFPub
      multiRed := fun _ =>
        sessAdv2Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeMulti ..) hA_pub hWPub hFPub
      slotSaltRed := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeSlot ..) hA_slot hSlotWords hSlotFit
      lSaltRed :=
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeSlot ..) hA_slot hSlotWords hSlotFit
      slotWireRed := fun _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeSlot ..) hA_slot hSlotWords hSlotFit
      lWireRed :=
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeSlot ..) hA_slot hSlotWords hSlotFit
      prgRedAuth := fun _ _ =>
        sessCoin2Spec_witOpt _ _ G_geom (wit_le_phaseTimePrg2 ..) hA_pub hWPub hFPub
      multiRedAuth := fun _ =>
        sessAdv2Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeMulti ..) hA_pub hWPub hFPub
      simFig8 := sessAdv1Spec_witOptP _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_sess hWSess hFSess
        (fun gq => by rcases gq with (((q1 | q2) | q3) | q4) | q5 <;> trivial)
      simDeliverForge := sessAdv1Spec_witOptP _ _ _ G_geom (wit_le_phaseTimeStd ..)
        hA_sess hWSess hFSess
        (fun gq => by rcases gq with (((q1 | q2) | q3) | q4) | q5 <;> trivial)
      epoch0Red := sessCoin1Spec_witOptP _ _ G_geom (wit_le_phaseTimeStd ..) hA_sess hWSess hFSess
        (fun gq => by rcases gq with (((q1 | q2) | q3) | q4) | q5 <;> trivial)
      uniformStartRed := sessCoin1Spec_witOptP _ _ G_geom (wit_le_phaseTimeStd ..)
        hA_sess hWSess hFSess
        (fun gq => by rcases gq with (((q1 | q2) | q3) | q4) | q5 <;> trivial)
      challSimDF := sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeK (by decide) ..) hA_df hWF8 hFF8
      B_cka := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8
      B_prng := fun _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8
      B_fs := fun _ _ _ _ _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8
      B_cka_u := fun _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8
      B_prng_u := fun _ _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8
      B_fs_u := fun _ _ _ _ _ _ _ _ _ =>
        sessAdv1Spec_witOpt _ _ _ G_geom (wit_le_phaseTimeStd ..) hA_df hWF8 hFF8 }⟩

/-- **Regime A (`w = 64, n = 2 ^ 20, ℓ = 1024`) real-hook `X25519Pt` witness** for
`SessionRedsPhaseSpecs`. -/
theorem sessionRedsPhaseSpecs_witness_regimeA (qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec 1024 X25519Pt) ProbComp)
    {bPrim : (sessPrimSpec 1024 X25519Pt).Domain → ℕ} :
    ∃ D : SessionRAMReds,
      SessionRedsPhaseSpecs 1024 X25519Pt 64 (2 ^ 20) qep q primImpl D
        (sessionGameAnsBound 1024 qep (2 ^ 20)) bPrim := by
  refine sessionRedsPhaseSpecs_real_witness bankGeom_session_regimeA ?_ ?_ primImpl
  · have := wordsFor_le_self 64 (sessQueryMaxSlot 1024 (2 ^ 20))
    unfold sessQueryMaxSlot at this; unfold sessQueryMaxSlot bankSz; omega
  · unfold Fits sessQueryMaxSlot; norm_num

/-- **Regime B (`w = 192, n = 2 ^ 130, ℓ = 999999`, `ramWireMax < 2 ^ 130`, NO `n ≤ ramWireMax`)
real-hook `X25519Pt` witness** for `SessionRedsPhaseSpecs`. -/
theorem sessionRedsPhaseSpecs_witness_regimeB (qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec 999999 X25519Pt) ProbComp)
    {bPrim : (sessPrimSpec 999999 X25519Pt).Domain → ℕ} :
    ramWireMax < 2 ^ 130 ∧
    ∃ D : SessionRAMReds,
      SessionRedsPhaseSpecs 999999 X25519Pt 192 (2 ^ 130) qep q primImpl D
        (sessionGameAnsBound 999999 qep (2 ^ 130)) bPrim := by
  refine ⟨by unfold ramWireMax; norm_num,
    sessionRedsPhaseSpecs_real_witness bankGeom_regimeB ?_ ?_ primImpl⟩
  · have := wordsFor_le_self 192 (sessQueryMaxSlot 999999 (2 ^ 130))
    unfold sessQueryMaxSlot at this; unfold sessQueryMaxSlot bankSz; norm_num at this ⊢; omega
  · unfold Fits sessQueryMaxSlot; norm_num

end PhaseSpecWitnesses

/-! ## §2. Unified `768`-Bit `PrefixCtx` (`(idA, (idB, s))`) & `StageInMode` Input Bridges -/

section PrefixCtxModes

@[simp] theorem encode_prefixCtx_length (ctx : PrefixCtx) :
    (BitCodec.encode ctx).length = 768 := by
  rcases ctx with ⟨idA, idB, s⟩
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_bitVec_length]

theorem encode_prefixCtx_eq (ctx : PrefixCtx) :
    BitCodec.encode ctx = BitCodec.encode (ctx.1, ctx.2.1) ++ BitCodec.encode ctx.2.2 := by
  rcases ctx with ⟨idA, idB, s⟩
  change BitCodec.encode idA ++ (BitCodec.encode idB ++ BitCodec.encode s) =
    (BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode s
  exact (List.append_assoc _ _ _).symm

theorem unpackWords_take_le {w : ℕ} (hw0 : 0 < w) (mem : ℕ → ℕ) (addr k n : ℕ) (hkn : k ≤ n) :
    unpackWords w mem addr k = (unpackWords w mem addr n).take k := by
  unfold unpackWords
  rw [List.take_take, Nat.min_eq_left hkn]
  have hwf : wordsFor w k ≤ wordsFor w n := wordsFor_mono w hkn
  have hSplit : List.range (wordsFor w n) =
      List.range (wordsFor w k) ++
        (List.range (wordsFor w n - wordsFor w k)).map (wordsFor w k + ·) := by
    have hAdd : wordsFor w k + (wordsFor w n - wordsFor w k) = wordsFor w n := by omega
    conv_lhs => rw [← hAdd, List.range_add]
  rw [hSplit, List.flatMap_append]
  have hLen : k ≤ ((List.range (wordsFor w k)).flatMap fun i => wordBits w (mem (addr + i))).length := by
    have hEach : ∀ l : List ℕ,
        (l.flatMap fun i => wordBits w (mem (addr + i))).length = w * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          simp [wordBits]
          ring
    rw [hEach, List.length_range]
    by_cases hk0 : k = 0
    · subst hk0; exact Nat.zero_le _
    · unfold wordsFor
      simp only [show ¬ w = 0 by omega, ↓reduceIte]
      have hMod : (k - 1) % w < w := Nat.mod_lt (k - 1) hw0
      have hDA : w * ((k - 1) / w) + (k - 1) % w = k - 1 := Nat.div_add_mod (k - 1) w
      have hLo : ((k - 1) / w + 1) * w ≤ k + w - 1 := by
        rw [Nat.add_one_mul, Nat.mul_comm ((k - 1) / w) w]
        omega
      have hGe : (k - 1) / w + 1 ≤ (k + w - 1) / w := (Nat.le_div_iff_mul_le hw0).2 hLo
      have hMul := Nat.mul_le_mul_left w hGe
      rw [Nat.mul_add_one] at hMul
      omega
  rw [List.take_append_of_le_length hLen]

/-- `unpackWords w mem (ctxSlotAddr w slotWords) 512 = BitCodec.encode (ctx.1, ctx.2.1)` whenever
`ctxExtendedInitP0` stores `BitCodec.encode ctx` (`768` bits) at `ctxSlotAddr w slotWords`. -/
theorem unpackWords_ctx512_of_ctx768 {w slotWords : ℕ} (hw0 : 0 < w)
    {mem : ℕ → ℕ} {ctx : PrefixCtx}
    (h768 : unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
      BitCodec.encode ctx) :
    unpackWords w mem (ctxSlotAddr w slotWords) 512 = BitCodec.encode (ctx.1, ctx.2.1) := by
  rw [encode_prefixCtx_length] at h768
  rw [unpackWords_take_le hw0 mem _ 512 768 (by decide), h768, encode_prefixCtx_eq]
  have h512 : (BitCodec.encode (ctx.1, ctx.2.1)).length = 512 := by
    rw [encode_pair_length, encode_idKey_length, encode_idKey_length]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/--Session input-length bounds (`≤ 1280 ≤ 4096`) across all concrete Session `In` types. -/
theorem sessionDynIn_len_unit (ids : IdentityKey × IdentityKey) :
    (BitCodec.encode (ids, ())).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_unit_length]; decide

theorem sessionDynIn_len_bv256 (ids : IdentityKey × IdentityKey) (s : BitVec 256) :
    (BitCodec.encode (ids, s)).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_bitVec_length]; decide

theorem sessionDynIn_len_rc (ids : IdentityKey × IdentityKey) (rc : BitVec 256 × BitVec 256) :
    (BitCodec.encode (ids, rc)).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_pair_length, encode_idKey_length,
    encode_idKey_length, encode_bitVec_length, encode_bitVec_length]; decide

theorem sessionDynIn_len_s_rc (ids : IdentityKey × IdentityKey) (s : BitVec 256)
    (rc : BitVec 256 × BitVec 256) :
    (BitCodec.encode (ids, (s, rc))).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_pair_length, encode_pair_length,
    encode_idKey_length, encode_idKey_length, encode_bitVec_length, encode_bitVec_length,
    encode_bitVec_length]; decide

/-- `StageInFits` + `StageInSmall` for `.constBits []`, `.ctxPlusConst 512 []`, `.ctxPlusConst 768 []`,
`.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256`, `.ctxPlusSlot 512 (topSlot28 w slotWords) 512`,
and `.ctxPlusSlot 768 (topSlot28 w slotWords) 512`. -/
theorem sessionStageIn_fits_and_small {w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords) :
    (∀ d ≤ 8, StageInFits w slotWords d (.constBits []) ∧ StageInSmall w slotWords (.constBits [])) ∧
    (∀ d ≤ 8, StageInFits w slotWords d (.ctxPlusConst 512 []) ∧
      StageInSmall w slotWords (.ctxPlusConst 512 [])) ∧
    (∀ d ≤ 8, StageInFits w slotWords d (.ctxPlusConst 768 []) ∧
      StageInSmall w slotWords (.ctxPlusConst 768 [])) ∧
    (∀ j : Fin 8,
      StageInFits w slotWords (j.val + 1) (.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256) ∧
      StageInSmall w slotWords (.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256)) ∧
    (∀ d ≤ 8,
      StageInFits w slotWords d (.ctxPlusSlot 512 (topSlot28 w slotWords) 512) ∧
      StageInSmall w slotWords (.ctxPlusSlot 512 (topSlot28 w slotWords) 512)) ∧
    (∀ d ≤ 8,
      StageInFits w slotWords d (.ctxPlusSlot 768 (topSlot28 w slotWords) 512) ∧
      StageInSmall w slotWords (.ctxPlusSlot 768 (topSlot28 w slotWords) 512)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hSF := G_geom.hSlot_fit
  have hSlot512 : wordsFor w 512 ≤ slotWords := le_trans (wordsFor_mono w (by decide)) hSlot768
  have hSlot256 : wordsFor w 256 ≤ slotWords := le_trans (wordsFor_mono w (by decide)) hSlot768
  have hw1280 : wordsFor w 1280 ≤ 20 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 (by omega))
  have hw768 : wordsFor w 768 ≤ 20 := le_trans (wordsFor_mono w (by decide)) hw1280
  have hw1024 : wordsFor w 1024 ≤ 20 := le_trans (wordsFor_mono w (by decide)) hw1280
  have hw512 : wordsFor w 512 ≤ 20 := le_trans (wordsFor_mono w (by decide)) hw1280
  have hFit1280 : Fits w 1280 := lt_of_lt_of_le (by decide : 1280 < 2 ^ 64) hPow64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact ⟨⟨Nat.two_pow_pos w, by rw [packBits_nil]; simp; omega⟩,
      ⟨by unfold immCapC; decide, by rw [packBits_nil]; simp; omega⟩⟩
  · intro d hd
    exact ⟨⟨lt_of_le_of_lt (by decide : 512 ≤ 1280) hFit1280, hSlot512,
      by rw [List.length_nil, wordsFor_zero]; exact Nat.zero_le _,
      by simp; omega, hd⟩,
      ⟨by unfold immCapC; decide, by unfold immCapC; decide,
       by rw [packBits_nil]; simp⟩⟩
  · intro d hd
    exact ⟨⟨lt_of_le_of_lt (by decide : 768 ≤ 1280) hFit1280, hSlot768,
      by rw [List.length_nil, wordsFor_zero]; exact Nat.zero_le _,
      by simp; omega, hd⟩,
      ⟨by unfold immCapC; decide, by unfold immCapC; decide,
       by rw [packBits_nil]; simp⟩⟩
  · intro j
    have hj := j.isLt
    have hUpEnd : upGQSlot w slotWords (j.val + 1) + wordsFor w 256 ≤ 15 * bankSz w := by
      unfold upGQSlot slotBase
      have : (3 + 3 * (j.val + 1) + 1) * slotWords ≤ 32 * slotWords :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact ⟨⟨lt_of_le_of_lt (by decide : 512 + 256 ≤ 1280) hFit1280, hSlot512,
      by unfold upGQSlot slotBase; omega, hUpEnd,
      by change 1 + wordsFor w 768 ≤ bankSz w; omega⟩,
      ⟨by unfold immCapC; decide,
       G_geom.slot_lt_immCap (s := 3 + 3 * (j.val + 1)) (by omega),
       by unfold immCapC; decide⟩⟩
  · intro _ _
    have hT28End : topSlot28 w slotWords + wordsFor w 512 ≤ 15 * bankSz w := by
      unfold topSlot28 slotBase
      have : 29 * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by decide)
      omega
    exact ⟨⟨lt_of_le_of_lt (by decide : 512 + 512 ≤ 1280) hFit1280, hSlot512,
      by unfold topSlot28 slotBase; omega, hT28End,
      by change 1 + wordsFor w 1024 ≤ bankSz w; omega⟩,
      ⟨by unfold immCapC; decide, G_geom.slot_lt_immCap (s := 28) (by decide),
       by unfold immCapC; decide⟩⟩
  · intro _ _
    have hT28End : topSlot28 w slotWords + wordsFor w 512 ≤ 15 * bankSz w := by
      unfold topSlot28 slotBase
      have : 29 * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by decide)
      omega
    exact ⟨⟨hFit1280, hSlot768,
      by unfold topSlot28 slotBase; omega, hT28End,
      by change 1 + wordsFor w 1280 ≤ bankSz w; omega⟩,
      ⟨by unfold immCapC; decide, G_geom.slot_lt_immCap (s := 28) (by decide),
       by unfold immCapC; decide⟩⟩

end PrefixCtxModes


/-! ## §3. `SplitQWithin` / `CoinQWithin` Query Extraction, Tight-Fuel `eqOnAnsAt`, `capQ`-Stripping,
& `Step*Spec` / `Coin*Spec` Converters -/

section ConvertersAndCapStrip

/-- Extract `.inr (.inl _)` and `.inr (.inr _)` `IsQueryBoundP` from `SplitQWithin`. -/
theorem isQueryBoundP_of_splitQWithin {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bPrimWords qPrim wExtra qGame : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {α : Type} {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    (h : SplitQWithin w bPrim ansG bPrimWords t qPrim wExtra qGame) :
    IsQueryBoundP t (fun q => q matches .inr (.inl _)) qPrim ∧
    IsQueryBoundP t (fun q => q matches .inr (.inr _)) qGame := by
  induction t using OracleComp.inductionOn generalizing qPrim wExtra qGame with
  | pure _ => exact ⟨by simp, by simp⟩
  | query_bind q mx ih =>
      simp only [SplitQWithin, OracleComp.construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      rcases q with u | (pq | gq)
      · exact ⟨⟨Or.inl (by simp), fun v => (ih v (h v)).1⟩,
          ⟨Or.inl (by simp), fun v => (ih v (h v)).2⟩⟩
      · obtain ⟨hqP, _, hRec⟩ := h
        exact ⟨⟨Or.inr (by omega), fun v => by simpa using (ih v (hRec v)).1⟩,
          ⟨Or.inl (by simp), fun v => by simpa using (ih v (hRec v)).2⟩⟩
      · obtain ⟨hqG, hRec⟩ := h
        exact ⟨⟨Or.inl (by simp), fun v => by simpa using (ih v (hRec v)).1⟩,
          ⟨Or.inr (by omega), fun v => by simpa using (ih v (hRec v)).2⟩⟩

/-- Extract `.isRight` `IsQueryBoundP` from `CoinQWithin`. -/
theorem isQueryBoundP_of_coinQWithin {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bPrimWords qP wEx : ℕ} {bPrim : Prim.Domain → ℕ}
    {α : Type} {t : OracleComp (unifSpec + specAnsAt Prim bPrim) α}
    (h : CoinQWithin w bPrim bPrimWords t qP wEx) :
    IsQueryBoundP t (fun q => q.isRight = true) qP := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff]
      rcases q with u | pq
      · exact ⟨Or.inl (by simp), fun v => ih v (h v)⟩
      · obtain ⟨hqP, _, hRec⟩ := h
        exact ⟨Or.inr (by omega), fun v => by simpa using ih v (hRec v)⟩

private theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (k : ℕ) (p : RAMProgram r), (advQuerySitesAux k p).length ≤ p.length
  | _, [] => Nat.zero_le _
  | k, ins :: rest => by
      cases ins <;> simp only [advQuerySitesAux, List.length_cons]
      all_goals
        have ih := advQuerySitesAux_length_le (k + 1) rest
        omega

/-- Convert `SessCoin1Spec` directly into a tight-fuel `Coin1Spec` (plus `ansPredIn` preservation). -/
theorem sessCoin1Spec_to_coin1Spec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι₀ ιG : Type} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀)
    (hLawPt : LawfulBitCodec Pt)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} [BitCodec In]
    (dIn : In)
    {r_A w slotWords n_red qF c_map tBudget : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : OracleRAMTransducer}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w)
    (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim) :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
      (Inv : Ctx → ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop),
      let R' := tighten1 R tInit tStep tFin
      let ws := coinWire ℓ Pt (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
          R' hr' ws toIn inMode qF Q_init Q_step Q_fin Inv ∧
        (∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R'.r), Inv o (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R'.handleP R'.tStep Q_step.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧
                ansPredIn gq (ws.game.decR gq outBits) ∧
                Inv o fuel snap')
              snap (ws.game.encQ gq)) ∧
        tInit ≤ R.tInit ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tStep ≤ stepFuel w R.tStep R.tStepK ws.game gq) ∧
        tFin ≤ R.tFin ∧
        tInit + qF * tStep + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have h42LtW : 2 ^ 42 < 2 ^ w := lt_of_lt_of_le (by decide : 2 ^ 42 < 2 ^ 64) hPow64
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, InvX,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tStep' := if qF = 0 then 0 else tStep
  have htS'_le : tStep' ≤ tStep := by dsimp [tStep']; split_ifs <;> omega
  have hMulEq : qF * tStep' = qF * tStep := by dsimp [tStep']; split_ifs with h0 <;> simp [h0]
  have hTIB : tInit ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTFB : tFin ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTSB : tStep' ≤ bankSz w := by
    dsimp [tStep']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le tStep) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hwTI : w * tInit < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTF : w * tFin < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTS : w * tStep' < 2 ^ w := by
    dsimp [tStep']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le tStep) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  let Inv : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvX x fuel snap
  have hStepPred : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handleP tStep' Q_step.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
            Inv o fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R.handleP tStep' bPrim snap (BitCodec.encode gq) ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R.handleP tStep' Q_step snap (BitCodec.encode gq) := by
    rintro o fuel snap ⟨hFLe, x, hx4, hInvX⟩ gq hqP hgq
    have hqF_ne : qF ≠ 0 := by omega
    have hEq : tStep' = tStep := by simp [tStep', hqF_ne]
    rw [hEq]
    obtain ⟨hHS, hCS, hQS⟩ := (hPh x hx4).2.1 fuel snap hInvX gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
      (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ⟨by omega, x, hx4, h4⟩⟩), hCS, hQS⟩
  refine ⟨tInit, tStep', tFin, Q_init, Q_step, Q_fin, Inv, hSpec.hr_hi, ?_,
    fun o fuel snap hInv gq hqP hgq => (hStepPred o fuel snap hInv gq hqP hgq).1,
    htI, fun gq hqP hgq => le_trans htS'_le (htS gq hqP hgq), htF,
    by rw [hMulEq]; exact hTBnd, hQP, hbI, hbS, hbF, hwEx⟩
  exact
    { hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn
      hFitIn := hFitIn
      hInFits := hInFits
      hInSmall := hInSmall
      hInSpec := hInSpec
      hInitP0Pres := hInitP0Pres
      hSitesInit := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.initP) (by omega)) h42LtW
      hSitesHandle := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.handleP) (by omega)) h42LtW
      hSitesFin := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.finishP) (by omega)) h42LtW
      hTInitBank := hTIB
      hwTInit := hwTI
      hTStepBank := hTSB
      hwTStep := hwTS
      hTFinBank := hTFB
      hwTFin := hwTF
      hQFuelFit := hQFFit
      hQFuelSmall := hQFSm
      hInit := fun o rc => by
        have hx4 := hIn4096 o rc
        obtain ⟨⟨hHI, hCI, hQI⟩, _, _⟩ := hPh (toIn o rc) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨le_rfl, toIn o rc, hx4, h⟩), hCI, hQI⟩
      hStep := fun o fuel snap hInv gq hgq hqP => by
        obtain ⟨hHS, hCS, hQS⟩ := hStepPred o fuel snap hInv gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩), hCS, hQS⟩
      hFin := fun o fuel snap ⟨_, x, hx4, hInvX⟩ b => (hPh x hx4).2.2 fuel snap hInvX b }

/-- Convert `SessCoin2Spec` directly into a tight-fuel `Coin2Spec` (`qFuel₁ = qFuel₂ = qF`). -/
theorem sessCoin2Spec_to_coin2Spec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι₀ ιG : Type} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀)
    (hLawPt : LawfulBitCodec Pt)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} [BitCodec In]
    (dIn : In)
    {r_A w slotWords n_red qF c_map tBudget : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : TwoStageRAMTransducer}
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hSlotAnsIn : wordsFor w nAns_in ≤ slotWords)
    (hFitAnsIn1 : Fits w (nAns_in + 1))
    (hInFits : StageInFits w slotWords j.val inMode)
    (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256),
      (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w)
    (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim) :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
      (InvPre InvPost : Ctx → ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop)
      (InvFin : Ctx → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop),
      let R' := tighten2 R tInit tPre tRes tPost tCD tFin
      let ws := coinWire2 ℓ Pt (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
          G_geom R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
          InvPre InvPost InvFin ∧
        tInit ≤ R.tInit ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tPre ≤ stepFuel w R.tPre R.tPreK ws.game gq) ∧
        tRes ≤ R.tRes ∧
        (∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          tPost ≤ stepFuel w R.tPost R.tPostK ws.game gq) ∧
        tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
        tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
          Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
        Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G_geom.hw_lo
  have h42LtW : 2 ^ 42 < 2 ^ w := lt_of_lt_of_le (by decide : 2 ^ 42 < 2 ^ 64) hPow64
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
      InvPreX, InvPostX, InvFinX, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tPre' := if qF = 0 then 0 else tPre
  let tPost' := if qF = 0 then 0 else tPost
  have htPr'_le : tPre' ≤ tPre := by dsimp [tPre']; split_ifs <;> omega
  have htPo'_le : tPost' ≤ tPost := by dsimp [tPost']; split_ifs <;> omega
  have hMulPr : qF * tPre' = qF * tPre := by dsimp [tPre']; split_ifs with h0 <;> simp [h0]
  have hMulPo : qF * tPost' = qF * tPost := by dsimp [tPost']; split_ifs with h0 <;> simp [h0]
  have hTIB : tInit ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTRB : tRes ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTCB : tCD ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTFB : tFin ≤ bankSz w := le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTPrB : tPre' ≤ bankSz w := by
    dsimp [tPre']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le tPre) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hTPoB : tPost' ≤ bankSz w := by
    dsimp [tPost']; split_ifs with h0
    · exact Nat.zero_le _
    · have := le_mul_of_one_le_left (Nat.zero_le tPost) (by omega : 1 ≤ qF)
      exact le_trans (by omega) (le_trans hTBnd hTimeBank)
  have hwTI : w * tInit < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTR : w * tRes < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTC : w * tCD < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTF : w * tFin < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTPr : w * tPre' < 2 ^ w := by
    dsimp [tPre']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le tPre) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  have hwTPo : w * tPost' < 2 ^ w := by
    dsimp [tPost']; split_ifs with h0
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos w
    · have := le_mul_of_one_le_left (Nat.zero_le tPost) (by omega : 1 ≤ qF)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans (by omega) hTBnd)) hwTime
  let InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPreX x fuel snap
  let InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPostX x fuel snap
  let InvFin : Ctx → RAMSnapshot R.r → Prop :=
    fun _ snap => ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvFinX x snap
  refine ⟨tInit, tPre', tRes, tPost', tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
    InvPre, InvPost, InvFin, hSpec.hr_hi, ?_,
    htI, fun gq hqP hgq => le_trans htPr'_le (htPr gq hqP hgq), htR,
    fun gq hqP hgq => le_trans htPo'_le (htPo gq hqP hgq), htC, htF,
    by rw [hMulPr, hMulPo]; exact hTBnd, hQP,
    hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩
  exact
    { hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hIn2Enc := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn
      hFitIn := hFitIn
      hAnsInLe := hAnsInLe
      hSlotAnsIn := hSlotAnsIn
      hFitAnsIn1 := hFitAnsIn1
      hInFits := hInFits
      hInSmall := hInSmall
      hInSpec := hInSpec
      hInitP0Pres := hInitP0Pres
      hSitesInit := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.initP) (by omega)) h42LtW
      hSitesPre := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.handlePreP) (by omega)) h42LtW
      hSitesRes := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.resumeP) (by omega)) h42LtW
      hSitesPost := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.handlePostP) (by omega)) h42LtW
      hSitesCD := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.chDoneP) (by omega)) h42LtW
      hSitesFin := lt_of_le_of_lt
        (le_trans (advQuerySitesAux_length_le 0 R.finishP) (by omega)) h42LtW
      hTInitBank := hTIB
      hwTInit := hwTI
      hTPreBank := hTPrB
      hwTPre := hwTPr
      hTResBank := hTRB
      hwTRes := hwTR
      hTPostBank := hTPoB
      hwTPost := hwTPo
      hTCDBank := hTCB
      hwTCD := hwTC
      hTFinBank := hTFB
      hwTFin := hwTF
      hQFuel1Fit := hQFFit
      hQFuel1Small := hQFSm
      hQFuel2Fit := hQFFit
      hQFuel2Small := hQFSm
      hInit := fun o rc => by
        have hx4 := hIn4096 o rc
        obtain ⟨⟨hHI, hCI, hQI⟩, _, _, _, _, _⟩ := hPh (toIn o rc) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨le_rfl, toIn o rc, hx4, h⟩), hCI, hQI⟩
      hPre := fun o fuel₁' snap ⟨hFLe, x, hx4, hIPre⟩ gq hgq hqP => by
        have hqF_ne : qF ≠ 0 := by omega
        have hEq : tPre' = tPre := by simp [tPre', hqF_ne]
        dsimp only [tighten2, stepFuel]
        rw [hEq]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.1 fuel₁' snap hIPre gq hqP hgq
        refine ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h) ?_, hCP, hQP0⟩
        intro outB sn hOut
        rcases outB with _ | ⟨hd, tl⟩
        · exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
        · cases hd
          · exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
          · exact ⟨ramPhaseHaltsStepAt_mono hOut.1 le_rfl le_rfl le_rfl (fun _ h => h)
              (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨le_rfl, x, hx4, h3⟩⟩), hOut.2.1, hOut.2.2⟩
      hPost := fun o fuel₂' snap ⟨hFLe, x, hx4, hIPost⟩ gq hgq hqP => by
        have hqF_ne : qF ≠ 0 := by omega
        have hEq : tPost' = tPost := by simp [tPost', hqF_ne]
        dsimp only [tighten2, stepFuel]
        rw [hEq]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.2.1 fuel₂' snap hIPost gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨by omega, x, hx4, h3⟩⟩), hCP, hQP0⟩
      hCD := fun o fuel₁ snap ⟨_, x, hx4, hIPre⟩ b => by
        obtain ⟨hHC, hCC, hQC0⟩ := (hPh x hx4).2.2.2.1 fuel₁ snap hIPre b
        exact ⟨ramPhaseHaltsStepAt_mono hHC le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨x, hx4, h⟩), hCC, hQC0⟩
      hPostFin := fun o fuel₂ snap ⟨_, x, hx4, hIPost⟩ =>
        ⟨x, hx4, (hPh x hx4).2.2.2.2.1 fuel₂ snap hIPost⟩
      hFin := fun o snap ⟨x, hx4, hIFin⟩ b => (hPh x hx4).2.2.2.2.2 snap hIFin b }/-! ### `restrictAnsAt` Multi-Hop `IsQueryBoundP` Composition (`step1`, `step2`, `coin1`, `coin2`) -/

theorem isQueryBoundP_bind_add {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {p : spec.Domain → Prop} [DecidablePred p] {m : OracleComp spec α}
    {k : α → OracleComp spec β} {q₁ q₂ : ℕ}
    (h₁ : IsQueryBoundP m p q₁)
    (h₂ : ∀ a ∈ support m, IsQueryBoundP (k a) p q₂) :
    IsQueryBoundP (m >>= k) p (q₁ + q₂) := by
  induction m using OracleComp.inductionOn generalizing q₁ with
  | pure a =>
      simpa using isQueryBoundP_mono_nat (h₂ a (by simp)) (by omega)
  | query_bind q mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      obtain ⟨hp, hRec⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₁
      refine ⟨hp.imp id (by omega), fun r => ?_⟩
      have hSub := ih r (hRec r) fun a ha => h₂ a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)
      exact isQueryBoundP_mono_nat hSub (by rcases hp with hnp | hpos <;> split_ifs <;> omega)

private theorem isQueryBoundP_bind_pure_zero {ι : Type} {S : OracleSpec.{0, 0} ι}
    {α β : Type} {P : S.Domain → Prop} [DecidablePred P] {q : ℕ}
    {oa : OracleComp S α} (h : IsQueryBoundP oa P q)
    (f : α → OracleComp S β) (hf : ∀ a ∈ support oa, ∃ b, f a = pure b) :
    IsQueryBoundP (oa >>= f) P q := by
  simpa only [Nat.add_zero] using isQueryBoundP_bind_add (q₂ := 0) h fun a ha => by
    obtain ⟨b, hb⟩ := hf a ha
    rw [hb]
    simp

private theorem isQueryBoundP_simulateQ_bind_pure {ι₁ ι₂ : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {α β γ : Type} {P : S₂.Domain → Prop} [DecidablePred P] {q : ℕ}
    (so : QueryImpl S₁ (OracleComp S₂))
    {oa : OracleComp S₁ (α × β)} (h : IsQueryBoundP (simulateQ so oa) P q)
    (g : α → γ) :
    IsQueryBoundP (simulateQ so (oa >>= fun (a, _) => pure (g a))) P q := by
  rw [simulateQ_bind]
  exact isQueryBoundP_bind_pure_zero h _ (fun ⟨a, _⟩ _ => ⟨g a, by simp only [simulateQ_pure]⟩)

private theorem isQueryBoundP_bind_le {ι : Type} {S : OracleSpec.{0, 0} ι}
    {α β : Type} {P : S.Domain → Prop} [DecidablePred P] {q₁ q₂ q : ℕ}
    {oa : OracleComp S α} {ob : α → OracleComp S β}
    (h₁ : IsQueryBoundP oa P q₁)
    (h₂ : ∀ a ∈ support oa, IsQueryBoundP (ob a) P q₂)
    (hle : q₁ + q₂ ≤ q) :
    IsQueryBoundP (oa >>= ob) P q :=
  isQueryBoundP_mono_nat (isQueryBoundP_bind_add h₁ h₂) hle

private theorem isQueryBoundP_of_iff {ι : Type} {S : OracleSpec.{0, 0} ι} {α : Type}
    {P₁ P₂ : S.Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ q, P₁ q ↔ P₂ q) {n : ℕ} {oa : OracleComp S α}
    (h : IsQueryBoundP oa P₁ n) : IsQueryBoundP oa P₂ n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      obtain ⟨h0, hr⟩ := h
      refine ⟨h0.imp_left (mt (hiff q).2), fun r => ?_⟩
      have hsub := ih r (hr r)
      by_cases hp : P₁ q
      · have hp2 : P₂ q := (hiff q).1 hp
        simpa [hp, hp2] using hsub
      · have hp2 : ¬ P₂ q := mt (hiff q).2 hp
        simpa [hp, hp2] using hsub

/-- Query-bound preservation of `AE.liftComp` along `restrictAnsAt`. -/
@[expose] def AmbEnvLiftQB {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP) : Prop :=
  ∀ {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {qP qG : ℕ}
    (X : OracleComp (unifSpec + (Prim + W)) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inl _)) qP →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inr _)) qG →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X))
      (fun q => q matches .inr (.inl _)) qP ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X))
      (fun q => q matches .inr (.inr _)) qG

theorem ambEnvLiftQB_l2Adv {ιP ιW : Type} (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l2Adv Prim W_leaf bPrim bChal) :=
  fun _ hP hG => ⟨hP, hG⟩

theorem ambEnvLiftQB_l2Coin {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l2Coin Prim bPrim) :=
  fun _ hP hG => ⟨hP, hG⟩

private theorem liftPrimInrAdv_isQueryBoundP_restrictAnsAt {ιB ιP ιW : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP) (W : OracleSpec.{0, 0} ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) {ansW : W.Domain → ℕ}
    {α : Type} {qP qG : ℕ} (X : OracleComp (unifSpec + (Prim + W)) α)
    (hP : IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inl _)) qP)
    (hG : IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inr _)) qG) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := (Base + Prim) + W)
          (ansBudgetSum (ansBudgetSum bBase bPrim) ansW))
        (simulateQ (liftPrimInrAdv Base Prim W) X))
      (fun q => q matches .inr (.inl _)) qP ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := (Base + Prim) + W)
          (ansBudgetSum (ansBudgetSum bBase bPrim) ansW))
        (simulateQ (liftPrimInrAdv Base Prim W) X))
      (fun q => q matches .inr (.inr _)) qG := by
  let S₁ := unifSpec + specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)
  let S₂ := unifSpec + specAnsAt ((Base + Prim) + W) (ansBudgetSum (ansBudgetSum bBase bPrim) ansW)
  induction X using OracleComp.inductionOn generalizing qP qG with
  | pure _ => exact ⟨by simp, by simp⟩
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, liftPrimInrAdv] at hP hG ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inl u) : OracleComp S₁ _) >>= _) _ qP at hP
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inl u) : OracleComp S₁ _) >>= _) _ qG at hG
        obtain ⟨_, rP⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
        obtain ⟨_, rG⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hG
        change IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inl u) : OracleComp S₂ _) >>= _) _ qP ∧
               IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inl u) : OracleComp S₂ _) >>= _) _ qG
        rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        exact ⟨⟨Or.inl (by simp), fun r => (ih r (by simpa using rP r) (by simpa using rG r)).1⟩,
               ⟨Or.inl (by simp), fun r => (ih r (by simpa using rP r) (by simpa using rG r)).2⟩⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, liftPrimInrAdv,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP hG ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inr (.inl pq)) : OracleComp S₁ _) >>= _) _ qP at hP
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inr (.inl pq)) : OracleComp S₁ _) >>= _) _ qG at hG
        obtain ⟨hpP, rP⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
        obtain ⟨_, rG⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hG
        have hqP0 : 0 < qP := hpP.resolve_left (by simp)
        change IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inr (.inl (.inr pq))) : OracleComp S₂ _) >>= _) _ qP ∧
               IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inr (.inl (.inr pq))) : OracleComp S₂ _) >>= _) _ qG
        rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        refine ⟨⟨Or.inr hqP0, fun a => ?_⟩, ⟨Or.inl (by simp), fun a => ?_⟩⟩
        · have hShP : ShortAnsAt Prim bPrim pq a.1 :=
            (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a.1).1
              ((shortAnsAt_sum_inl_iff _ _ (ansBudgetSum bBase bPrim) ansW (.inr pq) a.1).1 a.2)
          let a₁ : (specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)).Range (.inl pq) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bPrim ansW pq a.1).2 hShP⟩
          simpa using (ih a.1 (by simpa using rP a₁) (by simpa using rG a₁)).1
        · have hShP : ShortAnsAt Prim bPrim pq a.1 :=
            (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a.1).1
              ((shortAnsAt_sum_inl_iff _ _ (ansBudgetSum bBase bPrim) ansW (.inr pq) a.1).1 a.2)
          let a₁ : (specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)).Range (.inl pq) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bPrim ansW pq a.1).2 hShP⟩
          simpa using (ih a.1 (by simpa using rP a₁) (by simpa using rG a₁)).2
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, liftPrimInrAdv,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hP hG ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inr (.inr wq)) : OracleComp S₁ _) >>= _) _ qP at hP
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inr (.inr wq)) : OracleComp S₁ _) >>= _) _ qG at hG
        obtain ⟨_, rP⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hP
        obtain ⟨hpG, rG⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hG
        have hqG0 : 0 < qG := hpG.resolve_left (by simp)
        change IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inr (.inr wq)) : OracleComp S₂ _) >>= _) _ qP ∧
               IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inr (.inr wq)) : OracleComp S₂ _) >>= _) _ qG
        rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        refine ⟨⟨Or.inl (by simp), fun a => ?_⟩, ⟨Or.inr hqG0, fun a => ?_⟩⟩
        · have hShW : ShortAnsAt W ansW wq a.1 :=
            (shortAnsAt_sum_inr_iff _ _ (ansBudgetSum bBase bPrim) ansW wq a.1).1 a.2
          let a₁ : (specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)).Range (.inr wq) :=
            ⟨a.1, (shortAnsAt_sum_inr_iff _ _ bPrim ansW wq a.1).2 hShW⟩
          simpa using (ih a.1 (by simpa using rP a₁) (by simpa using rG a₁)).1
        · have hShW : ShortAnsAt W ansW wq a.1 :=
            (shortAnsAt_sum_inr_iff _ _ (ansBudgetSum bBase bPrim) ansW wq a.1).1 a.2
          let a₁ : (specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)).Range (.inr wq) :=
            ⟨a.1, (shortAnsAt_sum_inr_iff _ _ bPrim ansW wq a.1).2 hShW⟩
          simpa using (ih a.1 (by simpa using rP a₁) (by simpa using rG a₁)).2

theorem ambEnvLiftQB_l3Adv {ιB ιP ιW : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) := by
  intro _ W _ _ _ _ _ _ X hP hG
  dsimp only [ambEnv_l3Adv]
  obtain ⟨h1, h2⟩ := liftPrimInrAdv_isQueryBoundP_restrictAnsAt Base Prim W bBase bPrim X hP hG
  exact ⟨isQueryBoundP_of_iff (by rintro (_ | ((_ | _) | _)) <;> simp) h1,
         isQueryBoundP_of_iff (by rintro (_ | ((_ | _) | _)) <;> simp) h2⟩

theorem ambEnvLiftQB_l3Coin {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l3Coin Base Prim bBase bPrim) := by
  intro _ W _ _ _ _ _ _ X hP hG
  dsimp only [ambEnv_l3Coin]
  obtain ⟨h1, h2⟩ := liftPrimInrAdv_isQueryBoundP_restrictAnsAt Base Prim W bBase bPrim X hP hG
  exact ⟨isQueryBoundP_of_iff (by rintro (_ | ((_ | _) | _)) <;> simp) h1,
         isQueryBoundP_of_iff (by rintro (_ | ((_ | _) | _)) <;> simp) h2⟩

/-- Query-bound preservation of `CE.liftCoin` along `restrictAnsAt`. -/
@[expose] def CoinTopEnvLiftQB {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) : Prop :=
  ∀ {α : Type} {qP : ℕ} (X : OracleComp (unifSpec + Prim) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim) bPrim) X)
      (fun q => q.isRight = true) qP →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X))
      (fun q => q.isRight = true) qP

theorem coinTopEnvLiftQB_l2 {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    CoinTopEnvLiftQB (coinTopEnv_l2 Prim bPrim) :=
  fun _ h => h

theorem coinTopEnvLiftQB_l3 {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    CoinTopEnvLiftQB (coinTopEnv_l3 Base Prim bBase bPrim) := by
  intro α qP X h
  let S₁ := unifSpec + specAnsAt Prim bPrim
  let S₂ := unifSpec + specAnsAt (Base + Prim) (ansBudgetSum bBase bPrim)
  change IsQueryBoundP
    (simulateQ (restrictAnsAt (spec := Base + Prim) (ansBudgetSum bBase bPrim))
      (simulateQ (liftPrimInrCoin Base Prim) X)) _ qP
  induction X using OracleComp.inductionOn generalizing qP with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | pq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, liftPrimInrCoin] at h ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inl u) : OracleComp S₁ _) >>= _) _ qP at h
        obtain ⟨_, rP⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        change IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inl u) : OracleComp S₂ _) >>= _) _ qP
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using rP r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, liftPrimInrCoin,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S₁) (.inr pq) : OracleComp S₁ _) >>= _) _ qP at h
        obtain ⟨hpP, rP⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        have hqP0 : 0 < qP := hpP.resolve_left (by simp)
        change IsQueryBoundP ((OracleSpec.query (spec := S₂) (.inr (.inr pq)) : OracleComp S₂ _) >>= _) _ qP
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hqP0, fun a => ?_⟩
        have hShP : ShortAnsAt Prim bPrim pq a.1 :=
          (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a.1).1 a.2
        simpa using ih a.1 (by simpa using rP ⟨a.1, hShP⟩)

/-- **1-Stage `step1AdvSub` `IsQueryBoundP` along `restrictAnsAt`:** propagates any child `.inr (.inl _)`
query bound `q_sub` to `q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)` and bounds
`.inr (.inr _)` by `Q_init.qGame + qFuel * Q_step.qGame + Q_fin.qGame`. -/
theorem step1_isQueryBoundP_restrictAnsAt {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    (hLiftQB : AmbEnvLiftQB AE)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {q_sub : ℕ}
    (hSubQB : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in))
          (sub.comp a))
        (fun q => q matches .inr (.inl _)) q_sub)
    (x_out : outIn) :
    let comp_out := ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inl _))
      (q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inr _))
      (Q_init.qGame + qFuel * Q_step.qGame + Q_fin.qGame) := by
  let S_in := unifSpec + specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)
  let S_out := unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
  have hFinQB : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv fuel snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (AE.liftComp G_out
            (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap
              (ws.cAOut.encode b)) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q matches .inr (.inl _)) Q_fin.qPrim ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (AE.liftComp G_out
            (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap
              (ws.cAOut.encode b)) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q matches .inr (.inr _)) Q_fin.qGame := by
    intro fuel snap hInv b
    obtain ⟨_, _, hQF⟩ := S.hFin fuel snap hInv b
    obtain ⟨hP0, hG0⟩ := isQueryBoundP_of_splitQWithin hQF
    obtain ⟨hPL, hGL⟩ := hLiftQB _ hP0 hG0
    exact ⟨isQueryBoundP_simulateQ_bind_pure _ hPL ws.cOut.decodeOut,
           isQueryBoundP_simulateQ_bind_pure _ hGL ws.cOut.decodeOut⟩
  have hLoop : ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem fuel : ℕ)
      (snap : RAMSnapshot R.r),
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      Inv fuel snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (b, snap₁) =>
              AE.liftComp G_out
                (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁
                  (ws.cAOut.encode b)) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q matches .inr (.inl _))
        (q_rem + fuel * Q_step.qPrim + Q_fin.qPrim) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (b, snap₁) =>
              AE.liftComp G_out
                (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁
                  (ws.cAOut.encode b)) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q matches .inr (.inr _))
        (fuel * Q_step.qGame + Q_fin.qGame) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel snap _ _ hInv
        simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]
        obtain ⟨hFP, hFG⟩ := hFinQB fuel snap hInv b
        exact ⟨isQueryBoundP_mono_nat hFP (by omega), isQueryBoundP_mono_nat hFG (by omega)⟩
    | query_bind q mx ih =>
        intro q_rem fuel snap hSh hQB hInv
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          exact ⟨⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel snap (hSh r) (by simpa using rQB r) hInv).1⟩,
                 ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel snap (hSh r) (by simpa using rQB r) hInv).2⟩⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          refine ⟨⟨Or.inr (by omega), fun a => ?_⟩, ⟨Or.inl (by simp), fun a => ?_⟩⟩
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            have hSub := (ih a.1 (q_rem - 1) fuel snap (hSh a.1 hShA) (by simpa using rQB a_in) hInv).1
            exact isQueryBoundP_mono_nat hSub (by simp; omega)
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            exact (ih a.1 (q_rem - 1) fuel snap (hSh a.1 hShA) (by simpa using rQB a_in) hInv).2
        · cases fuel with
          | zero =>
              simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
              obtain ⟨hFP, hFG⟩ := hFinQB 0 snap hInv ws.cAOut.defaultVal
              exact ⟨isQueryBoundP_mono_nat hFP (by omega), isQueryBoundP_mono_nat hFG (by omega)⟩
          | succ fuel' =>
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHS, _, hQS⟩ := S.hStep fuel' snap hInv gq hqP hgqFit
              obtain ⟨hSP0, hSG0⟩ := isQueryBoundP_of_splitQWithin hQS
              obtain ⟨hSPL, hSGL⟩ := hLiftQB _ hSP0 hSG0
              simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              refine ⟨?_, ?_⟩
              · apply isQueryBoundP_bind_le hSPL
                · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHS p (S.hLiftSupp.1 _ hp)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                  simp only [← simulateQ_bind]
                  exact (ih _ q_rem fuel' p.2 (hShNext _ hShAns) (by simpa using rQB a_in) hInv').1
                · rw [Nat.succ_mul]; omega
              · apply isQueryBoundP_bind_le hSGL
                · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHS p (S.hLiftSupp.1 _ hp)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                  simp only [← simulateQ_bind]
                  exact (ih _ q_rem fuel' p.2 (hShNext _ hShAns) (by simpa using rQB a_in) hInv').2
                · rw [Nat.succ_mul]; omega
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  obtain ⟨hIP0, hIG0⟩ := isQueryBoundP_of_splitQWithin hQI
  obtain ⟨hIPL, hIGL⟩ := hLiftQB _ hIP0 hIG0
  dsimp only [ambEval1]
  rw [simulateQ_bind]
  refine ⟨?_, ?_⟩
  · apply isQueryBoundP_bind_le hIPL
    · intro p₀ hp₀; obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact (hLoop _ q_sub qFuel p₀.2 (sub.hShort _) (hSubQB _) hInv₀).1
    · omega
  · apply isQueryBoundP_bind_le hIGL
    · intro p₀ hp₀; obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact (hLoop _ q_sub qFuel p₀.2 (sub.hShort _) (hSubQB _) hInv₀).2
    · omega

/-- **Shared-Fuel 2-Stage `step2AdvSubShared` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem step2Shared_isQueryBoundP_restrictAnsAt {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    (hLiftQB : AmbEnvLiftQB AE)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    {q_sub : ℕ}
    (hSubQB : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in))
          (sub.comp a))
        (fun q => q matches .inr (.inl _)) q_sub)
    (x_out : outIn) :
    let comp_out := ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inl _))
      (q_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim +
        qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inr _))
      (Q_init.qGame + qFuel * Q_pre.qGame + Q_res.qGame +
        qFuel * Q_post.qGame + Q_cd.qGame + Q_fin.qGame) := by
  let S_in := unifSpec + specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)
  let S_out := unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
  have hFinQB : ∀ (snap : RAMSnapshot R.r), InvFin snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)))
        (fun q => q matches .inr (.inl _)) Q_fin.qPrim ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)))
        (fun q => q matches .inr (.inr _)) Q_fin.qGame := by
    intro snap hIF b
    obtain ⟨_, _, hQF⟩ := S.hFin snap hIF b
    obtain ⟨hP0, hG0⟩ := isQueryBoundP_of_splitQWithin hQF
    obtain ⟨hPL, hGL⟩ := hLiftQB _ hP0 hG0
    dsimp only [ambPostCont]
    exact ⟨isQueryBoundP_simulateQ_bind_pure _ hPL ws.cOut.decodeOut,
           isQueryBoundP_simulateQ_bind_pure _ hGL ws.cOut.decodeOut⟩
  have hCDFinQB : ∀ (f_cd fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre fuel₁ snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          ((AE.liftComp G_out
              (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap
                (ws.cAOut.encode b)) >>=
            fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (fun q => q matches .inr (.inl _)) (Q_cd.qPrim + Q_fin.qPrim) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          ((AE.liftComp G_out
              (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap
                (ws.cAOut.encode b)) >>=
            fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (fun q => q matches .inr (.inr _)) (Q_cd.qGame + Q_fin.qGame) := by
    intro f_cd fuel₁ snap hIPre b
    obtain ⟨hHC, _, hQC⟩ := S.hCD fuel₁ snap hIPre b
    obtain ⟨hCP0, hCG0⟩ := isQueryBoundP_of_splitQWithin hQC
    obtain ⟨hCPL, hCGL⟩ := hLiftQB _ hCP0 hCG0
    rw [bind_assoc, simulateQ_bind]
    refine ⟨isQueryBoundP_bind_add hCPL fun p hp => ?_,
            isQueryBoundP_bind_add hCGL fun p hp => ?_⟩
    · have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)
      simp only [pure_bind, ambStage2Cont]
      exact (hFinQB p.2 hIF b).1
    · have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)
      simp only [pure_bind, ambStage2Cont]
      exact (hFinQB p.2 hIF b).2
  have hPostLoop : ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem fuel₂ f_inv : ℕ)
      (snap : RAMSnapshot R.r),
      fuel₂ ≤ f_inv →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      InvPost f_inv snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel₂ snap >>=
            ambPostCont AE.liftComp R w RAMMacros.none ws))
        (fun q => q matches .inr (.inl _))
        (q_rem + fuel₂ * Q_post.qPrim + Q_fin.qPrim) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel₂ snap >>=
            ambPostCont AE.liftComp R w RAMMacros.none ws))
        (fun q => q matches .inr (.inr _))
        (fuel₂ * Q_post.qGame + Q_fin.qGame) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel₂ f_inv snap _ _ _ hIPost
        simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]
        obtain ⟨hFP, hFG⟩ := hFinQB snap (S.hPostFin f_inv snap hIPost) b
        exact ⟨isQueryBoundP_mono_nat hFP (by omega), isQueryBoundP_mono_nat hFG (by omega)⟩
    | query_bind q mx ih =>
        intro q_rem fuel₂ f_inv snap hLeInv hSh hQB hIPost
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          exact ⟨⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel₂ f_inv snap hLeInv (hSh r) (by simpa using rQB r) hIPost).1⟩,
                 ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel₂ f_inv snap hLeInv (hSh r) (by simpa using rQB r) hIPost).2⟩⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          refine ⟨⟨Or.inr (by omega), fun a => ?_⟩, ⟨Or.inl (by simp), fun a => ?_⟩⟩
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            have hSub := (ih a.1 (q_rem - 1) fuel₂ f_inv snap hLeInv (hSh a.1 hShA) (by simpa using rQB a_in) hIPost).1
            exact isQueryBoundP_mono_nat hSub (by simp; omega)
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            exact (ih a.1 (q_rem - 1) fuel₂ f_inv snap hLeInv (hSh a.1 hShA) (by simpa using rQB a_in) hIPost).2
        · cases fuel₂ with
          | zero =>
              simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
              obtain ⟨hFP, hFG⟩ := hFinQB snap (S.hPostFin f_inv snap hIPost) ws.cAOut.defaultVal
              exact ⟨isQueryBoundP_mono_nat hFP (by omega), isQueryBoundP_mono_nat hFG (by omega)⟩
          | succ fuel₂' =>
              obtain ⟨f_inv', rfl⟩ : ∃ f_inv', f_inv = f_inv' + 1 := ⟨f_inv - 1, by omega⟩
              have hLeInv' : fuel₂' ≤ f_inv' := by omega
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHP, _, hQP0⟩ := S.hPost f_inv' snap hIPost gq hqP hgqFit
              obtain ⟨hPP0, hPG0⟩ := isQueryBoundP_of_splitQWithin hQP0
              obtain ⟨hPPL, hPGL⟩ := hLiftQB _ hPP0 hPG0
              simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              refine ⟨?_, ?_⟩
              · apply isQueryBoundP_bind_le hPPL
                · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHP p (S.hLiftSupp.1 _ hp)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                  simp only [← simulateQ_bind]
                  exact (ih _ q_rem fuel₂' f_inv' p.2 hLeInv' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').1
                · rw [Nat.succ_mul]; omega
              · apply isQueryBoundP_bind_le hPGL
                · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHP p (S.hLiftSupp.1 _ hp)
                  have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                  let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                  simp only [← simulateQ_bind]
                  exact (ih _ q_rem fuel₂' f_inv' p.2 hLeInv' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').2
                · rw [Nat.succ_mul]; omega
  have hPreLoop : ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem fuel₁ : ℕ)
      (snap : RAMSnapshot R.r),
      fuel₁ ≤ qFuel →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      InvPre fuel₁ snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            oa fuel₁ snap >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (fun q => q matches .inr (.inl _))
        (q_rem + fuel₁ * Q_pre.qPrim + Q_res.qPrim +
          qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            oa fuel₁ snap >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (fun q => q matches .inr (.inr _))
        (fuel₁ * Q_pre.qGame + Q_res.qGame +
          qFuel * Q_post.qGame + Q_cd.qGame + Q_fin.qGame) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel₁ snap _ _ _ hIPre
        simp only [ambStage1LoopShared, OracleComp.construct_pure]
        obtain ⟨hCP, hCG⟩ := hCDFinQB fuel₁ fuel₁ snap hIPre b
        exact ⟨isQueryBoundP_mono_nat hCP (by omega), isQueryBoundP_mono_nat hCG (by omega)⟩
    | query_bind q mx ih =>
        intro q_rem fuel₁ snap hFLe hSh hQB hIPre
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          exact ⟨⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel₁ snap hFLe (hSh r) (by simpa using rQB r) hIPre).1⟩,
                 ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact (ih r q_rem fuel₁ snap hFLe (hSh r) (by simpa using rQB r) hIPre).2⟩⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _ ∧
                 IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr (.inl pa)) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          refine ⟨⟨Or.inr (by omega), fun a => ?_⟩, ⟨Or.inl (by simp), fun a => ?_⟩⟩
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            have hSub := (ih a.1 (q_rem - 1) fuel₁ snap hFLe (hSh a.1 hShA) (by simpa using rQB a_in) hIPre).1
            exact isQueryBoundP_mono_nat hSub (by simp; omega)
          · have hShA : ShortAnsAt Prim_amb bAmb pa a.1 :=
              (shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2
            let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inl pa) :=
              ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a.1).2 hShA⟩
            simp only [← simulateQ_bind]
            exact (ih a.1 (q_rem - 1) fuel₁ snap hFLe (hSh a.1 hShA) (by simpa using rQB a_in) hIPre).2
        · cases fuel₁ with
          | zero =>
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind]
              obtain ⟨hCP, hCG⟩ := hCDFinQB 0 0 snap hIPre ws.cAOut.defaultVal
              exact ⟨isQueryBoundP_mono_nat hCP (by omega), isQueryBoundP_mono_nat hCG (by omega)⟩
          | succ fuel₁' =>
              have hFLe' : fuel₁' ≤ qFuel := by omega
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHPre, _, hQPre⟩ := S.hPre fuel₁' snap hIPre gq hqP hgqFit
              obtain ⟨hPrP0, hPrG0⟩ := isQueryBoundP_of_splitQWithin hQPre
              obtain ⟨hPrPL, hPrGL⟩ := hLiftQB _ hPrP0 hPrG0
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              refine ⟨?_, ?_⟩
              · apply isQueryBoundP_bind_le
                  (q₂ := q_rem + fuel₁' * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim +
                    Q_cd.qPrim + Q_fin.qPrim) hPrPL
                · intro p hp; have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
                  rcases p with ⟨outBits, snap'⟩
                  rcases outBits with _ | ⟨hd, tl⟩
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
                    let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                      ⟨ws.game.decR gq [], (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                    simp only [← simulateQ_bind]
                    exact isQueryBoundP_mono_nat
                      (ih _ q_rem fuel₁' snap' hFLe' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').1
                      (by omega)
                  · cases hd
                    · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                      have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                      let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq tl, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                      simp only [← simulateQ_bind]
                      exact isQueryBoundP_mono_nat
                        (ih _ q_rem fuel₁' snap' hFLe' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').1
                        (by omega)
                    · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                      obtain ⟨hRP0, hRG0⟩ := isQueryBoundP_of_splitQWithin hQRes
                      obtain ⟨hRPL, _⟩ := hLiftQB _ hRP0 hRG0
                      simp only [simulateQ_pure, pure_bind, ambStage2Cont, simulateQ_bind]
                      apply isQueryBoundP_bind_le
                        (q₂ := q_rem + qFuel * Q_post.qPrim + Q_fin.qPrim) hRPL
                      · intro pr hpr; obtain ⟨hLen, hSig, hIPost₁⟩ :=
                          support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
                        have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                        let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                          ⟨ws.game.decR gq pr.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                        simp only [← simulateQ_bind]
                        have hMulLe : fuel₁' * Q_post.qPrim ≤ qFuel * Q_post.qPrim :=
                          Nat.mul_le_mul_right _ hFLe'
                        exact isQueryBoundP_mono_nat
                          (hPostLoop _ q_rem fuel₁' qFuel pr.2 hFLe' (hShNext _ hShAns)
                            (by simpa using rQB a_in) hIPost₁).1
                          (by omega)
                      · omega
                · rw [Nat.succ_mul]; omega
              · apply isQueryBoundP_bind_le
                  (q₂ := fuel₁' * Q_pre.qGame + Q_res.qGame + qFuel * Q_post.qGame +
                    Q_cd.qGame + Q_fin.qGame) hPrGL
                · intro p hp; have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
                  rcases p with ⟨outBits, snap'⟩
                  rcases outBits with _ | ⟨hd, tl⟩
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
                    let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                      ⟨ws.game.decR gq [], (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                    simp only [← simulateQ_bind]
                    exact isQueryBoundP_mono_nat
                      (ih _ q_rem fuel₁' snap' hFLe' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').2
                      (by omega)
                  · cases hd
                    · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                      have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                      let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq tl, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                      simp only [← simulateQ_bind]
                      exact isQueryBoundP_mono_nat
                        (ih _ q_rem fuel₁' snap' hFLe' (hShNext _ hShAns) (by simpa using rQB a_in) hInv').2
                        (by omega)
                    · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                      obtain ⟨hRP0, hRG0⟩ := isQueryBoundP_of_splitQWithin hQRes
                      obtain ⟨_, hRGL⟩ := hLiftQB _ hRP0 hRG0
                      simp only [simulateQ_pure, pure_bind, ambStage2Cont, simulateQ_bind]
                      apply isQueryBoundP_bind_le
                        (q₂ := qFuel * Q_post.qGame + Q_fin.qGame) hRGL
                      · intro pr hpr; obtain ⟨hLen, hSig, hIPost₁⟩ :=
                          support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
                        have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                        let a_in : (specAnsAt (Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)).Range (.inr gq) :=
                          ⟨ws.game.decR gq pr.1, (shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq _).2 hShAns⟩
                        simp only [← simulateQ_bind]
                        have hMulLe : fuel₁' * Q_post.qGame ≤ qFuel * Q_post.qGame :=
                          Nat.mul_le_mul_right _ hFLe'
                        exact isQueryBoundP_mono_nat
                          (hPostLoop _ q_rem fuel₁' qFuel pr.2 hFLe' (hShNext _ hShAns)
                            (by simpa using rQB a_in) hIPost₁).2
                          (by omega)
                      · omega
                · rw [Nat.succ_mul]; omega
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  obtain ⟨hIP0, hIG0⟩ := isQueryBoundP_of_splitQWithin hQI
  obtain ⟨hIPL, hIGL⟩ := hLiftQB _ hIP0 hIG0
  dsimp only [ambEval2Shared]
  rw [simulateQ_bind]
  refine ⟨?_, ?_⟩
  · apply isQueryBoundP_bind_le hIPL
    · intro p₀ hp₀; obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact (hPreLoop _ q_sub qFuel p₀.2 le_rfl (sub.hShort _) (hSubQB _) hInv₀).1
    · omega
  · apply isQueryBoundP_bind_le hIGL
    · intro p₀ hp₀; obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact (hPreLoop _ q_sub qFuel p₀.2 le_rfl (sub.hShort _) (hSubQB _) hInv₀).2
    · omega

private theorem support_restrictAnsAt_liftCoin_subset {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {α : Type} (X : OracleComp (unifSpec + Prim) α) :
    support (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) := by
  rw [CE.restrict_liftCoin_eq X]
  generalize simulateQ (restrictAnsAt (spec := Prim) bPrim) X = Y
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro z hz
      rw [simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, _, hz'⟩ := hz
      exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hz'⟩

/-- **1-Stage `ambCoinEval1` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem coin1_isQueryBoundP_restrictAnsAt {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv Prim bPrim S₀ bS₀}
    (hLiftQB : CoinTopEnvLiftQB CE)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in Prim T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      R hr₀ ws toIn inMode
      qFuel Q_init Q_step Q_fin Inv)
    (o : Ctx) {q_sub : ℕ}
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      (fun q => q matches .inr (.inl _)) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
      (fun q => q.isRight = true)
      (q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)) := by
  let S_in := unifSpec + specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)
  let S_out := unifSpec + specAnsAt S₀ bS₀
  have hFinQB : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o fuel snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap
            (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q.isRight = true) Q_fin.qPrim := by
    intro fuel snap hInv b
    rw [S.hAOutEnc b]
    obtain ⟨_, _, hQF⟩ := S.hFin o fuel snap hInv b
    have hPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQF)
    exact isQueryBoundP_simulateQ_bind_pure _ hPL ws.cOut.decodeOut
  have hLoop : ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem fuel : ℕ)
      (snap : RAMSnapshot R.r),
      AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      Inv o fuel snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (b, snap₁) =>
              CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁
                (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q.isRight = true)
        (q_rem + fuel * Q_step.qPrim + Q_fin.qPrim) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel snap _ _ hInv
        simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinQB fuel snap hInv b) (by omega)
    | query_bind q mx ih =>
        intro q_rem fuel snap hSh hQB hInv
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact ih r q_rem fuel snap (hSh r) (by simpa using rQB r) hInv⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr pa) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inr (by omega), fun a => ?_⟩
          let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl pa) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in pa a.1).2 a.2⟩
          simp only [← simulateQ_bind]
          have hSub := ih a.1 (q_rem - 1) fuel snap (hSh a.1 a.2) (by simpa using rQB a_in) hInv
          exact isQueryBoundP_mono_nat hSub (by simp; omega)
        · cases fuel with
          | zero =>
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinQB 0 snap hInv ws.cAOut.defaultVal) (by omega)
          | succ fuel' =>
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHS, _, hQS⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP
              have hSPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQS)
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              apply isQueryBoundP_bind_le hSPL
              · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                  support_restrictAnsAt_evalRAMPhase_of_halts hHS p
                    (support_restrictAnsAt_liftCoin_subset CE _ hp)
                have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                  ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                simp only [← simulateQ_bind]
                exact ih _ q_rem fuel' p.2 (hShNext _ hShAns) (by simpa using rQB a_in) hInv'
              · rw [Nat.succ_mul]; omega
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  have hIPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQI)
  dsimp only [ambCoinEval1]
  rw [simulateQ_bind]
  apply isQueryBoundP_bind_le hIPL
  · intro p₀ hp₀; have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
      (support_restrictAnsAt_liftCoin_subset CE _ hp₀)
    exact hLoop _ q_sub qFuel p₀.2 ((sub o).hShort ()) hSubQB hInv₀
  · omega

/-- **2-Stage `ambCoinEval2` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem coin2_isQueryBoundP_restrictAnsAt {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv Prim bPrim S₀ bS₀}
    (hLiftQB : CoinTopEnvLiftQB CE)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws
      toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (o : Ctx) {q_sub : ℕ}
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      (fun q => q matches .inr (.inl _)) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
      (fun q => q.isRight = true)
      (q_sub + (Q_init.qPrim + qFuel₁ * Q_pre.qPrim + Q_res.qPrim +
        qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)) := by
  let S_in := unifSpec + specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)
  let S_out := unifSpec + specAnsAt S₀ bS₀
  have hFinQB : ∀ (snap : RAMSnapshot R.r), InvFin o snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap
            (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q.isRight = true) Q_fin.qPrim := by
    intro snap hIF b
    rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
    obtain ⟨_, _, hQF⟩ := S.hFin o snap hIF b
    have hPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQF)
    exact isQueryBoundP_simulateQ_bind_pure _ hPL ws.cOut.decodeOut
  have hCDFinQB : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre o fuel₁ snap → ∀ b : Bool,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD snap
              (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (fun q => q.isRight = true) (Q_cd.qPrim + Q_fin.qPrim) := by
    intro fuel₁ snap hIPre b
    rw [S.hAOutEnc b]
    obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ snap hIPre b
    have hCPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQC)
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_add hCPL fun p hp => ?_
    have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p
      (support_restrictAnsAt_liftCoin_subset CE _ hp)
    simp only [pure_bind, ambCoinEval2Cont]
    exact hFinQB p.2 hIF b
  have hPostLoop : ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem fuel₂ : ℕ)
      (snap : RAMSnapshot R.r),
      AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      InvPost o fuel₂ snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa fuel₂ snap >>=
            fun (b, snap₂) =>
              CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
                (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        (fun q => q.isRight = true)
        (q_rem + fuel₂ * Q_post.qPrim + Q_fin.qPrim) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel₂ snap _ _ hIPost
        simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
        exact isQueryBoundP_mono_nat (hFinQB snap (S.hPostFin o fuel₂ snap hIPost) b) (by omega)
    | query_bind q mx ih =>
        intro q_rem fuel₂ snap hSh hQB hIPost
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact ih r q_rem fuel₂ snap (hSh r) (by simpa using rQB r) hIPost⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr pa) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inr (by omega), fun a => ?_⟩
          let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl pa) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in pa a.1).2 a.2⟩
          simp only [← simulateQ_bind]
          have hSub := ih a.1 (q_rem - 1) fuel₂ snap (hSh a.1 a.2) (by simpa using rQB a_in) hIPost
          exact isQueryBoundP_mono_nat hSub (by simp; omega)
        · cases fuel₂ with
          | zero =>
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact isQueryBoundP_mono_nat (hFinQB snap (S.hPostFin o 0 snap hIPost) ws.cAOut.defaultVal)
                (by omega)
          | succ fuel₂' =>
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHP, _, hQP0⟩ := S.hPost o fuel₂' snap hIPost gq hgqFit hqP
              have hPPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQP0)
              simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              apply isQueryBoundP_bind_le hPPL
              · intro p hp; obtain ⟨hLen, hSig, hInv'⟩ :=
                  support_restrictAnsAt_evalRAMPhase_of_halts hHP p
                    (support_restrictAnsAt_liftCoin_subset CE _ hp)
                have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                  ⟨ws.game.decR gq p.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                simp only [← simulateQ_bind]
                exact ih _ q_rem fuel₂' p.2 (hShNext _ hShAns) (by simpa using rQB a_in) hInv'
              · rw [Nat.succ_mul]; omega
  have hPreLoop : ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem fuel₁ : ℕ)
      (snap : RAMSnapshot R.r),
      AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
        (fun q => q matches .inr (.inl _)) q_rem →
      InvPre o fuel₁ snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            oa fuel₁ snap >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (fun q => q.isRight = true)
        (q_rem + fuel₁ * Q_pre.qPrim + Q_res.qPrim +
          qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro q_rem fuel₁ snap _ _ hIPre
        simp only [ambCoinStage1Loop, OracleComp.construct_pure]
        exact isQueryBoundP_mono_nat (hCDFinQB fuel₁ snap hIPre b) (by omega)
    | query_bind q mx ih =>
        intro q_rem fuel₁ snap hSh hQB hIPre
        rcases q with u | (pa | gq)
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun r => by simp only [← simulateQ_bind]; exact ih r q_rem fuel₁ snap (hSh r) (by simpa using rQB r) hIPre⟩
        · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
          change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inl pa)) : OracleComp S_in _) >>= _)
            _ q_rem at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc,
            simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, Function.comp, pure_bind]
          change IsQueryBoundP ((OracleSpec.query (spec := S_out) (.inr pa) : OracleComp S_out _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨Or.inr (by omega), fun a => ?_⟩
          let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inl pa) :=
            ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in pa a.1).2 a.2⟩
          simp only [← simulateQ_bind]
          have hSub := ih a.1 (q_rem - 1) fuel₁ snap (hSh a.1 a.2) (by simpa using rQB a_in) hIPre
          exact isQueryBoundP_mono_nat hSub (by simp; omega)
        · cases fuel₁ with
          | zero =>
              simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]
              exact isQueryBoundP_mono_nat (hCDFinQB 0 snap hIPre ws.cAOut.defaultVal) (by omega)
          | succ fuel₁' =>
              simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
              obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
              simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
                map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
              change IsQueryBoundP ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
                _ q_rem at hQB
              obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
              obtain ⟨hHPre, _, hQPre⟩ := S.hPre o fuel₁' snap hIPre gq hgqFit hqP
              have hPrPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQPre)
              simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              apply isQueryBoundP_bind_le
                (q₂ := q_rem + fuel₁' * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim +
                  Q_cd.qPrim + Q_fin.qPrim) hPrPL
              · intro p hp; have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p
                  (support_restrictAnsAt_liftCoin_subset CE _ hp)
                rcases p with ⟨outBits, snap'⟩
                rcases outBits with _ | ⟨hd, tl⟩
                · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                  have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
                  let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                    ⟨ws.game.decR gq [], (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                  simp only [← simulateQ_bind]
                  exact isQueryBoundP_mono_nat
                    (ih _ q_rem fuel₁' snap' (hShNext _ hShAns) (by simpa using rQB a_in) hInv')
                    (by omega)
                · cases hd
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                    let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                      ⟨ws.game.decR gq tl, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                    simp only [← simulateQ_bind]
                    exact isQueryBoundP_mono_nat
                      (ih _ q_rem fuel₁' snap' (hShNext _ hShAns) (by simpa using rQB a_in) hInv')
                      (by omega)
                  · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                    have hRPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQRes)
                    simp only [simulateQ_pure, pure_bind]
                    unfold ambCoinEval2Cont
                    rw [simulateQ_bind]
                    apply isQueryBoundP_bind_le hRPL
                    · intro pr hpr; obtain ⟨hLen, hSig, hIPost₁⟩ :=
                        support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr
                          (support_restrictAnsAt_liftCoin_subset CE _ hpr)
                      have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                      let a_in : (specAnsAt (S₀ + G_in) (ansBudgetSum bS₀ ansG_in)).Range (.inr gq) :=
                        ⟨ws.game.decR gq pr.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq _).2 hShAns⟩
                      exact hPostLoop _ q_rem qFuel₂ pr.2 (hShNext _ hShAns)
                        (by simpa using rQB a_in) hIPost₁
                    · omega
              · rw [Nat.succ_mul]; omega
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  have hIPL := hLiftQB _ (isQueryBoundP_of_coinQWithin hQI)
  dsimp only [ambCoinEval2]
  rw [simulateQ_bind]
  apply isQueryBoundP_bind_le hIPL
  · intro p₀ hp₀; have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
      (support_restrictAnsAt_liftCoin_subset CE _ hp₀)
    exact hPreLoop _ q_sub qFuel₁ p₀.2 ((sub o).hShort ()) hSubQB hInv₀
  · omega

/-! ### `eqOnHonest`, Ambient Semantic Commutation, Tight-Fuel Congruence, & `capQ`-Stripping (`§3c`) -/

/-- Observational equality of `oa₁, oa₂ : OracleComp (unifSpec + W) α` along all branches whose
`W`-answers satisfy both `honestW` and `ShortAnsAt W ansW`. -/
@[expose] def eqOnHonest {ι : Type} (W : OracleSpec.{0, 0} ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + W) α) : Prop :=
  simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) oa₁ =
    simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) oa₂

theorem eqOnHonest_refl {ι : Type} (W : OracleSpec.{0, 0} ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    eqOnHonest W ansW honestW oa oa := rfl

theorem eqOnHonest.symm {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (h : eqOnHonest W ansW honestW oa₁ oa₂) :
    eqOnHonest W ansW honestW oa₂ oa₁ :=
  Eq.symm h

theorem eqOnHonest.trans {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop} {α : Type}
    {oa₁ oa₂ oa₃ : OracleComp (unifSpec + W) α}
    (h₁ : eqOnHonest W ansW honestW oa₁ oa₂)
    (h₂ : eqOnHonest W ansW honestW oa₂ oa₃) :
    eqOnHonest W ansW honestW oa₁ oa₃ :=
  Eq.trans h₁ h₂

/-- `eqOnAnsAt` implies `eqOnHonest` for any additional answer predicate `honestW`. -/
theorem eqOnHonest_of_eqOnAnsAt {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (h : eqOnAnsAt (spec := W) ansW oa₁ oa₂) :
    eqOnHonest W ansW honestW oa₁ oa₂ := by
  unfold eqOnHonest
  rw [← simulateQ_narrowHonest, ← simulateQ_narrowHonest, h]

private def simPrimAdvHonestImpl {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (honestW : (wq : W_leaf.Domain) → W_leaf.Range wq → Prop)
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl
      (unifSpec + specHonest (S₀ + W_leaf)
        (fun q a =>
          (match q with | .inl _ => True | .inr wq => honestW wq a) ∧
          ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) q a))
      (OracleComp
        (unifSpec + specHonest W_leaf (fun wq a => honestW wq a ∧ ShortAnsAt W_leaf ansW wq a)))
  | .inl u =>
      liftM ((unifSpec + specHonest W_leaf
        (fun wq a => honestW wq a ∧ ShortAnsAt W_leaf ansW wq a)).query (.inl u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, ⟨trivial, (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq x.1).2 (hShort pq x.1 x.2)⟩⟩ :
          { a : (S₀ + W_leaf).Range (.inl pq) //
            True ∧ ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // honestW wq x ∧ ShortAnsAt W_leaf ansW wq x } =>
        (⟨a.1, ⟨a.2.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq a.1).2 a.2.2⟩⟩ :
          { x : (S₀ + W_leaf).Range (.inr wq) //
            honestW wq x ∧ ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inr wq) x })) <$>
        liftM ((unifSpec + specHonest W_leaf
          (fun wq x => honestW wq x ∧ ShortAnsAt W_leaf ansW wq x)).query (.inr wq))

/-- Honest-answer counterpart of `eqOnAnsAt_simPrimAdv_of_short`. -/
theorem eqOnHonest_simPrimAdv_of_honest {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (honestW : (wq : W_leaf.Domain) → W_leaf.Range wq → Prop)
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + (S₀ + W_leaf)) α}
    (hEq : eqOnHonest (S₀ + W_leaf) (ansBudgetSum bS₀ ansW)
      (fun q a => match q with | .inl _ => True | .inr wq => honestW wq a) oa₁ oa₂) :
    eqOnHonest W_leaf ansW honestW
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₁)
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₂) := by
  let H_W := fun wq a => honestW wq a ∧ ShortAnsAt W_leaf ansW wq a
  let S_W := unifSpec + specHonest W_leaf H_W
  have hSub : ∀ {β : Type} (u : ProbComp β),
      simulateQ (restrictHonest H_W) (liftM u : OracleComp (unifSpec + W_leaf) β) =
        (liftM u : OracleComp S_W β) := by
    intro β u
    rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n mu ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        change ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _) = _
        exact bind_congr fun r => ihu r
  have hFactor : ∀ X : OracleComp (unifSpec + (S₀ + W_leaf)) α,
      simulateQ (restrictHonest H_W) (simulateQ (simPrimAdv s0Impl W_leaf) X) =
        simulateQ (simPrimAdvHonestImpl honestW s0Impl hShort)
          (simulateQ (restrictHonest
            (fun q a =>
              (match q with | .inl _ => True | .inr wq => honestW wq a) ∧
              ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) q a)) X) := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | (pq | wq)
        · simp [simPrimAdv, restrictHonest, simPrimAdvHonestImpl]
          exact bind_congr fun r => ih r
        · conv_lhs =>
            simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
            rw [← WeaklyLawfulMonadAttach.map_attach (x := s0Impl pq), liftM_map, simulateQ_map,
              bind_map_left, hSub]
          conv_rhs =>
            simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left,
              simPrimAdvHonestImpl]
          exact bind_congr fun x => ih x.1
        · conv_lhs =>
            simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictHonest,
              bind_map_left]
          conv_rhs =>
            simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left,
              simPrimAdvHonestImpl]
          exact bind_congr fun a => ih a.1
  unfold eqOnHonest at hEq ⊢
  rw [hFactor oa₁, hFactor oa₂]
  exact congrArg (simulateQ (simPrimAdvHonestImpl honestW s0Impl hShort)) hEq

/-- Unified semantic commutation bundle for `AE : AmbEnv ...` covering both L2 (`ambImpl = P.impl`)
and L3 (`ambImpl = Sum.elim baseImpl P.impl`). -/
structure SessAmbAdvSem {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (primImpl : QueryImpl Prim ProbComp)
    (ambImpl : QueryImpl Prim_amb ProbComp) : Prop where
  liftQB : AmbEnvLiftQB AE
  ambShort : ∀ (pa : Prim_amb.Domain) (a : Prim_amb.Range pa),
    a ∈ support (ambImpl pa) → ShortAnsAt Prim_amb bAmb pa a
  primShort : ∀ (pq : Prim.Domain) (a : Prim.Range pq),
    a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a
  sim_ambEval1 : ∀ {ιG ιW ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec (Prim + G_out).Domain]
    [BitCodec (Σ q : (Prim + G_out).Domain, (Prim + G_out).Range q)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim_amb + G_in)) aOut) (x : In) (qFuel : ℕ),
    simulateQ (simPrimAdv ambImpl G_out) (ambEval1 AE.liftComp R wd M ws A x qFuel) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel)
  sim_ambEval2 : ∀ {ιG ιW ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec (Prim + G_out).Domain]
    [BitCodec (Σ q : (Prim + G_out).Domain, (Prim + G_out).Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim_amb + G_in)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ),
    simulateQ (simPrimAdv ambImpl G_out) (ambEval2 AE.liftComp R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂)

theorem sessAmbAdvSem_l2Adv {ιP ιW : Type}
    (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l2Adv Prim W_leaf bPrim bChal) primImpl primImpl :=
  { liftQB := ambEnvLiftQB_l2Adv Prim W_leaf bPrim bChal
    ambShort := hShort
    primShort := hShort
    sim_ambEval1 := fun R wd M ws A x qFuel => by
      dsimp only [ambEnv_l2Adv]
      rw [ambEval1_id_eq_liftEval1]
      exact simulateQ_simPrimAdv_liftEval1 primImpl R wd M ws A x qFuel
    sim_ambEval2 := fun R wd M ws A x qFuel₁ qFuel₂ => by
      dsimp only [ambEnv_l2Adv]
      rw [ambEval2_id_eq_liftEval2]
      exact simulateQ_simPrimAdv_liftEval2 primImpl R wd M ws A x qFuel₁ qFuel₂ }

theorem sessAmbAdvSem_l2Coin {ιP : Type}
    (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l2Coin Prim bPrim) primImpl primImpl :=
  { liftQB := ambEnvLiftQB_l2Coin Prim bPrim
    ambShort := hShort
    primShort := hShort
    sim_ambEval1 := fun R wd M ws A x qFuel => by
      dsimp only [ambEnv_l2Coin]
      rw [ambEval1_id_eq_liftEval1]
      exact simulateQ_simPrimAdv_liftEval1 primImpl R wd M ws A x qFuel
    sim_ambEval2 := fun R wd M ws A x qFuel₁ qFuel₂ => by
      dsimp only [ambEnv_l2Coin]
      rw [ambEval2_id_eq_liftEval2]
      exact simulateQ_simPrimAdv_liftEval2 primImpl R wd M ws A x qFuel₁ qFuel₂ }

theorem sessAmbAdvSem_l3Adv {ιB ιP ιW : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  { liftQB := ambEnvLiftQB_l3Adv Base Prim W_leaf bBase bPrim bChal
    ambShort := fun pa a ha => by
      rcases pa with bq | pq
      · exact (shortAnsAt_sum_inl_iff _ _ bBase bPrim bq a).2 (hBaseShort bq a ha)
      · exact (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a).2 (hPrimShort pq a ha)
    primShort := hPrimShort
    sim_ambEval1 := fun R wd M ws A x qFuel =>
      simulateQ_simPrimAdv_ambEval1_l3 baseImpl primImpl R wd M ws A x qFuel
    sim_ambEval2 := fun R wd M ws A x qFuel₁ qFuel₂ =>
      simulateQ_simPrimAdv_ambEval2_l3 baseImpl primImpl R wd M ws A x qFuel₁ qFuel₂ }

theorem sessAmbAdvSem_l3Coin {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l3Coin Base Prim bBase bPrim) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  { liftQB := ambEnvLiftQB_l3Coin Base Prim bBase bPrim
    ambShort := fun pa a ha => by
      rcases pa with bq | pq
      · exact (shortAnsAt_sum_inl_iff _ _ bBase bPrim bq a).2 (hBaseShort bq a ha)
      · exact (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a).2 (hPrimShort pq a ha)
    primShort := hPrimShort
    sim_ambEval1 := fun R wd M ws A x qFuel =>
      simulateQ_simPrimAdv_ambEval1_l3 baseImpl primImpl R wd M ws A x qFuel
    sim_ambEval2 := fun R wd M ws A x qFuel₁ qFuel₂ =>
      simulateQ_simPrimAdv_ambEval2_l3 baseImpl primImpl R wd M ws A x qFuel₁ qFuel₂ }

/-- Unified semantic commutation bundle for `CE : CoinTopEnv ...` covering both L2 and L3. -/
structure SessCoinTopSem {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (primImpl : QueryImpl Prim ProbComp)
    (ambImpl : QueryImpl S₀ ProbComp) : Prop where
  liftQB : CoinTopEnvLiftQB CE
  ambSem : SessAmbAdvSem CE.AE primImpl ambImpl
  sim_ambCoinEval1 : ∀ {ιG ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G_in)) aOut) (x : In) (qFuel : ℕ),
    simulateQ (simPrimCoin ambImpl) (ambCoinEval1 CE.liftCoin R wd M ws A x qFuel) =
      simulateQ (simPrimCoin primImpl)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel)
  sim_ambCoinEval2 : ∀ {ιG ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G_in)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ),
    simulateQ (simPrimCoin ambImpl) (ambCoinEval2 CE.liftCoin R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimCoin primImpl)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂)

theorem sessCoinTopSem_l2 {ιP : Type}
    (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessCoinTopSem (coinTopEnv_l2 Prim bPrim) primImpl primImpl :=
  { liftQB := coinTopEnvLiftQB_l2 Prim bPrim
    ambSem := sessAmbAdvSem_l2Coin Prim bPrim primImpl hShort
    sim_ambCoinEval1 := fun R wd M ws A x qFuel => by
      dsimp only [coinTopEnv_l2]
      rw [ambCoinEval1_id_eq_liftCoin1]
      exact simulateQ_simPrimCoin_liftCoin1 primImpl R wd M ws A x qFuel
    sim_ambCoinEval2 := fun R wd M ws A x qFuel₁ qFuel₂ => by
      dsimp only [coinTopEnv_l2]
      rw [ambCoinEval2_id_eq_liftCoin2]
      exact simulateQ_simPrimCoin_liftCoin2 primImpl R wd M ws A x qFuel₁ qFuel₂ }

theorem sessCoinTopSem_l3 {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessCoinTopSem (coinTopEnv_l3 Base Prim bBase bPrim) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  { liftQB := coinTopEnvLiftQB_l3 Base Prim bBase bPrim
    ambSem := sessAmbAdvSem_l3Coin Base Prim bBase bPrim baseImpl primImpl hBaseShort hPrimShort
    sim_ambCoinEval1 := fun R wd M ws A x qFuel =>
      simulateQ_simPrimCoin_ambCoinEval1_l3 baseImpl primImpl R wd M ws A x qFuel
    sim_ambCoinEval2 := fun R wd M ws A x qFuel₁ qFuel₂ =>
      simulateQ_simPrimCoin_ambCoinEval2_l3 baseImpl primImpl R wd M ws A x qFuel₁ qFuel₂ }

/-- Every game query along an honest-restricted tree `Y` satisfies `qPred` and encodes in `≤ n` bits. -/
@[expose] def AllHonestQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι} [BitCodec G.Domain]
    (H : (gq : G.Domain) → G.Range gq → Prop) (n : ℕ) (qPred : G.Domain → Prop) {α : Type}
    (Y : OracleComp (unifSpec + specHonest G H) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ rec => match q with
      | .inl _ => ∀ r, rec r
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n ∧ ∀ s, rec s)
    Y

private theorem allHonestQueriesWhere_liftM_bind {ι : Type} {G : OracleSpec.{0, 0} ι}
    [BitCodec G.Domain] (H : (gq : G.Domain) → G.Range gq → Prop) (n : ℕ)
    (qPred : G.Domain → Prop) {α β : Type} (u : ProbComp β)
    (k : β → OracleComp (unifSpec + specHonest G H) α)
    (hk : ∀ x ∈ support u, AllHonestQueriesWhere H n qPred (k x)) :
    AllHonestQueriesWhere H n qPred
      ((liftM u : OracleComp (unifSpec + specHonest G H) β) >>= k) := by
  let S_H := unifSpec + specHonest G H
  rw [← liftComp_eq_liftM]
  induction u using OracleComp.inductionOn with
  | pure x => simpa using hk x (by simp)
  | query_bind m mu ihu =>
      simp only [liftComp_bind, liftComp_query, bind_assoc]
      change AllHonestQueriesWhere H n qPred
        ((OracleSpec.query (spec := S_H) (.inl m) : OracleComp S_H _) >>= _)
      simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind]
      exact fun r => ihu r fun x hx => hk x ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, hx⟩)

theorem allHonestQueriesWhere_of_allGameQueriesShortWhere {ιA ιG : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop}
    (ambImpl : QueryImpl Prim_amb ProbComp)
    (hAmbShort : ∀ pa a, a ∈ support (ambImpl pa) → ShortAnsAt Prim_amb bAmb pa a)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop)
    {α : Type} {oa : OracleComp (unifSpec + (Prim_amb + G_in)) α}
    (hSh : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa) :
    let H_in := fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a
    AllHonestQueriesWhere H_in n_in qPredIn
      (simulateQ (restrictHonest H_in) (simulateQ (simPrimAdv ambImpl G_in) oa)) := by
  intro H_in
  let S_H := unifSpec + specHonest G_in H_in
  have hSub : ∀ {β : Type} (u : ProbComp β),
      simulateQ (restrictHonest H_in) (liftM u : OracleComp (unifSpec + G_in) β) =
        (liftM u : OracleComp S_H β) := by
    intro β u
    rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind m mu ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        change ((OracleSpec.query (spec := S_H) (.inl m) : OracleComp S_H _) >>= _) = _
        exact bind_congr fun r => ihu r
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllHonestQueriesWhere]
  | query_bind q mx ih =>
      rcases q with u | (pa | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictHonest]
        change AllHonestQueriesWhere H_in n_in qPredIn
          ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _)
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind]
        exact fun r => ih r (hSh r)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, hSub]
        exact allHonestQueriesWhere_liftM_bind H_in n_in qPredIn (ambImpl pa) _ fun x hx =>
          ih x (hSh x (hAmbShort pa x hx))
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictHonest, bind_map_left]
        change AllHonestQueriesWhere H_in n_in qPredIn
          ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind]
        exact ⟨hSh.1, hSh.2.1, fun s => ih s.1 (hSh.2.2 s.1 s.2.2)⟩

theorem allHonestQueriesWhere_of_allGameQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι}
    [BitCodec G.Domain] (H : (gq : G.Domain) → G.Range gq → Prop)
    {n : ℕ} {qPred : G.Domain → Prop} {α : Type}
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesWhere n qPred oa) :
    AllHonestQueriesWhere H n qPred (simulateQ (restrictHonest H) oa) := by
  let S_H := unifSpec + specHonest G H
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllHonestQueriesWhere]
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind] at h
        simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest]
        change AllHonestQueriesWhere H n qPred
          ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _)
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind]
        exact fun r => ih r (h r)
      · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind] at h
        simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
        change AllHonestQueriesWhere H n qPred
          ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind]
        exact ⟨h.1, h.2.1, fun s => ih s.1 (h.2.2 s.1)⟩

/-- Clamp an arbitrary `oa : OracleComp (unifSpec + G) Bool` to make at most `fuel` game queries
and only emit game queries satisfying `qPred gq ∧ (BitCodec.encode gq).length ≤ n_G`. Agrees
identically along `restrictHonest H` whenever `simulateQ (restrictHonest H) oa` already satisfies
those bounds. -/
@[expose] noncomputable def clampGameAdv {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) : OracleComp (unifSpec + G) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + G) Bool)
    (fun b _ => pure b)
    (fun q _ rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>=
            fun r => rec r st
      | .inr gq =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              @ite _ (qPred gq ∧ (BitCodec.encode gq).length ≤ n_G)
                (Classical.propDecidable _)
                ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                    OracleComp (unifSpec + G) _) >>= fun a => rec a st')
                (pure false))
    oa fuel

theorem clampGameAdv_isQueryBoundP {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) :
    IsQueryBoundP (clampGameAdv fuel n_G qPred oa) (fun q => q.isRight = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [clampGameAdv]
  | query_bind q mx ih =>
      rcases q with u | gq
      · dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r fuel⟩
      · cases fuel with
        | zero => simp [clampGameAdv]
        | succ st' =>
            dsimp only [clampGameAdv]
            simp only [OracleComp.construct_query_bind]
            split_ifs with hCond
            · rw [isQueryBoundP_query_bind_iff]
              refine ⟨Or.inr (Nat.succ_pos _), fun a => ?_⟩
              simp only [Nat.add_sub_cancel]
              exact ih a st'
            · simp

theorem clampGameAdv_allGameQueriesWhere {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) :
    AllGameQueriesWhere n_G qPred (clampGameAdv fuel n_G qPred oa) := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [clampGameAdv, AllGameQueriesWhere]
  | query_bind q mx ih =>
      rcases q with u | gq
      · dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, AllGameQueriesWhere]
        exact fun r => ih r fuel
      · cases fuel with
        | zero => simp [clampGameAdv, AllGameQueriesWhere]
        | succ st' =>
            dsimp only [clampGameAdv]
            simp only [OracleComp.construct_query_bind]
            split_ifs with hCond
            · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind]
              exact ⟨hCond.1, hCond.2, fun a => ih a st'⟩
            · simp [AllGameQueriesWhere]

theorem eqOnHonest_clampGameAdv {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {ansPred : (gq : G.Domain) → G.Range gq → Prop}
    {fuel n_G : ℕ} {qPred : G.Domain → Prop}
    {oa : OracleComp (unifSpec + G) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)
      (fun q => q.isRight = true) fuel)
    (hFit : AllHonestQueriesWhere (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a) n_G qPred
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)) :
    eqOnHonest G ansG ansPred oa (clampGameAdv fuel n_G qPred oa) := by
  let H := fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a
  let S_H := unifSpec + specHonest G H
  unfold eqOnHonest
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hQB hFit ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _)
          _ fuel at hQB
        change AllHonestQueriesWhere H n_G qPred
          ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFit
        obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFit
        dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
          restrictHonest]
        exact bind_congr fun r => ih r (by simpa using rQB r) (hFit r)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
          at hQB hFit ⊢
        change IsQueryBoundP ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)
          _ fuel at hQB
        change AllHonestQueriesWhere H n_G qPred
          ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFit
        obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        have h1 : 1 ≤ fuel := hPos.resolve_left (by simp)
        obtain ⟨st', rfl⟩ : ∃ st', fuel = st' + 1 := ⟨fuel - 1, by omega⟩
        simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFit
        obtain ⟨hqP, hgqLen, rFit⟩ := hFit
        dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, hqP, hgqLen, and_self, ↓reduceIte,
          simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
        exact bind_congr fun s => ih s.1 (by simpa using rQB s) (rFit s)

theorem isQueryBoundP_restrictHonest_of_restrictAnsAt {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    {fuel : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG) oa)
      (fun q => q.isRight = true) fuel) :
    IsQueryBoundP
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)
      (fun q => q.isRight = true) fuel := by
  rw [← simulateQ_narrowHonest]
  generalize simulateQ (restrictAnsAt (spec := G) ansG) oa = Z at h ⊢
  let S_H := unifSpec + specHonest G (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)
  induction Z using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp
  | query_bind q mx ih =>
      obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, narrowHonest]
        change IsQueryBoundP ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using rN r)⟩
      · have hPos : 0 < fuel := hP.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, narrowHonest, bind_map_left]
        change IsQueryBoundP ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hPos, fun s => by
          simpa using ih ⟨s.1, s.2.2⟩ (by simpa using rN ⟨s.1, s.2.2⟩)⟩

/-- Transfer `.inr (.inr _)` `IsQueryBoundP` on `simulateQ (restrictAnsAt (ansBudgetSum bS₀ ansW)) X`
to `(·.isRight = true)` `IsQueryBoundP` on `simulateQ (restrictAnsAt ansW) (simulateQ (simPrimAdv s0Impl W) X)`. -/
theorem isQueryBoundP_simPrimAdv_of_restrictAnsAt {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ pq a, a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {fuel : ℕ} {α : Type} {X : OracleComp (unifSpec + (S₀ + W)) α}
    (h : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W) (ansBudgetSum bS₀ ansW)) X)
      (fun q => q matches .inr (.inr _)) fuel) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simPrimAdv s0Impl W) X))
      (fun q => q.isRight = true) fuel := by
  let S_1 := unifSpec + specAnsAt (S₀ + W) (ansBudgetSum bS₀ ansW)
  let S_W := unifSpec + specAnsAt W ansW
  have hSub : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp S_W α) (m : ℕ),
      (∀ x ∈ support u, IsQueryBoundP (k x) (fun q => q.isRight = true) m) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW) (liftM u : OracleComp (unifSpec + W) β) >>= k)
        (fun q => q.isRight = true) m := by
    intro β u
    rw [← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure x => intro k m hk; simpa using hk x (by simp)
    | query_bind n mu ihu =>
        intro k m hk
        simp only [liftComp_bind, liftComp_query, simulateQ_bind, bind_assoc]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _) _ m
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ihu r k m fun x hx =>
          hk x ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, hx⟩)⟩
  induction X using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | (pq | wq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at h
        change IsQueryBoundP ((OracleSpec.query (spec := S_1) (.inl u) : OracleComp S_1 _) >>= _) _ fuel at h
        obtain ⟨_, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using rN r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left] at h
        change IsQueryBoundP
          ((OracleSpec.query (spec := S_1) (.inr (.inl pq)) : OracleComp S_1 _) >>= _) _ fuel at h
        obtain ⟨_, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
        exact hSub (s0Impl pq) _ fuel fun a ha => by
          let a₁ : (specAnsAt (S₀ + W) (ansBudgetSum bS₀ ansW)).Range (.inl pq) :=
            ⟨a, (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq a).2 (hShort pq a ha)⟩
          exact ih a (by simpa using rN a₁)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left] at h
        change IsQueryBoundP
          ((OracleSpec.query (spec := S_1) (.inr (.inr wq)) : OracleComp S_1 _) >>= _) _ fuel at h
        obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        have hPos : 0 < fuel := hP.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsAt, bind_map_left]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hPos, fun s => ?_⟩
        let a₁ : (specAnsAt (S₀ + W) (ansBudgetSum bS₀ ansW)).Range (.inr wq) :=
          ⟨s.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq s.1).2 s.2⟩
        simpa using ih s.1 (by simpa using rN a₁)

private theorem simulateQ_unifBridge_eq {ι : Type} {W : OracleSpec.{0, 0} ι} {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl X = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | wq <;>
        (simp only [simulateQ_bind, simulateQ_spec_query, TargetWireBridge.toQueryImpl, unifBridge]
         exact bind_congr fun r => ih r)

/-- Polymorphic 1-stage `evalKernel` tight-fuel congruence and `IsQueryBoundP` extractor under
`restrictAnsAt ansChal` (gated by `qPredIn`, specializing uniformly to both `Adv` and `Coin`). -/
theorem eval1Kernel_restrictAnsAt_congr {ιG ιC ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {W_chal : OracleSpec.{0, 0} ιC} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {ansChal : W_chal.Domain → ℕ}
    {In aIn : Type}
    {w tInit tStep tFin qFuel Q_i Q_s Q_f Sp : ℕ}
    (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in W_chal T In aIn Bool Bool)
    (x : In)
    {Inv : ℕ → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htS : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStep ≤ stepFuel w R.tStep R.tStepK ws.game gq)
    (htF : tFin ≤ R.tFin)
    (hInit : RAMPhaseHaltsStepAt W_chal w R.initP tInit Q_i Sp ansChal
      (fun s => ∀ a ∈ s, a < Sp)
      (fun _ snap₀ => Inv qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode x))
    (hStep : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt W_chal w R.handleP tStep Q_s Sp ansChal
          (fun s => ∀ a ∈ s, a < Sp)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq (ws.game.decR gq outBits) ∧
            Inv fuel snap')
          snap (ws.game.encQ gq))
    (hFin : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv fuel snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt W_chal w R.finishP tFin Q_f Sp ansChal
        (fun s => ∀ a ∈ s, a < Sp) (fun _ _ => True) snap (ws.cAOut.encode b))
    (A₁ A₂ : aIn → OracleComp (unifSpec + G_in) Bool)
    (hFit₁ : ∀ a : aIn,
      let H_in := fun gq ans => ansPredIn gq ans ∧ ShortAnsAt G_in ansG_in gq ans
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (A₁ a)))
    (hEqA : ∀ a : aIn, eqOnHonest G_in ansG_in ansPredIn (A₁ a) (A₂ a)) :
    let R' := tighten1 R tInit tStep tFin
    eqOnAnsAt (spec := W_chal) ansChal
      (R'.evalKernel w RAMMacros.none ws A₁ x qFuel)
      (R.evalKernel w RAMMacros.none ws A₂ x qFuel) ∧
    ∀ (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ]
      (qP_i qP_s qP_f : ℕ),
      (∀ u, ¬ pQ (.inl u)) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x))) pQ qP_i →
      (∀ fuel snap, Inv (fuel + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP tStep snap
              (ws.game.encQ gq))) pQ qP_s) →
      (∀ fuel snap, Inv fuel snap → ∀ b : Bool,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap
              (ws.cAOut.encode b))) pQ qP_f) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (R'.evalKernel w RAMMacros.none ws A₁ x qFuel))
        pQ (qP_i + qFuel * qP_s + qP_f) := by
  let R' := tighten1 R tInit tStep tFin
  let H_in := fun gq ans => ansPredIn gq ans ∧ ShortAnsAt G_in ansG_in gq ans
  let S_H := unifSpec + specHonest G_in H_in
  let S_out := unifSpec + specAnsAt W_chal ansChal
  let evalFin : Bool → RAMSnapshot R.r → OracleComp S_out Bool := fun b snap =>
    simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  let loopY : OracleComp S_H Bool → ℕ → RAMSnapshot R.r → OracleComp S_out Bool :=
    OracleComp.construct
      (C := fun _ => ℕ → RAMSnapshot R.r → OracleComp S_out Bool)
      (fun b _ snap => evalFin b snap)
      (fun q _ rec fuel snap =>
        match q with
        | .inl u =>
            (OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= fun r =>
              rec r fuel snap
        | .inr gq =>
            match fuel with
            | 0 => evalFin ws.cAOut.defaultVal snap
            | fuel' + 1 =>
                let stepComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                  (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP tStep snap
                    (ws.game.encQ gq))
                MonadAttach.attach stepComp >>= fun p =>
                  @dite _ (H_in gq (ws.game.decR gq p.1.1)) (Classical.propDecidable _)
                    (fun hMem => rec ⟨ws.game.decR gq p.1.1, hMem⟩ fuel' p.1.2)
                    (fun _ => pure false))
  have hLoopEq : ∀ (tStep_fn : G_in.Domain → ℕ) (tFin_v : ℕ),
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tStep ≤ tStep_fn gq) →
      tFin ≤ tFin_v →
      ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        Inv fuel snap →
        simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R.handleP tStep_fn ws.game ws.cAOut
            oa fuel snap >>= fun (b, snap₁) =>
              evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin_v snap₁
                (ws.cAOut.encode b) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) =
        loopY (simulateQ (restrictHonest H_in) oa) fuel snap := by
    intro tStep_fn tFin_v hTSLe hTFLe oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro fuel snap _ hInv
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind,
          simulateQ_pure, loopY, evalFin]
        rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le (hFin fuel snap hInv b) hTFLe]
    | query_bind q mx ih =>
        intro fuel snap hFitY hInv
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY ⊢
          change AllHonestQueriesWhere H_in n_in qPredIn
            ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
          simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          change ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) =
            loopY ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) fuel snap
          simp only [loopY, OracleComp.construct_query_bind]
          exact bind_congr fun r => by simp only [← simulateQ_bind]; exact ih r fuel snap (hFitY r) hInv
        · cases fuel with
          | zero =>
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind, simulateQ_pure]
              change _ = loopY ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)
                0 snap
              simp only [loopY, OracleComp.construct_query_bind, evalFin]
              rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le
                (hFin 0 snap hInv ws.cAOut.defaultVal) hTFLe]
          | succ fuel' =>
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                at hFitY ⊢
              change AllHonestQueriesWhere H_in n_in qPredIn
                ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
              simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
              obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
              have hHS := hStep fuel' snap hInv gq hqP hgq
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
                simulateQ_bind]
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hHS (hTSLe gq hqP hgq)]
              let stepComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP tStep snap
                  (ws.game.encQ gq))
              rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := stepComp)]
              change (MonadAttach.attach stepComp >>= _) =
                loopY ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)
                  (fuel' + 1) snap
              simp only [loopY, OracleComp.construct_query_bind]
              refine bind_congr fun p => ?_
              obtain ⟨hLen, hSig, hPred, hInv'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHS p.1 p.2
              have hSh := shortAnsAt_of_pair_encode_append hLen hSig
              have hMem : H_in gq (ws.game.decR gq p.1.1) := ⟨hPred, hSh⟩
              simp only [hMem, ↓reduceDIte, ← simulateQ_bind]
              exact ih (ws.game.decR gq p.1.1) fuel' p.1.2 (hFitNext ⟨_, hMem⟩) hInv'
  refine ⟨?_, ?_⟩
  · unfold eqOnAnsAt OracleRAMTransducer.evalKernel
    dsimp only [R', tighten1]
    rw [simulateQ_bind, simulateQ_bind]
    conv_rhs => rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hInit htI]
    refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
    have hYEq : simulateQ (restrictHonest H_in) (A₁ (ws.cAIn.decodeOut p₀.1)) =
        simulateQ (restrictHonest H_in) (A₂ (ws.cAIn.decodeOut p₀.1)) :=
      hEqA (ws.cAIn.decodeOut p₀.1)
    have hF₁ := hFit₁ (ws.cAIn.decodeOut p₀.1)
    have hF₂ : AllHonestQueriesWhere H_in n_in qPredIn
        (simulateQ (restrictHonest H_in) (A₂ (ws.cAIn.decodeOut p₀.1))) := hYEq ▸ hF₁
    rw [hLoopEq (stepFuel w tStep [] ws.game) tFin (fun _ _ _ => by simp [stepFuel]) le_rfl
          _ qFuel p₀.2 hF₁ hInv₀,
        hLoopEq (stepFuel w R.tStep R.tStepK ws.game) R.tFin htS htF _ qFuel p₀.2 hF₂ hInv₀,
        hYEq]
  · intro pQ _ qP_i qP_s qP_f hp0 hQBI hQBS hQBF
    have hLoopQB : ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        Inv fuel snap →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R.handleP (fun _ => tStep)
              ws.game ws.cAOut oa fuel snap >>= fun (b, snap₁) =>
                evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap₁
                  (ws.cAOut.encode b) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
          pQ (fuel * qP_s + qP_f) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure b =>
          intro fuel snap _ hInv
          simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
          exact isQueryBoundP_mono_nat
            (isQueryBoundP_simulateQ_bind_pure _ (hQBF fuel snap hInv b) ws.cOut.decodeOut)
            (by omega)
      | query_bind q mx ih =>
          intro fuel snap hFitY hInv
          rcases q with u | gq
          · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY
            change AllHonestQueriesWhere H_in n_in qPredIn
              ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
            simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
            simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            change IsQueryBoundP
              ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) pQ _
            rw [isQueryBoundP_query_bind_iff]
            refine ⟨Or.inl (hp0 u), fun r => ?_⟩
            simp only [hp0 u, ↓reduceIte, ← simulateQ_bind]
            exact ih r fuel snap (hFitY r) hInv
          · cases fuel with
            | zero =>
                simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind]
                exact isQueryBoundP_mono_nat
                  (isQueryBoundP_simulateQ_bind_pure _
                    (hQBF 0 snap hInv ws.cAOut.defaultVal) ws.cOut.decodeOut)
                  (by omega)
            | succ fuel' =>
                simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                  at hFitY
                change AllHonestQueriesWhere H_in n_in qPredIn
                  ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
                simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
                obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
                have hHS := hStep fuel' snap hInv gq hqP hgq
                simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
                  simulateQ_bind]
                apply isQueryBoundP_bind_le (hQBS fuel' snap hInv gq hqP hgq)
                · intro p hp; obtain ⟨hLen, hSig, hPred, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHS p hp
                  have hSh := shortAnsAt_of_pair_encode_append hLen hSig
                  simp only [← simulateQ_bind]
                  exact ih (ws.game.decR gq p.1) fuel' p.2 (hFitNext ⟨_, hPred, hSh⟩) hInv'
                · rw [Nat.succ_mul]; omega
    have hSF : stepFuel w tStep [] ws.game = fun _ => tStep := by
      funext gq; simp [stepFuel]
    unfold OracleRAMTransducer.evalKernel
    dsimp only [R', tighten1]
    rw [hSF, simulateQ_bind]
    apply isQueryBoundP_bind_le hQBI
    · intro p₀ hp₀; have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
      exact hLoopQB _ qFuel p₀.2 (hFit₁ (ws.cAIn.decodeOut p₀.1)) hInv₀
    · omega

/-- Polymorphic 2-stage `eval1Kernel >>= eval2Kernel` tight-fuel congruence and `IsQueryBoundP`
extractor under `restrictAnsAt ansChal` (gated by `qPredIn`, specializing to both `Adv2` and `Coin2`). -/
theorem eval2Kernel_restrictAnsAt_congr {ιG ιC ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {W_chal : OracleSpec.{0, 0} ιC} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop}
    {ansChal : W_chal.Domain → ℕ}
    {In : Type}
    {w tInit tPre tRes tPost tCD tFin qFuel₁ qFuel₂ Q_i Q_pr Q_r Q_po Q_cd Q_f Sp : ℕ}
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in W_chal W_chal T In Unit Unit Unit Bool Bool)
    (x : In)
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop}
    {InvFin : RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK ws.game gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK ws.game gq)
    (htC : tCD ≤ R.tCD)
    (htF : tFin ≤ R.tFin)
    (hInit : RAMPhaseHaltsStepAt W_chal w R.initP tInit Q_i Sp ansChal
      (fun s => ∀ a ∈ s, a < Sp)
      (fun _ snap₀ => InvPre qFuel₁ snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn₁.encode x))
    (hPre : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre (fuel₁' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt W_chal w R.handlePreP tPre Q_pr Sp ansChal
          (fun s => ∀ a ∈ s, a < Sp)
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                RAMPhaseHaltsStepAt W_chal w R.resumeP tRes Q_r Sp ansChal
                  (fun s => ∀ a ∈ s, a < Sp)
                  (fun respBits snap₁ =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPost qFuel₂ snap₁)
                  snap' (ws.cIn₂.encode ())
            | false :: respBits =>
                respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPre fuel₁' snap'
            | [] =>
                0 ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ∧
                InvPre fuel₁' snap')
          snap (ws.game.encQ gq))
    (hPost : ∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost (fuel₂' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt W_chal w R.handlePostP tPost Q_po Sp ansChal
          (fun s => ∀ a ∈ s, a < Sp)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            InvPost fuel₂' snap')
          snap (ws.game.encQ gq))
    (hCD : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre fuel₁ snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt W_chal w R.chDoneP tCD Q_cd Sp ansChal
        (fun s => ∀ a ∈ s, a < Sp) (fun _ snap' => InvFin snap') snap (ws.cAOut.encode b))
    (hPostFin : ∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost fuel₂ snap → InvFin snap)
    (hFin : ∀ (snap : RAMSnapshot R.r), InvFin snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt W_chal w R.finishP tFin Q_f Sp ansChal
        (fun s => ∀ a ∈ s, a < Sp) (fun _ _ => True) snap (ws.cAOut.encode b ++ ws.cIn₂.encode ()))
    (A₁ A₂ : Unit → OracleComp (unifSpec + G_in) Bool)
    (hFit₁ :
      let H_in := fun gq ans => True ∧ ShortAnsAt G_in ansG_in gq ans
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (A₁ ())))
    (hEqA : eqOnAnsAt (spec := G_in) ansG_in (A₁ ()) (A₂ ())) :
    let R' := tighten2 R tInit tPre tRes tPost tCD tFin
    eqOnAnsAt (spec := W_chal) ansChal
      (R'.eval1Kernel w RAMMacros.none ws A₁ x qFuel₁ >>=
        fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂)
      (R.eval1Kernel w RAMMacros.none ws A₂ x qFuel₁ >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂) ∧
    ∀ (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ]
      (qP_i qP_pr qP_r qP_po qP_cd qP_f : ℕ),
      (∀ u, ¬ pQ (.inl u)) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP tInit
            (RAMSnapshot.empty R.r) (ws.cIn₁.encode x))) pQ qP_i →
      (∀ fuel₁' snap, InvPre (fuel₁' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
              (ws.game.encQ gq))) pQ qP_pr) →
      (∀ fuel₁' snap, InvPre (fuel₁' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
            (ws.game.encQ gq))),
          (∃ chBits, p.1 = true :: chBits) →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP tRes p.2
                (ws.cIn₂.encode ()))) pQ qP_r) →
      (∀ fuel₂' snap, InvPost (fuel₂' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tPost snap
              (ws.game.encQ gq))) pQ qP_po) →
      (∀ fuel₁ snap, InvPre fuel₁ snap → ∀ b : Bool,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP tCD snap
              (ws.cAOut.encode b))) pQ qP_cd) →
      (∀ snap, InvFin snap → ∀ b : Bool,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap
              (ws.cAOut.encode b ++ ws.cIn₂.encode ()))) pQ qP_f) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (R'.eval1Kernel w RAMMacros.none ws A₁ x qFuel₁ >>=
            fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂))
        pQ (qP_i + qFuel₁ * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f) := by
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let H_in := fun gq ans => True ∧ ShortAnsAt G_in ansG_in gq ans
  let S_H := unifSpec + specHonest G_in H_in
  let S_out := unifSpec + specAnsAt W_chal ansChal
  let evalFin : Bool → RAMSnapshot R.r → OracleComp S_out Bool := fun b snap =>
    simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap
        (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  let evalCDFin : Bool → RAMSnapshot R.r → OracleComp S_out Bool := fun b snap =>
    simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP tCD snap (ws.cAOut.encode b)) >>=
      fun p => evalFin b p.2
  let loopsY : OracleComp S_H Bool →
      (ℕ → RAMSnapshot R.r → OracleComp S_out Bool) ×
      (ℕ → RAMSnapshot R.r → OracleComp S_out Bool) :=
    OracleComp.construct
      (C := fun _ =>
        (ℕ → RAMSnapshot R.r → OracleComp S_out Bool) ×
        (ℕ → RAMSnapshot R.r → OracleComp S_out Bool))
      (fun b => (fun _ snap => evalCDFin b snap, fun _ snap => evalFin b snap))
      (fun q _ rec =>
        match q with
        | .inl u =>
            (fun fuel₁ snap =>
              (OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= fun r =>
                (rec r).1 fuel₁ snap,
             fun fuel₂ snap =>
              (OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= fun r =>
                (rec r).2 fuel₂ snap)
        | .inr gq =>
            (fun fuel₁ snap =>
              match fuel₁ with
              | 0 => evalCDFin ws.cAOut.defaultVal snap
              | fuel₁' + 1 =>
                  let preComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                      (ws.game.encQ gq))
                  MonadAttach.attach preComp >>= fun p =>
                    match p.1.1 with
                    | true :: _ =>
                        let resComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP tRes p.1.2
                            (ws.cIn₂.encode ()))
                        MonadAttach.attach resComp >>= fun pr =>
                          @dite _ (H_in gq (ws.game.decR gq pr.1.1)) (Classical.propDecidable _)
                            (fun hMem => (rec ⟨ws.game.decR gq pr.1.1, hMem⟩).2 qFuel₂ pr.1.2)
                            (fun _ => pure false)
                    | false :: respBits =>
                        @dite _ (H_in gq (ws.game.decR gq respBits)) (Classical.propDecidable _)
                          (fun hMem => (rec ⟨ws.game.decR gq respBits, hMem⟩).1 fuel₁' p.1.2)
                          (fun _ => pure false)
                    | [] =>
                        @dite _ (H_in gq (ws.game.decR gq [])) (Classical.propDecidable _)
                          (fun hMem => (rec ⟨ws.game.decR gq [], hMem⟩).1 fuel₁' p.1.2)
                          (fun _ => pure false),
             fun fuel₂ snap =>
              match fuel₂ with
              | 0 => evalFin ws.cAOut.defaultVal snap
              | fuel₂' + 1 =>
                  let postComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tPost snap
                      (ws.game.encQ gq))
                  MonadAttach.attach postComp >>= fun p =>
                    @dite _ (H_in gq (ws.game.decR gq p.1.1)) (Classical.propDecidable _)
                      (fun hMem => (rec ⟨ws.game.decR gq p.1.1, hMem⟩).2 fuel₂' p.1.2)
                      (fun _ => pure false)))
  have hPostEq : ∀ (tPost_fn : G_in.Domain → ℕ) (tFin_v : ℕ),
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tPost ≤ tPost_fn gq) →
      tFin ≤ tFin_v →
      ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₂ : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        InvPost fuel₂ snap →
        simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R.handlePostP tPost_fn
            ws.game ws.cAOut oa fuel₂ snap >>= fun (b, snap₂) =>
              evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin_v snap₂
                (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>=
                fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) =
        (loopsY (simulateQ (restrictHonest H_in) oa)).2 fuel₂ snap := by
    intro tPost_fn tFin_v hTPoLe hTFLe oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro fuel₂ snap _ hIPost
        simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind,
          simulateQ_pure, loopsY, evalFin]
        rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le
          (hFin snap (hPostFin fuel₂ snap hIPost) b) hTFLe]
    | query_bind q mx ih =>
        intro fuel₂ snap hFitY hIPost
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY ⊢
          change AllHonestQueriesWhere H_in n_in qPredIn
            ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
          simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          change ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) =
            (loopsY ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _)).2
              fuel₂ snap
          simp only [loopsY, OracleComp.construct_query_bind]
          exact bind_congr fun r => by simp only [← simulateQ_bind]; exact ih r fuel₂ snap (hFitY r) hIPost
        · cases fuel₂ with
          | zero =>
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind, simulateQ_pure]
              change _ = (loopsY
                ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)).2 0 snap
              simp only [loopsY, OracleComp.construct_query_bind, evalFin]
              rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le
                (hFin snap (hPostFin 0 snap hIPost) ws.cAOut.defaultVal) hTFLe]
          | succ fuel₂' =>
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                at hFitY ⊢
              change AllHonestQueriesWhere H_in n_in qPredIn
                ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
              simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
              obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
              have hHP := hPost fuel₂' snap hIPost gq hqP hgq
              simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
                simulateQ_bind]
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hHP (hTPoLe gq hqP hgq)]
              let postComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tPost snap
                  (ws.game.encQ gq))
              rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := postComp)]
              change (MonadAttach.attach postComp >>= _) =
                (loopsY ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)).2
                  (fuel₂' + 1) snap
              simp only [loopsY, OracleComp.construct_query_bind]
              refine bind_congr fun p => ?_
              obtain ⟨hLen, hSig, hIPost'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHP p.1 p.2
              have hMem : H_in gq (ws.game.decR gq p.1.1) :=
                ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
              simp only [hMem, ↓reduceDIte, ← simulateQ_bind]
              exact ih (ws.game.decR gq p.1.1) fuel₂' p.1.2 (hFitNext ⟨_, hMem⟩) hIPost'
  let mkR2 (tInit_v tPre_v : ℕ) (tPreK_v : List ℕ) (tRes_v tPost_v : ℕ) (tPostK_v : List ℕ)
      (tCD_v tFin_v : ℕ) : TwoStageRAMTransducer :=
    { R with
      tInit := tInit_v, tPre := tPre_v, tPreK := tPreK_v, tRes := tRes_v,
      tPost := tPost_v, tPostK := tPostK_v, tCD := tCD_v, tFin := tFin_v }
  have hPreEq : ∀ (tInit_v tPre_v : ℕ) (tPreK_v : List ℕ) (tRes_v tPost_v : ℕ) (tPostK_v : List ℕ)
      (tCD_v tFin_v : ℕ),
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tPre ≤ stepFuel w tPre_v tPreK_v ws.game gq) →
      tRes ≤ tRes_v →
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tPost ≤ stepFuel w tPost_v tPostK_v ws.game gq) →
      tCD ≤ tCD_v →
      tFin ≤ tFin_v →
      ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        InvPre fuel₁ snap →
        simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (runRAMStage1Loop (W_chal₁ := W_chal) w RAMMacros.none R.handlePreP
            (stepFuel w tPre_v tPreK_v ws.game) R.chDoneP tCD_v
            ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
            fun r => (mkR2 tInit_v tPre_v tPreK_v tRes_v tPost_v tPostK_v tCD_v tFin_v).eval2Kernel
              w RAMMacros.none ws r.2 () qFuel₂) =
        (loopsY (simulateQ (restrictHonest H_in) oa)).1 fuel₁ snap := by
    intro tInit_v tPre_v tPreK_v tRes_v tPost_v tPostK_v tCD_v tFin_v hTPrLe hTRLe hTPoLe hTCLe hTFLe oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro fuel₁ snap _ hIPre
        dsimp only [mkR2]
        simp only [runRAMStage1Loop, OracleComp.construct_pure, bind_assoc, simulateQ_bind,
          simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, loopsY, evalCDFin, evalFin]
        rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le (hCD fuel₁ snap hIPre b) hTCLe]
        refine bind_congr_of_forall_mem_support _ fun p hp => ?_
        have hIF := support_restrictAnsAt_evalRAMPhase_of_halts (hCD fuel₁ snap hIPre b) p hp
        rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le (hFin p.2 hIF b) hTFLe]
    | query_bind q mx ih =>
        intro fuel₁ snap hFitY hIPre
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY ⊢
          change AllHonestQueriesWhere H_in n_in qPredIn
            ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
          simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
          simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          change ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) =
            (loopsY ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _)).1
              fuel₁ snap
          simp only [loopsY, OracleComp.construct_query_bind]
          exact bind_congr fun r => by simp only [← simulateQ_bind]; exact ih r fuel₁ snap (hFitY r) hIPre
        · cases fuel₁ with
          | zero =>
              dsimp only [mkR2]
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc,
                simulateQ_bind, simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel]
              change _ = (loopsY
                ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)).1 0 snap
              simp only [loopsY, OracleComp.construct_query_bind, evalCDFin, evalFin]
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le
                (hCD 0 snap hIPre ws.cAOut.defaultVal) hTCLe]
              refine bind_congr_of_forall_mem_support _ fun p hp => ?_
              have hIF := support_restrictAnsAt_evalRAMPhase_of_halts
                (hCD 0 snap hIPre ws.cAOut.defaultVal) p hp
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le
                (hFin p.2 hIF ws.cAOut.defaultVal) hTFLe]
          | succ fuel₁' =>
              simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                at hFitY ⊢
              change AllHonestQueriesWhere H_in n_in qPredIn
                ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
              simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
              obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
              have hHPre := hPre fuel₁' snap hIPre gq hqP hgq
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc,
                simulateQ_bind]
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hHPre (hTPrLe gq hqP hgq)]
              let preComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                  (ws.game.encQ gq))
              rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := preComp)]
              change (MonadAttach.attach preComp >>= _) =
                (loopsY ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _)).1
                  (fuel₁' + 1) snap
              simp only [loopsY, OracleComp.construct_query_bind]
              refine bind_congr fun p => ?_
              have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p.1 p.2
              rcases p with ⟨⟨outBits, snap'⟩, hp⟩
              rcases outBits with _ | ⟨hd, tl⟩
              · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                have hLen0 : ([] : List Bool).length ≤ ansG_in gq := hLen
                have hSig0 : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ [] := by rw [List.append_nil]; exact hSig
                have hMem : H_in gq (ws.game.decR gq []) :=
                  ⟨trivial, shortAnsAt_of_pair_encode_append hLen0 hSig0⟩
                simp only [hMem, ↓reduceDIte, ← simulateQ_bind]
                exact ih (ws.game.decR gq []) fuel₁' snap' (hFitNext ⟨_, hMem⟩) hInv'
              · cases hd
                · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                  have hMem : H_in gq (ws.game.decR gq tl) :=
                    ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                  simp only [hMem, ↓reduceDIte, ← simulateQ_bind]
                  exact ih (ws.game.decR gq tl) fuel₁' snap' (hFitNext ⟨_, hMem⟩) hInv'
                · dsimp only [mkR2]
                  simp only [simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel,
                    simulateQ_bind]
                  rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hPostP hTRLe]
                  let resComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP tRes snap'
                      (ws.cIn₂.encode ()))
                  rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := resComp)]
                  refine bind_congr fun pr => ?_
                  obtain ⟨hLen, hSig, hIPost₁⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hPostP pr.1 pr.2
                  have hMem : H_in gq (ws.game.decR gq pr.1.1) :=
                    ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                  simp only [hMem, ↓reduceDIte]
                  rw [← hPostEq (stepFuel w tPost_v tPostK_v ws.game) tFin_v hTPoLe hTFLe
                    (mx (ws.game.decR gq pr.1.1)) qFuel₂ pr.1.2 (hFitNext ⟨_, hMem⟩) hIPost₁]
                  simp only [simulateQ_bind, simulateQ_pure]
  refine ⟨?_, ?_⟩
  · unfold eqOnAnsAt TwoStageRAMTransducer.eval1Kernel
    dsimp only [R', tighten2]
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    conv_rhs => rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hInit htI]
    refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
    have hYEq : simulateQ (restrictHonest H_in) (A₁ ()) =
        simulateQ (restrictHonest H_in) (A₂ ()) := eqOnHonest_of_eqOnAnsAt (fun _ _ => True) hEqA
    have hF₂ : AllHonestQueriesWhere H_in n_in qPredIn
        (simulateQ (restrictHonest H_in) (A₂ ())) := hYEq ▸ hFit₁
    have h1 := hPreEq tInit tPre [] tRes tPost [] tCD tFin
      (fun _ _ _ => by simp [stepFuel]) le_rfl (fun _ _ _ => by simp [stepFuel]) le_rfl le_rfl
      (A₁ ()) qFuel₁ p₀.2 hFit₁ hInv₀
    have h2 := hPreEq R.tInit R.tPre R.tPreK R.tRes R.tPost R.tPostK R.tCD R.tFin
      htPr htR htPo htC htF (A₂ ()) qFuel₁ p₀.2 hF₂ hInv₀
    change simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (runRAMStage1Loop (W_chal₁ := W_chal) w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
        (A₂ ()) qFuel₁ p₀.2 >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂) = _ at h2
    dsimp only [mkR2] at h1
    exact h1.trans (hYEq ▸ h2.symm)
  · intro pQ _ qP_i qP_pr qP_r qP_po qP_cd qP_f hp0 hQBI hQBPr hQBR hQBPo hQBCD hQBF
    have hSFPo : stepFuel w tPost [] ws.game = fun _ => tPost := by
      funext gq; simp [stepFuel]
    have hSFPr : stepFuel w tPre [] ws.game = fun _ => tPre := by
      funext gq; simp [stepFuel]
    have hPostQB : ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₂ : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        InvPost fuel₂ snap →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R.handlePostP (fun _ => tPost)
              ws.game ws.cAOut oa fuel₂ snap >>= fun (b, snap₂) =>
                evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin snap₂
                  (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>=
                  fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
          pQ (fuel₂ * qP_po + qP_f) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure b =>
          intro fuel₂ snap _ hIPost
          simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind]
          exact isQueryBoundP_mono_nat
            (isQueryBoundP_simulateQ_bind_pure _
              (hQBF snap (hPostFin fuel₂ snap hIPost) b) ws.cOut.decodeOut)
            (by omega)
      | query_bind q mx ih =>
          intro fuel₂ snap hFitY hIPost
          rcases q with u | gq
          · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY
            change AllHonestQueriesWhere H_in n_in qPredIn
              ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
            simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
            simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            change IsQueryBoundP
              ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) pQ _
            rw [isQueryBoundP_query_bind_iff]
            refine ⟨Or.inl (hp0 u), fun r => ?_⟩
            simp only [hp0 u, ↓reduceIte, ← simulateQ_bind]
            exact ih r fuel₂ snap (hFitY r) hIPost
          · cases fuel₂ with
            | zero =>
                simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind]
                exact isQueryBoundP_mono_nat
                  (isQueryBoundP_simulateQ_bind_pure _
                    (hQBF snap (hPostFin 0 snap hIPost) ws.cAOut.defaultVal) ws.cOut.decodeOut)
                  (by omega)
            | succ fuel₂' =>
                simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                  at hFitY
                change AllHonestQueriesWhere H_in n_in qPredIn
                  ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
                simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
                obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
                have hHP := hPost fuel₂' snap hIPost gq hqP hgq
                simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc,
                  simulateQ_bind]
                apply isQueryBoundP_bind_le (hQBPo fuel₂' snap hIPost gq hqP hgq)
                · intro p hp; obtain ⟨hLen, hSig, hIPost'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHP p hp
                  have hMem : H_in gq (ws.game.decR gq p.1) :=
                    ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                  simp only [← simulateQ_bind]
                  exact ih (ws.game.decR gq p.1) fuel₂' p.2 (hFitNext ⟨_, hMem⟩) hIPost'
                · rw [Nat.succ_mul]; omega
    have hPreQB : ∀ (oa : OracleComp (unifSpec + G_in) Bool) (fuel₁ : ℕ) (snap : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) →
        InvPre fuel₁ snap →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
            (runRAMStage1Loop (W_chal₁ := W_chal) w RAMMacros.none R.handlePreP (fun _ => tPre)
              R.chDoneP tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>=
              fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂))
          pQ (fuel₁ * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure b =>
          intro fuel₁ snap _ hIPre
          dsimp only [R', tighten2]
          simp only [runRAMStage1Loop, OracleComp.construct_pure, bind_assoc,
            simulateQ_bind, simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel]
          apply isQueryBoundP_bind_le (hQBCD fuel₁ snap hIPre b)
          · intro p hp; have hIF := support_restrictAnsAt_evalRAMPhase_of_halts (hCD fuel₁ snap hIPre b) p hp
            exact isQueryBoundP_bind_pure_zero (hQBF p.2 hIF b) _
              (fun x _ => ⟨ws.cOut.decodeOut x.1, rfl⟩)
          · omega
      | query_bind q mx ih =>
          intro fuel₁ snap hFitY hIPre
          rcases q with u | gq
          · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hFitY
            change AllHonestQueriesWhere H_in n_in qPredIn
              ((OracleSpec.query (spec := S_H) (.inl u) : OracleComp S_H _) >>= _) at hFitY
            simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
            simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            change IsQueryBoundP
              ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) pQ _
            rw [isQueryBoundP_query_bind_iff]
            refine ⟨Or.inl (hp0 u), fun r => ?_⟩
            simp only [hp0 u, ↓reduceIte, ← simulateQ_bind]
            exact ih r fuel₁ snap (hFitY r) hIPre
          · cases fuel₁ with
            | zero =>
                dsimp only [R', tighten2]
                simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc,
                  simulateQ_bind, simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel]
                apply isQueryBoundP_bind_le
                  (hQBCD 0 snap hIPre ws.cAOut.defaultVal)
                · intro p hp; have hIF := support_restrictAnsAt_evalRAMPhase_of_halts
                    (hCD 0 snap hIPre ws.cAOut.defaultVal) p hp
                  exact isQueryBoundP_bind_pure_zero
                    (hQBF p.2 hIF ws.cAOut.defaultVal) _
                    (fun x _ => ⟨ws.cOut.decodeOut x.1, rfl⟩)
                · omega
            | succ fuel₁' =>
                simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
                  at hFitY
                change AllHonestQueriesWhere H_in n_in qPredIn
                  ((OracleSpec.query (spec := S_H) (.inr gq) : OracleComp S_H _) >>= _) at hFitY
                simp only [AllHonestQueriesWhere, OracleComp.construct_query_bind] at hFitY
                obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
                have hHPre := hPre fuel₁' snap hIPre gq hqP hgq
                simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc,
                  simulateQ_bind]
                apply isQueryBoundP_bind_le
                  (q₂ := fuel₁' * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f)
                  (hQBPr fuel₁' snap hIPre gq hqP hgq)
                · intro p hp; have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p hp
                  rcases p with ⟨outBits, snap'⟩
                  rcases outBits with _ | ⟨hd, tl⟩
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    have hLen0 : ([] : List Bool).length ≤ ansG_in gq := hLen
                    have hSig0 : BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                        BitCodec.encode gq ++ [] := by rw [List.append_nil]; exact hSig
                    have hMem : H_in gq (ws.game.decR gq []) :=
                      ⟨trivial, shortAnsAt_of_pair_encode_append hLen0 hSig0⟩
                    simp only [← simulateQ_bind]
                    exact isQueryBoundP_mono_nat
                      (ih (ws.game.decR gq []) fuel₁' snap' (hFitNext ⟨_, hMem⟩) hInv')
                      (by omega)
                  · cases hd
                    · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                      have hMem : H_in gq (ws.game.decR gq tl) :=
                        ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                      simp only [← simulateQ_bind]
                      exact isQueryBoundP_mono_nat
                        (ih (ws.game.decR gq tl) fuel₁' snap' (hFitNext ⟨_, hMem⟩) hInv')
                        (by omega)
                    · dsimp only [R', tighten2]
                      simp only [simulateQ_pure, pure_bind]
                      unfold TwoStageRAMTransducer.eval2Kernel
                      dsimp only
                      rw [hSFPo, simulateQ_bind]
                      apply isQueryBoundP_bind_le
                        (hQBR fuel₁' snap hIPre gq hqP hgq _ hp ⟨tl, rfl⟩)
                      · intro pr hpr; obtain ⟨hLen, hSig, hIPost₁⟩ :=
                          support_restrictAnsAt_evalRAMPhase_of_halts hPostP pr hpr
                        have hMem : H_in gq (ws.game.decR gq pr.1) :=
                          ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                        exact hPostQB (mx (ws.game.decR gq pr.1)) qFuel₂ pr.2
                          (hFitNext ⟨_, hMem⟩) hIPost₁
                      · omega
                · rw [Nat.succ_mul]; omega
    unfold TwoStageRAMTransducer.eval1Kernel
    dsimp only [R', tighten2]
    rw [hSFPr, bind_assoc, simulateQ_bind]
    apply isQueryBoundP_bind_le hQBI
    · intro p₀ hp₀; have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
      exact hPreQB (A₁ ()) qFuel₁ p₀.2 hFit₁ hInv₀
    · omega

/-- Helper discharging `SessAdv1Spec.hQOutSem` in 1 line for any reduction whose phase-level
game query counts satisfy `Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ qOut`. -/
theorem sessAdv1Spec_hQOutSem_of_qGame_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {ansG_out : G_out.Domain → ℕ}
    {In aIn : Type} [BitCodec In] [BitCodec aIn]
    {dA : aIn} {w qF qOut tInit tStep tFin : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {R : OracleRAMTransducer}
    {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {Q_init Q_step Q_fin : PhaseQSpec}
    {Inv : In → ℕ → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htS : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStep ≤ stepFuel w R.tStep R.tStepK (gameOf G_in) gq)
    (htF : tFin ≤ R.tFin)
    (hQG : Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ qOut)
    (hPhases : ∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.initP tInit Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => Inv x qF snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
        R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x (fuel + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handleP tStep Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
              Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
            R.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x fuel snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.finishP tFin Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
          R.finishP tFin Q_fin snap [b])) :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : aIn → OracleComp (unifSpec + G_in) Bool),
      (∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qF) →
      (∀ a, AllGameQueriesWhere n_in qPredIn (A a)) →
      ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
            (simulateQ (simPrimAdv primImpl G_out)
              (R.evalKernel w RAMMacros.none (advWire ℓ Pt G_out (gameOf G_in) dIn dA) A x qF)))
          (fun q => q.isRight = true) qOut := by
  intro hPrimShort A _ hFitA x dIn hx4
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  obtain ⟨⟨hHI, hQI⟩, hStp, hFn⟩ := hPhases x hx4
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws x htI htS htF
    hHI (fun fuel snap hI gq hqP hgq => (hStp fuel snap hI gq hqP hgq).1)
    (fun fuel snap hI b => (hFn fuel snap hI b).1) A A
    (fun a => allHonestQueriesWhere_of_allGameQueriesWhere _ (hFitA a))
    (fun a => eqOnHonest_refl G_in ansG_in ansPredIn (A a))
  have hQGame0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q matches .inr (.inr _)) Q_init.qGame Q_step.qGame Q_fin.qGame
      (by simp)
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) (isQueryBoundP_of_splitQWithin hQI).2)
      (fun fuel snap hI gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hStp fuel snap hI gq hqP hgq).2).2)
      (fun fuel snap hI b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hFn fuel snap hI b).2).2))
    hQG
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short primImpl hPrimShort hEqK
  unfold eqOnAnsAt at hEqSim
  rw [← hEqSim]
  exact isQueryBoundP_simPrimAdv_of_restrictAnsAt primImpl hPrimShort
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hQGame0)

private def simPrimAdvResImplLocal {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW))
      (OracleComp (unifSpec + specAnsAt W_leaf ansW))
  | .inl u =>
      (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inl u) :
        OracleComp (unifSpec + specAnsAt W_leaf ansW) (unifSpec.Range u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq x.1).2 (hShort pq x.1 x.2)⟩ :
          { a : (S₀ + W_leaf).Range (.inl pq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // ShortAnsAt W_leaf ansW wq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq a.1).2 a.2⟩ :
          { x : (S₀ + W_leaf).Range (.inr wq) //
            ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) (.inr wq) x })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt W_leaf ansW) (.inr wq) :
          OracleComp (unifSpec + specAnsAt W_leaf ansW) ((specAnsAt W_leaf ansW).Range wq))

private def simPrimCoinResImplLocal {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt S₀ bS₀) (OracleComp unifSpec)
  | .inl u => (OracleSpec.query (spec := unifSpec) u : OracleComp unifSpec (unifSpec.Range u))
  | .inr pq =>
      (fun x =>
        (⟨x.1, hShort pq x.1 x.2⟩ : { a : S₀.Range pq // ShortAnsAt S₀ bS₀ pq a })) <$>
        MonadAttach.attach (s0Impl pq)

private theorem isQueryBoundP_bind_liftM_probComp_inv {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    {α β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + W) α) {m : ℕ}
    (h : IsQueryBoundP ((liftM u : OracleComp (unifSpec + W) β) >>= k)
      (fun q => q.isRight = true) m) :
    ∀ x ∈ support u, IsQueryBoundP (k x) (fun q => q.isRight = true) m := by
  let S_W := unifSpec + W
  rw [← liftComp_eq_liftM] at h
  induction u using OracleComp.inductionOn with
  | pure x =>
      intro y hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simpa using h
  | query_bind n mu ihu =>
      simp only [liftComp_bind, liftComp_query, bind_assoc] at h
      change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _) _ m at h
      obtain ⟨_, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      intro y hy
      obtain ⟨r, _, hy'⟩ := (mem_support_bind_iff _ _ _).1 hy
      exact ihu r (by simpa using rN r) y hy'

/-- Strip `capQ` on `P.simAdv G_out` along `restrictAnsAt ansG_out` using semantic
`IsQueryBoundP` on `simulateQ (restrictAnsAt ansG_out) (simulateQ (simPrimAdv P.impl G_out) X_R')`
and primitive `IsQueryBoundP` on `simulateQ (restrictAnsAt ...) X_R'`. -/
theorem simPrimAdv_eqOnAnsAt_capQ {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {ansG_out : G_out.Domain → ℕ}
    (P : SessPrimArgs ℓ Pt)
    (hPrimShort : ∀ pq a, a ∈ support (P.impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {qOut c_map : ℕ}
    {X_R' X_R : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool}
    (hEqK : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
      (ansBudgetSum bPrim ansG_out) X_R' X_R)
    (hQGameSem : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv P.impl G_out) X_R'))
      (fun q => q.isRight = true) qOut)
    (hQPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
        (ansBudgetSum bPrim ansG_out)) X_R')
      (fun q => q matches .inr (.inl _)) c_map) :
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv P.impl G_out) X_R')
      (simulateQ (P.simAdv G_out)
        (capQ (advCls ℓ Pt ιW) ![qOut, c_map] (advDflt ℓ Pt G_out) X_R)) := by
  let S_W := unifSpec + specAnsAt G_out ansG_out
  let ansB := ansBudgetSum (W₁ := sessPrimSpec ℓ Pt) (W₂ := G_out) bPrim ansG_out
  have hSimAdvEq : P.simAdv G_out = simPrimAdv P.impl G_out := by
    funext q; rcases q with u | (p | t) <;> rfl
  let simResAdv : QueryImpl (unifSpec + (sessPrimSpec ℓ Pt + G_out)) (OracleComp S_W) :=
    fun q => simulateQ (restrictAnsAt (spec := G_out) ansG_out) (simPrimAdv P.impl G_out q)
  have hSubLift : ∀ {β : Type} (u : ProbComp β),
      simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (liftM u : OracleComp (unifSpec + G_out) β) =
        (liftM u : OracleComp S_W β) := by
    intro β u
    rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind m mu ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        change ((OracleSpec.query (spec := S_W) (.inl m) : OracleComp S_W _) >>= _) = _
        exact bind_congr fun r => ihu r
  have hComp : ∀ {α : Type} (Z : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) α),
      simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv P.impl G_out) Z) =
      simulateQ simResAdv Z := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        simp only [simulateQ_bind, simulateQ_spec_query, simResAdv]
        exact bind_congr fun r => ih r
  have hCntFactor : ∀ (ps : ℕ ⊕ (SessionPrim.SessPrimQuery ℓ Pt ⊕ ιW) → Bool)
      (Z : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool),
      (simulateQ (cntSim ps simResAdv) Z).run 0 =
        (simulateQ (cntSim ps (simPrimAdvResImplLocal P.impl hPrimShort))
          (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB) Z)).run 0 := by
    intro ps Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        have ihS : ∀ u s,
            (simulateQ (cntSim ps simResAdv) (mx u)).run s =
              (simulateQ (cntSim ps (simPrimAdvResImplLocal P.impl hPrimShort))
                (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB) (mx u))).run s :=
          fun u s => by
            rw [run_simulateQ_cntSim_eq ps simResAdv (mx u) s,
                run_simulateQ_cntSim_eq ps (simPrimAdvResImplLocal P.impl hPrimShort) _ s, ih u]
        rcases q with u | (pq | wq)
        · rw [run_simulateQ_cntSim_query_bind]
          have hR : simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB)
              (liftM ((unifSpec + (sessPrimSpec ℓ Pt + G_out)).query (.inl u)) >>= mx) =
            liftM ((unifSpec + specAnsAt (sessPrimSpec ℓ Pt + G_out) ansB).query (.inl u)) >>=
              fun r => simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB) (mx r) := by
            simp [restrictAnsAt]
          rw [hR, run_simulateQ_cntSim_query_bind]
          have hL : simResAdv (.inl u) =
              simPrimAdvResImplLocal P.impl hPrimShort (.inl u) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt, simPrimAdvResImplLocal]
          rw [hL]
          exact bind_congr fun r => ihS r _
        · rw [run_simulateQ_cntSim_query_bind]
          have hR : simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB)
              (liftM ((unifSpec + (sessPrimSpec ℓ Pt + G_out)).query (.inr (.inl pq))) >>= mx) =
            liftM ((unifSpec + specAnsAt (sessPrimSpec ℓ Pt + G_out) ansB).query (.inr (.inl pq))) >>=
              fun a => simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB) (mx a.1) := by
            simp [restrictAnsAt]; rfl
          rw [hR, run_simulateQ_cntSim_query_bind]
          conv_lhs =>
            dsimp only [simResAdv, simPrimAdv]
            rw [hSubLift, ← WeaklyLawfulMonadAttach.map_attach (x := P.impl pq), liftM_map,
              bind_map_left]
          conv_rhs =>
            dsimp only [simPrimAdvResImplLocal]
            rw [bind_map_left]
          exact bind_congr fun x => ihS x.1 _
        · rw [run_simulateQ_cntSim_query_bind]
          have hR : simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB)
              (liftM ((unifSpec + (sessPrimSpec ℓ Pt + G_out)).query (.inr (.inr wq))) >>= mx) =
            liftM ((unifSpec + specAnsAt (sessPrimSpec ℓ Pt + G_out) ansB).query (.inr (.inr wq))) >>=
              fun a => simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out) ansB) (mx a.1) := by
            simp [restrictAnsAt]; rfl
          rw [hR, run_simulateQ_cntSim_query_bind]
          have hL : simResAdv (.inr (.inr wq)) =
              Subtype.val <$> liftM (S_W.query (.inr wq)) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt]
          rw [hL, bind_map_left]
          conv_rhs =>
            dsimp only [simPrimAdvResImplLocal]
            rw [bind_map_left]
          exact bind_congr fun a => ihS a.1 _
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short P.impl hPrimShort hEqK
  have hSimAdv0 : ∀ (Z : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool) (s m : ℕ),
      IsQueryBoundP (simulateQ simResAdv Z) (fun q => q.isRight = true) m →
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) simResAdv) Z).run s), z.2 ≤ s + m := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure b =>
        intro s m _ z hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; omega
    | query_bind q mx ih =>
        intro s m hQBZ z hz
        rw [run_simulateQ_cntSim_query_bind, mem_support_bind_iff] at hz
        obtain ⟨r, hr, hz'⟩ := hz
        rcases q with u | (pq | wq)
        · have hL : simResAdv (.inl u) =
              (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hL] at hQBZ
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQBZ
          dsimp only [advCls] at hz'
          exact ih r s m (by simpa using rQB r) z hz'
        · have hL : simResAdv (.inr (.inl pq)) =
              (liftM (P.impl pq) : OracleComp S_W _) := by
            dsimp only [simResAdv, simPrimAdv]; exact hSubLift (P.impl pq)
          simp only [simulateQ_bind, simulateQ_spec_query, hL] at hQBZ
          rw [hL] at hr
          have hrSupp : r ∈ support (P.impl pq) := by
            rw [← liftComp_eq_liftM] at hr
            have : ∀ {β : Type} (v : ProbComp β) (x : β),
                x ∈ support (liftComp v S_W) → x ∈ support v := by
              intro β v
              induction v using OracleComp.inductionOn with
              | pure a => simp
              | query_bind n mv ihv =>
                  intro x hx
                  simp only [liftComp_bind, liftComp_query, mem_support_bind_iff] at hx
                  obtain ⟨w, _, hx'⟩ := hx
                  exact (mem_support_bind_iff _ _ _).2 ⟨w, by simp, ihv w x hx'⟩
            exact this (P.impl pq) r hr
          have hNextQB := isQueryBoundP_bind_liftM_probComp_inv (P.impl pq) _ hQBZ r hrSupp
          dsimp only [advCls] at hz'
          exact ih r s m hNextQB z hz'
        · have hL : simResAdv (.inr (.inr wq)) =
              Subtype.val <$> (OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hL, bind_map_left] at hQBZ
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQBZ
          have hmPos : 0 < m := hPos.resolve_left (by simp)
          rw [hL, support_map, Set.mem_image] at hr
          obtain ⟨a, _, rfl⟩ := hr
          dsimp only [advCls] at hz'
          have hSub := ih a.1 (s + 1) (m - 1) (by simpa using rQB a) z hz'
          omega
  have hSimBnd : ∀ j : Fin 2, SimBound X_R simResAdv (advCls ℓ Pt ιW j) (![qOut, c_map] j) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.elim0 k) i)
    · intro z hz
      have hQGameR : IsQueryBoundP (simulateQ simResAdv X_R) (fun q => q.isRight = true) qOut := by
        rw [← hComp X_R]
        unfold eqOnAnsAt at hEqSim
        rw [← hEqSim]
        exact hQGameSem
      simpa using hSimAdv0 X_R 0 qOut hQGameR z hz
    · intro z hz
      rw [hCntFactor, ← hEqK] at hz
      exact simBound_of_isQueryBoundP (simPrimAdvResImplLocal P.impl hPrimShort)
        (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [advCls]) hQPrim) z hz
  have hCap := @simulateQ_capQ_eq_of_simBound _ _ _ S_W 2
    (advCls ℓ Pt ιW) (advDflt ℓ Pt G_out) simResAdv
    (fun | .inl _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩ | .inr gq => let ⟨a, ha⟩ := hNEOut gq; ⟨⟨a, ha⟩⟩)
    Bool X_R ![qOut, c_map] hSimBnd
  unfold eqOnAnsAt at hEqSim ⊢
  rw [hSimAdvEq, hComp (capQ _ _ _ _), hCap, ← hComp X_R, hEqSim]

/-- Strip `closeAdvSub`'s `capInrChal fuel` under `eqOnAnsAt ansW` from semantic
`IsQueryBoundP` on `simulateQ (restrictAnsAt ansW) (simulateQ (simPrimAdv s0Impl W_leaf) oa)`! -/
theorem eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (s0Impl : QueryImpl S₀ ProbComp) {ansW : W_leaf.Domain → ℕ}
    {fuel : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W_leaf) ansW)
        (simulateQ (simPrimAdv s0Impl W_leaf) oa))
      (fun q => q.isRight = true) fuel) :
    eqOnAnsAt (spec := W_leaf) ansW
      (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal fuel oa))
      (simulateQ (simPrimAdv s0Impl W_leaf) oa) := by
  let S_W := unifSpec + specAnsAt W_leaf ansW
  let capRes : ℕ → OracleComp S_W Bool → OracleComp S_W Bool := fun st Y =>
    OracleComp.construct
      (C := fun _ => ℕ → OracleComp S_W Bool)
      (fun b _ => pure b)
      (fun q _ rec k =>
        match q with
        | .inl u => (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= fun r => rec r k
        | .inr wq =>
            match k with
            | 0 => pure false
            | k' + 1 =>
                (OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= fun a => rec a k')
      Y st
  have hSubLift : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp S_W Bool) (st : ℕ),
      capRes st (simulateQ (restrictAnsAt (spec := W_leaf) ansW)
          (liftM u : OracleComp (unifSpec + W_leaf) β) >>= k) =
        simulateQ (restrictAnsAt (spec := W_leaf) ansW)
          (liftM u : OracleComp (unifSpec + W_leaf) β) >>= fun x => capRes st (k x) := by
    intro β u
    rw [← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure x => intro k st; simp [capRes]
    | query_bind n mu ihu =>
        intro k st
        simp only [liftComp_bind, liftComp_query, simulateQ_bind, bind_assoc]
        change capRes st ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _) =
          ((OracleSpec.query (spec := S_W) (.inl n) : OracleComp S_W _) >>= _)
        dsimp only [capRes]
        simp only [OracleComp.construct_query_bind]
        exact bind_congr fun r => ihu r k st
  have hComm : ∀ (st : ℕ) (X : OracleComp (unifSpec + (S₀ + W_leaf)) Bool),
      simulateQ (restrictAnsAt (spec := W_leaf) ansW)
        (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal st X)) =
      capRes st
        (simulateQ (restrictAnsAt (spec := W_leaf) ansW)
          (simulateQ (simPrimAdv s0Impl W_leaf) X)) := by
    intro st X
    induction X using OracleComp.inductionOn generalizing st with
    | pure _ => rfl
    | query_bind q mx ih =>
        rcases q with u | (pq | wq)
        · dsimp only [capInrChal]
          simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
            simPrimAdv, restrictAnsAt]
          change _ = capRes st ((OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= _)
          dsimp only [capRes]
          simp only [OracleComp.construct_query_bind]
          exact bind_congr fun r => ih r st
        · dsimp only [capInrChal]
          simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
            simPrimAdv]
          rw [hSubLift (s0Impl pq) _ st]
          exact bind_congr fun a => ih a st
        · cases st with
          | zero =>
              dsimp only [capInrChal]
              simp only [OracleComp.construct_query_bind, simulateQ_pure, simulateQ_bind,
                simulateQ_spec_query, simPrimAdv, restrictAnsAt, bind_map_left]
              change pure false = capRes 0
                ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _)
              dsimp only [capRes]
              simp only [OracleComp.construct_query_bind]
          | succ st' =>
              dsimp only [capInrChal]
              simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
                simPrimAdv, restrictAnsAt, bind_map_left]
              change _ = capRes (st' + 1)
                ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _)
              dsimp only [capRes]
              simp only [OracleComp.construct_query_bind]
              exact bind_congr fun a => ih a.1 st'
  have hId : ∀ (st : ℕ) (Y : OracleComp S_W Bool),
      IsQueryBoundP Y (fun q => q.isRight = true) st → capRes st Y = Y := by
    intro st Y
    induction Y using OracleComp.inductionOn generalizing st with
    | pure _ => intro _; rfl
    | query_bind q mx ih =>
        intro hY
        obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hY
        rcases q with u | wq
        · dsimp only [capRes]
          simp only [OracleComp.construct_query_bind]
          exact bind_congr fun r => ih r st (by simpa using rN r)
        · have h1 : 1 ≤ st := hP.resolve_left (by simp)
          obtain ⟨st', rfl⟩ : ∃ st', st = st' + 1 := ⟨st - 1, by omega⟩
          dsimp only [capRes]
          simp only [OracleComp.construct_query_bind]
          exact bind_congr fun a => ih a st' (by simpa using rN a)
  unfold eqOnAnsAt
  rw [hComm fuel oa, hId fuel _ hQB]

/-- Strip `capQ` on `P.simCoin` using `IsQueryBoundP` on `simulateQ (restrictAnsAt ...) X_R'`. -/
theorem simPrimCoin_eq_capQ {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (P : SessPrimArgs ℓ Pt)
    (hPrimShort : ∀ pq a, a ∈ support (P.impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a)
    {c_map : ℕ}
    {X_R' X_R : OracleComp (unifSpec + sessPrimSpec ℓ Pt) Bool}
    (hEqK : eqOnAnsAt (spec := sessPrimSpec ℓ Pt) bPrim X_R' X_R)
    (hQPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim) X_R')
      (fun q => q.isRight = true) c_map) :
    simulateQ (simPrimCoin P.impl) X_R' =
      simulateQ P.simCoin (capQ (coinCls ℓ Pt) ![c_map] (coinDflt ℓ Pt) X_R) := by
  let simCoinOC : QueryImpl (unifSpec + sessPrimSpec ℓ Pt) (OracleComp unifSpec) :=
    simPrimCoin P.impl
  have hSimCoinEq : P.simCoin = simCoinOC := by
    funext q; rcases q with u | p <;> rfl
  have hCntFactor : ∀ (ps : ℕ ⊕ SessionPrim.SessPrimQuery ℓ Pt → Bool)
      (Z : OracleComp (unifSpec + sessPrimSpec ℓ Pt) Bool),
      (simulateQ (cntSim ps simCoinOC) Z).run 0 =
        (simulateQ (cntSim ps (simPrimCoinResImplLocal P.impl hPrimShort))
          (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim) Z)).run 0 := by
    intro ps Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        have ihS : ∀ u s,
            (simulateQ (cntSim ps simCoinOC) (mx u)).run s =
              (simulateQ (cntSim ps (simPrimCoinResImplLocal P.impl hPrimShort))
                (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim)
                  (mx u))).run s :=
          fun u s => by
            rw [run_simulateQ_cntSim_eq ps simCoinOC (mx u) s,
                run_simulateQ_cntSim_eq ps (simPrimCoinResImplLocal P.impl hPrimShort) _ s, ih u]
        rcases q with u | pq
        · rw [run_simulateQ_cntSim_query_bind]
          have hR : simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim)
              (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl u)) >>= mx) =
            liftM ((unifSpec + specAnsAt (sessPrimSpec ℓ Pt) bPrim).query (.inl u)) >>=
              fun r => simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim)
                (mx r) := by
            simp [restrictAnsAt]
          rw [hR, run_simulateQ_cntSim_query_bind]
          have hL : simCoinOC (.inl u) =
              simPrimCoinResImplLocal P.impl hPrimShort (.inl u) := by
            simp [simCoinOC, simPrimCoin, simPrimCoinResImplLocal]
          rw [hL]
          exact bind_congr fun r => ihS r _
        · rw [run_simulateQ_cntSim_query_bind]
          have hR : simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim)
              (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inr pq)) >>= mx) =
            liftM ((unifSpec + specAnsAt (sessPrimSpec ℓ Pt) bPrim).query (.inr pq)) >>=
              fun a => simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim)
                (mx a.1) := by
            simp [restrictAnsAt]
          rw [hR, run_simulateQ_cntSim_query_bind]
          conv_lhs =>
            dsimp only [simCoinOC, simPrimCoin]
            rw [← WeaklyLawfulMonadAttach.map_attach (x := P.impl pq), bind_map_left]
          conv_rhs =>
            dsimp only [simPrimCoinResImplLocal]
            rw [bind_map_left]
          exact bind_congr fun x => ihS x.1 _
  have hSimBnd : ∀ j : Fin 1,
      SimBound X_R simCoinOC (coinCls ℓ Pt j) (![c_map] j) := by
    intro j z hz
    rw [hCntFactor, ← hEqK] at hz
    refine Fin.cases ?_ (fun i => Fin.elim0 i) j z hz
    exact simBound_of_isQueryBoundP (simPrimCoinResImplLocal P.impl hPrimShort)
      (isQueryBoundP_of_iff (by rintro (_ | _) <;> simp [coinCls]) hQPrim)
  have hCap := @simulateQ_capQ_eq_of_simBound _ _ _ unifSpec 1
    (coinCls ℓ Pt) (coinDflt ℓ Pt) simCoinOC (fun _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩) Bool X_R ![c_map] hSimBnd
  rw [hSimCoinEq, hCap]
  exact eq_simPrimCoin_of_eqOnAnsAt P.impl hPrimShort hEqK

/-- Helper discharging `SessAdv2Spec.hQOutSem` in 1 line for any 2-stage reduction whose phase-level
game query counts satisfy `Q_init.qGame + qF * Q_pre.qGame + Q_res.qGame + qF * Q_post.qGame + Q_cd.qGame + Q_fin.qGame ≤ qOut`. -/
theorem sessAdv2Spec_hQOutSem_of_qGame_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {ansG_out : G_out.Domain → ℕ}
    {In : Type} [BitCodec In]
    {w qF qOut tInit tPre tRes tPost tCD tFin : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {R : TwoStageRAMTransducer}
    {qPredIn : G_in.Domain → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : In → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : In → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq)
    (htC : tCD ≤ R.tCD)
    (htF : tFin ≤ R.tFin)
    (hQG : Q_init.qGame + qF * Q_pre.qGame + Q_res.qGame +
      qF * Q_post.qGame + Q_cd.qGame + Q_fin.qGame ≤ qOut)
    (hPhases : ∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.initP tInit Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => InvPre x qF snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
        R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
      (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePreP tPre Q_pre.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              match outBits with
              | true :: _ =>
                  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.resumeP tRes Q_res.qTotal
                    (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                    (fun respBits snap₁ =>
                      respBits.length ≤ ansG_in gq ∧
                      BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                        BitCodec.encode gq ++ respBits ∧
                      InvPost x qF snap₁)
                    snap' [] ∧
                  StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out R.resumeP tRes Q_res snap' []
              | false :: respBits =>
                  respBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq respBits⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPre x fuel₁' snap'
              | [] =>
                  ([] : List Bool).length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
                    BitCodec.encode gq ∧
                  InvPre x fuel₁' snap')
            snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
            R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
      (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost x (fuel₂' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePostP tPost Q_post.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                BitCodec.encode gq ++ outBits ∧
              InvPost x fuel₂' snap')
            snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out
            R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
      (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre x fuel₁ snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.chDoneP tCD Q_cd.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap' => InvFin x snap') snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out R.chDoneP tCD Q_cd snap [b]) ∧
      (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ (snap : RAMSnapshot R.r), InvFin x snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.finishP tFin Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out R.finishP tFin Q_fin snap [b])) :
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP (A ()) (fun q => q.isRight = true) qF →
      AllGameQueriesWhere n_in qPredIn (A ()) →
      ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
        let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
            (simulateQ (simPrimAdv primImpl G_out)
              (R.eval1Kernel w RAMMacros.none ws A x qF >>=
                fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
          (fun q => q.isRight = true) qOut := by
  intro hPrimShort A _ hFitA x dIn hx4 ws
  obtain ⟨⟨hHI, hQI⟩, hPr, hPo, hCD, hPF, hFn⟩ := hPhases x hx4
  have hPreStep : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePreP tPre Q_pre.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.resumeP tRes Q_res.qTotal
                  (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                  (fun respBits snap₁ =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPost x qF snap₁)
                  snap' (ws.cIn₂.encode ())
            | false :: respBits =>
                respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPre x fuel₁' snap'
            | [] =>
                0 ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ∧
                InvPre x fuel₁' snap')
          snap (ws.game.encQ gq) := fun fuel₁' snap hIP gq hqP hgq => by
    refine ramPhaseHaltsStepAt_mono (hPr fuel₁' snap hIP gq hqP hgq).1 le_rfl le_rfl le_rfl
      (fun _ h => h) ?_
    intro outB _ hO
    rcases outB with _ | ⟨hd, tl⟩
    · exact hO
    · cases hd
      · exact hO
      · exact hO.1
  obtain ⟨hEqK, hQBK⟩ := eval2Kernel_restrictAnsAt_congr R ws x htI htPr htR htPo htC htF
    hHI hPreStep
    (fun fuel₂' snap hIP gq hqP hgq => (hPo fuel₂' snap hIP gq hqP hgq).1)
    (fun fuel₁ snap hIP b => (hCD fuel₁ snap hIP b).1)
    (hPF)
    (fun snap hIF b => (hFn snap hIF b).1)
    A A
    (allHonestQueriesWhere_of_allGameQueriesWhere _ hFitA)
    rfl
  have hQGame0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q matches .inr (.inr _))
      Q_init.qGame Q_pre.qGame Q_res.qGame Q_post.qGame Q_cd.qGame Q_fin.qGame
      (by simp)
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) (isQueryBoundP_of_splitQWithin hQI).2)
      (fun fuel₁' snap hIP gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hPr fuel₁' snap hIP gq hqP hgq).2).2)
      (fun fuel₁' snap hIP gq hqP hgq p hp ⟨tl, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts
          (hPr fuel₁' snap hIP gq hqP hgq).1 p hp
        rw [hTl] at hPostP
        exact isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin hPostP.2).2)
      (fun fuel₂' snap hIP gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hPo fuel₂' snap hIP gq hqP hgq).2).2)
      (fun fuel₁ snap hIP b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hCD fuel₁ snap hIP b).2).2)
      (fun snap hIF b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (hFn snap hIF b).2).2))
    hQG
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short primImpl hPrimShort hEqK
  unfold eqOnAnsAt at hEqSim
  rw [← hEqSim]
  exact isQueryBoundP_simPrimAdv_of_restrictAnsAt primImpl hPrimShort
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hQGame0)

/-- Recover `eqOnAnsAt ansG` directly from `eqOnHonest G ansG (fun _ _ => True)`. -/
theorem eqOnAnsAt_of_eqOnHonest_true {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {α : Type}
    {X Y : OracleComp (unifSpec + G) α}
    (h : eqOnHonest G ansG (fun _ _ => True) X Y) :
    eqOnAnsAt (spec := G) ansG X Y := by
  let H := fun gq a => True ∧ ShortAnsAt G ansG gq a
  let S_W := unifSpec + specAnsAt G ansG
  let widen : QueryImpl (unifSpec + specHonest G H) (OracleComp S_W)
    | .inl u => (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _)
    | .inr gq =>
        (fun s : { a : G.Range gq // ShortAnsAt G ansG gq a } =>
          (⟨s.1, ⟨trivial, s.2⟩⟩ : { a : G.Range gq // H gq a })) <$>
          (OracleSpec.query (spec := S_W) (.inr gq) : OracleComp S_W _)
  have hFact : ∀ (Z : OracleComp (unifSpec + G) α),
      simulateQ widen (simulateQ (restrictHonest H) Z) =
        simulateQ (restrictAnsAt (spec := G) ansG) Z := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, restrictAnsAt, widen]
          exact bind_congr fun r => ih r
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, restrictAnsAt,
            bind_map_left, widen]
          exact bind_congr fun s => ih s.1
  unfold eqOnAnsAt
  unfold eqOnHonest at h
  rw [← hFact X, ← hFact Y, h]

/-- **1-Stage `step1AdvSub` Semantic `capQ`-Stripping Hop Bridge (`step1_sim_eqOnAnsAt_runAdv`):**
relates `simulateQ (simPrimAdv ambImpl G_out) ((step1AdvSub S).comp x_out)` directly to
`runAdv P G_out (gameOf G_in) dIn dA w qF qOut c_map R A_map (toIn x_out)` under `eqOnAnsAt ansG_out`,
from `eqOnHonest G_in ansG_in ansPredIn` + `restrictAnsAt`-semantic `IsQueryBoundP` on the child
adversary, AND propagates `restrictAnsAt`-semantic `IsQueryBoundP ... qOut` to the next hop! -/
theorem step1_sim_eqOnAnsAt_runAdv {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιG ιW ιOut : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE P.impl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn]
    {dIn : In} {dA : aIn}
    {r_A w slotWords qF qOut c_map tInit tStep tFin : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC)
    {R : OracleRAMTransducer}
    {hr' : (tighten1 R tInit tStep tFin).r ≤ 256}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {Q_init Q_step Q_fin : PhaseQSpec}
    {Inv : ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub
      (tighten1 R tInit tStep tFin) hr' (advWire ℓ Pt G_out (gameOf G_in) dIn dA)
      outInLen toIn inMode paMode qF Q_init Q_step Q_fin Inv)
    (hStepPred : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handleP tStep Q_step.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
            Inv fuel snap')
          snap (BitCodec.encode gq))
    (htI : tInit ≤ R.tInit)
    (htS : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStep ≤ stepFuel w R.tStep R.tStepK (gameOf G_in) gq)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (hQOutSem :
      (∀ pq a, a ∈ support (P.impl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
      ∀ (A : aIn → OracleComp (unifSpec + G_in) Bool),
        (∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qF) →
        (∀ a, AllGameQueriesWhere n_in qPredIn (A a)) →
        ∀ (x dIn' : In), (BitCodec.encode x).length ≤ 4096 →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
              (simulateQ (simPrimAdv P.impl G_out)
                (R.evalKernel w RAMMacros.none (advWire ℓ Pt G_out (gameOf G_in) dIn' dA) A x qF)))
            (fun q => q.isRight = true) qOut)
    {A_map : aIn → OracleComp (unifSpec + G_in) Bool}
    (hSubQB : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
          (simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)))
        (fun q => q.isRight = true) qF)
    (hEqSub : ∀ a : aIn,
      eqOnHonest G_in ansG_in ansPredIn
        (simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)) (A_map a))
    (x_out : outIn)
    (hIn4096 : (BitCodec.encode (toIn x_out)).length ≤ 4096) :
    let comp_out := (step1AdvSub j G_geom sub hSubCallers (tighten1 R tInit tStep tFin) hr'
      (advWire ℓ Pt G_out (gameOf G_in) dIn dA) outInLen toIn inMode paMode qF
      Q_init Q_step Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv P G_out (gameOf G_in) dIn dA w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv ambImpl G_out) comp_out))
      (fun q => q.isRight = true) qOut := by
  intro comp_out
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)
  let A_cl := fun a => clampGameAdv qF n_in qPredIn (oa_sim a)
  have hFitSub : ∀ a : aIn,
      let H_in := fun gq ans => ansPredIn gq ans ∧ ShortAnsAt G_in ansG_in gq ans
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (oa_sim a)) :=
    fun a => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort ansPredIn
      (sub.hShort a)
  have hEqCl : ∀ a : aIn, eqOnHonest G_in ansG_in ansPredIn (oa_sim a) (A_cl a) :=
    fun a => eqOnHonest_clampGameAdv
      (isQueryBoundP_restrictHonest_of_restrictAnsAt ansPredIn (hSubQB a))
      (hFitSub a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  have hInit0 := ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2)
  have hFin0 := fun fuel snap hInv b => (S.hFin fuel snap hInv b).1
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htS htF
    hInit0 hStepPred hFin0 oa_sim A_map hFitSub hEqSub
  obtain ⟨hEqK_cl, _⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htS htF
    hInit0 hStepPred hFin0 oa_sim A_cl hFitSub hEqCl
  have hQGameCl := hQOutSem hSem.primShort A_cl
    (fun a => clampGameAdv_isQueryBoundP qF n_in qPredIn (oa_sim a))
    (fun a => clampGameAdv_allGameQueriesWhere qF n_in qPredIn (oa_sim a))
    (toIn x_out) dIn hIn4096
  have hEqSimCl := eqOnAnsAt_simPrimAdv_of_short P.impl hSem.primShort hEqK_cl
  unfold eqOnAnsAt at hEqSimCl
  have hQGameSem : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv P.impl G_out)
          ((tighten1 R tInit tStep tFin).evalKernel w RAMMacros.none ws oa_sim (toIn x_out) qF)))
      (fun q => q.isRight = true) qOut := by
    rw [hEqSimCl]
    exact hQGameCl
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q matches .inr (.inl _)) Q_init.qPrim Q_step.qPrim Q_fin.qPrim
      (by simp)
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) (isQueryBoundP_of_splitQWithin hQI).1)
      (fun fuel snap hInv gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin
            (by simpa [StagePhaseQBound, tighten1, stepFuel] using
              (S.hStep fuel snap hInv gq hqP hgq).2.2)).1)
      (fun fuel snap hInv b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (S.hFin fuel snap hInv b).2.2).1))
    hQP
  have hStep1Eq :
      simulateQ (simPrimAdv ambImpl G_out) comp_out =
      simulateQ (simPrimAdv P.impl G_out)
        ((tighten1 R tInit tStep tFin).evalKernel w RAMMacros.none ws oa_sim (toIn x_out) qF) := by
    dsimp only [comp_out, step1AdvSub]
    exact hSem.sim_ambEval1 _ w RAMMacros.none ws sub.comp (toIn x_out) qF
  refine ⟨?_, by rw [hStep1Eq]; exact hQGameSem⟩
  rw [hStep1Eq]
  unfold runAdv OracleRAMTransducer.eval
  dsimp only [advWire]
  rw [simulateQ_unifBridge_eq]
  exact simPrimAdv_eqOnAnsAt_capQ P hSem.primShort hNEOut hEqK hQGameSem
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hQPrim0)

/-- **2-Stage `step2AdvSub` Semantic `capQ`-Stripping Hop Bridge (`step2_sim_eqOnAnsAt_runAdv2`):**
relates `simulateQ (simPrimAdv ambImpl G_out) ((step2AdvSub S).comp x_out)` directly to
`runAdv2 P G_out (gameOf G_in) dIn () w qF qOut c_map R A_map (toIn x_out)` under `eqOnAnsAt ansG_out`,
from `eqOnAnsAt ansG_in` + `restrictAnsAt`-semantic `IsQueryBoundP` on the child adversary, AND
propagates `restrictAnsAt`-semantic `IsQueryBoundP ... qOut` to the next hop! -/
theorem step2_sim_eqOnAnsAt_runAdv2 {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιG ιW ιOut : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE P.impl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {outIn In : Type} [BitCodec outIn] [BitCodec In]
    {dIn : In}
    {r_A w slotWords qF qOut c_map tInit tPre tRes tPost tCD tFin : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 6 < immCapC)
    {R : TwoStageRAMTransducer}
    {hr' : (tighten2 R tInit tPre tRes tPost tCD tFin).r ≤ 256}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    {InvFin : RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub
      (tighten2 R tInit tPre tRes tPost tCD tFin) hr' (advWire2 ℓ Pt G_out (gameOf G_in) dIn ())
      outInLen toIn inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq)
    (htC : tCD ≤ R.tCD)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (hQOutSem :
      (∀ pq a, a ∈ support (P.impl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
      ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
        IsQueryBoundP (A ()) (fun q => q.isRight = true) qF →
        AllGameQueriesWhere n_in qPredIn (A ()) →
        ∀ (x dIn' : In), (BitCodec.encode x).length ≤ 4096 →
          let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn' ()
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
              (simulateQ (simPrimAdv P.impl G_out)
                (R.eval1Kernel w RAMMacros.none ws A x qF >>=
                  fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
            (fun q => q.isRight = true) qOut)
    {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hSubQB :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
          (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())))
        (fun q => q.isRight = true) qF)
    (hEqSub : eqOnAnsAt (spec := G_in) ansG_in
      (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())) (A_map ()))
    (x_out : outIn)
    (hIn4096 : (BitCodec.encode (toIn x_out)).length ≤ 4096) :
    let comp_out := (step2AdvSub j G_geom sub hSubCallers
      (tighten2 R tInit tPre tRes tPost tCD tFin) hr'
      (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) outInLen toIn inMode .unitAIn qF qF
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv2 P G_out (gameOf G_in) dIn () w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv ambImpl G_out) comp_out))
      (fun q => q.isRight = true) qOut := by
  intro comp_out
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)
  let A_cl : Unit → OracleComp (unifSpec + G_in) Bool :=
    fun () => clampGameAdv qF n_in qPredIn (oa_sim ())
  have hFitSub :=
    allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort (fun _ _ => True)
      (sub.hShort ())
  have hEqCl : eqOnAnsAt (spec := G_in) ansG_in (oa_sim ()) (A_cl ()) :=
    eqOnAnsAt_of_eqOnHonest_true
      (eqOnHonest_clampGameAdv
        (isQueryBoundP_restrictHonest_of_restrictAnsAt (fun _ _ => True) hSubQB)
        hFitSub)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  have hInit0 := ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2)
  have hPreStep : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre (fuel₁' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handlePreP tPre Q_pre.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.resumeP tRes Q_res.qTotal
                  (bankSz w) (ansBudgetSum bPrim ansG_out)
                  (fun s => ∀ a ∈ s, a < bankSz w)
                  (fun respBits snap₁ =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPost qF snap₁)
                  snap' (ws.cIn₂.encode ())
            | false :: respBits =>
                respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPre fuel₁' snap'
            | [] =>
                0 ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ∧
                InvPre fuel₁' snap')
          snap (ws.game.encQ gq) := fun fuel₁' snap hIP gq hqP hgq => by
    refine ramPhaseHaltsStepAt_mono (S.hPre fuel₁' snap hIP gq hqP hgq).1 le_rfl le_rfl le_rfl
      (fun _ h => h) ?_
    intro outB _ hO
    rcases outB with _ | ⟨hd, tl⟩
    · exact hO
    · cases hd
      · exact hO
      · exact hO.1
  obtain ⟨hEqK, hQBK⟩ := eval2Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htPr htR htPo htC htF
    hInit0 hPreStep
    (fun fuel₂' snap hIP gq hqP hgq => (S.hPost fuel₂' snap hIP gq hqP hgq).1)
    (fun fuel₁ snap hIP b => (S.hCD fuel₁ snap hIP b).1)
    S.hPostFin
    (fun snap hIF b => (S.hFin snap hIF b).1)
    oa_sim A_map hFitSub hEqSub
  obtain ⟨hEqK_cl, _⟩ := eval2Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htPr htR htPo htC htF
    hInit0 hPreStep
    (fun fuel₂' snap hIP gq hqP hgq => (S.hPost fuel₂' snap hIP gq hqP hgq).1)
    (fun fuel₁ snap hIP b => (S.hCD fuel₁ snap hIP b).1)
    S.hPostFin
    (fun snap hIF b => (S.hFin snap hIF b).1)
    oa_sim A_cl hFitSub hEqCl
  have hQGameCl := hQOutSem hSem.primShort A_cl
    (clampGameAdv_isQueryBoundP qF n_in qPredIn (oa_sim ()))
    (clampGameAdv_allGameQueriesWhere qF n_in qPredIn (oa_sim ()))
    (toIn x_out) dIn hIn4096
  have hEqSimCl := eqOnAnsAt_simPrimAdv_of_short P.impl hSem.primShort hEqK_cl
  unfold eqOnAnsAt at hEqSimCl
  have hQGameSem : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv P.impl G_out)
          (R'.eval1Kernel w RAMMacros.none ws oa_sim (toIn x_out) qF >>=
            fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qF)))
      (fun q => q.isRight = true) qOut := by
    rw [hEqSimCl]
    exact hQGameCl
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q matches .inr (.inl _))
      Q_init.qPrim Q_pre.qPrim Q_res.qPrim Q_post.qPrim Q_cd.qPrim Q_fin.qPrim
      (by simp)
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) (isQueryBoundP_of_splitQWithin hQI).1)
      (fun fuel₁' snap hIP gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin
            (by simpa [StagePhaseQBound, tighten2, stepFuel] using
              (S.hPre fuel₁' snap hIP gq hqP hgq).2.2)).1)
      (fun fuel₁' snap hIP gq hqP hgq p hp ⟨tl, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts
          (ramPhaseHaltsStepAt_mono (S.hPre fuel₁' snap hIP gq hqP hgq).1
            (by simp [tighten2, stepFuel]) le_rfl le_rfl (fun _ h => h) (fun _ _ h => h))
          p hp
        rw [hTl] at hPostP
        exact isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin hPostP.2.2).1)
      (fun fuel₂' snap hIP gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin
            (by simpa [StagePhaseQBound, tighten2, stepFuel] using
              (S.hPost fuel₂' snap hIP gq hqP hgq).2.2)).1)
      (fun fuel₁ snap hIP b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (S.hCD fuel₁ snap hIP b).2.2).1)
      (fun snap hIF b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (S.hFin snap hIF b).2.2).1))
    hQP
  have hStep2Eq :
      simulateQ (simPrimAdv ambImpl G_out) comp_out =
      simulateQ (simPrimAdv P.impl G_out)
        (R'.eval1Kernel w RAMMacros.none ws oa_sim (toIn x_out) qF >>=
          fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qF) := by
    dsimp only [comp_out, step2AdvSub]
    exact hSem.sim_ambEval2 _ w RAMMacros.none ws sub.comp (toIn x_out) qF qF
  refine ⟨?_, by rw [hStep2Eq]; exact hQGameSem⟩
  rw [hStep2Eq]
  unfold runAdv2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  dsimp only [advWire2]
  have hUnif2 : (do
      let r ← simulateQ (unifBridge (sessPrimSpec ℓ Pt + G_out)).toQueryImpl
        (R.eval1Kernel w RAMMacros.none ws A_map (toIn x_out) qF)
      simulateQ (unifBridge (sessPrimSpec ℓ Pt + G_out)).toQueryImpl
        (R.eval2Kernel w RAMMacros.none ws r.2 () qF)) =
      (R.eval1Kernel w RAMMacros.none ws A_map (toIn x_out) qF >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF) := by
    rw [simulateQ_unifBridge_eq]
    exact bind_congr fun r => simulateQ_unifBridge_eq _
  change eqOnAnsAt (spec := G_out) ansG_out _
    (simulateQ (P.simAdv G_out)
      (capQ (advCls ℓ Pt ιW) ![qOut, c_map] (advDflt ℓ Pt G_out) (do
        let r ← simulateQ (unifBridge (sessPrimSpec ℓ Pt + G_out)).toQueryImpl
          (R.eval1Kernel w RAMMacros.none ws A_map (toIn x_out) qF)
        simulateQ (unifBridge (sessPrimSpec ℓ Pt + G_out)).toQueryImpl
          (R.eval2Kernel w RAMMacros.none ws r.2 () qF))))
  rw [hUnif2]
  exact simPrimAdv_eqOnAnsAt_capQ P hSem.primShort hNEOut hEqK hQGameSem
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hQPrim0)

private theorem eqOnAnsAt_simPrimAdv_ambEval2Shared_eq_ambEval2 {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιG ιW ιOut ιT : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE primImpl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In : Type} [BitCodec outIn] [BitCodec In]
    {r_A w slotWords qF : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords initP0 j.val}
    {R' : TwoStageRAMTransducer} {hr' : R'.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt + G_out) (sessPrimSpec ℓ Pt + G_out) T In Unit
      Unit Unit Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R'.r → Prop}
    {InvFin : RAMSnapshot R'.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub
      R' hr' ws outInLen toIn inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (hSubQB :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
          (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())))
        (fun q => q.isRight = true) qF)
    (x_out : outIn) :
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out)
        (ambEval2Shared AE.liftComp R' w RAMMacros.none ws sub.comp (toIn x_out) qF))
      (simulateQ (simPrimAdv ambImpl G_out)
        (ambEval2 AE.liftComp R' w RAMMacros.none ws sub.comp (toIn x_out) qF qF)) := by
  let S_W := unifSpec + specAnsAt G_out ansG_out
  let S_in := unifSpec + specAnsAt G_in ansG_in
  let simResOut : QueryImpl (unifSpec + (Prim_amb + G_out)) (OracleComp S_W) :=
    fun q => simulateQ (restrictAnsAt (spec := G_out) ansG_out) (simPrimAdv ambImpl G_out q)
  let simResIn : QueryImpl (unifSpec + (Prim_amb + G_in)) (OracleComp S_in) :=
    fun q => simulateQ (restrictAnsAt (spec := G_in) ansG_in) (simPrimAdv ambImpl G_in q)
  have hSubLift : ∀ {ιX : Type} {W : OracleSpec.{0, 0} ιX}
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      (ansW : W.Domain → ℕ) {β : Type} (u : ProbComp β),
      simulateQ (restrictAnsAt (spec := W) ansW) (liftM u : OracleComp (unifSpec + W) β) =
        (liftM u : OracleComp (unifSpec + specAnsAt W ansW) β) := by
    intro ιX W _ _ ansW β u
    let S_X := unifSpec + specAnsAt W ansW
    rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
    induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind m mu ihu =>
        simp only [liftComp_bind, liftComp_query, simulateQ_bind]
        change ((OracleSpec.query (spec := S_X) (.inl m) : OracleComp S_X _) >>= _) = _
        exact bind_congr fun r => ihu r
  have hSuppLift : ∀ {ιX : Type} {X_sp : OracleSpec.{0, 0} ιX} {β : Type}
      (v : ProbComp β) (x : β),
      x ∈ support (liftM v : OracleComp (unifSpec + X_sp) β) → x ∈ support v := by
    intro ιX X_sp β v
    rw [← liftComp_eq_liftM]
    induction v using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n mv ihv =>
        intro x hx
        simp only [liftComp_bind, liftComp_query, mem_support_bind_iff] at hx
        obtain ⟨r, _, hx'⟩ := hx
        exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ihv r x hx'⟩
  have hCompOut : ∀ {α : Type} (Z : OracleComp (unifSpec + (Prim_amb + G_out)) α),
      simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv ambImpl G_out) Z) =
      simulateQ simResOut Z := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        simp only [simulateQ_bind, simulateQ_spec_query, simResOut]
        exact bind_congr fun r => ih r
  have hCompIn : ∀ {α : Type} (Z : OracleComp (unifSpec + (Prim_amb + G_in)) α),
      simulateQ (restrictAnsAt (spec := G_in) ansG_in)
        (simulateQ (simPrimAdv ambImpl G_in) Z) =
      simulateQ simResIn Z := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        simp only [simulateQ_bind, simulateQ_spec_query, simResIn]
        exact bind_congr fun r => ih r
  have hSimResFactor : ∀ {α : Type} (Z : OracleComp (unifSpec + (Prim_amb + G_out)) α),
      simulateQ simResOut Z =
        simulateQ (simPrimAdvResImplLocal ambImpl hSem.ambShort)
          (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) Z) := by
    intro α Z
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | (pa | wq)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, simResOut, simPrimAdv]
          exact bind_congr fun r => ih r
        · have hR : simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
              (liftM ((unifSpec + (Prim_amb + G_out)).query (.inr (.inl pa))) >>= mx) =
            liftM ((unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)).query
              (.inr (.inl pa))) >>=
              fun a => simulateQ (restrictAnsAt (spec := Prim_amb + G_out)
                (ansBudgetSum bAmb ansG_out)) (mx a.1) := by
            simp [restrictAnsAt]; rfl
          conv_lhs =>
            simp only [simulateQ_bind, simulateQ_spec_query, simResOut, simPrimAdv]
            rw [hSubLift ansG_out (ambImpl pa),
              ← WeaklyLawfulMonadAttach.map_attach (x := ambImpl pa), liftM_map, bind_map_left]
          conv_rhs =>
            rw [hR, simulateQ_bind, simulateQ_spec_query]
            dsimp only [simPrimAdvResImplLocal]
            rw [bind_map_left]
          exact bind_congr fun x => ih x.1
        · have hR : simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
              (liftM ((unifSpec + (Prim_amb + G_out)).query (.inr (.inr wq))) >>= mx) =
            liftM ((unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)).query
              (.inr (.inr wq))) >>=
              fun a => simulateQ (restrictAnsAt (spec := Prim_amb + G_out)
                (ansBudgetSum bAmb ansG_out)) (mx a.1) := by
            simp [restrictAnsAt]; rfl
          have hL : simResOut (.inr (.inr wq)) =
              Subtype.val <$>
                (OracleSpec.query (spec := unifSpec + specAnsAt G_out ansG_out) (.inr wq) :
                  OracleComp (unifSpec + specAnsAt G_out ansG_out) _) := by
            simp [simResOut, simPrimAdv, restrictAnsAt]
          conv_lhs =>
            rw [simulateQ_bind, simulateQ_spec_query, hL, bind_map_left]
          conv_rhs =>
            rw [hR, simulateQ_bind, simulateQ_spec_query]
            dsimp only [simPrimAdvResImplLocal]
            rw [bind_map_left]
          exact bind_congr fun a => ih a.1
  have hSuppSimSub : ∀ {ι₁ ι₂ α : Type} {sp₁ : OracleSpec.{0, 0} ι₁} {sp₂ : OracleSpec.{0, 0} ι₂}
      (f : QueryImpl sp₁ (OracleComp sp₂)) (Y : OracleComp sp₁ α),
      support (simulateQ f Y) ⊆ support Y := by
    intro ι₁ ι₂ α sp₁ sp₂ f Y
    induction Y using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        intro x hx
        rw [simulateQ_bind, mem_support_bind_iff] at hx
        obtain ⟨a, _, hx'⟩ := hx
        exact (mem_support_bind_iff _ _ _).2 ⟨a, by simp, ih a hx'⟩
  have hPhaseSupp : ∀ {α : Type}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) α) (p : α),
      p ∈ support (simulateQ simResOut (AE.liftComp G_out X)) →
        p ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
          (ansBudgetSum bPrim ansG_out)) X) := by
    intro α X p hp
    rw [hSimResFactor] at hp
    exact S.hLiftSupp.1 X (hSuppSimSub _ _ hp)
  have hPostFuelEq : ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool)
      (q_rem f₁ f₂ : ℕ) (snap : RAMSnapshot R'.r),
      q_rem ≤ f₁ →
      f₁ ≤ f₂ →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ simResIn oa) (fun q => q.isRight = true) q_rem →
      InvPost f₂ snap →
      simulateQ simResOut
        (ambHandleLoop AE.liftComp w RAMMacros.none R'.handlePostP
          (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut oa f₁ snap >>=
          ambPostCont AE.liftComp R' w RAMMacros.none ws) =
      simulateQ simResOut
        (ambHandleLoop AE.liftComp w RAMMacros.none R'.handlePostP
          (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut oa f₂ snap >>=
          ambPostCont AE.liftComp R' w RAMMacros.none ws) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro _ _ _ _ _ _ _ _ _
        simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]
    | query_bind q mx ih =>
        intro q_rem f₁ f₂ snap hq1 h12 hSh hQB hIPost
        rcases q with u | (pa | gq)
        · have hInU : simResIn (.inl u) =
              (OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInU] at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
            simulateQ_spec_query]
          refine bind_congr fun r => ?_
          simp only [← simulateQ_bind]
          exact ih r q_rem f₁ f₂ snap hq1 h12 (hSh r) (by simpa using rQB r) hIPost
        · have hInPa : simResIn (.inr (.inl pa)) = (liftM (ambImpl pa) : OracleComp S_in _) :=
            hSubLift ansG_in (ambImpl pa)
          have hOutPa : simResOut (.inr (.inl pa)) = (liftM (ambImpl pa) : OracleComp S_W _) :=
            hSubLift ansG_out (ambImpl pa)
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInPa] at hQB
          have hNextQB := isQueryBoundP_bind_liftM_probComp_inv (ambImpl pa) _ hQB
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
            simulateQ_spec_query, hOutPa]
          refine bind_congr_of_forall_mem_support _ fun a ha => ?_
          simp only [← simulateQ_bind]
          have haS : a ∈ support (ambImpl pa) := hSuppLift (ambImpl pa) a ha
          exact ih a q_rem f₁ f₂ snap hq1 h12 (hSh a (hSem.ambShort pa a haS)) (hNextQB a haS) hIPost
        · have hInGQ : simResIn (.inr (.inr gq)) =
              Subtype.val <$> (OracleSpec.query (spec := S_in) (.inr gq) : OracleComp S_in _) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hInGQ, bind_map_left] at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          obtain ⟨f₁', rfl⟩ : ∃ f₁', f₁ = f₁' + 1 := ⟨f₁ - 1, by omega⟩
          obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
          obtain ⟨hHP, _, _⟩ := S.hPost f₂' snap hIPost gq hqP hgqFit
          simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          refine bind_congr_of_forall_mem_support _ fun p hp => ?_
          simp only [← simulateQ_bind]
          obtain ⟨hLen, hSig, hInv'⟩ :=
            support_restrictAnsAt_evalRAMPhase_of_halts hHP p (hPhaseSupp _ p hp)
          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
          exact ih (ws.game.decR gq p.1) (q_rem - 1) f₁' f₂' p.2 (by omega) (by omega)
            (hShNext _ hShAns) (by simpa using rQB ⟨_, hShAns⟩) hInv'
  have hPreFuelEq : ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool)
      (q_rem fuel₁ : ℕ) (snap : RAMSnapshot R'.r),
      q_rem ≤ fuel₁ →
      fuel₁ ≤ qF →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ simResIn oa) (fun q => q.isRight = true) q_rem →
      InvPre fuel₁ snap →
      simulateQ simResOut
        (ambStage1LoopShared AE.liftComp w RAMMacros.none R'.handlePreP
          (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut
          oa fuel₁ snap >>=
          fun fr => ambStage2Cont AE.liftComp R' w RAMMacros.none ws fr.1 fr.2) =
      simulateQ simResOut
        (ambStage1Loop AE.liftComp w RAMMacros.none R'.handlePreP
          (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut
          oa fuel₁ snap >>=
          ambStage2Cont AE.liftComp R' w RAMMacros.none ws qF) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
        intro _ _ _ _ _ _ _ _
        simp only [ambStage1LoopShared, ambStage1Loop, OracleComp.construct_pure, bind_assoc,
          pure_bind, ambStage2Cont]
    | query_bind q mx ih =>
        intro q_rem fuel₁ snap hqF hFLe hSh hQB hIPre
        rcases q with u | (pa | gq)
        · have hInU : simResIn (.inl u) =
              (OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInU] at hQB
          obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [ambStage1LoopShared, ambStage1Loop, OracleComp.construct_query_bind,
            bind_assoc, simulateQ_bind, simulateQ_spec_query]
          refine bind_congr fun r => ?_
          simp only [← simulateQ_bind]
          exact ih r q_rem fuel₁ snap hqF hFLe (hSh r) (by simpa using rQB r) hIPre
        · have hInPa : simResIn (.inr (.inl pa)) = (liftM (ambImpl pa) : OracleComp S_in _) :=
            hSubLift ansG_in (ambImpl pa)
          have hOutPa : simResOut (.inr (.inl pa)) = (liftM (ambImpl pa) : OracleComp S_W _) :=
            hSubLift ansG_out (ambImpl pa)
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInPa] at hQB
          have hNextQB := isQueryBoundP_bind_liftM_probComp_inv (ambImpl pa) _ hQB
          simp only [ambStage1LoopShared, ambStage1Loop, OracleComp.construct_query_bind,
            bind_assoc, simulateQ_bind, simulateQ_spec_query, hOutPa]
          refine bind_congr_of_forall_mem_support _ fun a ha => ?_
          simp only [← simulateQ_bind]
          have haS : a ∈ support (ambImpl pa) := hSuppLift (ambImpl pa) a ha
          exact ih a q_rem fuel₁ snap hqF hFLe (hSh a (hSem.ambShort pa a haS))
            (hNextQB a haS) hIPre
        · have hInGQ : simResIn (.inr (.inr gq)) =
              Subtype.val <$> (OracleSpec.query (spec := S_in) (.inr gq) : OracleComp S_in _) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hInGQ, bind_map_left] at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          have hq0 : 0 < q_rem := hPos.resolve_left (by simp)
          obtain ⟨fuel₁', rfl⟩ : ∃ fuel₁', fuel₁ = fuel₁' + 1 := ⟨fuel₁ - 1, by omega⟩
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
          obtain ⟨hHPre, _, _⟩ := S.hPre fuel₁' snap hIPre gq hqP hgqFit
          simp only [ambStage1LoopShared, ambStage1Loop, OracleComp.construct_query_bind,
            bind_assoc, simulateQ_bind]
          refine bind_congr_of_forall_mem_support _ fun p hp => ?_
          have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (hPhaseSupp _ p hp)
          rcases p with ⟨outBits, snap'⟩
          rcases outBits with _ | ⟨hd, tl⟩
          · simp only [← simulateQ_bind]
            obtain ⟨hLen, hSig, hInv'⟩ := hPostP
            have hShAns := shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)
            exact ih (ws.game.decR gq []) (q_rem - 1) fuel₁' snap' (by omega) (by omega)
              (hShNext _ hShAns) (by simpa using rQB ⟨_, hShAns⟩) hInv'
          · cases hd
            · simp only [← simulateQ_bind]
              obtain ⟨hLen, hSig, hInv'⟩ := hPostP
              have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
              exact ih (ws.game.decR gq tl) (q_rem - 1) fuel₁' snap' (by omega) (by omega)
                (hShNext _ hShAns) (by simpa using rQB ⟨_, hShAns⟩) hInv'
            · obtain ⟨hHRes, _, _⟩ := hPostP
              simp only [simulateQ_pure, pure_bind, ambStage2Cont, simulateQ_bind]
              refine bind_congr_of_forall_mem_support _ fun pr hpr => ?_
              simp only [← simulateQ_bind]
              obtain ⟨hLen, hSig, hIPost₁⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (hPhaseSupp _ pr hpr)
              have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
              exact hPostFuelEq (mx (ws.game.decR gq pr.1)) (q_rem - 1) fuel₁' qF pr.2
                (by omega) (by omega) (hShNext _ hShAns) (by simpa using rQB ⟨_, hShAns⟩) hIPost₁
  unfold eqOnAnsAt
  rw [hCompOut, hCompOut]
  dsimp only [ambEval2Shared, ambEval2]
  rw [simulateQ_bind, simulateQ_bind]
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hPhaseSupp _ p₀ hp₀)
  exact hPreFuelEq (sub.comp (ws.cAIn.decodeOut p₀.1)) qF qF p₀.2 le_rfl le_rfl
    (sub.hShort (ws.cAIn.decodeOut p₀.1))
    (by
      have hU : ws.cAIn.decodeOut p₀.1 = () := rfl
      rw [hU, ← hCompIn]
      exact hSubQB)
    hInv₀

/-- **Shared-Fuel 2-Stage `step2AdvSubShared` `eqOnAnsAt` Hop Bridge (`step2Shared_sim_eqOnAnsAt_runAdv2`):**
matches `step2_sim_eqOnAnsAt_runAdv2` on `step2AdvSubShared` by reducing `ambEval2Shared` to `ambEval2`
under `eqOnAnsAt ansG_out` via `eqOnAnsAt_simPrimAdv_ambEval2Shared_eq_ambEval2`. -/
theorem step2Shared_sim_eqOnAnsAt_runAdv2 {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιG ιW ιOut : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE P.impl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {outIn In : Type} [BitCodec outIn] [BitCodec In]
    {dIn : In}
    {r_A w slotWords qF qOut c_map tInit tPre tRes tPost tCD tFin : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 6 < immCapC)
    {R : TwoStageRAMTransducer}
    {hr' : (tighten2 R tInit tPre tRes tPost tCD tFin).r ≤ 256}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    {InvFin : RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub
      (tighten2 R tInit tPre tRes tPost tCD tFin) hr' (advWire2 ℓ Pt G_out (gameOf G_in) dIn ())
      outInLen toIn inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq)
    (htC : tCD ≤ R.tCD)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (hQOutSem :
      (∀ pq a, a ∈ support (P.impl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
      ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
        IsQueryBoundP (A ()) (fun q => q.isRight = true) qF →
        AllGameQueriesWhere n_in qPredIn (A ()) →
        ∀ (x dIn' : In), (BitCodec.encode x).length ≤ 4096 →
          let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn' ()
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
              (simulateQ (simPrimAdv P.impl G_out)
                (R.eval1Kernel w RAMMacros.none ws A x qF >>=
                  fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
            (fun q => q.isRight = true) qOut)
    {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hSubQB :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
          (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())))
        (fun q => q.isRight = true) qF)
    (hEqSub : eqOnAnsAt (spec := G_in) ansG_in
      (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())) (A_map ()))
    (x_out : outIn)
    (hIn4096 : (BitCodec.encode (toIn x_out)).length ≤ 4096) :
    let comp_out := (step2AdvSubShared j G_geom sub hSubCallers
      (tighten2 R tInit tPre tRes tPost tCD tFin) hr'
      (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) outInLen toIn inMode .unitAIn qF
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv2 P G_out (gameOf G_in) dIn () w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv ambImpl G_out) comp_out))
      (fun q => q.isRight = true) qOut := by
  intro comp_out
  obtain ⟨hEqUnsh, hQBUnsh⟩ := step2_sim_eqOnAnsAt_runAdv2 hSem hNEOut hSubCallers S
    htI htPr htR htPo htC htF hQP hQOutSem hSubQB hEqSub x_out hIn4096
  have hSharedEq : eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (simulateQ (simPrimAdv ambImpl G_out)
        ((step2AdvSub j G_geom sub hSubCallers (tighten2 R tInit tPre tRes tPost tCD tFin) hr'
          (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) outInLen toIn inMode .unitAIn qF qF
          Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp x_out)) := by
    dsimp only [comp_out, step2AdvSubShared, step2AdvSub]
    exact eqOnAnsAt_simPrimAdv_ambEval2Shared_eq_ambEval2 hSem S hSubQB x_out
  refine ⟨hSharedEq.trans hEqUnsh, ?_⟩
  unfold eqOnAnsAt at hSharedEq
  rwa [hSharedEq]

/-- **1-Stage `ambCoinEval1` Exact `=` Hop Bridge (`coin1_sim_eq_runCoin`):**
proves `simulateQ (simPrimCoin ambImpl) (ambCoinEval1 ...) = runCoin P ...` from `eqOnHonest`
on the child adversary (`0` unrestricted query bounds!). -/
theorem coin1_sim_eq_runCoin {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ ιG : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
    (hSem : SessCoinTopSem CE P.impl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {Ctx In : Type} [BitCodec In]
    {dIn : In}
    {r_A w slotWords qF c_map tInit tStep tFin : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : OracleRAMTransducer}
    {hr' : (tighten1 R tInit tStep tFin).r ≤ 256}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      (tighten1 R tInit tStep tFin) hr' (coinWire ℓ Pt (gameOf G_in) dIn ())
      toIn inMode qF Q_init Q_step Q_fin Inv)
    (hStepPred : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handleP tStep Q_step.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G_in).decR gq outBits) ∧
            Inv o fuel snap')
          snap (BitCodec.encode gq))
    (htI : tInit ≤ R.tInit)
    (htS : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStep ≤ stepFuel w R.tStep R.tStepK (gameOf G_in) gq)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (o : Ctx)
    {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hEqSub : eqOnHonest G_in ansG_in ansPredIn
      (simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp ())) (A_map ()))
    (rc : BitVec 256 × BitVec 256) :
    simulateQ (simPrimCoin ambImpl)
      (ambCoinEval1 CE.liftCoin (tighten1 R tInit tStep tFin) w RAMMacros.none
        (coinWire ℓ Pt (gameOf G_in) dIn ()) (sub o).comp (toIn o rc) qF) =
    runCoin P (gameOf G_in) dIn () w qF c_map R A_map (toIn o rc) := by
  let ws := coinWire ℓ Pt (gameOf G_in) dIn ()
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn o rc) htI htS htF
    hHI (hStepPred o)
    (fun fuel snap hInv b => by
      rw [S.hAOutEnc b]
      exact (S.hFin o fuel snap hInv b).1)
    oa_sim A_map
    (fun a => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambSem.ambShort
      ansPredIn ((sub o).hShort a))
    (fun () => hEqSub)
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q.isRight = true) Q_init.qPrim Q_step.qPrim Q_fin.qPrim
      (by simp) (isQueryBoundP_of_coinQWithin hQI)
      (fun fuel snap hInv gq hqP hgq =>
        isQueryBoundP_of_coinQWithin (S.hStep o fuel snap hInv gq hgq hqP).2.2)
      (fun fuel snap hInv b => by
        rw [S.hAOutEnc b]
        exact isQueryBoundP_of_coinQWithin (S.hFin o fuel snap hInv b).2.2))
    hQP
  rw [hSem.sim_ambCoinEval1]
  unfold runCoin OracleRAMTransducer.eval
  dsimp only [coinWire]
  rw [simulateQ_unifBridge_eq]
  exact simPrimCoin_eq_capQ P hSem.ambSem.primShort hEqK hQPrim0

/-- **2-Stage `ambCoinEval2` Exact `=` Hop Bridge (`coin2_sim_eq_runCoin2`).** -/
theorem coin2_sim_eq_runCoin2 {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι₀ ιG : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
    (hSem : SessCoinTopSem CE P.impl ambImpl)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} [BitCodec In]
    {dIn : In}
    {r_A w slotWords qF c_map tInit tPre tRes tPost tCD tFin : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : TwoStageRAMTransducer}
    {hr' : (tighten2 R tInit tPre tRes tPost tCD tFin).r ≤ 256}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    {InvFin : Ctx → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom (tighten2 R tInit tPre tRes tPost tCD tFin) hr' (coinWire2 ℓ Pt (gameOf G_in) dIn ())
      toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf G_in) gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf G_in) gq)
    (htC : tCD ≤ R.tCD)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (o : Ctx)
    {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hEqSub : eqOnAnsAt (spec := G_in) ansG_in
      (simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp ())) (A_map ()))
    (rc : BitVec 256 × BitVec 256) :
    simulateQ (simPrimCoin ambImpl)
      (ambCoinEval2 CE.liftCoin (tighten2 R tInit tPre tRes tPost tCD tFin) w RAMMacros.none
        (coinWire2 ℓ Pt (gameOf G_in) dIn ()) (sub o).comp (toIn o rc) qF qF) =
    runCoin2 P (gameOf G_in) dIn () w qF c_map R A_map (toIn o rc) := by
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn ()
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  have hPreStep : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre o (fuel₁' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handlePreP tPre Q_pre.qPrim
          (bankSz w) bPrim
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.resumeP tRes Q_res.qPrim
                  (bankSz w) bPrim
                  (fun s => ∀ a ∈ s, a < bankSz w)
                  (fun respBits snap₁ =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPost o qF snap₁)
                  snap' (ws.cIn₂.encode ())
            | false :: respBits =>
                respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPre o fuel₁' snap'
            | [] =>
                0 ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ∧
                InvPre o fuel₁' snap')
          snap (ws.game.encQ gq) := fun fuel₁' snap hIP gq hqP hgq => by
    refine ramPhaseHaltsStepAt_mono (S.hPre o fuel₁' snap hIP gq hgq hqP).1 le_rfl le_rfl le_rfl
      (fun _ h => h) ?_
    intro outB _ hO
    rcases outB with _ | ⟨hd, tl⟩
    · exact hO
    · cases hd
      · exact hO
      · rw [S.hIn2Enc]; exact hO.1
  obtain ⟨hEqK, hQBK⟩ := eval2Kernel_restrictAnsAt_congr R ws (toIn o rc) htI htPr htR htPo htC htF
    hHI hPreStep
    (fun fuel₂' snap hIP gq hqP hgq => (S.hPost o fuel₂' snap hIP gq hgq hqP).1)
    (fun fuel₁ snap hIP b => by rw [S.hAOutEnc b]; exact (S.hCD o fuel₁ snap hIP b).1)
    (S.hPostFin o)
    (fun snap hIF b => by
      rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
      exact (S.hFin o snap hIF b).1)
    oa_sim A_map
    (allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambSem.ambShort
      (fun _ _ => True) ((sub o).hShort ()))
    hEqSub
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q.isRight = true)
      Q_init.qPrim Q_pre.qPrim Q_res.qPrim Q_post.qPrim Q_cd.qPrim Q_fin.qPrim
      (by simp) (isQueryBoundP_of_coinQWithin hQI)
      (fun fuel₁' snap hIP gq hqP hgq =>
        isQueryBoundP_of_coinQWithin (S.hPre o fuel₁' snap hIP gq hgq hqP).2.2)
      (fun fuel₁' snap hIP gq hqP hgq p hp ⟨tl, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts
          (S.hPre o fuel₁' snap hIP gq hgq hqP).1 p hp
        rw [hTl] at hPostP
        rw [S.hIn2Enc]
        exact isQueryBoundP_of_coinQWithin hPostP.2.2)
      (fun fuel₂' snap hIP gq hqP hgq =>
        isQueryBoundP_of_coinQWithin (S.hPost o fuel₂' snap hIP gq hgq hqP).2.2)
      (fun fuel₁ snap hIP b => by
        rw [S.hAOutEnc b]
        exact isQueryBoundP_of_coinQWithin (S.hCD o fuel₁ snap hIP b).2.2)
      (fun snap hIF b => by
        rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
        exact isQueryBoundP_of_coinQWithin (S.hFin o snap hIF b).2.2))
    hQP
  rw [hSem.sim_ambCoinEval2]
  unfold runCoin2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  dsimp only [coinWire2]
  have hUnif2 : (do
      let r ← simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
        (R.eval1Kernel w RAMMacros.none ws A_map (toIn o rc) qF)
      simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
        (R.eval2Kernel w RAMMacros.none ws r.2 () qF)) =
      (R.eval1Kernel w RAMMacros.none ws A_map (toIn o rc) qF >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF) := by
    rw [simulateQ_unifBridge_eq]
    exact bind_congr fun r => simulateQ_unifBridge_eq _
  change _ = simulateQ P.simCoin
    (capQ (coinCls ℓ Pt) ![c_map] (coinDflt ℓ Pt) (do
      let r ← simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
        (R.eval1Kernel w RAMMacros.none ws A_map (toIn o rc) qF)
      simulateQ (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
        (R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
  rw [hUnif2]
  exact simPrimCoin_eq_capQ P hSem.ambSem.primShort hEqK hQPrim0

end ConvertersAndCapStrip

/-! ## §4. Unconditional `Step1Spec` & `eqOnHonest` Bridge for `refuseCorrB0Transducer` -/

section RefuseCorrB0Stage

private theorem ramCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {q₁ q₂ : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ}
    (hImp : ∀ rawLen bs, q₁ rawLen bs → q₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w q₁ p maxTime ansB fuel c →
      ramCanonQueriesWhere spec w q₂ p maxTime ansB fuel c
  | 0, _, _ => trivial
  | _ + 1, c, ⟨hHere, hNext⟩ =>
      ⟨by rcases hp : p[c.pc]? with _ | ins
          · trivial
          · rw [hp] at hHere
            cases ins with
            | query ptr len _ _ => exact fun hT => hImp _ _ (hHere hT)
            | _ => trivial,
       fun st hst => by
         cases st with
         | next _ => exact ramCanonQueriesWhere_mono hImp (hNext _ hst)
         | halt _ _ => trivial
         | fault => trivial⟩

/-- Unconditional `Step1Spec` for `refuseCorrB0Transducer M` (`Q_init = Q_fin = ⟨0, 0, 512, 0⟩`,
`Q_step = ⟨0, 1, 512, 0⟩`). -/
theorem refuseCorrB0_step1Spec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιA ιOut : Type} {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLiftSupp : AmbEnvLiftSupp AE)
    (hLawPt : LawfulBitCodec Pt)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    {r_A slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (M : RefuseParams)
    (G_geom : BankGeom M.w slotWords)
    (hB : M.BoundsOK (bankSz M.w))
    (sub : AdvSubWhere AE (fun _ => M.nAns) M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val)
    (hSlotN : wordsFor M.w M.n ≤ slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow M.w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hSubAInLen : sub.aInLen = 0)
    (hQFit : Fits M.w M.q) (hQSm : M.q < immCapC)
    (hTStepBank : M.stepBudget ≤ bankSz M.w)
    (hwTStep : M.w * M.stepBudget < 2 ^ M.w) :
    Step1Spec AE (fun _ => M.nAns) M.n (fun _ => M.nAns) M.n M.nAns (fun _ => True) j G_geom sub
      (refuseCorrB0Transducer M) (by dsimp [refuseCorrB0Transducer, rRefuse]; decide)
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (LoopInv M (bankSz M.w)) := by
  have hw64 : 64 ≤ M.w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ M.w := Nat.pow_le_pow_right (by decide) hw64
  have hFitN : Fits M.w M.n := by
    have := hB.bits_fit; unfold Fits; omega
  have hFitTot : Fits M.w (M.n + M.nAns + 1) := by
    have := hB.bits_fit; unfold Fits; omega
  have hBufOut : wordsFor M.w (M.n + M.nAns) ≤ bankSz M.w := by
    have h1 : wordsFor M.w (M.n + M.nAns) ≤ wordsFor M.w (1 + M.n + M.nAns) :=
      wordsFor_mono M.w (by omega)
    have h2 : wordsFor M.w (1 + M.n + M.nAns) ≤ M.memTop := by
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase
      omega
    exact le_trans h1 (le_trans h2 hB.mem_le)
  have h16Bank : 16 ≤ bankSz M.w := by
    unfold bankSz; have : 2 ^ 60 ≤ 2 ^ (M.w - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hw16 : M.w * 16 < 2 ^ M.w := by
    have := G_geom.hw_hi; omega
  exact
    { hLiftSupp := hLiftSupp
      hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hLawOut := lawful_sessG_domain ℓ
      hAOutEnc := fun _ => rfl
      hAOutDef := rfl
      hOutDec := fun _ => rfl
      hGameEnc := fun _ => rfl
      hSlotIn := hSlotN
      hFitIn := hFitN
      hSlotOut := hSlotN
      hAnsOutLe := fun _ _ _ => le_rfl
      hFitTotOut := hFitTot
      hBufOut := hBufOut
      hInFits := ⟨Nat.two_pow_pos M.w, by
        rw [packBits_nil]; simp; exact le_trans (by decide : 1 ≤ 4) G_geom.bank_ge_four⟩
      hInSmall := ⟨by unfold immCapC; decide, by
        rw [packBits_nil]; simp; exact lt_of_lt_of_le (by decide : 0 < 4) G_geom.bank_ge_four⟩
      hInSpec := fun () _ _ _ => rfl
      hInitP0Pres := hInitP0Pres
      hPassAFits := trivial
      hSubAInLen := hSubAInLen
      hSitesInit := lt_of_le_of_lt (advQuerySitesAux_length_le 0 _)
        (by dsimp [refuseCorrB0Transducer]
            exact lt_of_lt_of_le (by decide : 10 < 2 ^ 64) hPow64)
      hSitesHandle := lt_of_le_of_lt (advQuerySitesAux_length_le 0 _)
        (by dsimp [refuseCorrB0Transducer]; rw [handleProg_length]
            exact lt_of_lt_of_le (by decide : 389 < 2 ^ 64) hPow64)
      hSitesFin := lt_of_le_of_lt (advQuerySitesAux_length_le 0 _)
        (by dsimp [refuseCorrB0Transducer]
            exact lt_of_lt_of_le (by decide : 6 < 2 ^ 64) hPow64)
      hTInitBank := h16Bank
      hwTInit := hw16
      hTStepBank := hTStepBank
      hwTStep := hwTStep
      hTFinBank := h16Bank
      hwTFin := hw16
      hQFuelFit := hQFit
      hQFuelSmall := hQSm
      hInit := fun () => by
        have hHI := initProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim
        obtain ⟨sn₀, hEv₀⟩ := initProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB
        refine ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (by rintro _ _ ⟨rfl, hL⟩; exact ⟨rfl, hL⟩),
          initProg_canonQueries M, ?_⟩
        unfold StagePhaseQBound
        dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        rw [hEv₀, simulateQ_pure]
        trivial
      hStep := fun fuel snap hInv gq _ hgq => by
        have hSF : stepFuel M.w (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tStepK
            (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()).game gq = M.stepBudget := by
          simp [refuseCorrB0Transducer, stepFuel]
        rw [hSF]
        dsimp only [refuseCorrB0Transducer, advWire, gameOf, nativeGameCodec, nativeGameCodecR]
        obtain ⟨hHS, hEvS⟩ := handleProg_haltsStep_and_eval (Prim := sessPrimSpec ℓ Pt)
          (bPrim := bPrim) M hB hNEPrim snap hInv gq hgq
        have hCS := handleProg_canonQueries (Prim := sessPrimSpec ℓ Pt)
          (bPrim := bPrim) M hB snap hInv gq hgq
        have hCS' : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SessG ℓ) M.w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SessG ℓ) M.n (fun _ => True)) (handleProg M) M.stepBudget
            (ansBudgetSum bPrim (fun _ => M.nAns)) snap (BitCodec.encode gq) :=
          fun c₀ hLd => ramCanonQueriesWhere_mono
            (fun rawLen bs ⟨hRL, gq', hBs⟩ => by
              rw [hBs]
              change stageQBufOKWhere (sessPrimSpec ℓ Pt) (SessG ℓ) M.n (fun _ => True) rawLen
                (true :: BitCodec.encode gq')
              exact ⟨by omega, gq', trivial, rfl⟩)
            (hCS c₀ hLd)
        refine ⟨hHS, hCS', ?_⟩
        unfold StagePhaseQBound
        rcases hEvS with ⟨sn', hPure⟩ | ⟨k_end, hQry⟩
        · rw [hPure]; trivial
        · rw [hQry]
          simp only [SplitQWithin, OracleComp.construct_query_bind]
          exact ⟨le_rfl, fun _ => trivial⟩
      hFin := fun fuel snap hInv b => by
        have hHF := finProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim snap hInv b
        obtain ⟨sn₁, hEv₁⟩ := finProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB snap hInv b
        refine ⟨ramPhaseHaltsStepAt_mono hHF le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial),
          finProg_canonQueries M snap _, ?_⟩
        unfold StagePhaseQBound
        dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        change SplitQWithin M.w bPrim (fun _ => M.nAns) 512
          (simulateQ (restrictAnsAt _) (evalRAMPhase M.w RAMMacros.none (finProg M) 16 snap [b])) 0 0 0
        rw [hEv₁, simulateQ_pure]
        trivial }

private theorem simulateQ_simPrimAdv_liftSessToPrim {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    {ℓ : ℕ} (primImpl : QueryImpl Prim ProbComp) {α : Type}
    (X : OracleComp (unifSpec + SessG ℓ) α) :
    simulateQ (simPrimAdv primImpl (SessG ℓ)) (simulateQ (liftSessToPrim Prim ℓ) X) = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq <;>
        (simp only [simulateQ_bind, simulateQ_spec_query, liftSessToPrim, simPrimAdv]
         exact bind_congr fun r => ih r)

/-- **`refuseCorrB0Transducer` `eqOnHonest` Hop Bridge (`refuseCorrB0_sim_eqOnHonest`):**
relates `simulateQ (simPrimAdv ambImpl (SessG ℓ)) ((step1AdvSub S_ref).comp ())` to
`refuseCorrB0 A_map` along `SessHonestAns M.ctCap M.w ∧ ShortAnsAt (SessG ℓ) (fun _ => M.nAns)`
whenever `MakesAtMostQueries A_map M.q`, `AllGameQueriesFit M.n A_map`, and
`eqOnAnsAt (fun _ => M.nAns) (simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())) A_map`! -/
theorem refuseCorrB0_sim_eqOnHonest {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιA ιOut : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE P.impl ambImpl)
    {r_A slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8}
    (M : RefuseParams)
    {G_geom : BankGeom M.w slotWords}
    (hB : M.BoundsOK (bankSz M.w))
    {sub : AdvSubWhere AE (fun _ => M.nAns) M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC)
    {hrRef : (refuseCorrB0Transducer M).r ≤ 256}
    (S_ref : Step1Spec AE (fun _ => M.nAns) M.n (fun _ => M.nAns) M.n M.nAns (fun _ => True) j
      G_geom sub (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id
      (.constBits []) .unitAIn M.q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
      (LoopInv M (bankSz M.w)))
    {A_map : OracleComp (unifSpec + SessG ℓ) Bool}
    (hQB : MakesAtMostQueries A_map M.q)
    (hFit : AllGameQueriesFit M.n A_map)
    (hEqSub : eqOnAnsAt (spec := SessG ℓ) (fun _ => M.nAns)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())) A_map) :
    let comp_ref := (step1AdvSub j G_geom sub hSubCallers (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ S_ref).comp ()
    eqOnHonest (SessG ℓ) (fun _ => M.nAns) (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref)
      (refuseCorrB0 A_map) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := SessG ℓ) (fun _ => M.nAns))
        (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref))
      (fun q => q.isRight = true) M.q := by
  intro comp_ref
  let ws := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  let oa_sim := simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())
  obtain ⟨hHI, _, hQI⟩ := S_ref.hInit ()
  have hSF_ref : ∀ gq : (SessG ℓ).Domain, (fun _ => True) gq → (BitCodec.encode gq).length ≤ M.n →
      (refuseCorrB0Transducer M).tStep ≤
        stepFuel M.w (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tStepK ws.game gq :=
    fun _ _ _ => by simp [refuseCorrB0Transducer, stepFuel]
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr (qPredIn := fun _ => True)
    (ansPredIn := fun _ _ => True)
    (tInit := (refuseCorrB0Transducer M).tInit)
    (tStep := (refuseCorrB0Transducer M).tStep)
    (tFin := (refuseCorrB0Transducer M).tFin)
    (refuseCorrB0Transducer M) ws () le_rfl hSF_ref le_rfl
    (ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2))
    (fun fuel snap hInv gq hqP hgq =>
      ramPhaseHaltsStepAt_mono (S_ref.hStep fuel snap hInv gq hqP hgq).1
        (by simp [refuseCorrB0Transducer, stepFuel]) le_rfl le_rfl
        (fun _ h => h) (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩))
    (fun fuel snap hInv b => (S_ref.hFin fuel snap hInv b).1)
    (fun _ => oa_sim) (fun _ => A_map)
    (fun () => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort
      (fun _ _ => True) (sub.hShort ()))
    (fun () => eqOnHonest_of_eqOnAnsAt (fun _ _ => True) hEqSub)
  have hTgtRef :
      tighten1 (refuseCorrB0Transducer M) (refuseCorrB0Transducer M).tInit
        (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tFin =
      refuseCorrB0Transducer M := rfl
  have hStep1Eq :
      simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref =
      simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q) := by
    dsimp only [comp_ref, step1AdvSub]
    exact hSem.sim_ambEval1 (refuseCorrB0Transducer M) M.w RAMMacros.none ws sub.comp () M.q
  have hQGame0 :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + SessG ℓ)
          (ansBudgetSum bPrim (fun _ => M.nAns)))
          ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
        (fun q => q matches .inr (.inr _)) M.q := by
    have hRaw := hQBK (fun q => q matches .inr (.inr _)) 0 1 0
      (by simp)
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) (isQueryBoundP_of_splitQWithin hQI).2)
      (fun fuel snap hInv gq hqP hgq =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin
            (by simpa [StagePhaseQBound, refuseCorrB0Transducer, stepFuel] using
              (S_ref.hStep fuel snap hInv gq hqP hgq).2.2)).2)
      (fun fuel snap hInv b =>
        isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl)
          (isQueryBoundP_of_splitQWithin (S_ref.hFin fuel snap hInv b).2.2).2)
    rw [hTgtRef] at hRaw
    exact isQueryBoundP_mono_nat (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hRaw)
      (by omega)
  have hQBSem :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := SessG ℓ) (fun _ => M.nAns))
          (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref))
        (fun q => q.isRight = true) M.q := by
    rw [hStep1Eq]
    exact isQueryBoundP_simPrimAdv_of_restrictAnsAt P.impl hSem.primShort
      (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> rfl) hQGame0)
  have hCongr : eqOnHonest (SessG ℓ) (fun _ => M.nAns) (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => A_map) () M.q)) :=
    eqOnHonest_of_eqOnAnsAt _ (eqOnAnsAt_simPrimAdv_of_short P.impl hSem.primShort hEqK)
  have hRefSim : eqOnHonest (SessG ℓ) (fun _ => M.nAns) (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        (simulateQ (liftSessToPrim (sessPrimSpec ℓ Pt) ℓ) (refuseCorrB0 A_map))) := by
    refine hCongr.trans (eqOnHonest_simPrimAdv_of_honest (W_leaf := SessG ℓ)
      (ansW := fun _ => M.nAns) (SessHonestAns M.ctCap M.w) P.impl hSem.primShort ?_)
    have hRaw : eqOnHonest (sessPrimSpec ℓ Pt + SessG ℓ)
        (ansBudgetSum bPrim (fun _ => M.nAns))
        (refuseHonestOnly (sessPrimSpec ℓ Pt) M)
        ((refuseCorrB0Transducer M).evalKernel M.w RAMMacros.none ws (fun _ => A_map) () M.q)
        (simulateQ (liftSessToPrim (sessPrimSpec ℓ Pt) ℓ) (refuseCorrB0 A_map)) :=
      evalKernel_eq_lift_refuseCorrB0 (Prim := sessPrimSpec ℓ Pt)
        (bPrim := bPrim) M hB A_map hQB hFit
    convert hRaw using 1
    funext q a
    rcases q with _ | _ <;> rfl
  rw [simulateQ_simPrimAdv_liftSessToPrim] at hRefSim
  rw [hStep1Eq]
  exact ⟨hRefSim, by rw [← hStep1Eq]; exact hQBSem⟩

end RefuseCorrB0Stage

end Computational.Proofs.WordRAM.Session.BankedSessionSpecs
