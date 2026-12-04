/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import sessMPrimLeafPredsEqOn appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessMixMapsPurePreds appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight, relocTransducer2BitsCoinTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 -- proof-setup: allow-public-import FlatSessBaseEnv appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded -- proof-setup: allow-public-import dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch -- proof-setup: allow-public-import sessPrimAllCapBudget appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile

/-!
# Tight-Relocation Full `35`-Leaf Session Chain Assembly (`FlatSessionPrologueAssembly`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Shared across BOTH flat Bank-`0..3` Model composition (`A → R_pref → Session`) and CLI
(`A → R_adapt → R_pref → Session`) prologues:
* `flatSessChainGlue := 5_690_000`: exact ceiling on the root-to-leaf stage + closer + `refuseCorrB0`
  + `prependIdsSlotTransducer` glue bits across all `35` leaves (deepest 8-hop path `4,006,300`,
  and depth-`7` `prependIdsSlotTransducer` multi-slot wire leaf `5,519,300 < 5,690,000`).
* `FlatSessRelocCaps`: parametric per-reduction tight relocation caps (`relocTransducer{1,2}BitsTight`
  / `relocTransducer{1,2}BitsCoinTight`) for all `34` Session reductions in `SessionRAMReds`, with
  exact max-over-paths aggregate `FlatSessRelocCaps.maxPathReloc` (plus uniform convenience
  constructor `FlatSessRelocCaps.ofUniform`).
* `flatSessMixMapsPurePreds`: closes all `11` fields (`35` leaves) of `SessMixMapsPurePreds` into
  `sessMPrimLeafPredsEqOn` at description-bit bound `D_base + C.maxPathReloc + flatSessChainGlue`
  and existing time/query bounds `(sessionTimeH ℓ qep qInst T_ki n, c_pref + sessionPrimCap ℓ qep qInst)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open PRGScheme (PRGAdversary)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (IdentityKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (prependIdsSlot)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (SessAdv fsRatchetCostBudgetN prefixAdvAvg prefixPrfAvg
  prefixPrgAvg ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN
  spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle MultiSlotWireGA
  SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin ckaAnsBudget fsQA multiSlotWireAnsBudget
  prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessionCostSum sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx PrngG PtPrfG SaltPrfG
  SessG SessionRAMReds SlotG fsQ gameOf runAdv runAdv2 runCoin runCoin2 sessionWireMin)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (FsAdv)
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMInstr
  RAMProgram TwoStageRAMTransducer eqOnAnsAt ramProgramBits restrictAnsAt)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_unit_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt
  sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub (
  deqOnAnsAt_prefixAdvAvg_of_joint)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessMixMapsPurePreds)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_domain
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsPubG_domain
  lawful_prngG_domain lawful_ptPrfG_domain lawful_saltPrfG_domain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred topSlot28)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageInCodeLen)
open Computational.Proofs.WordRAM.Link.BankedChainStep (stageInBits stageInStepBound upGQSlot)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_nil)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (FsPrivMixInPreds
  FsSlotAuthMixInPreds)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (sessionChainGeom_of_widthOK
  sessionLayerBudgets_le shortAnsNonemptyAt_ckaG shortAnsNonemptyAt_of_falseAnsGame
  shortAnsNonemptyAt_prngG shortAnsNonemptyAt_ptPrfG shortAnsNonemptyAt_saltPrfG
  sigmaAppend_ckaG sigmaAppend_prngG sigmaAppend_ptPrfG sigmaAppend_saltPrfG)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessCoin1Spec SessCoin2Spec SessionRedsPhaseSpecs encode_prefixCtx_eq encode_prefixCtx_length
  sessFig8AnsCap sessFig8AnsCap_le_max sessFig8AnsCap_pos sessFig8AnsMax sessFig8DFAnsCap
  sessFig8DFAnsCap_le_max sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred sessFsAnsCap
  sessFsAnsCap_le_max sessFsAnsCap_pos sessFsAnsMax sessFsQPred sessPhaseTimeK
  sessPhaseTimeMulti sessPhaseTimePrg2 sessPhaseTimePub sessPhaseTimeSlot sessPhaseTimeStd
  sessPubAnsCap sessPubAnsCap_le_max sessPubAnsCap_pos sessPubAnsMax sessPubQPred
  sessQueryMaxCka sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng sessQueryMaxPtPrf
  sessQueryMaxPub sessQueryMaxSaltPrf sessQueryMaxSlot sessQueryMaxWire sessSlotAnsCap
  sessSlotAnsCap_le_max sessSlotAnsCap_pos sessSlotAnsMax sessSlotQPred sessionDynIn_len_bv256
  sessionDynIn_len_rc sessionDynIn_len_s_rc sessionDynIn_len_unit sessionStageIn_fits_and_small
  slotToHybridHopIndex_lt_fsHopBound unpackWords_ctx512_of_ctx768)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (hybImpl)
open Computational.Proofs.WordRAM.Session.PrependIdsSlotCompile (allGameQueriesShortOn_of_sub_eq
  lawful_multiSlotWireGA_domain multiSlotWireAnsBudget_le_maxWire prependIdsSlotParams_boundsOK
  prependIdsSlotTransducer prependIdsSlotTransducerOf_bits_lt prependIdsSlotTransducer_len_eq
  prependIdsSlot_sessAdv1Spec runAdv_prependIdsSlot_eqOnAnsAt shortAnsNonemptyAt_multiSlotWireGA
  sigmaAppend_multiSlotWireGA)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget
  shortAnsNonemptyAt_sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain2 (flatHybCoin_sem)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain3 (FlatSessBaseEnv
  FlatSessChainNode FlatSessChainNodeHonest flatChainBase flatChainCloseAdv flatChainCloseCoin1
  flatChainCloseCoin2 flatChainRefuse flatChainStep1 flatChainStep2)

/-! ## §1. Parametric Tight Relocation Caps for All `34` Session Reductions -/

section SessionRelocCaps

/-- Fixed root-to-leaf stage + closer + `refuseCorrB0` + `prependIdsSlotTransducer` glue ceiling
(`5,690,000` bits) across all `35` leaves of the `8`-hop Session chain (deepest 8-hop path
`4,006,300`, and depth-`7` `prependIdsSlotTransducer` multi-slot wire leaf `5,519,300 ≤ 5,690,000`). -/
@[expose] def flatSessChainGlue : ℕ := 5690000

/-- Parametric tight site-aware relocation bit caps for all `34` Session reductions in
`SessionRAMReds`, matching the exact index domains of `SessionRedsPhaseSpecs`. Plugging in exact
per-reduction tight bounds (or uniform bounds via `FlatSessRelocCaps.ofUniform`) yields an exact
max-over-paths relocation cost `maxPathReloc`. -/
structure FlatSessRelocCaps (R : SessionRAMReds) (qep q : ℕ) where
  c_spkLeakRed : ℕ
  h_spkLeakRed : relocTransducer1BitsTight R.spk.spkLeakRed ≤ c_spkLeakRed
  c_spkLeakRedU : ℕ
  h_spkLeakRedU : relocTransducer1BitsTight R.spk.spkLeakRedU ≤ c_spkLeakRedU
  c_hop2PrgRedK : ℕ
  h_hop2PrgRedK : ∀ j < spkSwapHybridCount,
    relocTransducer1BitsCoinTight (R.spk.hop2PrgRedK j) ≤ c_hop2PrgRedK
  c_hop2PrfRedK : ℕ
  h_hop2PrfRedK : ∀ j < spkSwapHybridCount,
    relocTransducer1BitsTight (R.spk.hop2PrfRedK j) ≤ c_hop2PrfRedK
  c_simFig8 : ℕ
  h_simFig8 : relocTransducer1BitsTight R.simFig8 ≤ c_simFig8
  c_simDeliverForge : ℕ
  h_simDeliverForge : relocTransducer1BitsTight R.simDeliverForge ≤ c_simDeliverForge
  c_epoch0Red : ℕ
  h_epoch0Red : relocTransducer1BitsCoinTight R.epoch0Red ≤ c_epoch0Red
  c_uniformStartRed : ℕ
  h_uniformStartRed : relocTransducer1BitsCoinTight R.uniformStartRed ≤ c_uniformStartRed
  c_challSimDF : ℕ
  h_challSimDF : relocTransducer1BitsTight R.challSimDF ≤ c_challSimDF
  c_B_cka : ℕ
  h_B_cka : ∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_cka tL t) ≤ c_B_cka
  c_B_prng : ℕ
  h_B_prng : ∀ (tL : Option ℕ) (t : ℕ), t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_prng tL t) ≤ c_B_prng
  c_B_fs : ℕ
  h_B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    j < q → t < qep + 3 →
    ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    relocTransducer1BitsTight (R.B_fs stage la j tL t) ≤ c_B_fs
  c_B_cka_u : ℕ
  h_B_cka_u : ∀ (tL : Option ℕ) (par : Bool),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    relocTransducer1BitsTight (R.B_cka_u tL par) ≤ c_B_cka_u
  c_B_prng_u : ℕ
  h_B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    relocTransducer1BitsTight (R.B_prng_u tL par t) ≤ c_B_prng_u
  c_B_fs_u : ℕ
  h_B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q →
    relocTransducer1BitsTight (R.B_fs_u stage la j tL par t) ≤ c_B_fs_u
  c_challSim : ℕ
  h_challSim : relocTransducer1BitsTight R.fig8.challSim ≤ c_challSim
  c_privRedB : ℕ
  h_privRedB : ∀ i < qep + 2, relocTransducer1BitsTight (R.fig8.privRedB i) ≤ c_privRedB
  c_redCKAAuth : ℕ
  h_redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    relocTransducer1BitsTight (R.fig8.redCKAAuth tL) ≤ c_redCKAAuth
  c_redPRNGAuth : ℕ
  h_redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    relocTransducer1BitsTight (R.fig8.redPRNGAuth tL t) ≤ c_redPRNGAuth
  c_redFSAuth : ℕ
  h_redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) →
    t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q →
    relocTransducer1BitsTight (R.fig8.redFSAuth stage la j tL t) ≤ c_redFSAuth
  c_redCKAPriv : ℕ
  h_redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 →
    tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redCKAPriv tL i) ≤ c_redCKAPriv
  c_redCKAPrivU : ℕ
  h_redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 →
    tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redCKAPrivU tL i) ≤ c_redCKAPrivU
  c_redPRNGPriv : ℕ
  h_redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 →
    tL ∈ admissibleLastLeakGuesses 3 i →
    relocTransducer1BitsTight (R.fig8.redPRNGPriv tL i) ≤ c_redPRNGPriv
  c_redFSPriv : ℕ
  h_redFSPriv : ∀ i < qep + 2, relocTransducer1BitsTight (R.fig8.redFSPriv i) ≤ c_redFSPriv
  c_redFSPrivCoin : ℕ
  h_redFSPrivCoin : ∀ i < qep + 2, relocTransducer1BitsTight (R.fig8.redFSPrivCoin i) ≤ c_redFSPrivCoin
  c_pubRed : ℕ
  h_pubRed : relocTransducer1BitsTight R.fs.pubRed ≤ c_pubRed
  c_prgRedZero : ℕ
  h_prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer2BitsCoinTight (R.fs.prgRedZero m) ≤ c_prgRedZero
  c_multiRed : ℕ
  h_multiRed : ∀ la : Bool, relocTransducer2BitsTight (R.fs.multiRed la) ≤ c_multiRed
  c_slotSaltRed : ℕ
  h_slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer1BitsTight (R.fs.slotSaltRed m) ≤ c_slotSaltRed
  c_lSaltRed : ℕ
  h_lSaltRed : relocTransducer1BitsTight R.fs.lSaltRed ≤ c_lSaltRed
  c_slotWireRed : ℕ
  h_slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer1BitsTight (R.fs.slotWireRed m) ≤ c_slotWireRed
  c_lWireRed : ℕ
  h_lWireRed : relocTransducer1BitsTight R.fs.lWireRed ≤ c_lWireRed
  c_prgRedAuth : ℕ
  h_prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    relocTransducer2BitsCoinTight (R.fs.prgRedAuth m) ≤ c_prgRedAuth
  c_multiRedAuth : ℕ
  h_multiRedAuth : ∀ la : Bool, relocTransducer2BitsTight (R.fs.multiRedAuth la) ≤ c_multiRedAuth

/-- Max relocated bit cost across the FS-AEAD authenticated tail (`pubRed → prgRedAuth` vs
`pubRed → multiRedAuth → slot{Salt,Wire}Red → l{Salt,Wire}Red`). -/
@[expose] def FlatSessRelocCaps.fsAuthTail {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  max (C.c_pubRed + C.c_prgRedAuth)
    (C.c_pubRed + C.c_multiRedAuth + max (C.c_slotSaltRed + C.c_lSaltRed) (C.c_slotWireRed + C.c_lWireRed))

/-- Max relocated bit cost across the FS-AEAD privacy tail (`pubRed → prgRedZero` vs
`pubRed → multiRed → slot{Salt,Wire}Red → l{Salt,Wire}Red`). -/
@[expose] def FlatSessRelocCaps.fsPrivTail {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  max (C.c_pubRed + C.c_prgRedZero)
    (C.c_pubRed + C.c_multiRed + max (C.c_slotSaltRed + C.c_lSaltRed) (C.c_slotWireRed + C.c_lWireRed))

/-- Exact maximum root-to-leaf relocated Session-reduction bit sum across all `35` leaves. -/
@[expose] def FlatSessRelocCaps.maxPathReloc {R : SessionRAMReds} {qep q : ℕ}
    (C : FlatSessRelocCaps R qep q) : ℕ :=
  let fig8Auth := C.c_simFig8 + C.c_challSim +
    max C.c_redCKAAuth (max C.c_redPRNGAuth (C.c_redFSAuth + C.fsAuthTail))
  let fig8Priv := C.c_simFig8 + C.c_privRedB +
    max C.c_redCKAPriv (max C.c_redCKAPrivU (max C.c_redPRNGPriv
      (max C.c_redFSPriv C.c_redFSPrivCoin + C.fsPrivTail)))
  let delForge := C.c_simDeliverForge + C.c_challSimDF +
    max C.c_B_cka (max C.c_B_prng (max (C.c_B_fs + C.fsAuthTail)
      (max C.c_B_cka_u (max C.c_B_prng_u (C.c_B_fs_u + C.fsAuthTail)))))
  let epochCoins := max C.c_epoch0Red C.c_uniformStartRed
  let spk := max (C.c_spkLeakRed + C.c_spkLeakRedU) (max C.c_hop2PrgRedK C.c_hop2PrfRedK)
  max fig8Auth (max fig8Priv (max delForge (max epochCoins spk)))

end SessionRelocCaps

/-! ## §2. Shared Helpers & Full `35`-Leaf Assembly -/

section Full35LeafFlatAssembly

private theorem le_bufBound_of_le_768_f {ℓ q nIO x : ℕ} (hx : x ≤ 768) :
    x ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) :=
  le_trans (le_trans hx (le_trans (by decide : 768 ≤ 2 ^ 29 * 3)
    (Nat.mul_le_mul_left _ (by omega)))) (Nat.le_add_left _ _)

private theorem deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt_f {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bW : W.Domain → ℕ} {Y : Type} {oa : ProbComp Y}
    {D₁ D₂ : Y → OracleComp (unifSpec + W) Bool}
    (h : ∀ y ∈ support oa, eqOnAnsAt (spec := W) bW (D₁ y) (D₂ y)) :
    deqOnAnsAt (spec := W) bW (prefixAdvAvg oa D₂) (prefixAdvAvg oa D₁) := by
  let J : ProbComp (Y × Y) := (fun y => (y, y)) <$> oa
  exact deqOnAnsAt_prefixAdvAvg_of_joint J
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    (by dsimp only [J]; rw [Functor.map_map]; simp)
    D₂ D₁ fun p hp => by
      dsimp only [J] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      exact deqOnAnsAt.of_eqOnAnsAt (h y hy).symm

private theorem advQH_len_le_f {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, x :: rest => by
      have ih := advQH_len_le_f (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

private theorem relocPhaseBitsTight_le_5372_f {r₀ : ℕ} (p : RAMProgram r₀) :
    relocPhaseBitsTight p ≤ ramProgramBits p + 5372 * p.length + 506 := by
  have hQH := advQH_len_le_f 0 p
  unfold relocPhaseBitsTight
  omega

private theorem relocTransducer1BitsTight_le_red1_f (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R ≤ red1Bits R + 5372 * red1Len R + 1518 := by
  have hI := relocPhaseBitsTight_le_5372_f R.initP
  have hH := relocPhaseBitsTight_le_5372_f R.handleP
  have hF := relocPhaseBitsTight_le_5372_f R.finishP
  unfold relocTransducer1BitsTight red1Bits red1Len
  omega

section AssemblyHelpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ}
  {St : Type} {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
  (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
    (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)

private theorem flatSessionGameCaps {ℓ n qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    let nIO := sessionIOBound ℓ qep n
    let B_buf := 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3)
    (nIO ≤ B_buf ∧ nIO ≤ 1 * nIO + 2 ^ 28 * (q + 3)) ∧
    (sessQueryMaxF8 ℓ nIO ≤ B_buf ∧
      sessQueryMaxF8 ℓ nIO ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessFig8AnsMax ℓ q nIO ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxF8 ℓ nIO + sessFig8AnsMax ℓ q nIO ≤ B_buf) ∧
    (sessQueryMaxFs ℓ nIO ≤ B_buf ∧
      sessQueryMaxFs ℓ nIO ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessFsAnsMax ℓ q nIO ≤ 2 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxFs ℓ nIO + sessFsAnsMax ℓ q nIO ≤ B_buf) ∧
    (sessQueryMaxPub ℓ nIO ≤ B_buf ∧
      sessQueryMaxPub ℓ nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessPubAnsMax ℓ q ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxPub ℓ nIO + sessPubAnsMax ℓ q ≤ B_buf) ∧
    (sessQueryMaxSlot ℓ nIO ≤ B_buf ∧
      sessQueryMaxSlot ℓ nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessSlotAnsMax ℓ ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxSlot ℓ nIO + sessSlotAnsMax ℓ ≤ B_buf) ∧
    (sessQueryMaxWire ℓ nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18 ≤ 4 * nIO + 2 ^ 28 * (q + 3) ∧
      sessQueryMaxWire ℓ nIO + (sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18) ≤ B_buf) ∧
    (4096 ≤ B_buf ∧ 4096 ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧
      2 ^ 17 ≤ 0 * nIO + 2 ^ 28 * (q + 3) ∧ 4096 + 2 ^ 17 ≤ B_buf) := by
  intro nIO B_buf
  have hℓ1 : ℓ < 1000000 := hℓ
  dsimp only [B_buf, nIO]
  generalize sessionIOBound ℓ qep n = nIO0
  unfold sessQueryMaxF8 sessFig8AnsMax sessQueryMaxFs sessFsAnsMax
    sessQueryMaxPub sessPubAnsMax sessQueryMaxSlot sessSlotAnsMax sessQueryMaxWire
  norm_num only
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩⟩

private theorem flatStep1IdsUnit
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) (k_io quad_in m_in m_out m_ans : ℕ)
    {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map tBudget : ℕ}
    {R : OracleRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ m_in * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ m_out * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ m_ans * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hkIOLe : k_io ≤ 2048) (hqInLe : quad_in ≤ 8)
    (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (htBLe : tBudget ≤ 65536 * c_map + quad_in * 2 ^ 40 * (q + 3) ^ 2 +
      2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (qF + 1) * (sessionIOBound ℓ qep n + 1) + 1024)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w (sessionIOBound ℓ qep n) qF qOut
      c_map tBudget E.P_args.impl R qPredIn qPredOut ansPredIn (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + (2 * k_io + 144 + m_in + 4 * (4 * m_out + 22 * m_ans)))
      (quadCoeff + (2 * quad_in + 1)) (extraBits + c_reloc + 167000)
      (fun y () => runAdv E.P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) () w qF
        qOut c_map R (A_sem y) ((y.1.1, y.1.2.1), ()))) := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hw0 : 0 < w := pos_of_ramWordWindow E.hWin
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFits512, hSmall512⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.1 j.val (le_of_lt j.isLt)
  exact flatChainStep1 E hLawOut hNEOut (outIn := Unit) (outInLen := 0)
    ((defaultIdKey, defaultIdKey), ()) () j k_io quad_in m_in m_out m_ans
    (fun o () => (((E.ctxOf o).1, (E.ctxOf o).2.1), ())) (fun ctx () => ((ctx.1, ctx.2.1), ()))
    (fun p hp () => by rw [E.hJ_ctx p hp]) (.ctxPlusConst 512 []) .unitAIn
    N hReloc hnInBuf hnInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit hqFLe hkIOLe hqInLe
    hcMapLe htBLe hFits512 hSmall512 (by rw [stageInCodeLen, packBits_nil]; decide)
    (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () c hInit _ => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 h768]; rfl)
    (fun o () => sessionDynIn_len_unit ((E.ctxOf o).1, (E.ctxOf o).2.1)) (by decide) hSpec

private theorem flatStep2IdsUnit
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    (j : Fin 8) {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hSpec : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) w (sessionIOBound ℓ qep n) qF qOut c_map
      (sessPhaseTimeMulti ℓ q qF c_map (sessionIOBound ℓ qep n)) E.P_args.impl R qPredIn qPredOut
      (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + 2444) (quadCoeff + 5) (extraBits + c_reloc + 230000)
      (fun y () => runAdv2 E.P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) () w qF
        qOut c_map R (A_sem y) ((y.1.1, y.1.2.1), ()))) := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hw0 : 0 < w := pos_of_ramWordWindow E.hWin
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFits512, hSmall512⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.1 j.val (le_of_lt j.isLt)
  exact flatChainStep2 E hLawOut hNEOut ((defaultIdKey, defaultIdKey), ()) j
    (fun o () => (((E.ctxOf o).1, (E.ctxOf o).2.1), ())) (fun ctx () => ((ctx.1, ctx.2.1), ()))
    (fun p hp => by rw [E.hJ_ctx p hp]) (.ctxPlusConst 512 [])
    N hReloc hnInBuf hnInSplit hAnsInLe hnAnsInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit
    hqFLe hcMapLe hFits512 hSmall512 (by rw [stageInCodeLen, packBits_nil]; decide)
    (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () c hInit _ => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 h768]; rfl)
    (fun o () => sessionDynIn_len_unit ((E.ctxOf o).1, (E.ctxOf o).2.1)) hSpec

private theorem flatStep1IdsSeed
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    (hLawOut : LawfulBitCodec G_out.Domain) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff extraBits c_reloc qF qOut c_map : ℕ}
    {R : OracleRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 1 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsOutLe : ∀ gq : G_out.Domain, qPredOut gq → (BitCodec.encode gq).length ≤ n_out →
      ansG_out gq ≤ nAns_out)
    (hTotOutBuf : n_out + nAns_out ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnOutSplit : n_out ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hnAnsOutSplit : nAns_out ≤ 0 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hSpec : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn w (sessionIOBound ℓ qep n) qF qOut
      c_map (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) E.P_args.impl R qPredIn
      qPredOut ansPredIn (sessPrimAllCapBudget ℓ)) :
    Nonempty (FlatSessChainNode E G_out ansG_out n_out qPredOut Unit 0 (j.val + 1) qOut
      (c_acc + c_map) (nIOCoeff + 2193) (quadCoeff + 17) (extraBits + c_reloc + 167000)
      (fun y () => runAdv E.P_args G_out (gameOf G_in) ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
        () w qF qOut c_map R (A_sem y) ((y.1.1, y.1.2.1), y.1.2.2))) := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFits768, hSmall768⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.2.1 j.val (le_of_lt j.isLt)
  exact flatChainStep1 E hLawOut hNEOut (outIn := Unit) (outInLen := 0)
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () j 1024 8 1 0 0
    (fun o () => (((E.ctxOf o).1, (E.ctxOf o).2.1), (E.ctxOf o).2.2))
    (fun ctx () => ((ctx.1, ctx.2.1), ctx.2.2))
    (fun p hp () => by rw [E.hJ_ctx p hp]) (.ctxPlusConst 768 []) .unitAIn
    N hReloc hnInBuf hnInSplit hAnsOutLe hTotOutBuf hnOutSplit hnAnsOutSplit hqFLe
    (by decide) le_rfl hcMapLe (by unfold sessPhaseTimeStd; exact le_rfl) hFits768 hSmall768
    (by rw [stageInCodeLen, packBits_nil]; decide) (by rw [stageInStepBound, packBits_nil]; decide)
    (fun o () c hInit _ => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      dsimp only [stageInBits]; rw [h768, List.append_nil, encode_prefixCtx_eq]; rfl)
    (fun o () => sessionDynIn_len_bv256 ((E.ctxOf o).1, (E.ctxOf o).2.1) (E.ctxOf o).2.2)
    (by decide) hSpec

private theorem flatCloseCoin1IdsRc
    {D_H : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ}
    {R : OracleRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn ansPredIn
      (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1434000 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin E.P_args (gameOf G_in) ((defaultIdKey, defaultIdKey), rc') () w qF
            c_map R (A_sem y) ((y.1.1, y.1.2.1), rc')) rc =ᵈ B_ram rc := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hw0 : 0 < w := pos_of_ramWordWindow E.hWin
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFitsRc, hSmallRc⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.2.2.2.1 j.val (le_of_lt j.isLt)
  exact flatChainCloseCoin1 E (fun rc => ((defaultIdKey, defaultIdKey), rc)) j
    (fun o rc => (((E.ctxOf o).1, (E.ctxOf o).2.1), rc)) (fun ctx rc => ((ctx.1, ctx.2.1), rc))
    (fun p hp rc => by rw [E.hJ_ctx p hp]) (.ctxPlusSlot 512 (topSlot28 w E.slotW) 512)
    N hReloc hnInBuf hnInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe hFitsRc hSmallRc
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc c hInit hTop => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 h768, hTop]; rfl)
    (fun o rc => sessionDynIn_len_rc ((E.ctxOf o).1, (E.ctxOf o).2.1) rc) hSpec hDTarget

private theorem flatCloseCoin1IdsSeedRc
    {D_H : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ}
    {R : OracleRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNodeHonest E G_in ansG_in n_in qPredIn Unit 0 ansPredIn j.val qF c_acc nIOCoeff
      quadCoeff extraBits A_sem)
    (hReloc : relocTransducer1BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 36)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimeStd ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn ansPredIn
      (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1434000 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin E.P_args (gameOf G_in)
            ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc')) () w qF c_map R (A_sem y)
            ((y.1.1, y.1.2.1), (y.1.2.2, rc'))) rc =ᵈ B_ram rc := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFitsSRc, hSmallSRc⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.2.2.2.2 j.val (le_of_lt j.isLt)
  exact flatChainCloseCoin1 E (fun rc => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc))) j
    (fun o rc => (((E.ctxOf o).1, (E.ctxOf o).2.1), ((E.ctxOf o).2.2, rc)))
    (fun ctx rc => ((ctx.1, ctx.2.1), (ctx.2.2, rc)))
    (fun p hp rc => by rw [E.hJ_ctx p hp]) (.ctxPlusSlot 768 (topSlot28 w E.slotW) 512)
    N hReloc hnInBuf hnInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe hFitsSRc hSmallSRc
    (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc c hInit hTop => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      dsimp only [stageInBits]; rw [h768, hTop, encode_prefixCtx_eq, List.append_assoc]; rfl)
    (fun o rc => sessionDynIn_len_s_rc ((E.ctxOf o).1, (E.ctxOf o).2.1) (E.ctxOf o).2.2 rc)
    hSpec hDTarget

private theorem flatCloseCoin2IdsRc
    {D_H : ℕ} {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    (j : Fin 8) {c_acc nIOCoeff quadCoeff extraBits c_reloc qF c_map : ℕ}
    {R : TwoStageRAMTransducer} {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool}
    (N : FlatSessChainNode E G_in ansG_in n_in qPredIn Unit 0 j.val qF c_acc nIOCoeff quadCoeff
      extraBits A_sem)
    (hReloc : relocTransducer2BitsCoinTight R ≤ c_reloc)
    (hnInBuf : n_in ≤ 8 * sessionIOBound ℓ qep n + 256 * ℓ + 2 ^ 29 * (q + 3))
    (hnInSplit : n_in ≤ 4 * sessionIOBound ℓ qep n + 2 ^ 28 * (q + 3))
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hnAnsInSplit : nAns_in ≤ 2 ^ 28 * (q + 3))
    (hqFLe : qF ≤ q + 2) (hcMapLe : c_map ≤ sessionCostSum ℓ qep qInst)
    (hcAccLe : c_acc + c_map ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIOLe : nIOCoeff ≤ 9000) (hqdLe : quadCoeff ≤ 60)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w (sessionIOBound ℓ qep n) qF c_map
      (sessPhaseTimePrg2 ℓ q qF c_map (sessionIOBound ℓ qep n)) R qPredIn
      (sessPrimAllCapBudget ℓ))
    (hDTarget : D_base + extraBits + c_reloc + 1478500 ≤ D_H) :
    ∃ B_ram : PRGAdversary (BitVec 256 × BitVec 256),
      SessMPrimPrgAdvRAMWithin ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        prefixPrgAvg oa_ram
          (fun y rc' => runCoin2 E.P_args (gameOf G_in) ((defaultIdKey, defaultIdKey), rc') () w qF
            c_map R (A_sem y) ((y.1.1, y.1.2.1), rc')) rc =ᵈ B_ram rc := by
  obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
  have hw0 : 0 < w := pos_of_ramWordWindow E.hWin
  obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
  obtain ⟨hFitsRc, hSmallRc⟩ :=
    (sessionStageIn_fits_and_small G_geom hSlot768).2.2.2.2.1 j.val (le_of_lt j.isLt)
  exact flatChainCloseCoin2 E (fun rc => ((defaultIdKey, defaultIdKey), rc)) j
    (fun o rc => (((E.ctxOf o).1, (E.ctxOf o).2.1), rc)) (fun ctx rc => ((ctx.1, ctx.2.1), rc))
    (fun p hp rc => by rw [E.hJ_ctx p hp]) (.ctxPlusSlot 512 (topSlot28 w E.slotW) 512)
    N hReloc hnInBuf hnInSplit hAnsInLe hnAnsInSplit hqFLe hcMapLe hcAccLe hnIOLe hqdLe
    hFitsRc hSmallRc (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
    (fun o rc c hInit hTop => by
      have h768 := E.hInitP0_ctx o _ _ hInit.1
      rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
      dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 h768, hTop]; rfl)
    (fun o rc => sessionDynIn_len_rc ((E.ctxOf o).1, (E.ctxOf o).2.1) rc) hSpec hDTarget

private theorem flatCloseSmallNode
    {D_H : ℕ} {ιW : Type} (W : OracleSpec.{0, 0} ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (n_W q_chal_max : ℕ)
    {d q_chal c_acc nIOCoeff quadCoeff extraBits : ℕ}
    {D : PrefixCtx × St → OracleComp (unifSpec + W) Bool}
    (N : FlatSessChainNode E W ansW n_W (fun _ => True) Unit 0 d q_chal
      c_acc nIOCoeff quadCoeff extraBits (fun y () => D y))
    (hLawW : LawfulBitCodec W.Domain) (hNEW : ShortAnsNonemptyAt W ansW)
    (hSigW : ∀ (wq : W.Domain) (a : W.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsLe : ∀ gq : W.Domain, (BitCodec.encode gq).length ≤ n_W → ansW gq ≤ 2 ^ 17)
    (hnW4096 : n_W ≤ 4096) (hq2 : q_chal ≤ 2 * (q + 3))
    (hqChal : q_chal ≤ q_chal_max)
    (hcAcc : c_acc ≤ 3 * sessionCostSum ℓ qep qInst)
    (hnIO : nIOCoeff ≤ 16050) (hqd : quadCoeff ≤ 72)
    (hDTarget : D_base + extraBits + 1407300 ≤ D_H) :
    ∃ B_ram : OracleComp (unifSpec + W) Bool,
      IsQueryBoundP B_ram (fun q' => q' matches .inr _) q_chal_max ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt W ansW MP w
        (sessionTimeH ℓ qep qInst T_ki n) D_H
        q_chal_max (c_pref + sessionPrimCap ℓ qep qInst) B_ram ∧
      deqOnAnsAt (spec := W) ansW (prefixAdvAvg oa_ram D) B_ram :=
  flatChainCloseAdv E W ansW (nAns_W := 2 ^ 17) (q_chal_max := q_chal_max) N
    hLawW hNEW hSigW hAnsLe
    (le_trans (Nat.add_le_add_right hnW4096 _) (flatSessionGameCaps (n := n) (qep := qep) (q := q) E.hℓ).2.2.2.2.2.2.2.2.2)
    (Or.inr ⟨hq2, hnW4096, le_rfl⟩) hqChal hcAcc hnIO hqd hDTarget

set_option maxHeartbeats 800000 in
private theorem flatChainFsPrgSalt_one
    {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))
    {extraBits m c_prg c_multi : ℕ}
    (hmLt : m < 2 * (fsQ q + maxForwardJumps + 2))
    {R_prg R_multi : TwoStageRAMTransducer}
    (hRelPrg : relocTransducer2BitsCoinTight R_prg ≤ c_prg)
    (hRelMulti : relocTransducer2BitsTight R_multi ≤ c_multi)
    (hSpecPrg : SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q)
      (sessQueryMaxPub ℓ (sessionIOBound ℓ qep n))
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w (sessionIOBound ℓ qep n)
      (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (sessionIOBound ℓ qep n))
      R_prg (sessPubQPred ℓ (sessionIOBound ℓ qep n)) (sessPrimAllCapBudget ℓ))
    (hSpecMulti : SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q)
      (sessQueryMaxPub ℓ (sessionIOBound ℓ qep n)) (sessSlotAnsCap ℓ)
      (sessQueryMaxSlot ℓ (sessionIOBound ℓ qep n)) ((IdentityKey × IdentityKey) × Unit)
      w (sessionIOBound ℓ qep n) (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (sessionIOBound ℓ qep n))
      E.P_args.impl R_multi (sessPubQPred ℓ (sessionIOBound ℓ qep n))
      (sessSlotQPred ℓ (sessionIOBound ℓ qep n)) (sessPrimAllCapBudget ℓ))
    (hTailPrg : extraBits + C.c_pubRed + c_prg ≤ 1367000 + 3 * 167000 + C.maxPathReloc)
    (hTailSalt : extraBits + C.c_pubRed + c_multi + C.c_slotSaltRed + C.c_lSaltRed ≤
      1367000 + 3 * 167000 + C.maxPathReloc)
    {A_F : PrefixCtx × St → FsAdv Pt ℓ}
    (N4F : FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q (sessionIOBound ℓ qep n))
      (sessQueryMaxFs ℓ (sessionIOBound ℓ qep n)) (sessFsQPred ℓ (sessionIOBound ℓ qep n))
      Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
      extraBits (fun y () => A_F y)) :
    let P_out := sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
      (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst)
    let pub := fun (A : FsAdv Pt ℓ) (y : PrefixCtx × St) =>
      runAdv E.P_args (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) R.fs.pubRed (fun () => A)
        ((y.1.1, y.1.2.1), ())
    let multi := fun (A : FsAdv Pt ℓ) (y : PrefixCtx × St) =>
      runAdv2 E.P_args (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) R_multi (fun () => pub A y)
        ((y.1.1, y.1.2.1), ())
    P_out.chainPrg (prefixPrgAvg oa_ram fun y rc =>
      runCoin2 E.P_args (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w (fsQ q)
        (fsRatchetCostBudgetN (fsQ q) (qep + 1)) R_prg (fun () => pub (A_F y) y)
        ((y.1.1, y.1.2.1), rc)) ∧
    P_out.saltPrf (prefixPrfAvg oa_ram fun y =>
      runAdv E.P_args SaltPrfG (gameOf (SlotG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) () w
        (fsQ q) (fsQA q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) R.fs.lSaltRed
        (fun () => runAdv E.P_args (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) () w
          (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) (R.fs.slotSaltRed m)
          (fun () => multi (A_F y) y) ((y.1.1, y.1.2.1), ())) ((y.1.1, y.1.2.1), ())) := by
  intro P_out pub multi
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hcAdp, hcFs, _, _, _, hc311, hc331⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hc331' :
      3 * ratchetCostBudgetN q (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
        fsRatchetCostBudgetN (fsQ q) (qep + 1) + ratchetFsAdapterBudgetN (fsQ q) (qep + 1) +
        ratchetFsAdapterBudgetN (fsQ q) (qep + 1) ≤ 3 * sessionCostSum ℓ qep qInst :=
    le_trans (by exact (by ring : _ = _).le) hc331
  have hCaps := flatSessionGameCaps (n := n) (qep := qep) (q := q) E.hℓ
  obtain ⟨hnFsB, hnFsH, _, _⟩ := hCaps.2.2.1
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, hTotPub⟩ := hCaps.2.2.2.1
  obtain ⟨hnSlotB, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hCaps.2.2.2.2.1
  have hSaltOut0 : sessQueryMaxSaltPrf ≤ 0 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxSaltPrf; decide) hCaps.2.2.2.2.2.2.2.1
  have hAns217 : (2 ^ 17 : ℕ) ≤ 0 * nIO + 2 ^ 28 * (q + 3) := hCaps.2.2.2.2.2.2.2.2.1
  have hCap5 : 4096 + 2 ^ 17 ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) := hCaps.2.2.2.2.2.2.2.2.2
  have hnAnsPub : sessPubAnsMax ℓ q ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsPub0
  have hnAnsSlot : sessSlotAnsMax ℓ ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsSlot0
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  have hNEPub : ShortAnsNonemptyAt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsPubG Pt ℓ) (sessPubAnsCap_pos ℓ q)
  have hNESlot : ShortAnsNonemptyAt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) :=
    shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ)
  obtain ⟨N5F⟩ := flatStep1IdsUnit E (lawful_fsPubG_domain Pt ℓ E.hLawPt) hNEPub
    (nAns_out := sessPubAnsMax ℓ q) ⟨4, by decide⟩ 830 2 2 4 0
    (N4F.toHonest _) C.h_pubRed hnFsB hnFsH (fun gq _ _ => sessPubAnsCap_le_max ℓ q gq) hTotPub
    hnPubH hnAnsPub0 hFsQ_le (by decide) (by decide) hcAdp
    (by unfold sessPhaseTimePub; exact le_rfl) hSpecs.pubRed
  obtain ⟨N6F⟩ := flatStep2IdsUnit E (lawful_slotG_domain Pt ℓ E.hLawPt) hNESlot
    (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) ⟨5, by decide⟩
    N5F hRelMulti hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
    (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot hnSlotH hnAnsSlot hFsQ_le hcFs hSpecMulti
  obtain ⟨N7Salt⟩ := flatStep1IdsUnit E (lawful_slotG_domain Pt ℓ E.hLawPt) hNESlot
    (nAns_out := sessSlotAnsMax ℓ) ⟨6, by decide⟩ 1030 2 4 4 0
    (N6F.toHonest _) (C.h_slotSaltRed m hmLt) hnSlotB hnSlotH
    (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot hnSlotH hnAnsSlot0 hFsQ_le
    (by decide) (by decide) hcAdp (by unfold sessPhaseTimeSlot; exact le_rfl) (hSpecs.slotSaltRed m hmLt)
  obtain ⟨N8Salt⟩ := flatStep1IdsUnit E lawful_saltPrfG_domain shortAnsNonemptyAt_saltPrfG
    (nAns_out := 2 ^ 17) ⟨7, by decide⟩ 1030 2 4 0 0
    (N7Salt.toHonest _) C.h_lSaltRed hnSlotB hnSlotH (fun _ _ _ => le_rfl)
    (le_trans (by unfold sessQueryMaxSaltPrf; decide) hCap5) hSaltOut0 hAns217 hFsQ_le
    (by decide) (by decide) hcAdp (by unfold sessPhaseTimeSlot; exact le_rfl) hSpecs.lSaltRed
  refine ⟨?_, ?_⟩
  · obtain ⟨B_ram, hWithin, hDeq⟩ := flatCloseCoin2IdsRc E
      (D_H := D_base + C.maxPathReloc + flatSessChainGlue) (nAns_in := sessPubAnsMax ℓ q)
      ⟨5, by decide⟩ N5F hRelPrg hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
      hFsQ_le hcFs hc311 (by decide) (by decide) hSpecPrg (by unfold flatSessChainGlue; linarith)
    exact ⟨B_ram, hWithin, hDeq⟩
  · obtain ⟨B_ram, _, hWithin, hDeq⟩ := flatCloseSmallNode E SaltPrfG saltPrfAnsBudget
      sessQueryMaxSaltPrf (fsQA q) (D_H := D_base + C.maxPathReloc + flatSessChainGlue) N8Salt
      lawful_saltPrfG_domain shortAnsNonemptyAt_saltPrfG
      sigmaAppend_saltPrfG (fun _ _ => le_rfl) (by unfold sessQueryMaxSaltPrf; decide)
      (by omega) le_rfl hc331' (by decide) (by decide)
      (by unfold flatSessChainGlue; linarith)
    exact ⟨_, B_ram, AdvEq.refl _, hWithin, hDeq⟩

set_option maxHeartbeats 800000 in
private theorem flatChainFsMultiWire_one
    {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))
    {extraBits c_multi : ℕ}
    {R_multi : TwoStageRAMTransducer}
    (hRelMulti : relocTransducer2BitsTight R_multi ≤ c_multi)
    (hSpecMulti : SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q)
      (sessQueryMaxPub ℓ (sessionIOBound ℓ qep n)) (sessSlotAnsCap ℓ)
      (sessQueryMaxSlot ℓ (sessionIOBound ℓ qep n)) ((IdentityKey × IdentityKey) × Unit)
      w (sessionIOBound ℓ qep n) (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
        (sessionIOBound ℓ qep n))
      E.P_args.impl R_multi (sessPubQPred ℓ (sessionIOBound ℓ qep n))
      (sessSlotQPred ℓ (sessionIOBound ℓ qep n)) (sessPrimAllCapBudget ℓ))
    (hTailMulti : extraBits + C.c_pubRed + c_multi ≤ 1367000 + 3 * 167000 + C.maxPathReloc)
    {A_T : PrefixCtx × St → FsAdv Pt ℓ}
    (N4T : FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q (sessionIOBound ℓ qep n))
      (sessQueryMaxFs ℓ (sessionIOBound ℓ qep n)) (sessFsQPred ℓ (sessionIOBound ℓ qep n))
      Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
      extraBits (fun y () => A_T y)) :
    let P_out := sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
      (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst)
    let pub := fun (A : FsAdv Pt ℓ) (y : PrefixCtx × St) =>
      runAdv E.P_args (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) R.fs.pubRed (fun () => A)
        ((y.1.1, y.1.2.1), ())
    let multi := fun (A : FsAdv Pt ℓ) (y : PrefixCtx × St) =>
      runAdv2 E.P_args (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
        w (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) R_multi (fun () => pub A y)
        ((y.1.1, y.1.2.1), ())
    P_out.multiWireOtcca (prefixAdvAvg oa_ram fun y =>
      prependIdsSlot (y.1.1, y.1.2.1) (multi (A_T y) y)) := by
  intro P_out pub multi
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hcAdp, hcFs, _, _, _, hc311, _⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have hCaps := flatSessionGameCaps (n := n) (qep := qep) (q := q) E.hℓ
  obtain ⟨hnFsB, hnFsH, _, _⟩ := hCaps.2.2.1
  obtain ⟨hnPubB, hnPubH, hnAnsPub0, hTotPub⟩ := hCaps.2.2.2.1
  obtain ⟨hnSlotB, hnSlotH, hnAnsSlot0, hTotSlot⟩ := hCaps.2.2.2.2.1
  obtain ⟨hnWireH, hnAnsWireH, hTotWire⟩ := hCaps.2.2.2.2.2.1
  have hnAnsPub : sessPubAnsMax ℓ q ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsPub0
  have hnAnsSlot : sessSlotAnsMax ℓ ≤ 2 ^ 28 * (q + 3) := by simpa using hnAnsSlot0
  have hFsQ_le : fsQ q ≤ q + 2 := by unfold fsQ; omega
  have hNEPub : ShortAnsNonemptyAt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsPubG Pt ℓ) (sessPubAnsCap_pos ℓ q)
  have hNESlot : ShortAnsNonemptyAt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) :=
    shortAnsNonemptyAt_of_falseAnsGame (SlotG Pt ℓ) (sessSlotAnsCap_pos ℓ)
  obtain ⟨N5T⟩ := flatStep1IdsUnit E (lawful_fsPubG_domain Pt ℓ E.hLawPt) hNEPub
    (nAns_out := sessPubAnsMax ℓ q) ⟨4, by decide⟩ 830 2 2 4 0
    (N4T.toHonest _) C.h_pubRed hnFsB hnFsH (fun gq _ _ => sessPubAnsCap_le_max ℓ q gq) hTotPub
    hnPubH hnAnsPub0 hFsQ_le (by decide) (by decide) hcAdp
    (by unfold sessPhaseTimePub; exact le_rfl) hSpecs.pubRed
  obtain ⟨N6T⟩ := flatStep2IdsUnit E (lawful_slotG_domain Pt ℓ E.hLawPt) hNESlot
    (nAns_in := sessPubAnsMax ℓ q) (nAns_out := sessSlotAnsMax ℓ) ⟨5, by decide⟩
    N5T hRelMulti hnPubB hnPubH (fun gq _ => sessPubAnsCap_le_max ℓ q gq) hnAnsPub
    (fun gq _ _ => sessSlotAnsCap_le_max ℓ gq) hTotSlot hnSlotH hnAnsSlot hFsQ_le hcFs hSpecMulti
  have hBPrep := prependIdsSlotParams_boundsOK E.hWin E.hℓ E.hqInst E.hW (le_rfl : nIO ≤ nIO)
  have hRelocPrep : relocTransducer1BitsTight (prependIdsSlotTransducer ℓ w nIO) ≤ 1680000 := by
    have h1 := relocTransducer1BitsTight_le_red1_f (prependIdsSlotTransducer ℓ w nIO)
    have h2 : red1Bits (prependIdsSlotTransducer ℓ w nIO) < 1048576 :=
      prependIdsSlotTransducerOf_bits_lt hBPrep
    have h3 : red1Len (prependIdsSlotTransducer ℓ w nIO) = 117 :=
      prependIdsSlotTransducer_len_eq ℓ w nIO
    rw [h3] at h1
    omega
  have hSpecPrep :=
    prependIdsSlot_sessAdv1Spec (Pt := Pt) (c_map := 0) E.hLawPt E.hWin E.hℓ E.hqInst E.hW
      (le_rfl : nIO ≤ nIO) hFsQ_le E.P_args.impl
      (shortAnsNonemptyAt_sessPrimAllCapBudget (ℓ := ℓ) E.hPtLe)
  obtain ⟨N7MW⟩ := flatStep1IdsUnit E (lawful_multiSlotWireGA_domain Pt ℓ E.hLawPt)
    (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ)
    (nAns_out := sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18) ⟨6, by decide⟩ 1030 2 4 4 4
    (N6T.toHonest _) hRelocPrep hnSlotB hnSlotH
    (fun gq _ hwq => multiSlotWireAnsBudget_le_maxWire gq hwq)
    hTotWire hnWireH hnAnsWireH hFsQ_le (by decide) (by decide) (Nat.zero_le _)
    (by unfold sessPhaseTimeSlot; exact le_rfl) hSpecPrep
  have hq3 : fsQ q ≤ q + 3 := by unfold fsQ; omega
  obtain ⟨B_ram, _, hWithin, hDeq⟩ := flatChainCloseAdv E (MultiSlotWireGA Pt ℓ)
    (multiSlotWireAnsBudget ℓ) (D_H := D_base + C.maxPathReloc + flatSessChainGlue)
    (nAns_W := sessQueryMaxWire ℓ nIO + 9 * ℓ + 2 ^ 18) (q_chal_max := fsQA q) N7MW
    (lawful_multiSlotWireGA_domain Pt ℓ E.hLawPt) (shortAnsNonemptyAt_multiSlotWireGA Pt ℓ)
    (sigmaAppend_multiSlotWireGA Pt ℓ) (fun wq hwq => multiSlotWireAnsBudget_le_maxWire wq hwq)
    hTotWire (Or.inl ⟨hq3, hnWireH, hnAnsWireH⟩) le_rfl (by omega) (by decide) (by decide)
    (by unfold flatSessChainGlue; linarith)
  refine ⟨_, B_ram, fun _ => by rfl, hWithin,
    (deqOnAnsAt_prefixAdvAvg_congr_eqOnAnsAt_f fun y hy => ?_).trans hDeq⟩
  have hMem : y ∈ support (Prod.fst <$> E.J) := by
    rwa [OracleComp.support_eq_of_evalDistEq E.hJ1]
  rw [support_map, Set.mem_image] at hMem
  obtain ⟨p, hp, rfl⟩ := hMem
  have hEqSlot :
      eqOnAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ)
        (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SlotG Pt ℓ))
          ((N6T.sub_coin p.2).comp ()))
        (multi (A_T p.1) p.1) :=
    N6T.hEq_coin p hp ()
  have hQBSlot :
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := SlotG Pt ℓ) (sessSlotAnsCap ℓ))
          (multi (A_T p.1) p.1))
        (fun q' => q'.isRight = true) (fsQ q) := by
    rw [← hEqSlot]
    exact N6T.hQGame_coin p hp ()
  have hShortSlot :=
    allGameQueriesShortOn_of_sub_eq
      (flatHybCoin_sem E.hPtLe MP E.hP E.hSpqr).ambSem.ambShort
      ((N6T.sub_coin p.2).hShort ()) hEqSlot
  exact runAdv_prependIdsSlot_eqOnAnsAt E.hLawPt E.hWin E.hℓ E.hqInst E.hW (le_rfl : nIO ≤ nIO)
    E.P_args (defaultIdKey, defaultIdKey) p.1.1.1 p.1.1.2.1 (multi (A_T p.1) p.1)
    hQBSlot hShortSlot

private theorem flatChainFsSlotAuth
    {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))
    {extraBits : ℕ}
    {A_fs_ext : Bool → Bool → PrefixCtx × St → FsAdv Pt ℓ}
    (hNFs : ∀ stage la : Bool,
      Nonempty (FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q (sessionIOBound ℓ qep n))
        (sessQueryMaxFs ℓ (sessionIOBound ℓ qep n)) (sessFsQPred ℓ (sessionIOBound ℓ qep n))
        Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
        extraBits (fun y () => A_fs_ext stage la y)))
    (hbPref : extraBits + C.fsAuthTail ≤ 1367000 + 3 * 167000 + C.maxPathReloc) :
    let M := fun y : PrefixCtx × St => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R
    let P_out := sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
      (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst)
    FsSlotAuthMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      P_out (fun y => (M y).fs) A_fs_ext := by
  intro M P_out
  unfold FlatSessRelocCaps.fsAuthTail at hbPref
  refine ⟨fun k hk => ?_, fun la => ?_⟩
  · let m := slotToHybridHopIndex (min (2 * q) (q + 2)) k
    have hmLt := slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk)
    let la := isLookaheadHop m
    obtain ⟨N4F⟩ := hNFs false la
    exact flatChainFsPrgSalt_one E C hSpecs hmLt (C.h_prgRedAuth m hmLt)
      (C.h_multiRedAuth la) (hSpecs.prgRedAuth m hmLt) (hSpecs.multiRedAuth la)
      (by omega) (by omega) N4F
  · obtain ⟨N4T⟩ := hNFs true la
    exact flatChainFsMultiWire_one E C hSpecs (C.h_multiRedAuth la) (hSpecs.multiRedAuth la)
      (by omega) N4T

private theorem flatChainFsPriv
    {R : SessionRAMReds} (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ))
    {extraBits : ℕ}
    {A_fs_ext : PrefixCtx × St → FsAdv Pt ℓ}
    (N4 : FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q (sessionIOBound ℓ qep n))
      (sessQueryMaxFs ℓ (sessionIOBound ℓ qep n)) (sessFsQPred ℓ (sessionIOBound ℓ qep n))
      Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
      extraBits (fun y () => A_fs_ext y))
    (hbPref : extraBits + C.fsPrivTail ≤ 1367000 + 3 * 167000 + C.maxPathReloc) :
    let M := fun y : PrefixCtx × St => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R
    let P_out := sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
      (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst)
    FsPrivMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
      P_out (fun y => (M y).fs) A_fs_ext := by
  intro M P_out
  unfold FlatSessRelocCaps.fsPrivTail at hbPref
  refine ⟨fun k hk => ?_, fun la => ?_⟩
  · let m := slotToHybridHopIndex (min (2 * q) (q + 2)) k
    have hmLt := slotToHybridHopIndex_lt_fsHopBound (Finset.mem_range.mp hk)
    let la := isLookaheadHop m
    exact flatChainFsPrgSalt_one E C hSpecs hmLt (C.h_prgRedZero m hmLt)
      (C.h_multiRed la) (hSpecs.prgRedZero m hmLt) (hSpecs.multiRed la)
      (by omega) (by omega) N4
  · exact flatChainFsMultiWire_one E C hSpecs (C.h_multiRed la) (hSpecs.multiRed la)
      (by omega) N4

end AssemblyHelpers

set_option maxHeartbeats 1600000 in
/-- **Full `35`-Leaf Tight-Relocation Session Chain Assembly** for any Bank-`0..3`
`FlatSessBaseEnv`: closes all `11` fields of `SessMixMapsPurePreds` directly into
`sessMPrimLeafPredsEqOn` at description-bit bound `D_base + C.maxPathReloc + flatSessChainGlue`. -/
theorem flatSessMixMapsPurePreds
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {MP : ModelPrimBundle ℓ Pt} {w n qep q qInst T_ki D_base c_pref : ℕ} {St : Type}
    {oa_ram : ProbComp (PrefixCtx × St)} {A_sm_ram : PrefixCtx × St → SessAdv ℓ}
    (E : FlatSessBaseEnv MP (w := w) (n := n) (qep := qep) (q := q) (qInst := qInst)
      (T_ki := T_ki) (D_base := D_base) (c_pref := c_pref) oa_ram A_sm_ram)
    {R : SessionRAMReds}
    (C : FlatSessRelocCaps R qep q)
    (hSpecs : SessionRedsPhaseSpecs ℓ Pt w (sessionIOBound ℓ qep n) qep q E.P_args.impl R
      (sessionGameAnsBound ℓ qep n) (sessPrimAllCapBudget ℓ)) :
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        (D_base + C.maxPathReloc + flatSessChainGlue) q (c_pref + sessionPrimCap ℓ qep qInst))
      (fun y => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R)
      A_sm_ram := by
  let nIO := sessionIOBound ℓ qep n
  let M := fun y : PrefixCtx × St => dynSessionMapsAt E.P_args w q qep y.1.1 y.1.2.1 R
  let D_H := D_base + C.maxPathReloc + flatSessChainGlue
  obtain ⟨hcRat, _, _, hcSpk, hcSpU, hcSpkSum, _, _⟩ :=
    sessionLayerBudgets_le (ℓ := ℓ) (qep := qep) E.hqInst
  have h3Rat : 3 * ratchetCostBudgetN q (qep + 1) ≤ 3 * sessionCostSum ℓ qep qInst :=
    Nat.mul_le_mul_left 3 hcRat
  have h0Rat3 : 0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1) +
      ratchetCostBudgetN q (qep + 1) = 3 * ratchetCostBudgetN q (qep + 1) := by ring
  have hCaps := flatSessionGameCaps (n := n) (qep := qep) (q := q) E.hℓ
  obtain ⟨hnRedB, hnRed1⟩ := hCaps.1
  have hnRed4 : nIO ≤ 4 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans hnRed1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _)
  obtain ⟨hnF8B, hnF8H, hnAnsF8H, hTotF8⟩ := hCaps.2.1
  obtain ⟨_, hnFsH, hnAnsFsH, hTotFs⟩ := hCaps.2.2.1
  have h4096_0 : 4096 ≤ 0 * nIO + 2 ^ 28 * (q + 3) := hCaps.2.2.2.2.2.2.2.1
  have hAns217 : (2 ^ 17 : ℕ) ≤ 0 * nIO + 2 ^ 28 * (q + 3) := hCaps.2.2.2.2.2.2.2.2.1
  have hCap5 : 4096 + 2 ^ 17 ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) := hCaps.2.2.2.2.2.2.2.2.2
  have hCka0 : sessQueryMaxCka ≤ 0 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxCka; decide) h4096_0
  have hPrng0 : sessQueryMaxPrng ≤ 0 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxPrng; decide) h4096_0
  have hPtPrf0 : sessQueryMaxPtPrf ≤ 0 * nIO + 2 ^ 28 * (q + 3) :=
    le_trans (by unfold sessQueryMaxPtPrf; decide) h4096_0
  have hNEF8 : ShortAnsNonemptyAt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q nIO) :=
    shortAnsNonemptyAt_of_falseAnsGame (Fig8G Pt ℓ) (sessFig8AnsCap_pos ℓ q nIO)
  have hNEDF : ShortAnsNonemptyAt (Fig8DFG Pt ℓ) (sessFig8DFAnsCap ℓ q nIO) :=
    shortAnsNonemptyAt_of_falseAnsGame (Fig8DFG Pt ℓ) (sessFig8DFAnsCap_pos ℓ q nIO)
  have hNEFs : ShortAnsNonemptyAt (FsG Pt ℓ) (sessFsAnsCap ℓ q nIO) :=
    shortAnsNonemptyAt_of_falseAnsGame (FsG Pt ℓ) (sessFsAnsCap_pos ℓ q nIO)
  have hqLe : q ≤ q + 2 := by omega
  let N₀ := flatChainBase E
  obtain ⟨N_ref⟩ := flatChainRefuse E N₀
  obtain ⟨N_simF8⟩ := flatStep1IdsUnit E (lawful_fig8G_domain Pt ℓ E.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q nIO) ⟨1, by decide⟩ 1024 8 1 2 2
    N_ref C.h_simFig8 hnRedB hnRed1 (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq) hTotF8
    hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat (by unfold sessPhaseTimeStd; exact le_rfl) hSpecs.simFig8
  obtain ⟨N_challF8⟩ := flatStep1IdsUnit E (lawful_fig8G_domain Pt ℓ E.hLawPt) hNEF8
    (nAns_out := sessFig8AnsMax ℓ q nIO) ⟨2, by decide⟩ 700 8 2 2 2
    (N_simF8.toHonest _) C.h_challSim hnF8B hnF8H (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq)
    hTotF8 hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl)
    hSpecs.challSim
  obtain ⟨N_simDF⟩ := flatStep1IdsUnit E (lawful_fig8DFG_domain Pt ℓ E.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q nIO) ⟨1, by decide⟩ 1024 8 1 2 2
    N_ref C.h_simDeliverForge hnRedB hnRed1 (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q nIO gq)
    hTotF8 hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat (by unfold sessPhaseTimeStd; exact le_rfl)
    hSpecs.simDeliverForge
  obtain ⟨N_challDF⟩ := flatStep1IdsUnit E (lawful_fig8DFG_domain Pt ℓ E.hLawPt) hNEDF
    (nAns_out := sessFig8AnsMax ℓ q nIO) ⟨2, by decide⟩ 700 8 2 2 2
    (N_simDF.toHonest _) C.h_challSimDF hnF8B hnF8H (fun gq _ _ => sessFig8DFAnsCap_le_max ℓ q nIO gq)
    hTotF8 hnF8H hnAnsF8H hqLe (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl)
    hSpecs.challSimDF
  have hMaxFig8Auth : C.c_simFig8 + C.c_challSim +
      max C.c_redCKAAuth (max C.c_redPRNGAuth (C.c_redFSAuth + C.fsAuthTail)) ≤ C.maxPathReloc :=
    le_max_left _ _
  have hMaxFig8Priv : C.c_simFig8 + C.c_privRedB +
      max C.c_redCKAPriv (max C.c_redCKAPrivU (max C.c_redPRNGPriv
        (max C.c_redFSPriv C.c_redFSPrivCoin + C.fsPrivTail))) ≤ C.maxPathReloc :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hMaxDelForge : C.c_simDeliverForge + C.c_challSimDF +
      max C.c_B_cka (max C.c_B_prng (max (C.c_B_fs + C.fsAuthTail)
        (max C.c_B_cka_u (max C.c_B_prng_u (C.c_B_fs_u + C.fsAuthTail))))) ≤ C.maxPathReloc :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMaxEpoch : max C.c_epoch0Red C.c_uniformStartRed ≤ C.maxPathReloc :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hMaxSpk : max (C.c_spkLeakRed + C.c_spkLeakRedU) (max C.c_hop2PrgRedK C.c_hop2PrfRedK) ≤
      C.maxPathReloc :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- Local combinators for the 35 leaves
  have stepCloseCka : ∀ {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
      [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
      {ansG_in : G_in.Domain → ℕ} {qPredIn : G_in.Domain → Prop}
      {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
      {qOut c_reloc extraBits : ℕ} {R_op : OracleRAMTransducer}
      {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool},
      FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0 ansPredIn 3 q
        (0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1)) 4438 35
        extraBits A_sem →
      relocTransducer1BitsTight R_op ≤ c_reloc →
      qOut ≤ 2 + 2 * q →
      extraBits + c_reloc ≤ 1367000 + 2 * 167000 + C.maxPathReloc →
      SessAdv1Spec ℓ Pt G_in (CkaG Pt) ansG_in (sessQueryMaxF8 ℓ nIO) ckaAnsBudget sessQueryMaxCka
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w nIO q qOut
        (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) nIO)
        E.P_args.impl R_op qPredIn (fun _ => True) ansPredIn (sessPrimAllCapBudget ℓ) →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).cka
        (prefixAdvAvg oa_ram fun y => runAdv E.P_args (CkaG Pt) (gameOf G_in)
          ((defaultIdKey, defaultIdKey), ()) () w q qOut (ratchetCostBudgetN q (qep + 1))
          R_op (A_sem y) ((y.1.1, y.1.2.1), ())) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ N_in hRel hqOut hPath hSpec
    obtain ⟨N_cka⟩ := flatStep1IdsUnit E (lawful_ckaG_domain Pt E.hLawPt)
      (shortAnsNonemptyAt_ckaG E.hPtLe) (nAns_out := 2 ^ 17) ⟨3, by decide⟩ 1024 8 2 0 0
      N_in hRel hnF8B hnF8H (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxCka; decide) hCap5) hCka0 hAns217 hqLe (by decide) le_rfl
      hcRat (by unfold sessPhaseTimeStd; exact le_rfl) hSpec
    obtain ⟨B_ram, hQB, hWithin, hDeq⟩ := flatCloseSmallNode E (CkaG Pt) ckaAnsBudget
      sessQueryMaxCka (2 + 2 * q) (D_H := D_H) N_cka (lawful_ckaG_domain Pt E.hLawPt)
      (shortAnsNonemptyAt_ckaG E.hPtLe) sigmaAppend_ckaG (fun _ _ => le_rfl)
      (by unfold sessQueryMaxCka; decide) (by omega) hqOut (by rw [h0Rat3]; exact h3Rat)
      (by decide) (by decide) (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hPath; omega)
    exact ⟨_, B_ram, AdvEq.refl _,
      isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hDeq⟩
  have stepClosePrng : ∀ {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
      [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
      {ansG_in : G_in.Domain → ℕ} {qPredIn : G_in.Domain → Prop}
      {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
      {qOut c_reloc extraBits : ℕ} {R_op : OracleRAMTransducer}
      {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool},
      FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0 ansPredIn 3 q
        (0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1)) 4438 35
        extraBits A_sem →
      relocTransducer1BitsTight R_op ≤ c_reloc →
      qOut ≤ min (2 + 2 * q) (q + 3) →
      extraBits + c_reloc ≤ 1367000 + 2 * 167000 + C.maxPathReloc →
      SessAdv1Spec ℓ Pt G_in (PrngG Pt) ansG_in (sessQueryMaxF8 ℓ nIO) prngAnsBudget
        sessQueryMaxPrng ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w nIO q qOut
        (ratchetCostBudgetN q (qep + 1))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) nIO)
        E.P_args.impl R_op qPredIn (fun _ => True) ansPredIn (sessPrimAllCapBudget ℓ) →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).prng
        (prefixAdvAvg oa_ram fun y => runAdv E.P_args (PrngG Pt) (gameOf G_in)
          ((defaultIdKey, defaultIdKey), ()) () w q qOut (ratchetCostBudgetN q (qep + 1))
          R_op (A_sem y) ((y.1.1, y.1.2.1), ())) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ N_in hRel hqOut hPath hSpec
    obtain ⟨N_prng⟩ := flatStep1IdsUnit E (lawful_prngG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_prngG (nAns_out := 2 ^ 17) ⟨3, by decide⟩ 1024 8 2 0 0
      N_in hRel hnF8B hnF8H (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPrng; decide) hCap5) hPrng0 hAns217 hqLe (by decide) le_rfl
      hcRat (by unfold sessPhaseTimeStd; exact le_rfl) hSpec
    obtain ⟨B_ram, hQB, hWithin, hDeq⟩ := flatCloseSmallNode E (PrngG Pt) prngAnsBudget
      sessQueryMaxPrng (min (2 + 2 * q) (q + 3)) (D_H := D_H) N_prng (lawful_prngG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_prngG sigmaAppend_prngG (fun _ _ => le_rfl)
      (by unfold sessQueryMaxPrng; decide) (by omega) hqOut (by rw [h0Rat3]; exact h3Rat)
      (by decide) (by decide) (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hPath; omega)
    exact ⟨_, B_ram, AdvEq.refl _,
      isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp at h ⊢) le_rfl, hWithin, hDeq⟩
  have stepFsNode : ∀ {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
      [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
      {ansG_in : G_in.Domain → ℕ} {qPredIn : G_in.Domain → Prop}
      {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
      (k_io : ℕ) {c_reloc extraBits tB : ℕ} {R_op : OracleRAMTransducer}
      {A_sem : PrefixCtx × St → Unit → OracleComp (unifSpec + G_in) Bool},
      FlatSessChainNodeHonest E G_in ansG_in (sessQueryMaxF8 ℓ nIO) qPredIn Unit 0 ansPredIn 3 q
        (0 + ratchetCostBudgetN q (qep + 1) + ratchetCostBudgetN q (qep + 1)) 4438 35
        extraBits A_sem →
      relocTransducer1BitsTight R_op ≤ c_reloc →
      k_io ≤ 1024 →
      tB ≤ 65536 * ratchetCostBudgetN q (qep + 1) + 8 * 2 ^ 40 * (q + 3) ^ 2 +
        2 ^ 24 * (q + 2) * (ℓ + 1) + k_io * (q + 1) * (nIO + 1) + 1024 →
      SessAdv1Spec ℓ Pt G_in (FsG Pt ℓ) ansG_in (sessQueryMaxF8 ℓ nIO)
        (sessFsAnsCap ℓ q nIO) (sessQueryMaxFs ℓ nIO)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w nIO q (fsQ q)
        (ratchetCostBudgetN q (qep + 1)) tB E.P_args.impl R_op qPredIn (sessFsQPred ℓ nIO)
        ansPredIn (sessPrimAllCapBudget ℓ) →
      Nonempty (FlatSessChainNode E (FsG Pt ℓ) (sessFsAnsCap ℓ q nIO) (sessQueryMaxFs ℓ nIO)
        (sessFsQPred ℓ nIO) Unit 0 4 (fsQ q) (3 * ratchetCostBudgetN q (qep + 1)) 6840 52
        (extraBits + c_reloc + 167000)
        (fun y () => runAdv E.P_args (FsG Pt ℓ) (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) ()
          w q (fsQ q) (ratchetCostBudgetN q (qep + 1)) R_op (A_sem y) ((y.1.1, y.1.2.1), ()))) := by
    intro _ _ _ _ _ _ _ _ k_io _ _ _ _ _ N_in hRel hkIO htB hSpec
    obtain ⟨N_fs⟩ := flatStep1IdsUnit E (lawful_fsG_domain Pt ℓ E.hLawPt) hNEFs
      (nAns_out := sessFsAnsMax ℓ q nIO) ⟨3, by decide⟩ k_io 8 2 2 2
      N_in hRel hnF8B hnF8H (fun gq _ _ => sessFsAnsCap_le_max ℓ q nIO gq) hTotFs
      hnFsH hnAnsFsH hqLe (by clear * - hkIO; omega) le_rfl hcRat htB hSpec
    rw [h0Rat3] at N_fs
    exact ⟨N_fs.mono le_rfl (by clear * - hkIO; omega) le_rfl le_rfl⟩
  have closePtPrf : ∀ {d q_chal c_acc nIOC quadC extraBits : ℕ}
      {D : PrefixCtx × St → OracleComp (unifSpec + PtPrfG Pt) Bool},
      FlatSessChainNode E (PtPrfG Pt) ptPrfAnsBudget sessQueryMaxPtPrf (fun _ => True)
        Unit 0 d q_chal c_acc nIOC quadC extraBits (fun y () => D y) →
      q_chal ≤ q + 1 → c_acc ≤ 3 * sessionCostSum ℓ qep qInst →
      nIOC ≤ 16050 → quadC ≤ 72 → D_base + extraBits + 1407300 ≤ D_H →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).extractPrf (prefixPrfAvg oa_ram D) := by
    intro _ _ _ _ _ _ _ N hqC hcA hnI hqd hDT
    obtain ⟨B_ram, _, hWithin, hDeq⟩ := flatCloseSmallNode E (PtPrfG Pt) ptPrfAnsBudget
      sessQueryMaxPtPrf (q + 1) N (lawful_ptPrfG_domain Pt E.hLawPt) shortAnsNonemptyAt_ptPrfG
      sigmaAppend_ptPrfG (fun _ _ => le_rfl) (by unfold sessQueryMaxPtPrf; decide) (by omega)
      hqC hcA hnI hqd hDT
    exact ⟨_, B_ram, AdvEq.refl _, hWithin, hDeq⟩
  have closeHiddenSalt : ∀ (t : ℕ) (tL : Option ℕ) (htLt : t < qep + 3)
      (hAdm : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))),
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).cka
        (prefixAdvAvg oa_ram fun y => (M y).B_cka tL t ((M y).challSimDF ((M y).simDeliverForge (refuseCorrB0 (A_sm_ram y))))) ∧
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).prng
        (prefixAdvAvg oa_ram fun y => (M y).B_prng tL t ((M y).challSimDF ((M y).simDeliverForge (refuseCorrB0 (A_sm_ram y))))) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (min (2 * q) (q + 2))
          (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
            D_H q (c_pref + sessionPrimCap ℓ qep qInst))
          (fun y => (M y).fs) (fun stage la y =>
            (M y).B_fs stage la j tL t ((M y).challSimDF ((M y).simDeliverForge (refuseCorrB0 (A_sm_ram y))))) := by
    intro t tL htLt hAdm
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · exact stepCloseCka (N_challDF.toHonest _) (C.h_B_cka tL t htLt hAdm) le_rfl
        (by clear * - hMaxDelForge; omega) (hSpecs.B_cka tL t htLt hAdm)
    · exact stepClosePrng (N_challDF.toHonest _) (C.h_B_prng tL t htLt hAdm) le_rfl
        (by clear * - hMaxDelForge; omega) (hSpecs.B_prng tL t htLt hAdm)
    · have hjLt := Finset.mem_range.mp hj
      exact flatChainFsSlotAuth E C hSpecs
        (fun stage la => stepFsNode 1024 (N_challDF.toHonest _)
          (C.h_B_fs stage la j tL t hjLt htLt hAdm) le_rfl
          (by unfold sessPhaseTimeStd; exact le_rfl) (hSpecs.B_fs stage la j tL t hjLt htLt hAdm))
        (by clear * - hMaxDelForge; omega)
  have closeEpochCoin : ∀ {c_r : ℕ} {R_ep : OracleRAMTransducer},
      relocTransducer1BitsCoinTight R_ep ≤ c_r → c_r ≤ C.maxPathReloc →
      SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => sessionGameAnsBound ℓ qep n) nIO
        ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w nIO q
        (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) nIO)
        R_ep (fun _ => True)
        (Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile.SessHonestAns
          (Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessRefuseCtCap ℓ) w)
        (sessPrimAllCapBudget ℓ) →
      (sessMPrimLeafPredsEqOn ℓ Pt MP w (sessionTimeH ℓ qep qInst T_ki n)
        D_H q (c_pref + sessionPrimCap ℓ qep qInst)).chainPrg
        (prefixPrgAvg oa_ram fun y rc => runCoin E.P_args (gameOf (SessG ℓ))
          ((defaultIdKey, defaultIdKey), rc) () w q (ratchetCostBudgetN q (qep + 1))
          R_ep (fun () => refuseCorrB0 (A_sm_ram y)) ((y.1.1, y.1.2.1), rc)) := by
    intro _ _ hRel hPath hSpec
    obtain ⟨B_ram, hWithin, hDeq⟩ := flatCloseCoin1IdsRc E (D_H := D_H) ⟨1, by decide⟩ N_ref
      hRel hnRedB hnRed4 hqLe hcRat (by omega) (by decide) (by decide) hSpec
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hPath; omega)
    exact ⟨B_ram, hWithin, hDeq⟩
  refine
    { fig8Auth := fun tL htL => ?_
      fig8Priv := fun i hi => ?_
      hiddenSalt2 := fun t ht => closeHiddenSalt t (some (t - 2)) (by have := Finset.mem_Ico.mp ht; omega) (Or.inl ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSalt3 := fun t ht => closeHiddenSalt t (some (t - 3)) (by have := Finset.mem_Ico.mp ht; omega) (Or.inr ⟨(Finset.mem_Ico.mp ht).1, rfl⟩)
      hiddenSaltU := fun tL htL par _ => ?_
      epoch0 := closeEpochCoin C.h_epoch0Red (by clear * - hMaxEpoch; omega) hSpecs.epoch0Red
      uniformStart := closeEpochCoin C.h_uniformStartRed (by clear * - hMaxEpoch; omega) hSpecs.uniformStartRed
      spkLeak := ?_
      spkLeakU := ?_
      hop2Prg := fun j hj => ?_
      hop2Prf := fun j hj => ?_ }
  · -- fig8Auth
    refine ⟨?_, fun t ht => ⟨?_, fun j hj => ?_⟩⟩
    · exact stepCloseCka (N_challF8.toHonest _) (C.h_redCKAAuth tL htL) (by omega)
        (by clear * - hMaxFig8Auth; omega) (hSpecs.redCKAAuth tL htL)
    · exact stepClosePrng (N_challF8.toHonest _) (C.h_redPRNGAuth tL t htL ht) le_rfl
        (by clear * - hMaxFig8Auth; omega) (hSpecs.redPRNGAuth tL t htL ht)
    · have hjLe : j ≤ q := by have := Finset.mem_range.mp hj; omega
      exact flatChainFsSlotAuth E C hSpecs
        (fun stage la => stepFsNode 930 (N_challF8.toHonest _)
          (C.h_redFSAuth stage la j tL t htL ht hjLe) (by decide)
          (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.redFSAuth stage la j tL t htL ht hjLe))
        (by clear * - hMaxFig8Auth; omega)
  · -- fig8Priv
    have hiLt : i < qep + 2 := by have := Finset.mem_range.mp hi; omega
    obtain ⟨N_priv⟩ := flatStep1IdsUnit E (lawful_fig8G_domain Pt ℓ E.hLawPt) hNEF8
      (nAns_out := sessFig8AnsMax ℓ q nIO) ⟨2, by decide⟩ 700 8 2 2 2
      (N_simF8.toHonest _) (C.h_privRedB i hiLt) hnF8B hnF8H
      (fun gq _ _ => sessFig8AnsCap_le_max ℓ q nIO gq) hTotF8 hnF8H hnAnsF8H hqLe
      (by decide) le_rfl hcRat (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.privRedB i hiLt)
    refine ⟨fun tL htL => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact stepCloseCka (N_priv.toHonest _) (C.h_redCKAPriv tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redCKAPriv tL i hiLt htL)
    · exact stepCloseCka (N_priv.toHonest _) (C.h_redCKAPrivU tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redCKAPrivU tL i hiLt htL)
    · exact stepClosePrng (N_priv.toHonest _) (C.h_redPRNGPriv tL i hiLt htL) (by omega)
        (by clear * - hMaxFig8Priv; omega) (hSpecs.redPRNGPriv tL i hiLt htL)
    · obtain ⟨N_fs⟩ := stepFsNode 930 (N_priv.toHonest _) (C.h_redFSPriv i hiLt) (by decide)
        (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.redFSPriv i hiLt)
      exact flatChainFsPriv E C hSpecs N_fs (by clear * - hMaxFig8Priv; omega)
    · obtain ⟨N_fsC⟩ := stepFsNode 930 (N_priv.toHonest _) (C.h_redFSPrivCoin i hiLt) (by decide)
        (by unfold sessPhaseTimeK; exact le_rfl) (hSpecs.redFSPrivCoin i hiLt)
      exact flatChainFsPriv E C hSpecs N_fsC (by clear * - hMaxFig8Priv; omega)
  · -- hiddenSaltU
    refine ⟨?_, fun t ht => ⟨?_, fun j hj => ?_⟩⟩
    · exact stepCloseCka (N_challDF.toHonest _) (C.h_B_cka_u tL par htL) le_rfl
        (by clear * - hMaxDelForge; omega) (hSpecs.B_cka_u tL par htL)
    · exact stepClosePrng (N_challDF.toHonest _) (C.h_B_prng_u tL par t htL ht) le_rfl
        (by clear * - hMaxDelForge; omega) (hSpecs.B_prng_u tL par t htL ht)
    · have hjLt := Finset.mem_range.mp hj
      exact flatChainFsSlotAuth E C hSpecs
        (fun stage la => stepFsNode 1024 (N_challDF.toHonest _)
          (C.h_B_fs_u stage la j tL par t htL ht hjLt) le_rfl
          (by unfold sessPhaseTimeStd; exact le_rfl) (hSpecs.B_fs_u stage la j tL par t htL ht hjLt))
        (by clear * - hMaxDelForge; omega)
  · -- spkLeak
    obtain ⟨N_spk⟩ := flatStep1IdsSeed E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) ⟨0, by decide⟩ (N₀.toHonest _) C.h_spkLeakRed
      hnRedB hnRed1 (fun _ _ _ => le_rfl) (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 hqLe hcSpk hSpecs.spkLeakRed
    exact closePtPrf N_spk le_rfl (by omega) (by decide) (by decide)
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hMaxSpk; omega)
  · -- spkLeakU
    obtain ⟨G_geom, _, _, hBuf⟩ := sessionChainGeom_of_widthOK E.hWin E.hℓ E.hqInst E.hW
    have hw0 : 0 < w := pos_of_ramWordWindow E.hWin
    obtain ⟨hSlot768, _, _⟩ := hBuf 768 (le_bufBound_of_le_768_f le_rfl)
    have hSM := sessionStageIn_fits_and_small G_geom hSlot768
    obtain ⟨hFitsSlot, hSmallSlot⟩ := hSM.2.2.2.1 ⟨0, by decide⟩
    obtain ⟨hFitsConst, hSmallConst⟩ := hSM.1 1 (by decide)
    obtain ⟨N_spk1⟩ := flatChainStep1 E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := BitVec 256) (outInLen := 256)
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () ⟨0, by decide⟩ 1024 8 1 0 0
      (fun o x => (((E.ctxOf o).1, (E.ctxOf o).2.1), x)) (fun ctx x => ((ctx.1, ctx.2.1), x))
      (fun p hp x => by rw [E.hJ_ctx p hp]) (.ctxPlusSlot 512 (upGQSlot w E.slotW 1) 256) .unitAIn
      (N₀.toHonest _) C.h_spkLeakRed hnRedB hnRed1 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5) hPtPrf0 hAns217 hqLe
      (by decide) le_rfl hcSpk (by unfold sessPhaseTimeStd; exact le_rfl) hFitsSlot hSmallSlot
      (by dsimp [stageInCodeLen]; decide) (by dsimp [stageInStepBound]; decide)
      (fun o x c hInit hx => by
        have h768 := E.hInitP0_ctx o _ _ hInit.1
        rw [← encode_prefixCtx_length (E.ctxOf o)] at h768
        dsimp only [stageInBits]; rw [unpackWords_ctx512_of_ctx768 hw0 h768, hx]; rfl)
      (fun o x => sessionDynIn_len_bv256 ((E.ctxOf o).1, (E.ctxOf o).2.1) x)
      (by decide) hSpecs.spkLeakRed
    obtain ⟨N_spk2⟩ := flatChainStep1 E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) (outIn := Unit) (outInLen := 0)
      () (0 : BitVec 256) ⟨1, by decide⟩ 1024 8 0 0 0
      (fun _ () => ()) (fun _ () => ()) (fun _ _ () => rfl) (.constBits []) (.slotAIn 256)
      (N_spk1.toHonest _) C.h_spkLeakRedU
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCaps.2.2.2.2.2.2.1) hPtPrf0
      (fun _ _ _ => le_rfl) (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5)
      hPtPrf0 hAns217 (by omega) (by decide) le_rfl hcSpU (by unfold sessPhaseTimeStd; exact le_rfl)
      hFitsConst hSmallConst (by rw [stageInCodeLen, packBits_nil]; decide)
      (by rw [stageInStepBound, packBits_nil]; decide)
      (fun _ () _ _ _ => rfl) (fun _ () => by rw [encode_unit_length]; decide)
      (by decide) hSpecs.spkLeakRedU
    exact closePtPrf N_spk2 le_rfl (by omega) (by decide) (by decide)
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hMaxSpk; omega)
  · -- hop2Prg
    have hjLt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    obtain ⟨B_ram, hWithin, hDeq⟩ := flatCloseCoin1IdsSeedRc E (D_H := D_H) ⟨0, by decide⟩
      (N₀.toHonest _) (C.h_hop2PrgRedK j hjLt) hnRedB hnRed4 hqLe hcSpk (by omega)
      (by decide) (by decide) (hSpecs.hop2PrgRedK j hjLt)
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hMaxSpk; omega)
    exact ⟨B_ram, hWithin, hDeq⟩
  · -- hop2Prf
    have hjLt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    obtain ⟨N_prf⟩ := flatStep1IdsSeed E (lawful_ptPrfG_domain Pt E.hLawPt)
      shortAnsNonemptyAt_ptPrfG (nAns_out := 2 ^ 17) ⟨0, by decide⟩ (N₀.toHonest _)
      (C.h_hop2PrfRedK j hjLt) hnRedB hnRed1 (fun _ _ _ => le_rfl)
      (le_trans (by unfold sessQueryMaxPtPrf; decide) hCap5) hPtPrf0 hAns217 hqLe hcSpk
      (hSpecs.hop2PrfRedK j hjLt)
    exact closePtPrf N_prf (by omega) (by omega) (by decide) (by decide)
      (by dsimp only [D_H]; unfold flatSessChainGlue; clear * - hMaxSpk; omega)

end Full35LeafFlatAssembly

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly
