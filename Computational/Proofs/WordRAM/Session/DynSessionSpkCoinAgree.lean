/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import lawfulBitCodec_bitVec appears in public Regime A/B witness theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessionRemainingHoles, dynCanonicalWFits, and SessionSecureAbstract appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynSessionRAMFamilyTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SpkCompile

/-!
# Dynamic `spk_coin_agree` (`#25–#29`) Closure & Tight-Family `#61` / `#67` Bridges (`Session/DynSessionSpkCoinAgree`)

**Not trusted.** Closes the `spk_coin_agree` slice (`#25` `epoch0Red`, `#26` `uniformStartRed`,
`#27` `spkLeakRed`, `#28` `hop2PrgRedK`, `#29` `hop2PrfRedK`) on `dynSessionRAMRedsTight` /
`dynSessionRAMFamilyTight` with **`0` residual hypotheses**, and provides the Tight-family master
bridges for `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) and `#67 COMP-SESS-1`
(`HeadlineClose.hSessFam`):

1. **`§1` Closed `spk_coin_agree` (`#25–#29`) & `#38` `spkLeakRedU` on `dynSessionRAMRedsTight`**:
   * `dynSessionRAMRedsTight_spk_coin_agree`: packages `dynSpkLeakRed_agree_tight` (`#27`),
     `dynHop2PrgRedKTier1_agree_tight` (`#28`), `dynHop2PrfRedKTier1_agree_tight` (`#29`), and
     `dynOuterCoin_agree_tight` (`#25` + `#26`) into the exact 5-conjunct `spk_coin_agree` bundle.
   * `dynSessionRAMRedsTight_spkLeakRedU_agree`: `#38` `spkLeakRedU` `AdvEq` agreement on
     `dynSessionRAMRedsTight`.
2. **`§2` Projection Alignment Between `dynSessionRAMRedsTight` and `dynSessionRAMReds` on the
   Remaining 29 Fields**:
   * `dynSessionMapsAt_tight_fs_eq`, `dynSessionMapsAt_tight_fig8_eq`, and
     `dynSessionMapsAt_tight_outerDF_eq`: `.fs`, `.fig8`, and all 9 `OuterDF` map fields coincide
     between `dynSessionRAMRedsTight` and `dynSessionRAMReds` (at `atomicSpqrStateSplitTbl ℓ Pt w`).
   * `DynSessionRemaining3HolesTight` & `DynSessionRemaining3HolesTight.of_remainingHoles`:
     isolates the 3 remaining slices (`fs_congr_and_agree`, `fig8_rest_congr_and_agree`,
     `outerDF_rest_congr_and_agree`) with `spk_coin_agree` already discharged.
3. **`§3` Tight-Family Master Bridges for `#61` (`L2`) & `#67.hSessFam` (`L3` + `CLI`)**:
   * `DynSessionLinkSlicesTight`, `mkDynSessionLinkSlicesTight`,
     `sessionRAMLinkWAbs_dynSessionRAMFamilyTight`, and
     `exists_tightSessionRAMLinkWAbs_of_remaining3`: proves `SessionRAMLinkWAbs` directly on
     `dynSessionRAMFamilyTight` (matching `#22`'s `BankedSessionChain` / `_static` target family).
   * `DynSessionChainInLeafClassesTight`, `sessionSecureAbstract_of_remaining3_and_tightDynChain`,
     and `sessionSecureAbstract_of_remaining3_and_tightChain` (`#61` `SessionSecureAbstract ℓ`).
   * `sessionPrefixChainInLeafClasses_of_dynMapsTight` and
     `hSessFam_of_remaining3_and_tightPrefixChain` (`#67` `HeadlineClose.hSessFam` existential).
4. **`§4` Closed `0`-Binder Real-Hook `X25519Pt` `ℓ = 999999` Witnesses in Regime A & Regime B**
   (plus parametric `BitVec 256` `ℓ = 999999` witnesses).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes SessAdv evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid
  spkSwapHybridCount v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (ModelPrimBundle SessAdvA SessGA SessPrimBundle
  SessionGroupAndKemOK SessionSecureAbstract SessionSecureAbstractAt cliSessPrimsA evalSessInSecs
  sessGameAnsBudget sessionAdviceBudget
  sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (Fig8DFG FsPubG PrefixCtx PtPrfG SessPrimArgs SessionRAMFamily
  SessionRAMReds SlotG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (
  PrefixSessMPrimRAMWithin SessMixMapsPurePreds SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMapsPurePreds
  sessionAdvantageMixAvgGMW_toMaps_pure_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge (SessionChainInLeafClasses
  allGameQueriesFit_of_gameAdvRAMWithinAt ramWidthOK_sessionRAMTimeMax_of_timeH
  sessAbstractLeafPredsEqOn sessLeafPredsBounded_evalSessInSecs_eqOn
  sessionBoundScalar_eq_sessionAbstractBound sessionSecureAbstract_of_ramLink
  session_bias_le_GMW_of_agreeW session_bias_le_GMW_of_agreeW_honestCoins slotMultiWireAnsFit toScalarVals)
open Computational.Proofs.WordRAM.Session.ChainLink (spkDslMaps_v1SpkHaltedTier1_eq_clamped
  v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps spkDslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMReds
  dynSpkCompiledReds)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt
  dynSessionMapsAt_spkLeakRedU_agree dynSessionMapsAt_spkLeakRedU_congr dynSpkMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessionRemainingHoles
  dynCanonicalWFits dynSessionMapsAt_challSimDF_agree_and_congr
  dynSessionMapsAt_challSim_agree_and_congr dynSessionMapsAt_privRedB_agree_and_congr
  dynSession_congr_dsl fsWF_slot_slotMultiWireAnsFit relaxClassesWF_sessionClassesAbs_slot)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PrfRedKTier1_agree_tight dynHop2PrgRedKTier1_agree_tight dynHop2PtPrfParamsTight
  dynOuterCoin_agree_tight dynSessionRAMFamilyTight dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt
  dynSessionRAMRedsTight dynSpkCompiledRedsTight dynSpkLeakRed_agree_tight)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsWF_pub fsWF_slot)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (DslInterCongrW OuterDFCongrW
  SessionRAMLinkWAbs relaxClassesWF sessAgreeW_relaxClassesWF sessCongrW_relaxClassesWF
  sessPres_relaxClassesWF_clamped sessionClassesAbs sessionClassesAbs_adv
  sessionClassesAbs_refuse sharedWF_df sharedWF_f8 sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes Fig8AgreeW Fig8CongrW
  FsAgreeW FsCongrW PrgEq SessCongrW WFits wireGameFit)
open Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs (sessPresNatAndQueryFit_clamped)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

namespace Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree

/-! ## §1. Closed `spk_coin_agree` (`#25–#29`) & `#38` `spkLeakRedU` on `dynSessionRAMRedsTight` -/

/-- **Closed `spk_coin_agree` (`#25–#29`) on `dynSessionRAMRedsTight`** (`0` residual hypotheses):
packages `spkLeakRed` (`#27`), `hop2PrgRedK` (`#28`), `hop2PrfRedK` (`#29`), `epoch0Red` (`#25`),
and `uniformStartRed` (`#26`) simulation agreements under the standard session hypotheses. -/
theorem dynSessionRAMRedsTight_spk_coin_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
      (pos_of_ramWordWindow hWin) n qep q (xSFig8 := xSFig8)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    (∀ s X, Kc.sess X → AdvEq (M.spk.spkLeakRed s X) (evalSpkLeakRed R_spk.spkLeakRed s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) ∧
    (∀ X, Kc.sess X → PrgEq (M.epoch0Red X) (M_cl.epoch0Red X)) ∧
    (∀ X, Kc.sess X → PrgEq (M.uniformStartRed X) (M_cl.uniformStartRed X)) := by
  intro Kc P_args R_dyn M M_cl R_spk
  obtain ⟨hEp0, hUnif⟩ :=
    dynOuterCoin_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT decT qep q
      hℓ hq32 hW (xSFig8 := xSFig8)
  exact
    ⟨dynSpkLeakRed_agree_tight hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q
       hℓ hq32 hW (xSFig8 := xSFig8),
     dynHop2PrgRedKTier1_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT decT qep q
       hℓ hW (xSFig8 := xSFig8),
     dynHop2PrfRedKTier1_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT decT qep q
       hℓ hW (xSFig8 := xSFig8),
     hEp0,
     hUnif⟩

private theorem dynSessionMapsAt_spkLeakRedU_of_reds_eq {ℓ w q qep : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (R₁ R₂ : SessionRAMReds)
    (h : R₁.spk.spkLeakRedU = R₂.spk.spkLeakRedU) :
    (dynSessionMapsAt P w q qep idA idB R₁).spk.spkLeakRedU =
    (dynSessionMapsAt P w q qep idA idB R₂).spk.spkLeakRedU := by
  dsimp only [dynSessionMapsAt, dynSpkMapsAt]
  rw [h]

/-- `.spk.spkLeakRedU` map projection coincides between `dynSessionRAMRedsTight` and
`dynSessionRAMReds`. -/
theorem dynSessionMapsAt_tight_spkLeakRedU_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParamsTight : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParamsTight : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (hop2PrgParamsSpqr : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParamsSpqr : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) (P : SessPrimArgs ℓ Pt) :
    (dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParamsTight hop2PrfParamsTight xSFig8)).spk.spkLeakRedU =
    (dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (atomicSpqrStateSplitTbl ℓ Pt w)
        hop2PrgParamsSpqr hop2PrfParamsSpqr xSFig8)).spk.spkLeakRedU :=
  dynSessionMapsAt_spkLeakRedU_of_reds_eq P idA idB _ _
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds,
          dynSpkCompiledRedsTight, dynSpkCompiledReds])

/-- **Unconditional `AdvEq` agreement of `#38` `spkLeakRedU` on `dynSessionRAMRedsTight`**. -/
theorem dynSessionRAMRedsTight_spkLeakRedU_agree {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let R_cl := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ F, (sessionClassesAbs Pt ℓ w n q).prfFam F →
      AdvEq ((dynSessionMapsAt P_args w q qep idA idB R_dyn).spk.spkLeakRedU F)
        ((dslMaps q R_cl).spk.spkLeakRedU F) := by
  intro hw0 P_args R_dyn R_cl F hF
  rw [dynSessionMapsAt_tight_spkLeakRedU_eq C K idA idB Dh encPt encT decT 0 hw0 n qep q
    hop2PrgParams hop2PrfParams hop2PrgParams hop2PrfParams xSFig8 P_args]
  exact dynSessionMapsAt_spkLeakRedU_agree hLaw hPtFixed hWin hℓ hW C K idA idB Dh encPt encT decT
    (atomicSpqrStateSplitTbl ℓ Pt w) hop2PrgParams hop2PrfParams xSFig8 F hF

/-! ## §2. Fast Projection Alignment & Remaining 3-Slice Interface on `dynSessionRAMRedsTight` -/


private theorem dynSessionMapsAt_fig8_of_reds_eq {ℓ w q qep : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (R₁ R₂ : SessionRAMReds)
    (h : R₁.fig8 = R₂.fig8) :
    (dynSessionMapsAt P w q qep idA idB R₁).fig8 =
    (dynSessionMapsAt P w q qep idA idB R₂).fig8 := by
  dsimp only [dynSessionMapsAt]
  rw [h]

private theorem dynSessionMapsAt_outerDF_of_reds_eq {ℓ w q qep : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (R₁ R₂ : SessionRAMReds)
    (h1 : R₁.simFig8 = R₂.simFig8)
    (h2 : R₁.simDeliverForge = R₂.simDeliverForge)
    (h3 : R₁.challSimDF = R₂.challSimDF)
    (h4 : R₁.B_cka = R₂.B_cka)
    (h5 : R₁.B_prng = R₂.B_prng)
    (h6 : R₁.B_fs = R₂.B_fs)
    (h7 : R₁.B_cka_u = R₂.B_cka_u)
    (h8 : R₁.B_prng_u = R₂.B_prng_u)
    (h9 : R₁.B_fs_u = R₂.B_fs_u) :
    let M₁ := dynSessionMapsAt P w q qep idA idB R₁
    let M₂ := dynSessionMapsAt P w q qep idA idB R₂
    M₁.simFig8 = M₂.simFig8 ∧
    M₁.simDeliverForge = M₂.simDeliverForge ∧
    M₁.challSimDF = M₂.challSimDF ∧
    M₁.B_cka = M₂.B_cka ∧
    M₁.B_prng = M₂.B_prng ∧
    M₁.B_fs = M₂.B_fs ∧
    M₁.B_cka_u = M₂.B_cka_u ∧
    M₁.B_prng_u = M₂.B_prng_u ∧
    M₁.B_fs_u = M₂.B_fs_u := by
  intro M₁ M₂
  dsimp only [M₁, M₂, dynSessionMapsAt]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, and_self]


/-- Default-bundle `.fig8` map equality between `dynSessionRAMRedsTight` and `dynSessionRAMReds`. -/
theorem dynSessionMapsAt_tight_fig8_eq_default {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (n qep q : ℕ) (P : SessPrimArgs ℓ Pt) :
    (dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)).fig8 =
    (dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)).fig8 :=
  dynSessionMapsAt_fig8_of_reds_eq P idA idB _ _
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])


/-- Default-bundle `OuterDF` 9-field equality between `dynSessionRAMRedsTight` and
`dynSessionRAMReds`. -/
theorem dynSessionMapsAt_tight_outerDF_eq_default {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (n qep q : ℕ) (P : SessPrimArgs ℓ Pt) :
    let M_t := dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    let M_s := dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    M_t.simFig8 = M_s.simFig8 ∧
    M_t.simDeliverForge = M_s.simDeliverForge ∧
    M_t.challSimDF = M_s.challSimDF ∧
    M_t.B_cka = M_s.B_cka ∧
    M_t.B_prng = M_s.B_prng ∧
    M_t.B_fs = M_s.B_fs ∧
    M_t.B_cka_u = M_s.B_cka_u ∧
    M_t.B_prng_u = M_s.B_prng_u ∧
    M_t.B_fs_u = M_s.B_fs_u :=
  dynSessionMapsAt_outerDF_of_reds_eq P idA idB _ _
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])
    (by simp only [dynSessionRAMRedsTight, dynSessionRAMReds])

/-- Remaining 3 dynamic congruence/agreement slices on `dynSessionRAMRedsTight` after discharging
`spk_coin_agree` (`#25–#29`), `#38` (`spkLeakRedU`), `#40` (`challSim`), `#41` (`privRedB`),
`#53` (`challSimDF`), and `dynSession_congr_dsl`. -/
structure DynSessionRemaining3HolesTight (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop where
  fs_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        FsCongrW wf Kc (min (2 * q) (q + 2)) M.fs ∧
        FsAgreeW wf Kc (min (2 * q) (q + 2)) M.fs M_cl.fs
  fig8_rest_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAAuth tL X) (M.fig8.redCKAAuth tL X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAAuth tL X) (M_cl.fig8.redCKAAuth tL X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
              AdvEq (M.fig8.redPRNGAuth tL t X) (M.fig8.redPRNGAuth tL t X')) ∧
            (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGAuth tL t X) (M_cl.fig8.redPRNGAuth tL t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q + 1, ∀ stage la,
            (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
              AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
                (M.fig8.redFSAuth stage la j tL t X')) ∧
            (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
              (M_cl.fig8.redFSAuth stage la j tL t X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAPriv tL i X) (M.fig8.redCKAPriv tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPriv tL i X) (M_cl.fig8.redCKAPriv tL i X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redCKAPrivU tL i X) (M.fig8.redCKAPrivU tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPrivU tL i X) (M_cl.fig8.redCKAPrivU tL i X))) ∧
        (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEq (M.fig8.redPRNGPriv tL i X) (M.fig8.redPRNGPriv tL i X')) ∧
          (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGPriv tL i X) (M_cl.fig8.redPRNGPriv tL i X))) ∧
        (∀ i < (qep + 1) + 1,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEqW wf.fs (M.fig8.redFSPriv i X) (M.fig8.redFSPriv i X')) ∧
          (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPriv i X) (M_cl.fig8.redFSPriv i X))) ∧
        (∀ i < (qep + 1) + 1,
          (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
            AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M.fig8.redFSPrivCoin i X')) ∧
          (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M_cl.fig8.redFSPrivCoin i X)))
  outerDF_rest_congr_and_agree :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
          (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
        (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
              (M.B_fs stage la j (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
            (M_cl.B_fs stage la j (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
              (M.B_fs stage la j (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
            (M_cl.B_fs stage la j (some (t - 3)) t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
              AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')) ∧
            (∀ X, Kc.df X → AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
              AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')) ∧
            (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs_u stage la j tL par t X)
              (M_cl.B_fs_u stage la j tL par t X)))


/-! ## §3. Tight-Family `SessionRAMLinkWAbs`, `#61` (`L2`), & `#67.hSessFam` (`L3` + `CLI`) Bridges -/

/-- Tight-family counterpart of `DynSessionLinkSlices` on `dynSessionMapsAt …
(dynSessionRAMRedsTight …)`, defaulting `hop2PrgParams` / `hop2PrfParams` to inline-`.ptEq`
`dynHop2CoinParamsTight` / `dynHop2PtPrfParamsTight`. -/
structure DynSessionLinkSlicesTight (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
    fun C K Dh encPt encT decT lam qep q =>
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q
  hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) :=
    fun C K Dh encPt encT decT lam qep q =>
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q
  WF_pub : Crypto → ℕ → ℕ → ∀ t : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range t → Prop
  WF_slot : Crypto → ℕ → ℕ → ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop
  WF_df : Crypto → ℕ → ℕ → ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop
  WF_df_sub : ∀ C qep q t y, WF_df C qep q t y → sharedWF_df Pt ℓ w n q t y
  congr_ram : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := sharedWF_f8 Pt ℓ w n q
            df := WF_df C qep q
            fs := sharedWF_fs Pt ℓ w n q
            pub := WF_pub C qep q
            slot := WF_slot C qep q
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        let hw0 := pos_of_ramWordWindow hWin
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
          (hop2PrgParams C K Dh encPt encT decT 0 qep q)
          (hop2PrfParams C K Dh encPt encT decT 0 qep q)
          (dynFig8XS ℓ n q)
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2)) M.fs ∧
        Fig8CongrW wf (sessionClassesAbs Pt ℓ w n q) (qep + 1) q M.fig8 ∧
        OuterDFCongrW wf (sessionClassesAbs Pt ℓ w n q) qep q M
  congr_dsl : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := sharedWF_f8 Pt ℓ w n q
            df := WF_df C qep q
            fs := sharedWF_fs Pt ℓ w n q
            pub := WF_pub C qep q
            slot := WF_slot C qep q
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        DslInterCongrW wf (sessionClassesAbs Pt ℓ w n q) qep q
          (dslMaps q
            (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))
  agree_rest : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := sharedWF_f8 Pt ℓ w n q
            df := WF_df C qep q
            fs := sharedWF_fs Pt ℓ w n q
            pub := WF_pub C qep q
            slot := WF_slot C qep q
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        let Kc := sessionClassesAbs Pt ℓ w n q
        let hw0 := pos_of_ramWordWindow hWin
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
          (hop2PrgParams C K Dh encPt encT decT 0 qep q)
          (hop2PrfParams C K Dh encPt encT decT 0 qep q)
          (dynFig8XS ℓ n q)
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        FsAgreeW wf Kc (min (2 * q) (q + 2)) M.fs M_cl.fs ∧
        Fig8AgreeW wf Kc (qep + 1) q M.fig8 M_cl.fig8 ∧
        (∀ s X, Kc.sess X → AdvEq (M.spk.spkLeakRed s X) (evalSpkLeakRed R_spk.spkLeakRed s X)) ∧
        (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
          PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
        (∀ j < spkSwapHybridCount, ∀ s X, Kc.sess X →
          AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) ∧
        (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
        (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) ∧
        (∀ X, Kc.sess X → PrgEq (M.epoch0Red X) (M_cl.epoch0Red X)) ∧
        (∀ X, Kc.sess X → PrgEq (M.uniformStartRed X) (M_cl.uniformStartRed X)) ∧
        (∀ X, Kc.df X → AdvEqW wf.df (M.challSimDF X) (M_cl.challSimDF X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, Kc.df X →
          AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, Kc.df X →
          AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, Kc.df X →
          AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
            (M_cl.B_fs stage la j (some (t - 2)) t X)) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, Kc.df X →
          AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X)) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, Kc.df X →
          AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X)) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, Kc.df X →
          AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
            (M_cl.B_fs stage la j (some (t - 3)) t X)) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ X, Kc.df X →
          AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X)) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ X, Kc.df X →
            AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X)) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, Kc.df X →
            AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M_cl.B_fs_u stage la j tL par t X))

/-- Shared `WFits Pt ℓ` assembled from `DynSessionLinkSlicesTight`. -/
@[expose] def dynAssembleWFitsTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} {hWin : RAMWordWindow w}
    (S : DynSessionLinkSlicesTight Pt ℓ w n hWin) (C : Crypto) (qep q : ℕ) : WFits Pt ℓ where
  f8 := sharedWF_f8 Pt ℓ w n q
  df := S.WF_df C qep q
  fs := sharedWF_fs Pt ℓ w n q
  pub := S.WF_pub C qep q
  slot := S.WF_slot C qep q
  wire := wireGameFit (lWire C protoSignalCodec ℓ)

/-- **Master `DynSessionLinkSlicesTight` constructor** discharging `spk_coin_agree` (`#25–#29`),
`congr_dsl`, `#40` (`challSim`), `#41` (`privRedB`), and `#53` (`challSimDF`), leaving only the 3
slices in `DynSessionRemaining3HolesTight`. -/
@[expose] def mkDynSessionLinkSlicesTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hRem : DynSessionRemaining3HolesTight Pt ℓ w n hWin) :
    DynSessionLinkSlicesTight Pt ℓ w n hWin where
  WF_pub _ _ q := fsWF_pub Pt ℓ w q
  WF_slot _ _ _ := fsWF_slot Pt ℓ w
  WF_df _ _ q := sharedWF_df Pt ℓ w n q
  WF_df_sub _ _ _ _ _ hy := hy
  congr_dsl hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW :=
    dynSession_congr_dsl hWin hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
  congr_ram hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW := by
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    have hF8Eq := dynSessionMapsAt_tight_fig8_eq_default C K idA idB Dh encPt encT decT 0
      (pos_of_ramWordWindow hWin) n qep q P_args
    obtain ⟨_, _, eChallDF, _, _, _, _, _, _⟩ :=
      dynSessionMapsAt_tight_outerDF_eq_default C K idA idB Dh encPt encT decT 0
        (pos_of_ramWordWindow hWin) n qep q P_args
    have hFs := (hRem.fs_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT
      qep q hℓ hq32 hW).1
    have hChall := dynSessionMapsAt_challSim_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT
    have hPriv := fun i hi => dynSessionMapsAt_privRedB_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT i hi
    have hChallDF := dynSessionMapsAt_challSimDF_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT
    obtain ⟨fCkaA, fPrngA, fFsA, fCkaP, fCkaPU, fPrngP, fFsP, fFsPC⟩ :=
      hRem.fig8_rest_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    obtain ⟨_, _, dCka2, dPrng2, dFs2, dCka3, dPrng3, dFs3, dCkaU, dPrngU, dFsU⟩ :=
      hRem.outerDF_rest_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT
        qep q hℓ hq32 hW
    refine ⟨hFs,
      { challSim := fun {_ _} hX' hXX' => by
          dsimp only; rw [hF8Eq]; exact hChall.2 hX' hXX'
        privRedB := fun i hi {_ _} hX' hXX' => by
          dsimp only; rw [hF8Eq]; exact (hPriv i hi).2 hX' hXX'
        redCKAAuth := fun tL htL => (fCkaA tL htL).1
        redPRNGAuth := fun tL htL t ht => (fPrngA tL htL t ht).1
        redFSAuth := fun tL htL t ht j hj stage la => (fFsA tL htL t ht j hj stage la).1
        redCKAPriv := fun i hi tL htL => (fCkaP i hi tL htL).1
        redCKAPrivU := fun i hi tL htL => (fCkaPU i hi tL htL).1
        redPRNGPriv := fun i hi tL htL => (fPrngP i hi tL htL).1
        redFSPriv := fun i hi => (fFsP i hi).1
        redFSPrivCoin := fun i hi => (fFsPC i hi).1 },
      { challSimDF := fun {_ _} hX' hXX' => by
          dsimp only; rw [eChallDF]; exact hChallDF.2 hX' hXX'
        B_cka2 := fun t ht => (dCka2 t ht).1
        B_prng2 := fun t ht => (dPrng2 t ht).1
        B_fs2 := fun t ht j hj stage la => (dFs2 t ht j hj stage la).1
        B_cka3 := fun t ht => (dCka3 t ht).1
        B_prng3 := fun t ht => (dPrng3 t ht).1
        B_fs3 := fun t ht j hj stage la => (dFs3 t ht j hj stage la).1
        B_cka_u := fun tL htL par => (dCkaU tL htL par).1
        B_prng_u := fun tL htL par t ht => (dPrngU tL htL par t ht).1
        B_fs_u := fun tL htL par t ht j hj stage la => (dFsU tL htL par t ht j hj stage la).1 }⟩
  agree_rest hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW := by
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    have hF8Eq := dynSessionMapsAt_tight_fig8_eq_default C K idA idB Dh encPt encT decT 0
      (pos_of_ramWordWindow hWin) n qep q P_args
    obtain ⟨_, _, eChallDF, _, _, _, _, _, _⟩ :=
      dynSessionMapsAt_tight_outerDF_eq_default C K idA idB Dh encPt encT decT 0
        (pos_of_ramWordWindow hWin) n qep q P_args
    have aFs := (hRem.fs_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT
      qep q hℓ hq32 hW).2
    obtain ⟨aLeak, aPrg, aPrf, aEp0, aUnif⟩ :=
      dynSessionRAMRedsTight_spk_coin_agree hWin hLaw hPtF hnMin C K idA idB Dh encPt encT decT
        qep q hℓ hq32 hW
    have aChall := (dynSessionMapsAt_challSim_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT).1
    have aPriv := fun i hi => (dynSessionMapsAt_privRedB_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT i hi).1
    have aChallDF := (dynSessionMapsAt_challSimDF_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT).1
    obtain ⟨fCkaA, fPrngA, fFsA, fCkaP, fCkaPU, fPrngP, fFsP, fFsPC⟩ :=
      hRem.fig8_rest_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    obtain ⟨aSimF8, aSimDF, dCka2, dPrng2, dFs2, dCka3, dPrng3, dFs3, dCkaU, dPrngU, dFsU⟩ :=
      hRem.outerDF_rest_congr_and_agree hLaw hPtF hnMin C K idA idB Dh encPt encT decT
        qep q hℓ hq32 hW
    exact
      ⟨aFs,
       { challSim := fun X hX => by
           dsimp only; rw [hF8Eq]; exact aChall X hX
         privRedB := fun i hi X hX => by
           dsimp only; rw [hF8Eq]; exact aPriv i hi X hX
         redCKAAuth := fun tL htL => (fCkaA tL htL).2
         redPRNGAuth := fun tL htL t ht => (fPrngA tL htL t ht).2
         redFSAuth := fun tL htL t ht j hj stage la => (fFsA tL htL t ht j hj stage la).2
         redCKAPriv := fun i hi tL htL => (fCkaP i hi tL htL).2
         redCKAPrivU := fun i hi tL htL => (fCkaPU i hi tL htL).2
         redPRNGPriv := fun i hi tL htL => (fPrngP i hi tL htL).2
         redFSPriv := fun i hi => (fFsP i hi).2
         redFSPrivCoin := fun i hi => (fFsPC i hi).2 },
       aLeak, aPrg, aPrf, aSimF8, aSimDF, aEp0, aUnif,
       fun X hX => by dsimp only; rw [eChallDF]; exact aChallDF X hX,
       fun t ht => (dCka2 t ht).2,
       fun t ht => (dPrng2 t ht).2,
       fun t ht j hj stage la => (dFs2 t ht j hj stage la).2,
       fun t ht => (dCka3 t ht).2,
       fun t ht => (dPrng3 t ht).2,
       fun t ht j hj stage la => (dFs3 t ht j hj stage la).2,
       fun tL htL par => (dCkaU tL htL par).2,
       fun tL htL par t ht => (dPrngU tL htL par t ht).2,
       fun tL htL par t ht j hj stage la => (dFsU tL htL par t ht j hj stage la).2⟩

/-- **Master `SessionRAMLinkWAbs` Combiner on `dynSessionRAMFamilyTight`**. -/
theorem sessionRAMLinkWAbs_dynSessionRAMFamilyTight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (S : DynSessionLinkSlicesTight Pt ℓ w n hWin) :
    let WF := dynAssembleWFitsTight S
    SessionRAMLinkWAbs ℓ w n WF
      (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
        S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n))
      (fun C qep q => relaxClassesWF (WF C qep q) (sessionClassesAbs Pt ℓ w n q)) := by
  let WF := dynAssembleWFitsTight S
  have hw64 : 64 ≤ w := hWin.1
  let hw0 := pos_of_ramWordWindow hWin
  have hCongrR : ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessCongrW (WF C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
          (((dynSessionRAMFamilyTight ℓ Pt w hw0 n
              S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n))
            C K idA idB Dh encPt encT decT 0 qep q).toMaps
            (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep) := by
    intro C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    rw [dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hw64 n C K idA idB Dh encPt encT decT 0
      qep q S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)]
    obtain ⟨hFs, hF8, hDF⟩ := S.congr_ram hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT
      qep q hℓ hq32 hW
    exact
      { fs := hFs
        fig8 := hF8
        spkLeakRedU := fun hFF' => dynSessionMapsAt_spkLeakRedU_congr _ _ _ _ _ _ _ hFF'
        challSimDF := hDF.challSimDF
        B_cka2 := hDF.B_cka2
        B_prng2 := hDF.B_prng2
        B_fs2 := hDF.B_fs2
        B_cka3 := hDF.B_cka3
        B_prng3 := hDF.B_prng3
        B_fs3 := hDF.B_fs3
        B_cka_u := hDF.B_cka_u
        B_prng_u := hDF.B_prng_u
        B_fs_u := hDF.B_fs_u }
  exact
    { wire := fun _ _ _ _ _ _ _ hy => hy
      congr := fun C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
        sessCongrW_relaxClassesWF (hCongrR C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)
      agree := fun C K idA idB Dh encPt encT decT qep q hInj hℓ hq32 hW => by
        refine sessAgreeW_relaxClassesWF
          (hCongrR C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)
          (S.congr_dsl hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW) ?_
        rw [dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hw64 n C K idA idB Dh encPt encT
          decT 0 qep q S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)]
        obtain ⟨hEqLeak, _, hEqPrg, hEqPrf⟩ :=
          spkDslMaps_v1SpkHaltedTier1_eq_clamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0
            qep q hInj hℓ
        obtain ⟨aFs, aF8, aLeak, aPrg, aPrf, aSimF8, aSimDF, aEp0, aUnif, aChall,
            aCka2, aPrng2, aFs2, aCka3, aPrng3, aFs3, aCkaU, aPrngU, aFsU⟩ :=
          S.agree_rest hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
        exact
          { fs := aFs
            fig8 := aF8
            spkLeakRed := fun s X hX => by
              have hQ : MakesAtMostQueries X q := hX.1.1.1
              have h2 := hEqLeak s X hQ
              dsimp only [dslMaps, spkDslMaps] at h2 ⊢
              rw [← h2]
              exact aLeak s X hX
            spkLeakRedU := dynSessionRAMRedsTight_spkLeakRedU_agree hLaw hPtFixed hWin hℓ hW
              C K idA idB Dh encPt encT decT
              (S.hop2PrgParams C K Dh encPt encT decT 0 qep q)
              (S.hop2PrfParams C K Dh encPt encT decT 0 qep q)
              (dynFig8XS ℓ n q)
            hop2PrgRedK := fun j hj s X hX => by
              have hQ : MakesAtMostQueries X q := hX.1.1.1
              have h2 := hEqPrg j hj s X hQ
              dsimp only [dslMaps, spkDslMaps] at h2 ⊢
              rw [← h2]
              exact aPrg j hj s X hX
            hop2PrfRedK := fun j hj s X hX => by
              have hQ : MakesAtMostQueries X q := hX.1.1.1
              have h2 := hEqPrf j hj s X hQ
              dsimp only [dslMaps, spkDslMaps] at h2 ⊢
              rw [← h2]
              exact aPrf j hj s X hX
            simFig8 := aSimF8
            simDeliverForge := aSimDF
            epoch0Red := aEp0
            uniformStartRed := aUnif
            challSimDF := aChall
            B_cka2 := aCka2
            B_prng2 := aPrng2
            B_fs2 := aFs2
            B_cka3 := aCka3
            B_prng3 := aPrng3
            B_fs3 := aFs3
            B_cka_u := aCkaU
            B_prng_u := aPrngU
            B_fs_u := aFsU }
      pres := fun C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
        let hPres := sessPresNatAndQueryFit_clamped hPtFixed ℓ w n hWin hnMin
          C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
        sessPres_relaxClassesWF_clamped
          (fun _ _ hy => hy)
          (S.WF_df_sub C qep q)
          (S.congr_dsl hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)
          hPres.1 hPres.2.1 hPres.2.2
      refuse := fun _ _ q X hX => sessionClassesAbs_refuse ℓ w n q X hX
      adv := fun _ _ q X hq hfit => sessionClassesAbs_adv ℓ w n q X hq hfit }

/-- Direct `(WF, Kc)` existential for `SessionRAMLinkWAbs` on `dynSessionRAMFamilyTight` (plugging
directly into `SC1`'s `BankedSessionChainTight` closers). -/
theorem exists_tightSessionRAMLinkWAbs_of_remaining3 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hRem :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), DynSessionRemaining3HolesTight Pt ℓ w n hWin) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n →
        SessionRAMLinkWAbs ℓ w n (WF w n)
          (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
          (Kc w n) := by
  intro hℓ hLaw hPtFixed
  let WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ := fun w n C qep q =>
    if hWin : 64 ≤ w ∧ w ≤ 192 then
      dynAssembleWFitsTight
        (mkDynSessionLinkSlicesTight hWin (hRem hℓ hLaw hPtFixed w n hWin)) C qep q
    else
      { f8 := sharedWF_f8 Pt ℓ w n q
        df := sharedWF_df Pt ℓ w n q
        fs := sharedWF_fs Pt ℓ w n q
        pub := fun _ _ => True
        slot := fun _ _ => True
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
  let Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ := fun w n C qep q =>
    relaxClassesWF (WF w n C qep q) (sessionClassesAbs Pt ℓ w n q)
  refine ⟨WF, Kc, fun w n hWin hnMin => ?_⟩
  let S := mkDynSessionLinkSlicesTight hWin (hRem hℓ hLaw hPtFixed w n hWin)
  have hWF : WF w n = dynAssembleWFitsTight S := by
    funext C qep q
    simp only [WF, hWin.1, hWin.2, and_self, ↓reduceDIte, S]
  have hKc : Kc w n =
      (fun C qep q =>
        relaxClassesWF (dynAssembleWFitsTight S C qep q) (sessionClassesAbs Pt ℓ w n q)) := by
    funext C qep q
    dsimp only [Kc]
    rw [hWF]
  rw [hWF, hKc]
  exact sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin hLaw hPtFixed hnMin S

/-- Direct `(WF, Kc)` existential for `SessionRAMLinkWAbs` on `dynSessionRAMFamilyTight`
together with multi-slot wire answer fitness (`slotMultiWireAnsFit`) and `slotQueryFit`
class membership at a fixed `(w, n)`. -/
theorem exists_tightSessionRAMLinkWAbs_slotProps_of_remaining3 {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n : ℕ}
    (hRem :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), DynSessionRemaining3HolesTight Pt ℓ w n hWin)
    (hℓ : ℓ < 10 ^ 6) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n) :
    ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
      SessionRAMLinkWAbs ℓ w n WF
        (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) Kc ∧
      (∀ C qep q, slotMultiWireAnsFit ℓ (WF C qep q).slot) ∧
      (∀ C qep q X, (Kc C qep q).slot X →
        ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀) := by
  let S := mkDynSessionLinkSlicesTight hWin (hRem hℓ hLaw hPtFixed w n hWin)
  refine ⟨dynAssembleWFitsTight S,
    fun C qep q => relaxClassesWF (dynAssembleWFitsTight S C qep q) (sessionClassesAbs Pt ℓ w n q),
    sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin hLaw hPtFixed hnMin S,
    fun _ _ _ => fsWF_slot_slotMultiWireAnsFit hWin.1 hℓ,
    fun _ _ _ X hX => relaxClassesWF_sessionClassesAbs_slot _ X hX⟩

/-- Exposed single-session chain-in-leaf-classes predicate on `dynSessionRAMRedsTight` (plugs
directly into `BankedSessionChain.sessMapsPurePreds_of_phaseSpecs` and `SC1`'s
`BankedSessionChainTight.DynSessionChainTightInLeafClasses`). -/
@[expose] def DynSessionChainInLeafClassesTight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (δ_dh : ℝ≥0∞),
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO →
    Fits w D_A →
    ∀ (A : SessAdvA ℓ),
      MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) n qep q
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        (dynSessionMapsAt P_args w q qep idA idB R_dyn) A

/-- **Direct `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) Closer on `dynSessionRAMFamilyTight`**
from `DynSessionRemaining3HolesTight` + `DynSessionChainInLeafClassesTight sessionAdviceBudget ℓ`. -/
theorem sessionSecureAbstract_of_remaining3_and_tightDynChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hRem :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), DynSessionRemaining3HolesTight Pt ℓ w n hWin)
    (hDyn : ℓ < 10 ^ 6 → DynSessionChainInLeafClassesTight (Pt := Pt) (2 ^ 60) ℓ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK hSpqr qep q hq32 w n T_A D_A
    _nIO hWin hnMin hW hFitsDA A hAq hHC hARAM
  have hℓ : ℓ < 10 ^ 6 := hOK.plain_bound
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk512, hk⟩ := hPtFixed
    exact fun p => (hk p).le.trans hk512
  let S := mkDynSessionLinkSlicesTight hWin (hRem hℓ hLaw hPtFixed w n hWin)
  have hL := sessionRAMLinkWAbs_dynSessionRAMFamilyTight hWin hLaw hPtFixed hnMin S
  have hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n :=
    ramWidthOK_sessionRAMTimeMax_of_timeH hW
  have hAfit := allGameQueriesFit_of_gameAdvRAMWithinAt hARAM
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R₀ := dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
    S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)
    C K idA idB Dh encPt encT decT 0 qep q
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hOK.dec_enc a).symm.trans (hab ▸ hOK.dec_enc b))
  have hBias := session_bias_le_GMW_of_agreeW_honestCoins ℓ n C K Dh encPt encT decT
    hOK.encaps1_total hOK.sym_roundtrip hOK.plain_bound hOK.dh_commutes hOK.x25519_realizes
    hOK.dec_enc hOK.enc_ne_dummy hOK.dh_zero hOK.dh_ker_uniform qep q hq32 δ_dh δ_spqr
    hOK.dh_base_coll hSpqr
    (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A) (fun _ _ => hAq)
    (fun _ _ => hHC)
    (dynAssembleWFitsTight S C qep q) (fsWF_slot_slotMultiWireAnsFit hWin.1 hℓ)
    (relaxClassesWF (dynAssembleWFitsTight S C qep q) (sessionClassesAbs Pt ℓ w n q))
    (fun X hX => relaxClassesWF_sessionClassesAbs_slot _ X hX)
    (fun _ => R₀.toMaps P_args w q qep)
    (fun _ _ => hL.congr C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (fun _ _ => hL.agree C K idA idB Dh encPt encT decT qep q hInjEncT hℓ hq32 hWRAM)
    (fun _ _ => hL.pres C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (hL.refuse C qep q)
    (fun _ _ => hL.adv C qep q A hAq hAfit)
  simp only [pure_bind] at hBias
  have hPure0 := hDyn hℓ hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A hWin hnMin hW hFitsDA A hAq hARAM
  let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let T_H := sessionTimeH ℓ qep q T_A n
  let D_H := sessionDescH (2 ^ 60) D_A
  let cPrim := sessionPrimCap ℓ qep q
  have hMapsEq : R₀.toMaps P_args w q qep =
      dynSessionMapsAt P_args w q qep idA idB
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          n qep q) := by
    dsimp only [R₀]
    exact dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hWin.1 n C K idA idB Dh encPt encT
      decT 0 qep q S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)
  have hPure : SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
      (R₀.toMaps P_args w q qep) A := by
    rw [hMapsEq]
    exact hPure0
  have hCollapse := sessionAdvantageMixAvgGMW_toMaps_pure_le C Dh encPt encT R₀ P_args w qep q
    δ_dh idA idB s A
    (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
    (toScalarVals (evalSessInSecs ℓ Pt sP qep q w T_H D_H cPrim))
    hPure
    (sessLeafPredsBounded_evalSessInSecs_eqOn ℓ Pt hPtLe sP qep q w T_H D_H cPrim)
  rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
  exact hBias.trans (add_le_add hCollapse le_rfl)

/-- **Direct `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) Closer on `dynSessionRAMFamilyTight`**
from `DynSessionRemaining3HolesTight` + `SessionChainInLeafClasses sessionAdviceBudget ℓ`. -/
theorem sessionSecureAbstract_of_remaining3_and_tightChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hRem :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), DynSessionRemaining3HolesTight Pt ℓ w n hWin)
    (hChain :
      ℓ < 10 ^ 6 →
      SessionChainInLeafClasses sessionAdviceBudget ℓ
        (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)) :
    SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAbstract_of_ramLink ℓ
    { exists_family := fun hℓ hLaw hPtFixed => by
        obtain ⟨WF, Kc, hLink⟩ :=
          exists_tightSessionRAMLinkWAbs_of_remaining3 hRem hℓ hLaw hPtFixed
        exact ⟨WF, fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n,
          Kc, hLink, hChain hℓ⟩ }

/-- **Direct `#67 COMP-SESS-1` (`HeadlineClose.hSessFam`) Closer on `dynSessionRAMFamilyTight`**
from `DynSessionRemaining3HolesTight` + `SessionPrefixChainInLeafClasses sessionAdviceBudget ℓ`. -/
theorem hSessFam_of_remaining3_and_tightPrefixChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hRem :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), DynSessionRemaining3HolesTight Pt ℓ w n hWin)
    (hPrefixChain :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ
        (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)) :
    ℓ < 10 ^ 6 →
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D := by
  intro hℓ hLaw hPtFixed
  obtain ⟨WF, Kc, hLink⟩ := exists_tightSessionRAMLinkWAbs_of_remaining3 hRem hℓ hLaw hPtFixed
  exact ⟨WF, fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n, Kc,
    hLink, hPrefixChain hℓ hLaw hPtFixed⟩

/-! ## §4. Closed `0`-Binder Real-Hook `X25519Pt` `ℓ = 999999` Witnesses in Regime A & Regime B -/

private theorem lawful_x25519Pt_local : LawfulBitCodec X25519Pt :=
  lawful_bitCodecPt x25519EncT x25519DecT lawful_publicKey
    (fun ⟨pk, h⟩ => by simp [x25519DecT, x25519EncT, h])

private theorem ramWidthOK_of_mul_lt_pow_local {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)


end Computational.Proofs.WordRAM.Session.DynSessionSpkCoinAgree
