/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly -- proof-setup: allow-public-import FlatSessRelocCaps appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import SessChainBudget, red1Bits appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import SessRedsRelocCapsAt appears in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainWire -- proof-setup: allow-public-import DynSessionStaticCapsAt appears in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceCoinTight -- proof-setup: allow-public-import withZeroHop2Prg appears in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy -- proof-setup: allow-public-import relocTightPolicy, sessRelocBudget_tight33 appear in public signatures
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AbstractBridge
import Computational.Proofs.WordRAM.Session.BankedSessionChain
import Computational.Proofs.WordRAM.Session.BankedSessionChainGuard
import Computational.Proofs.WordRAM.Session.BankedSessionChainTight
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
import Computational.Proofs.WordRAM.Session.TightAdviceFig8
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDF
import Computational.Proofs.WordRAM.Session.TightAdviceS2
import Computational.Proofs.WordRAM.Session.TightAdviceSim
import Computational.Proofs.WordRAM.Session.TightAdviceSitesBase
import Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8
import Computational.Proofs.WordRAM.Session.TightAdviceSitesOdf
import Computational.Proofs.WordRAM.Session.TightAdviceSpk

/-!
# Unified `34 / 34` Tight Session Advice Bundles (`TightAdviceAll`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to `Specifications/`).

Assembles all `34 / 34` Session reduction advice caps on `dynSessionRAMRedsTight` into:
1. **`dynSessionStaticCapsAt_tight36_closed`** (`DynSessionStaticCapsAt Pt ℓ .tight36`) and the
   immediate `2 ^ 35` (`4` GiB) standalone closer `sessionSecureAbstractAt_tight35_closed`.
2. **`dynSessionRelocCaps33_hop2Tight`**: complete `34 / 34` site-aware `2 ^ 33` (`1` GiB) caps
   for `BankedSessionChain` (`33 / 34` fields inside `SessRedsRelocCapsAt relocTightPolicy
   sessRelocBudget_tight33`, plus `hop2PrgRedK` bounded directly under
   `relocTransducer1BitsCoinTight ≤ 2,830,000,000 ≤ 8,500,000,000 = coin1_M2_I`).
3. **`dynSessionFlatRelocCaps_tight33`**: complete `34 / 34` concrete `FlatSessRelocCaps` bundle
   for `FlatSessionPrologue` (Model) and `FlatSessionPrologueCli` (CLI), with
   `maxPathReloc ≤ 5,820,000,000` bits (`≤ 5.82B`, giving `2 ^ 33 = 1` GiB with `> 1.3B` bits
   headroom for both Model and CLI Session leaves!).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceAll

open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open _root_.CryptoVerification.E2E (Bytes spkSwapHybridCount)
open _root_.CryptoVerification.E2E.Abstract (SessionSecureAbstractAt)
open _root_.CryptoVerification.E2E.RAM (fsQ sessionRAMTimeMax sessionWireMin)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMWidthOK RAMWordWindow
  TwoStageRAMTransducer)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueAssembly (FlatSessRelocCaps)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (
  relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget red1Bits
  red1Len red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap Red2CoinCap
  Red2RelocCap SessRedsRelocCapsAt)
open Computational.Proofs.WordRAM.Session.TightAdviceChainWire (DynSessionStaticCapsAt)
open Computational.Proofs.WordRAM.Session.TightAdviceCoinTight (dummyEmptyRed1_coinCap
  relocTransducer1BitsCoinTight_le_of_reloc_and_len
  relocTransducer2BitsCoinTight_le_of_reloc_and_len withZeroHop2Prg)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8 (dynFig8CompiledReds_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDF (dynOuterDFReds_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33 sessionSecureAbstractAt_tight35_of_tight36Caps)
open Computational.Proofs.WordRAM.Session.TightAdviceS2 (dynFsCompiledReds_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSim (dynSessionRAMRedsTight_simDeliverForge_tight36
  dynSessionRAMRedsTight_simFig8_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesBase (dynSessionBase17_allReloc33
  dynSessionBase17_tight33 epoch0Red_raw_cap fs_prgRedAuth_coin33 fs_prgRedZero_coin33
  uniformStartRed_raw_cap)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8 (dynFig8CompiledReds_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesOdf (dynOuterDFReds_tight33_of_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSpk (dynSpkReds_tight36 hop2PrgRedK_raw_cap)

/-! ## §1. Unified `34 / 34` Static Caps (`SessChainBudget.tight36` → Automatic `2 ^ 35`) -/

/-- **Complete `34 / 34` static `(ramProgramBits, length)` cap bundle** for
`dynSessionRAMRedsTight` at `SessChainBudget.tight36`. -/
theorem dynSessionStaticCapsAt_tight36_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    DynSessionStaticCapsAt Pt ℓ .tight36 := by
  intro hℓ _hLaw hPtF C K Dh encPt encT decT qep q _hq32 w n_red hWin _hnMin hW
  have hPt : ptBitsOf Pt ≤ 512 := (ptBitsOf_spec hPtF).1
  let hw0 := pos_of_ramWordWindow hWin
  let hp1 := dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let hp2 := dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let xf := dynFig8XS ℓ n_red q
  have hSpk := dynSpkReds_tight36 hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0
  have hFig8 := dynFig8CompiledReds_tight36 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt)
  have hFs := dynFsCompiledReds_tight36 C encT w hw0 n_red qep q hWin hℓ hW hPt
  have hSimF8 := dynSessionRAMRedsTight_simFig8_tight36 hWin hℓ hW hPt C K Dh encPt encT decT
    (0 : Pt) hw0 hp1 hp2 xf
  have hSimDF := dynSessionRAMRedsTight_simDeliverForge_tight36 hWin hℓ hW hPt C K Dh encPt encT
    decT (0 : Pt) hw0 hp1 hp2 xf
  have hEp0 : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L _ :=
    (epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0).mono
      (by decide) (by decide)
  have hUni : Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L _ :=
    (uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0).mono
      (by decide) (by decide)
  have hOdf := dynOuterDFReds_tight36 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt) hw0 hp1 hp2 xf
  exact
    { spkLeakRed := hSpk.1
      spkLeakRedU := hSpk.2.1
      hop2PrgRedK := hSpk.2.2.1
      hop2PrfRedK := hSpk.2.2.2
      challSim := hFig8.challSim
      privRedB := hFig8.privRedB
      redCKAAuth := hFig8.redCKAAuth
      redPRNGAuth := hFig8.redPRNGAuth
      redFSAuth := hFig8.redFSAuth
      redCKAPriv := hFig8.redCKAPriv
      redCKAPrivU := hFig8.redCKAPrivU
      redPRNGPriv := hFig8.redPRNGPriv
      redFSPriv := hFig8.redFSPriv
      redFSPrivCoin := hFig8.redFSPrivCoin
      pubRed := hFs.1
      prgRedZero := hFs.2.1
      multiRed := hFs.2.2.1
      slotSaltRed := hFs.2.2.2.1
      lSaltRed := hFs.2.2.2.2.1
      slotWireRed := hFs.2.2.2.2.2.1
      lWireRed := hFs.2.2.2.2.2.2.1
      prgRedAuth := hFs.2.2.2.2.2.2.2.1
      multiRedAuth := hFs.2.2.2.2.2.2.2.2
      simFig8 := hSimF8
      simDeliverForge := hSimDF
      epoch0Red := hEp0
      uniformStartRed := hUni
      challSimDF := hOdf.1
      B_cka := hOdf.2.1
      B_prng := hOdf.2.2.1
      B_fs := hOdf.2.2.2.1
      B_cka_u := hOdf.2.2.2.2.1
      B_prng_u := hOdf.2.2.2.2.2.1
      B_fs_u := hOdf.2.2.2.2.2.2 }

/-- **Unconditional Standalone Session Lemma 2 at `D_sess = 2 ^ 35` (`4` GiB)** directly from
`dynSessionStaticCapsAt_tight36_closed` via `TightAdviceRelocPolicy`. -/
theorem sessionSecureAbstractAt_tight35_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 35) ℓ :=
  sessionSecureAbstractAt_tight35_of_tight36Caps (dynSessionStaticCapsAt_tight36_closed ℓ)

/-! ## §2. Unified `34 / 34` Site-Aware `2 ^ 33` (`1` GiB) Caps for Standalone & Flat Session -/

private theorem reloc1_le_of_relocCap {capB capI : ℕ} {R : OracleRAMTransducer}
    (h : Red1RelocCap relocTightPolicy capB capI R) :
    relocTransducer1BitsTight R ≤ capI := by
  have h2 := h.2
  change relocTransducer1BitsTight R + 500 * 60 + 500 * 24 + 200000 ≤ capI at h2
  omega

private theorem reloc2_le_of_relocCap {capB capI : ℕ} {R : TwoStageRAMTransducer}
    (h : Red2RelocCap relocTightPolicy capB capI R) :
    relocTransducer2BitsTight R ≤ capI := by
  have h2 := h.2
  change relocTransducer2BitsTight R + 500 * 60 + 500 * 24 + 200000 ≤ capI at h2
  omega

private theorem red2Len_le_of_coinCap {capB capCoinI capL : ℕ} {R : TwoStageRAMTransducer}
    (h : Red2CoinCap capB capCoinI R) (hL : capCoinI ≤ 10000 * capL) :
    red2Len R ≤ capL := by
  have h2 := h.2
  omega

/-- **Complete `34 / 34` site-aware `2 ^ 33` (`1` GiB) relocation caps for standalone Session
Lemma 2 (`BankedSessionChain`):** all `33 / 34` non-`hop2Prg` fields populate
`SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33` (on `withZeroHop2Prg D`), and
`hop2PrgRedK j` satisfies `red1Bits ≤ tierM2_B` and
`relocTransducer1BitsCoinTight ≤ 2,830,000,000 ≤ coin1_M2_I + 1518`. -/
theorem dynSessionRelocCaps33_hop2Tight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n_red qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w
      (pos_of_ramWordWindow hWin) n_red qep q
    SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q (withZeroHop2Prg D) ∧
    (∀ j < spkSwapHybridCount,
      red1Bits (D.spk.hop2PrgRedK j) ≤ sessRelocBudget_tight33.tierM2_B ∧
      relocTransducer1BitsCoinTight (D.spk.hop2PrgRedK j) ≤
        sessRelocBudget_tight33.coin1_M2_I + 1518) := by
  intro D
  have hPt : ptBitsOf Pt ≤ 512 := (ptBitsOf_spec hPtF).1
  let hw0 := pos_of_ramWordWindow hWin
  let hp1 := dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let hp2 := dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let xf := dynFig8XS ℓ n_red q
  have hBase := dynSessionBase17_tight33 hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0
  have hFig8 := dynFig8CompiledReds_tight33 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt)
  have hOdfSt := dynOuterDFReds_tight36 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt) hw0 hp1 hp2 xf
  have hOdf := dynOuterDFReds_tight33_of_tight36 hWin hW C K Dh encPt encT decT (0 : Pt) hw0
    hp1 hp2 xf hOdfSt
  refine ⟨?_, fun j hj => ?_⟩
  · exact
      { spkLeakRed := hBase.1
        spkLeakRedU := hBase.2.1
        hop2PrgRedK := fun _ _ => dummyEmptyRed1_coinCap (by decide) (by decide)
        hop2PrfRedK := hBase.2.2.2.1
        challSim := hFig8.challSim
        privRedB := hFig8.privRedB
        redCKAAuth := hFig8.redCKAAuth
        redPRNGAuth := hFig8.redPRNGAuth
        redFSAuth := hFig8.redFSAuth
        redCKAPriv := hFig8.redCKAPriv
        redCKAPrivU := hFig8.redCKAPrivU
        redPRNGPriv := hFig8.redPRNGPriv
        redFSPriv := hFig8.redFSPriv
        redFSPrivCoin := hFig8.redFSPrivCoin
        pubRed := hBase.2.2.2.2.1
        prgRedZero := hBase.2.2.2.2.2.1
        multiRed := hBase.2.2.2.2.2.2.1
        slotSaltRed := hBase.2.2.2.2.2.2.2.1
        lSaltRed := hBase.2.2.2.2.2.2.2.2.1
        slotWireRed := hBase.2.2.2.2.2.2.2.2.2.1
        lWireRed := hBase.2.2.2.2.2.2.2.2.2.2.1
        prgRedAuth := hBase.2.2.2.2.2.2.2.2.2.2.2.1
        multiRedAuth := hBase.2.2.2.2.2.2.2.2.2.2.2.2.1
        simFig8 := hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simDeliverForge := hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        epoch0Red := hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        uniformStartRed := hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        challSimDF := hOdf.challSimDF
        B_cka := hOdf.B_cka
        B_prng := hOdf.B_prng
        B_fs := hOdf.B_fs
        B_cka_u := hOdf.B_cka_u
        B_prng_u := hOdf.B_prng_u
        B_fs_u := hOdf.B_fs_u }
  · have hRel := hBase.2.2.1 j hj
    have hRaw := hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0 hj
    have hCoin := relocTransducer1BitsCoinTight_le_of_reloc_and_len
      (reloc1_le_of_relocCap hRel) hRaw.2
    refine ⟨hRel.1, hCoin.trans (by decide)⟩

/-- **Unconditional Standalone Session Lemma 2 at `D_sess = 2 ^ 33` (`1` GiB)!**
Closes `SessionSecureAbstractAt (Pt := Pt) (2 ^ 33) ℓ` with `0` open hypotheses via
`BankedSessionChain.sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight` +
`dynSessionRelocCaps33_hop2Tight`. -/
theorem sessionSecureAbstractAt_tight33_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 33) ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK
  obtain ⟨WF, Kc, hLink⟩ :=
    Computational.Proofs.WordRAM.Session.DynSessionLinkClosed.exists_tightSessionRAMLinkWAbs
      (Pt := Pt) (ℓ := ℓ) hOK.plain_bound hLaw hPtFixed
  have hDyn : Computational.Proofs.WordRAM.Session.BankedSessionChainTight.DynSessionChainTightInLeafClasses
      (Pt := Pt) (2 ^ 33) ℓ := by
    intro hLawPt hPtF C' K' Dh' encPt' encT' decT' idA' idB' s' δ_dh' hOK' qep q hq32
      w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
    obtain ⟨kPt, hk512, hkEq⟩ := hPtF
    have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkEq p).le.trans hk512
    have hWRAM :=
      Computational.Proofs.WordRAM.Session.AbstractBridge.ramWidthOK_sessionRAMTimeMax_of_timeH hW
    have hSpecs :=
      Computational.Proofs.WordRAM.Session.BankedSessionChainTight.sessionRedsPhaseSpecs_of_gameAnsBound_zero
        n
        (Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll.dynSessionRAMRedsTight_phaseSpecs_closed
          hWin hLawPt ⟨kPt, hk512, hkEq⟩ hnMin hOK'.plain_bound hq32 hWRAM
          C' K' Dh' encPt' encT' decT')
    have hEntry :=
      Computational.Proofs.WordRAM.Session.BankedSessionSpecsAll.dynSessionRAMRedsTight_entryPhaseSpecs_closed
        hWin hLawPt ⟨kPt, hk512, hkEq⟩ hnMin hOK'.plain_bound hq32 hWRAM
        C' K' Dh' encPt' encT' decT'
    have hCaps := dynSessionRelocCaps33_hop2Tight (Pt := Pt) hOK'.plain_bound ⟨kPt, hk512, hkEq⟩
      C' K' Dh' encPt' encT' decT' hWin hWRAM
    exact Computational.Proofs.WordRAM.Session.BankedSessionChain.sessMapsPurePreds_of_phaseSpecs_reloc_hop2Tight_ansBudget
      sessRelocBudget_tight33 hLawPt hPtLe ⟨C', K', Dh', encPt', encT', decT', 0⟩
      idA' idB' s'
      (CryptoVerification.E2E.Abstract.sessGameAnsBudget ℓ qep)
      (Computational.Proofs.WordRAM.Session.BankedSessionChain.sessGameAnsBudget_pos ℓ qep)
      (Computational.Proofs.WordRAM.Session.BankedSessionChain.sessGameAnsBudget_le_gameAnsBound
        hOK'.plain_bound qep n)
      (Computational.Proofs.WordRAM.Session.BankedSessionChainGuard.primCapGuard_of_fixed_width
        ⟨C', K', Dh', encPt', encT', decT', 0⟩ w ⟨kPt, hk512, hkEq⟩)
      hWin hOK'.plain_bound hq32 hnMin hW hFitsDA hAq hARAM hSpecs hEntry hCaps.1 hCaps.2
  exact (Computational.Proofs.WordRAM.Session.TightAdviceChainWire.sessionSecureAbstractAt_of_tightLink_and_dynChain
    (2 ^ 33) WF Kc (hLink := fun _ _ _ => hLink) (hDyn := fun _ => hDyn))
    hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK

/-- **Complete `34 / 34` concrete `FlatSessRelocCaps` bundle** for `dynSessionRAMRedsTight`
feeding both `FlatSessionPrologue` (Model) and `FlatSessionPrologueCli` (CLI) at
`maxPathReloc ≤ 5,820,000,000` bits (`≤ 5.82B`, giving `2 ^ 33 = 1` GiB end-to-end!). -/
def dynSessionFlatRelocCaps_tight33 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n_red qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    FlatSessRelocCaps
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w
        (pos_of_ramWordWindow hWin) n_red qep q)
      qep q :=
  let hPt : ptBitsOf Pt ≤ 512 := (ptBitsOf_spec hPtF).1
  let hw0 := pos_of_ramWordWindow hWin
  let hp1 := dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let hp2 := dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT (0 : Pt) w hw0 n_red qep q
  let xf := dynFig8XS ℓ n_red q
  let hBase := dynSessionBase17_allReloc33 hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0
  let hFig8 := dynFig8CompiledReds_tight33 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt)
  let hOdfSt := dynOuterDFReds_tight36 hWin hℓ hW hPt C K Dh encPt encT decT (0 : Pt) hw0 hp1 hp2 xf
  let hOdf := dynOuterDFReds_tight33_of_tight36 hWin hW C K Dh encPt encT decT (0 : Pt) hw0
    hp1 hp2 xf hOdfSt
  { c_spkLeakRed := 1620000000
    h_spkLeakRed := reloc1_le_of_relocCap hBase.1
    c_spkLeakRedU := 170000000
    h_spkLeakRedU := reloc1_le_of_relocCap hBase.2.1
    c_hop2PrgRedK := 2830000000
    h_hop2PrgRedK := fun j hj =>
      (relocTransducer1BitsCoinTight_le_of_reloc_and_len
        (reloc1_le_of_relocCap (hBase.2.2.1 j hj))
        (hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0 hj).2).trans
        (by decide)
    c_hop2PrfRedK := 2600000000
    h_hop2PrfRedK := fun j hj => reloc1_le_of_relocCap (hBase.2.2.2.1 j hj)
    c_simFig8 := 1620000000
    h_simFig8 := reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c_simDeliverForge := 1620000000
    h_simDeliverForge := reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c_epoch0Red := 1700000000
    h_epoch0Red :=
      (relocTransducer1BitsCoinTight_le_of_reloc_and_len
        (reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0).2).trans
        (by decide)
    c_uniformStartRed := 1680000000
    h_uniformStartRed :=
      (relocTransducer1BitsCoinTight_le_of_reloc_and_len
        (reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT (0 : Pt) hw0).2).trans
        (by decide)
    c_challSimDF := 170000000
    h_challSimDF := reloc1_le_of_relocCap hOdf.challSimDF
    c_B_cka := 1620000000
    h_B_cka := fun tL t ht htL => reloc1_le_of_relocCap (hOdf.B_cka tL t ht htL)
    c_B_prng := 1620000000
    h_B_prng := fun tL t ht htL => reloc1_le_of_relocCap (hOdf.B_prng tL t ht htL)
    c_B_fs := 2600000000
    h_B_fs := fun st la j tL t hj ht htL => reloc1_le_of_relocCap (hOdf.B_fs st la j tL t hj ht htL)
    c_B_cka_u := 1620000000
    h_B_cka_u := fun tL par htL => reloc1_le_of_relocCap (hOdf.B_cka_u tL par htL)
    c_B_prng_u := 1620000000
    h_B_prng_u := fun tL par t htL ht => reloc1_le_of_relocCap (hOdf.B_prng_u tL par t htL ht)
    c_B_fs_u := 3200000000
    h_B_fs_u := fun st la j tL par t htL ht hj =>
      reloc1_le_of_relocCap (hOdf.B_fs_u st la j tL par t htL ht hj)
    c_challSim := 170000000
    h_challSim := reloc1_le_of_relocCap hFig8.challSim
    c_privRedB := 170000000
    h_privRedB := fun i hi => reloc1_le_of_relocCap (hFig8.privRedB i hi)
    c_redCKAAuth := 1620000000
    h_redCKAAuth := fun tL htL => reloc1_le_of_relocCap (hFig8.redCKAAuth tL htL)
    c_redPRNGAuth := 1620000000
    h_redPRNGAuth := fun tL t htL ht => reloc1_le_of_relocCap (hFig8.redPRNGAuth tL t htL ht)
    c_redFSAuth := 1620000000
    h_redFSAuth := fun st la j tL t htL ht hj =>
      reloc1_le_of_relocCap (hFig8.redFSAuth st la j tL t htL ht hj)
    c_redCKAPriv := 1620000000
    h_redCKAPriv := fun tL i hi htL => reloc1_le_of_relocCap (hFig8.redCKAPriv tL i hi htL)
    c_redCKAPrivU := 1620000000
    h_redCKAPrivU := fun tL i hi htL => reloc1_le_of_relocCap (hFig8.redCKAPrivU tL i hi htL)
    c_redPRNGPriv := 1620000000
    h_redPRNGPriv := fun tL i hi htL => reloc1_le_of_relocCap (hFig8.redPRNGPriv tL i hi htL)
    c_redFSPriv := 1620000000
    h_redFSPriv := fun i hi => reloc1_le_of_relocCap (hFig8.redFSPriv i hi)
    c_redFSPrivCoin := 1620000000
    h_redFSPrivCoin := fun i hi => reloc1_le_of_relocCap (hFig8.redFSPrivCoin i hi)
    c_pubRed := 170000000
    h_pubRed := reloc1_le_of_relocCap hBase.2.2.2.2.1
    c_prgRedZero := 360000000
    h_prgRedZero := fun m hm =>
      (relocTransducer2BitsCoinTight_le_of_reloc_and_len
        (reloc2_le_of_relocCap (hBase.2.2.2.2.2.1 m hm))
        (red2Len_le_of_coinCap
          (fs_prgRedZero_coin33 C encT w hw0 n_red qep q hWin hℓ hW hPt m hm)
          (by decide : sessRelocBudget_tight33.coin2_S_I ≤ 10000 * 320000))).trans
        (by decide)
    c_multiRed := 320000000
    h_multiRed := fun la => reloc2_le_of_relocCap (hBase.2.2.2.2.2.2.1 la)
    c_slotSaltRed := 170000000
    h_slotSaltRed := fun m hm => reloc1_le_of_relocCap (hBase.2.2.2.2.2.2.2.1 m hm)
    c_lSaltRed := 170000000
    h_lSaltRed := reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.1
    c_slotWireRed := 170000000
    h_slotWireRed := fun m hm => reloc1_le_of_relocCap (hBase.2.2.2.2.2.2.2.2.2.1 m hm)
    c_lWireRed := 170000000
    h_lWireRed := reloc1_le_of_relocCap hBase.2.2.2.2.2.2.2.2.2.2.1
    c_prgRedAuth := 360000000
    h_prgRedAuth := fun m hm =>
      (relocTransducer2BitsCoinTight_le_of_reloc_and_len
        (reloc2_le_of_relocCap (hBase.2.2.2.2.2.2.2.2.2.2.2.1 m hm))
        (red2Len_le_of_coinCap
          (fs_prgRedAuth_coin33 C encT w hw0 n_red qep q hWin hℓ hW hPt m hm)
          (by decide : sessRelocBudget_tight33.coin2_S_I ≤ 10000 * 320000))).trans
        (by decide)
    c_multiRedAuth := 320000000
    h_multiRedAuth := fun la => reloc2_le_of_relocCap (hBase.2.2.2.2.2.2.2.2.2.2.2.2.1 la) }

/-- Exact maximum root-to-leaf Session-reduction relocation cost across all `35` leaves:
`5,820,000,000` bits (`delForge = 1620M + 170M + 3200M + 830M`). -/
theorem dynSessionFlatRelocCaps_tight33_maxPathReloc_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n_red qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    (dynSessionFlatRelocCaps_tight33 hℓ hPtF C K Dh encPt encT decT hWin hW).maxPathReloc ≤
      5820000000 := by
  dsimp only [dynSessionFlatRelocCaps_tight33, FlatSessRelocCaps.maxPathReloc,
    FlatSessRelocCaps.fsAuthTail, FlatSessRelocCaps.fsPrivTail]
  decide

end Computational.Proofs.WordRAM.Session.TightAdviceAll
