/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import DHFun, IdentityKey, MlKem, PtPrfG, PublicKey, RAMWidthOK, RAMWordWindow, SessPrimArgs, SessionMaps, admissibleLastLeakGuesses, evalSpkLeakRed, evalSpkSwapPrfHybrid, evalSpkSwapPrgHybrid, healEpoch, sessionRAMTimeMax, sessionWireMin, spkSwapHybridCount, and v1SessionRedsHaltedClamped appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported default parameters
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 appears in mkDynSessionRemainingHoles_of_fs_spk_fig8
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in exported agreement signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import defaultIdKey appears in exported X25519Pt witnesses
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynHop2PrfRedKTier1 and dynHop2PrgRedKTier1 appear in exported default parameters
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8XS and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessionRemainingHoles and dynCanonicalWFits appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynHop2CoinParamsTight, dynHop2PtPrfParamsTight, dynSessionRAMFamilyTight, and dynSessionRAMRedsTight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessionClassesAbs appears in exported signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq, AdvEqW, Classes, FsAgreeW, FsCongrW, PrgEq, and WFits appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported default parameters
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import mkSpkSessBaseParamsSpqr and mkSpkSessCoinParamsSpqr appear in exported default parameters
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
import Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side

/-!
# Closed `DynSessionRemainingHoles.outerDF_rest_congr_and_agree` (`#51, #52, #54–#59`)

**Not trusted.** Packages all 11 conjuncts of `DynSessionRemainingHoles.outerDF_rest_congr_and_agree`
(`Computational/Proofs/WordRAM/Session/DynSessionSlices.lean:4508-4564`) with **`0` open hypotheses**
by combining:
1. **Conjuncts 1–2 (`#51 simFig8`, `#52 simDeliverForge`):**
   `DynOuterDFRuntimeSim.dynSessionMapsAt_outerSims_agree`.
2. **Conjuncts 3, 4, 6, 7, 9, 10 (`#54 B_cka` at `t - 2` / `t - 3`, `#55 B_prng` at `t - 2` / `t - 3`,
   `#57 B_cka_u`, `#58 B_prng_u`):**
   `OuterDFDynSingleHoles.dynSessionMapsAt_outerDF_single_congr_and_agree`.
3. **Conjuncts 5, 8, 11 (`#56 B_fs` at `t - 2` / `t - 3`, `#59 B_fs_u`):**
   `OuterDFDynFsHoles.dynSessionMapsAt_B_fs{2,3,_u}_agree_and_congr` (with `agree ∧ congr` swapped
   to `congr ∧ agree`).

Exports:
* `OuterDFRestCongrAndAgreeOn`: `@[expose]` predicate bundling the 11 OuterDF congruence + agreement
  clauses for arbitrary `(M M_cl : SessionMaps Pt ℓ)`.
* `dynSessionMapsAt_outerDF_rest_congr_and_agree`: **verbatim** field type of
  `DynSessionRemainingHoles.outerDF_rest_congr_and_agree` on `dynSessionRAMReds`.
* `mkDynSessionRemainingHoles_of_fs_spk_fig8`: constructs `DynSessionRemainingHoles Pt ℓ w n hWin`
  from only `fs_congr_and_agree`, `spk_coin_agree`, and `fig8_rest_congr_and_agree`.
* `dynSessionMapsAt_outerDF_rest_congr_and_agree_gen`: `hop2PrgParams` / `hop2PrfParams` / `xSFig8`
  parametric form on `dynSessionRAMReds`.
* `dynSessionRAMRedsTight_outerDF_rest_congr_and_agree` and
  `dynSessionRAMFamilyTight_outerDF_rest_congr_and_agree`: specializations to
  `dynSessionRAMRedsTight` (`rfl`-equal on all 8 OuterDF fields) and
  `(dynSessionRAMFamilyTight …).toMaps`.
* `outerDFDynRestCongrAgree_x25519_witness_regimeA` (`w = 64, ℓ = 999999, n = 2 ^ 20`) and
  `outerDFDynRestCongrAgree_x25519_witness_regimeB` (`w = 192, ℓ = 999999, n = 2 ^ 130`,
  `0` `ramWireMax`): closed `0`-binder ground `X25519Pt` witnesses.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes SessionMaps evalSpkLeakRed evalSpkSwapPrfHybrid
  evalSpkSwapPrgHybrid spkSwapHybridCount v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (PtPrfG SessPrimArgs SessionRAMReds sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (extractPtPrfBaseIface)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynOuterDFCompiled
  dynSessionRAMReds)
open Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim (dynSessionMapsAt_outerSims_agree)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessionRemainingHoles
  dynCanonicalWFits)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMFamilyTight
  dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes FsAgreeW FsCongrW PrgEq
  WFits)
open Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles (dynSessionMapsAt_B_fs2_agree_and_congr
  dynSessionMapsAt_B_fs3_agree_and_congr dynSessionMapsAt_B_fs_u_agree_and_congr)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
  (dynSessionMapsAt_outerDF_single_congr_and_agree)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree

/-- Named `@[expose]` bundle of the 11 OuterDF (`#51, #52, #54–#59`) congruence + agreement clauses
of `DynSessionRemainingHoles.outerDF_rest_congr_and_agree` for arbitrary `(M M_cl : SessionMaps Pt ℓ)`. -/
@[expose] def OuterDFRestCongrAndAgreeOn {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (wf : WFits Pt ℓ) (Kc : Classes Pt ℓ) (qep q : ℕ) (M M_cl : SessionMaps Pt ℓ) : Prop :=
  (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
  (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')) ∧
    (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X))) ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')) ∧
    (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X))) ∧
  (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
        (M.B_fs stage la j (some (t - 2)) t X')) ∧
    (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
      (M_cl.B_fs stage la j (some (t - 2)) t X))) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')) ∧
    (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X))) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')) ∧
    (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X))) ∧
  (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
        (M.B_fs stage la j (some (t - 3)) t X')) ∧
    (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
      (M_cl.B_fs stage la j (some (t - 3)) t X))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
      AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')) ∧
    (∀ X, Kc.df X → AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' → AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')) ∧
      (∀ X, Kc.df X → AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X))) ∧
  (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
      (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
        AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')) ∧
      (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M_cl.B_fs_u stage la j tL par t X)))

/-- **Closed discharge of `DynSessionRemainingHoles.outerDF_rest_congr_and_agree`**
(`#51, #52, #54–#59`) matching the exact field signature of `DynSessionRemainingHoles` on
`dynSessionRAMReds`. -/
theorem dynSessionMapsAt_outerDF_rest_congr_and_agree
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf := dynCanonicalWFits Pt ℓ w n C qep q
        let Kc := sessionClassesAbs Pt ℓ w n q
        let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q
        let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
        let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
        (∀ X, Kc.sess X → AdvEqW wf.f8 (M.simFig8 X) (M_cl.simFig8 X)) ∧
        (∀ X, Kc.sess X → AdvEqW wf.df (M.simDeliverForge X) (M_cl.simDeliverForge X)) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M_cl.B_cka (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M_cl.B_prng (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
              (M.B_fs stage la j (some (t - 2)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 2)) t X)
            (M_cl.B_fs stage la j (some (t - 2)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M_cl.B_cka (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M_cl.B_prng (some (t - 3)) t X))) ∧
        (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
              (M.B_fs stage la j (some (t - 3)) t X')) ∧
          (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs stage la j (some (t - 3)) t X)
            (M_cl.B_fs stage la j (some (t - 3)) t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
            AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')) ∧
          (∀ X, Kc.df X → AdvEq (M.B_cka_u tL par X) (M_cl.B_cka_u tL par X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' → AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')) ∧
            (∀ X, Kc.df X → AdvEq (M.B_prng_u tL par t X) (M_cl.B_prng_u tL par t X))) ∧
        (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
          ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
            (∀ {X X'}, Kc.df X' → AdvEqW wf.df X X' →
              AdvEqW wf.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')) ∧
            (∀ X, Kc.df X → AdvEqW wf.fs (M.B_fs_u stage la j tL par t X)
              (M_cl.B_fs_u stage la j tL par t X))) := by
  intro hLaw hPtF _hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW wf Kc P_args R_dyn M M_cl
  have hSims := dynSessionMapsAt_outerSims_agree hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT
  obtain ⟨hCka2, hPrng2, hCka3, hPrng3, hCkaU, hPrngU⟩ :=
    dynSessionMapsAt_outerDF_single_congr_and_agree hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT
  exact ⟨hSims.1, hSims.2, hCka2, hPrng2,
    fun t ht j hj stage la =>
      let h := dynSessionMapsAt_B_fs2_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT t ht j hj stage la
      ⟨h.2, h.1⟩,
    hCka3, hPrng3,
    fun t ht j hj stage la =>
      let h := dynSessionMapsAt_B_fs3_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT t ht j hj stage la
      ⟨h.2, h.1⟩,
    hCkaU, hPrngU,
    fun tL htL par t ht j hj stage la =>
      let h := dynSessionMapsAt_B_fs_u_agree_and_congr hWin hℓ hq32 hW hLaw hPtF
        C K idA idB Dh encPt encT decT tL htL par t ht j hj stage la
      ⟨h.2, h.1⟩⟩

private theorem OuterDFRestCongrAndAgreeOn.of_reds_eq
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {wf : WFits Pt ℓ} {Kc : Classes Pt ℓ} {w q qep : ℕ} {P : SessPrimArgs ℓ Pt} {idA idB : IdentityKey}
    (R₁ R₂ : SessionRAMReds) {M_cl : SessionMaps Pt ℓ} (h1 : R₁.simFig8 = R₂.simFig8)
    (h2 : R₁.simDeliverForge = R₂.simDeliverForge) (h3 : R₁.B_cka = R₂.B_cka) (h4 : R₁.B_prng = R₂.B_prng)
    (h5 : R₁.B_fs = R₂.B_fs) (h6 : R₁.B_cka_u = R₂.B_cka_u) (h7 : R₁.B_prng_u = R₂.B_prng_u)
    (h8 : R₁.B_fs_u = R₂.B_fs_u)
    (h : OuterDFRestCongrAndAgreeOn wf Kc qep q (dynSessionMapsAt P w q qep idA idB R₂) M_cl) :
    OuterDFRestCongrAndAgreeOn wf Kc qep q (dynSessionMapsAt P w q qep idA idB R₁) M_cl := by
  dsimp only [OuterDFRestCongrAndAgreeOn, dynSessionMapsAt] at h ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact h

private theorem dynSessionRAMReds_outerDF_eq_dDF
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      (atomicSpqrStateSplitTbl ℓ Pt w) hop2PrgParams hop2PrfParams xSFig8
    let dDF := dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q (atomicSpqrStateSplitTbl ℓ Pt w)
    R_dyn.simFig8 = dDF.simFig8 ∧
    R_dyn.simDeliverForge = dDF.simDeliverForge ∧
    R_dyn.B_cka = dDF.B_cka ∧
    R_dyn.B_prng = dDF.B_prng ∧
    R_dyn.B_fs = dDF.B_fs ∧
    R_dyn.B_cka_u = dDF.B_cka_u ∧
    R_dyn.B_prng_u = dDF.B_prng_u ∧
    R_dyn.B_fs_u = dDF.B_fs_u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dynSessionRAMRedsTight_outerDF_eq_dDF
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let dDF := dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q (atomicSpqrStateSplitTbl ℓ Pt w)
    R_dyn.simFig8 = dDF.simFig8 ∧
    R_dyn.simDeliverForge = dDF.simDeliverForge ∧
    R_dyn.B_cka = dDF.B_cka ∧
    R_dyn.B_prng = dDF.B_prng ∧
    R_dyn.B_fs = dDF.B_fs ∧
    R_dyn.B_cka_u = dDF.B_cka_u ∧
    R_dyn.B_prng_u = dDF.B_prng_u ∧
    R_dyn.B_fs_u = dDF.B_fs_u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dynSessionRAMRedsTight_outerDF_rest_congr_and_agree
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    OuterDFRestCongrAndAgreeOn wf Kc qep q M M_cl := by
  intro hw0 wf Kc P_args R_dyn M M_cl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    dynSessionRAMRedsTight_outerDF_eq_dDF (qep := qep) (q := q) hw0 C K Dh encPt encT decT
      hop2PrgParams hop2PrfParams xSFig8
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    dynSessionRAMReds_outerDF_eq_dDF (qep := qep) (q := q) (pos_of_ramWordWindow hWin) C K Dh encPt encT decT
      (fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
      (fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
      (dynFig8XS ℓ n q)
  exact OuterDFRestCongrAndAgreeOn.of_reds_eq R_dyn
    (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (e1.trans f1.symm) (e2.trans f2.symm) (e3.trans f3.symm) (e4.trans f4.symm)
    (e5.trans f5.symm) (e6.trans f6.symm) (e7.trans f7.symm) (e8.trans f8.symm)
    (dynSessionMapsAt_outerDF_rest_congr_and_agree hWin hLaw hPtF hnMin
      C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)

end Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree
