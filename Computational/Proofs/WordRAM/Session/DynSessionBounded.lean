/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import SessionPrefixChainInLeafClasses appears in hSessFam_of_dynSlices_and_prefixChain
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import SessionRAMLinkWAbs, v1SpkHaltedTier1, and spkDslMaps_v1SpkHaltedTier1_eq_clamped appear in public combiner theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessionRAMReds, dynSessionRAMFamily, and spqrStateSplitInlineInst appear in public signatures
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.ToMapsCongr

/-!
# Dynamic Session Map Records, `Spk` / `OuterCoin` Runtime Transfer, & `#67 COMP-SESS-1` (`hSessFam`) Combiner (`DynSessionBounded`)

**Not trusted.** Bridges the complete **34 / 34** `(idA, idB)`-independent dynamic transducer bundle
`dynSessionRAMReds` and wrapped `dynSessionRAMFamily` (`DynIdsTransducers`) directly to
`HeadlineClose.hSessFam` (`SessionRAMLinkWAbs` + `SessionPrefixChainInLeafClasses`, `#67
COMP-SESS-1`) and `SC1`'s `BankedPrefixLink` (`Step1Spec` / `Step2Spec` in banks `4..11`):

1. **Exact `SessionMaps` / `SpkMaps` / `FsMaps` / `Fig8Maps` record equalities (`§1`)**:
   * Defines `dynSpkMapsAt`, `dynFsMapsAt`, `dynFig8MapsAt`, and `dynSessionMapsAt`: the direct
     evaluation of an `(idA, idB)`-independent `R : SessionRAMReds` on runtime inputs `((idA, idB), x)`.
   * Proves **exact `=` of `SessionMaps Pt ℓ` records** (`wrapSessionRAMReds_toMaps_eq_record` and
     `dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt`): across `64 ≤ w`,
     `(dynSessionRAMFamily … idA idB …).toMaps P w q qep = dynSessionMapsAt P w q qep idA idB (dynSessionRAMReds …)`.
     This eliminates `prependConstIds` / `prependConstIds2` from **both** `SessionRAMLinkWAbs`
     (`congr` + `agree`) and `SessionPrefixChainInLeafClasses` (`SC1` banks `4..11`).
2. **Closed `spkLeakRedU` (`AdvEq` + `Congr`) & `dynSpkLeakRedTier1` (`wOpSamp` + `gameQueries`)
   (`§2`)**:
   * Discharges `dynSessionMapsAt_spkLeakRedU_congr` and `dynSessionMapsAt_spkLeakRedU_agree`
     unconditionally (`0` open hypotheses).
   * Proves `dynSpkLeakRedTier1_wOpSamp_le` (`≤ spkHopBudgetN q qep ℓ`) and
     `dynSpkLeakRedTier1_gameQueries_le` (`≤ q + 1`) unconditionally across all `ℓ, qep, q`.
3. **Master `SessionRAMLinkWAbs` & `#67 COMP-SESS-1` (`HeadlineClose.hSessFam`) Combiner (`§3`)**:
   * Packages `DynSessionLinkSlices` on `dynSessionMapsAt … (dynSessionRAMReds …)` (with
     `SpqrStateSplitInline`, `spkLeakRedU` agreement & congruence, `spkDslMaps_v1SpkHaltedTier1_eq_clamped`,
     `SessPresNatFitStrict8`, `SessPresQueryFit14`, `SessPresSimClamped`, `refuse`, and `adv` all
     discharged automatically) into `sessionRAMLinkWAbs_dynSessionRAMFamily` and
     `hSessFam_of_dynSlices_and_prefixChain` matching `HeadlineClose.lean:243-252, 290-299` 1-to-1.
4. **Banked Chain Stage Bridges for `SC1` (`BankedPrefixLink`, `§4`)**:
   * Exports `.r ≤ 256` (`r = numRegs = 16`) across all 34 dynamic transducers (`dynSessionRAMReds_regs_le_256`)
     and `sessionPrefixChainInLeafClasses_of_dynMaps` reducing `SessionPrefixChainInLeafClasses` on
     `dynSessionRAMFamily` directly to `(idA, idB)`-independent `dynSessionRAMReds` evaluated at
     `((o.1.1, o.1.2.1), x)`.
5. **Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) satisfiability witnesses (`§5`)**.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8Maps FsMaps SessAdv SessionMaps SpkMaps evalSpkLeakRed
  evalSpkLeakRedU evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid fsRatchetCostBudgetN
  ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.Abstract (ModelPrimBundle SessionGroupAndKemOK sessionAdviceBudget
  sessionDescH sessionGameAnsBound sessionIOBound sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG FsPubG FsRAMReds PrefixCtx
  PrngG PtPrfG SaltPrfG SessG SessPrimArgs SessionRAMFamily SessionRAMReds SlotG SpkRAMReds WireG
  fsQ gameOf runAdv runAdv2 runCoin runCoin2 sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp CostedReduction GameCodec Iface Ops Sig Ty atomicPureOps
  atomicSig extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (
  PrefixSessMPrimRAMWithin SessMixMapsPurePreds SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Session.AbstractBridge (slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.ChainLink (spkDslMaps_v1SpkHaltedTier1_eq_clamped
  v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps spkDslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey elimDynComp
  elimDynComp_queries liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPatchInitOnlyRed dynSpkLeakRedTier1 liftRed_dynSpkLeakRedTier1_totalQueries_eq
  patchIdsInComp)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMFamily
  dynSessionRAMReds spqrStateSplitInlineInst wrapFig8RAMReds wrapFig8RAMReds_toMaps_eq
  wrapFsRAMReds wrapFsRAMReds_toMaps_eq wrapSessionRAMReds wrapSessionRAMReds_toMaps_eq
  wrapSpkRAMReds wrapSpkRAMReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessBaseRed
  liftSessBaseRed_totalQueries ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (DslInterCongrW OuterDFCongrW
  SessionRAMLinkWAbs relaxClassesWF sessAgreeW_relaxClassesWF sessCongrW_relaxClassesWF
  sessPres_relaxClassesWF_clamped sessionClassesAbs sessionClassesAbs_adv
  sessionClassesAbs_refuse sharedWF_df sharedWF_f8 sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes Fig8AgreeW Fig8CongrW
  FsAgreeW FsCongrW PrgEq SessAgreeW SessCongrW WFits wireGameFit)
open Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs (sessPresNatAndQueryFit_clamped)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compilePureRestAdv_runAdv extractPtPrfBaseWireBij extractPtPrfBase_fwdU)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_spkLeakRedU)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUAtomic_simHoles spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (v1SpkHaltedTier1_spkLeakRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline
  mkSpkSessBaseParamsSpqr mkSpkSessCoinParamsSpqr v1SpkHaltedTier1_spkLeakRed_gameQueries_le)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (runAdv_advEq)

namespace Computational.Proofs.WordRAM.Session.DynSessionBounded

/-! ## §1. Direct Dynamic Map Records (`dyn*MapsAt`) & Exact `SessionMaps` Record Equalities -/

section DynMapsRecords

/-- Direct evaluation of an `(idA, idB)`-independent `D : SpkRAMReds` on runtime inputs
`((idA, idB), x)`. -/
@[expose] def dynSpkMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (w q qep : ℕ)
    (idA idB : IdentityKey) (D : SpkRAMReds) : SpkMaps Pt ℓ where
  spkLeakRed s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () w q (q + 1)
      (spkHopBudgetN q qep ℓ) D.spkLeakRed (fun _ => A) ((idA, idB), s)
  spkLeakRedU F :=
    runAdv P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
      (spkLeakRedUBudgetN q) D.spkLeakRedU F ()
  hop2PrgRedK j s A rc :=
    runCoin P (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) () w q
      (spkHopBudgetN q qep ℓ) (D.hop2PrgRedK j) (fun _ => A) ((idA, idB), (s, rc))
  hop2PrfRedK j s A :=
    runAdv P (PtPrfG Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () w q q
      (spkHopBudgetN q qep ℓ) (D.hop2PrfRedK j) (fun _ => A) ((idA, idB), s)

/-- Direct evaluation of an `(idA, idB)`-independent `F : FsRAMReds` on runtime inputs
`((idA, idB), x)`. -/
@[expose] def dynFsMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (w qR qep : ℕ)
    (idA idB : IdentityKey) (F : FsRAMReds) : FsMaps Pt ℓ :=
  let cA := ratchetFsAdapterBudgetN qR qep
  let cH := fsRatchetCostBudgetN qR qep
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { pubRed A :=
      runAdv P (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) dU () w qR qR cA F.pubRed
        (fun _ => A) ((idA, idB), ())
    prgRedZero m A rc :=
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedZero m) (fun _ => A) ((idA, idB), rc)
    multiRed la A :=
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRed la)
        (fun _ => A) ((idA, idB), ())
    slotSaltRed m A :=
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotSaltRed m)
        (fun _ => A) ((idA, idB), ())
    lSaltRed A :=
      runAdv P SaltPrfG (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lSaltRed
        (fun _ => A) ((idA, idB), ())
    slotWireRed m A :=
      runAdv P (SlotG Pt ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA (F.slotWireRed m)
        (fun _ => A) ((idA, idB), ())
    lWireRed A :=
      runAdv P (WireG ℓ) (gameOf (SlotG Pt ℓ)) dU () w qR qR cA F.lWireRed
        (fun _ => A) ((idA, idB), ())
    prgRedAuth m A rc :=
      runCoin2 P (gameOf (FsPubG Pt ℓ)) ((defaultIdKey, defaultIdKey), rc) () w qR cH
        (F.prgRedAuth m) (fun _ => A) ((idA, idB), rc)
    multiRedAuth la A :=
      runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) dU () w qR qR cH (F.multiRedAuth la)
        (fun _ => A) ((idA, idB), ()) }

/-- Direct evaluation of an `(idA, idB)`-independent `D : Fig8RAMReds` on runtime inputs
`((idA, idB), ())`. -/
@[expose] def dynFig8MapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (w q qep : ℕ)
    (idA idB : IdentityKey) (D : Fig8RAMReds) : Fig8Maps Pt ℓ :=
  let c := ratchetCostBudgetN q qep
  let g := gameOf (Fig8G Pt ℓ)
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { challSim A := runAdv P (Fig8G Pt ℓ) g dU () w q q c D.challSim (fun _ => A) ((idA, idB), ())
    privRedB i A :=
      runAdv P (Fig8G Pt ℓ) g dU () w q q c (D.privRedB i) (fun _ => A) ((idA, idB), ())
    redCKAAuth tL A :=
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAAuth tL)
        (fun _ => A) ((idA, idB), ())
    redPRNGAuth tL t A :=
      runAdv P (PrngG Pt) g dU () w q (min (2 + 2 * q) (q + 3)) c (D.redPRNGAuth tL t)
        (fun _ => A) ((idA, idB), ())
    redFSAuth stage la j tL t A :=
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c
        (D.redFSAuth stage la j tL t) (fun _ => A) ((idA, idB), ())
    redCKAPriv tL i A :=
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPriv tL i)
        (fun _ => A) ((idA, idB), ())
    redCKAPrivU tL i A :=
      runAdv P (CkaG Pt) g dU () w q (min (2 * q) (q + 2)) c (D.redCKAPrivU tL i)
        (fun _ => A) ((idA, idB), ())
    redPRNGPriv tL i A :=
      runAdv P (PrngG Pt) g dU () w q (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) c
        (D.redPRNGPriv tL i) (fun _ => A) ((idA, idB), ())
    redFSPriv i A :=
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSPriv i)
        (fun _ => A) ((idA, idB), ())
    redFSPrivCoin i A :=
      runAdv P (FsG Pt ℓ) g dU () w q (min (2 * q) (q + 2)) c (D.redFSPrivCoin i)
        (fun _ => A) ((idA, idB), ()) }

/-- Direct evaluation of an `(idA, idB)`-independent `R : SessionRAMReds` across all 34 fields on
runtime inputs `((idA, idB), x)`. -/
@[expose] def dynSessionMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (w q qep : ℕ)
    (idA idB : IdentityKey) (R : SessionRAMReds) : SessionMaps Pt ℓ :=
  let c := ratchetCostBudgetN q (qep + 1)
  let gS := gameOf (SessG ℓ)
  let gDF := gameOf (Fig8DFG Pt ℓ)
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  { spk := dynSpkMapsAt P w q qep idA idB R.spk
    fig8 := dynFig8MapsAt P w q (qep + 1) idA idB R.fig8
    fs := dynFsMapsAt P w (fsQ q) (qep + 1) idA idB R.fs
    simFig8 A :=
      runAdv P (Fig8G Pt ℓ) gS dU () w q q c R.simFig8 (fun _ => A) ((idA, idB), ())
    simDeliverForge A :=
      runAdv P (Fig8DFG Pt ℓ) gS dU () w q q c R.simDeliverForge (fun _ => A) ((idA, idB), ())
    epoch0Red A rc :=
      runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c R.epoch0Red
        (fun _ => A) ((idA, idB), rc)
    uniformStartRed A rc :=
      runCoin P gS ((defaultIdKey, defaultIdKey), rc) () w q c R.uniformStartRed
        (fun _ => A) ((idA, idB), rc)
    challSimDF A :=
      runAdv P (Fig8DFG Pt ℓ) gDF dU () w q q c R.challSimDF (fun _ => A) ((idA, idB), ())
    B_cka tL t A :=
      runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka tL t)
        (fun _ => A) ((idA, idB), ())
    B_prng tL t A :=
      runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng tL t)
        (fun _ => A) ((idA, idB), ())
    B_fs stage la j tL t A :=
      runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c (R.B_fs stage la j tL t)
        (fun _ => A) ((idA, idB), ())
    B_cka_u tL par A :=
      runAdv P (CkaG Pt) gDF dU () w q (2 + 2 * q) c (R.B_cka_u tL par)
        (fun _ => A) ((idA, idB), ())
    B_prng_u tL par t A :=
      runAdv P (PrngG Pt) gDF dU () w q (min (2 + 2 * q) (q + 3)) c (R.B_prng_u tL par t)
        (fun _ => A) ((idA, idB), ())
    B_fs_u stage la j tL par t A :=
      runAdv P (FsG Pt ℓ) gDF dU () w q (min (2 * q) (q + 2)) c (R.B_fs_u stage la j tL par t)
        (fun _ => A) ((idA, idB), ()) }

theorem wrapSpkRAMReds_toMaps_eq_record {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {w : ℕ} (hw : 64 ≤ w) (q qep : ℕ)
    (idA idB : IdentityKey) (D : SpkRAMReds)
    (hr1 : 6 ≤ D.spkLeakRed.r)
    (hr2 : ∀ j, 6 ≤ (D.hop2PrgRedK j).r)
    (hr3 : ∀ j, 6 ≤ (D.hop2PrfRedK j).r) :
    (wrapSpkRAMReds w idA idB D).toMaps P w q qep = dynSpkMapsAt P w q qep idA idB D := by
  obtain ⟨e1, e2, e3, e4⟩ := wrapSpkRAMReds_toMaps_eq P hw q qep idA idB D hr1 hr2 hr3
  cases hM : (wrapSpkRAMReds w idA idB D).toMaps P w q qep
  dsimp only [dynSpkMapsAt]
  rw [hM] at e1 e2 e3 e4
  congr 1
  · funext s A; exact e1 s A
  · funext F; exact e2 F
  · funext j s A rc; exact e3 j s A rc
  · funext j s A; exact e4 j s A

theorem wrapFsRAMReds_toMaps_eq_record {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {w : ℕ} (hw : 64 ≤ w) (qR qep : ℕ)
    (idA idB : IdentityKey) (F : FsRAMReds)
    (h1 : 6 ≤ F.pubRed.r) (h2 : ∀ m, 6 ≤ (F.prgRedZero m).r)
    (h3 : ∀ la, 6 ≤ (F.multiRed la).r) (h4 : ∀ m, 6 ≤ (F.slotSaltRed m).r)
    (h5 : 6 ≤ F.lSaltRed.r) (h6 : ∀ m, 6 ≤ (F.slotWireRed m).r)
    (h7 : 6 ≤ F.lWireRed.r) (h8 : ∀ m, 6 ≤ (F.prgRedAuth m).r)
    (h9 : ∀ la, 6 ≤ (F.multiRedAuth la).r) :
    (wrapFsRAMReds w idA idB F).toMaps P w qR qep = dynFsMapsAt P w qR qep idA idB F := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
    wrapFsRAMReds_toMaps_eq P hw qR qep idA idB F h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases hM : (wrapFsRAMReds w idA idB F).toMaps P w qR qep
  dsimp only [dynFsMapsAt]
  rw [hM] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  congr 1
  · funext A; exact e1 A
  · funext m A rc; exact e2 m A rc
  · funext la A; exact e3 la A
  · funext m A; exact e4 m A
  · funext A; exact e5 A
  · funext m A; exact e6 m A
  · funext A; exact e7 A
  · funext m A rc; exact e8 m A rc
  · funext la A; exact e9 la A

theorem wrapFig8RAMReds_toMaps_eq_record {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {w : ℕ} (hw : 64 ≤ w) (q qep : ℕ)
    (idA idB : IdentityKey) (D : Fig8RAMReds)
    (h1 : 6 ≤ D.challSim.r) (h2 : ∀ i, 6 ≤ (D.privRedB i).r)
    (h3 : ∀ tL, 6 ≤ (D.redCKAAuth tL).r) (h4 : ∀ tL t, 6 ≤ (D.redPRNGAuth tL t).r)
    (h5 : ∀ stage la j tL t, 6 ≤ (D.redFSAuth stage la j tL t).r)
    (h6 : ∀ tL i, 6 ≤ (D.redCKAPriv tL i).r) (h7 : ∀ tL i, 6 ≤ (D.redCKAPrivU tL i).r)
    (h8 : ∀ tL i, 6 ≤ (D.redPRNGPriv tL i).r) (h9 : ∀ i, 6 ≤ (D.redFSPriv i).r)
    (h10 : ∀ i, 6 ≤ (D.redFSPrivCoin i).r) :
    (wrapFig8RAMReds w idA idB D).toMaps P w q qep = dynFig8MapsAt P w q qep idA idB D := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    wrapFig8RAMReds_toMaps_eq P hw q qep idA idB D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  cases hM : (wrapFig8RAMReds w idA idB D).toMaps P w q qep
  dsimp only [dynFig8MapsAt]
  rw [hM] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  congr 1
  · funext A; exact e1 A
  · funext i A; exact e2 i A
  · funext tL A; exact e3 tL A
  · funext tL t A; exact e4 tL t A
  · funext stage la j tL t A; exact e5 stage la j tL t A
  · funext tL i A; exact e6 tL i A
  · funext tL i A; exact e7 tL i A
  · funext tL i A; exact e8 tL i A
  · funext i A; exact e9 i A
  · funext i A; exact e10 i A

/-- **Exact `=` of `SessionMaps Pt ℓ` records** on `dynSessionRAMFamily` across `64 ≤ w`. -/
theorem dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (by omega) extraTbl n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (by omega) extraTbl n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) :
    let hw0 : 0 < w := by omega
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    ((dynSessionRAMFamily ℓ Pt w hw0 n extraTbl hop2PrgParams hop2PrfParams xSFig8)
      C K idA idB Dh encPt encT decT lam qep q).toMaps P w q qep =
    dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q)) := by
  intro hw0 P
  let R := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q extraTbl
    (hop2PrgParams C K Dh encPt encT decT lam qep q)
    (hop2PrfParams C K Dh encPt encT decT lam qep q)
    (xSFig8 q)
  have hr : 6 ≤ numRegs := by decide
  obtain ⟨⟨hSpk, hFs, hF8⟩, eSimF8, eSimDF, eEp0, eUnif, eChall,
      eCka, ePrng, eFs, eCkaU, ePrngU, eFsU⟩ :=
    wrapSessionRAMReds_toMaps_eq P hw q qep idA idB R
      hr hr hr hr hr
      (fun _ _ => hr) (fun _ _ => hr) (fun _ _ _ _ _ => hr)
      (fun _ _ => hr) (fun _ _ _ => hr) (fun _ _ _ _ _ _ => hr)
  have rSpk := wrapSpkRAMReds_toMaps_eq_record P hw q qep idA idB R.spk
    hr (fun _ => hr) (fun _ => hr)
  have rFs := wrapFsRAMReds_toMaps_eq_record P hw (fsQ q) (qep + 1) idA idB R.fs
    hr (fun _ => hr) (fun _ => hr) (fun _ => hr) hr (fun _ => hr) hr (fun _ => hr) (fun _ => hr)
  have rF8 := wrapFig8RAMReds_toMaps_eq_record P hw q (qep + 1) idA idB R.fig8
    hr (fun _ => hr) (fun _ => hr) (fun _ _ => hr) (fun _ _ _ _ _ => hr)
    (fun _ _ => hr) (fun _ _ => hr) (fun _ _ => hr) (fun _ => hr) (fun _ => hr)
  change (wrapSessionRAMReds w idA idB R).toMaps P w q qep = dynSessionMapsAt P w q qep idA idB R
  cases hM : (wrapSessionRAMReds w idA idB R).toMaps P w q qep
  dsimp only [dynSessionMapsAt]
  rw [hM] at hSpk hFs hF8 eSimF8 eSimDF eEp0 eUnif eChall eCka ePrng eFs eCkaU ePrngU eFsU
  congr 1
  · exact hSpk.trans rSpk
  · exact hF8.trans rF8
  · exact hFs.trans rFs
  · funext A; exact eSimF8 A
  · funext A; exact eSimDF A
  · funext A rc; exact eEp0 A rc
  · funext A rc; exact eUnif A rc
  · funext A; exact eChall A
  · funext tL t A; exact eCka tL t A
  · funext tL t A; exact ePrng tL t A
  · funext stage la j tL t A; exact eFs stage la j tL t A
  · funext tL par A; exact eCkaU tL par A
  · funext tL par t A; exact ePrngU tL par t A
  · funext stage la j tL par t A; exact eFsU stage la j tL par t A

end DynMapsRecords

/-! ## §2. Closed `spkLeakRedU`, `dynSpkLeakRedTier1`, & `dynOuterCoin` Bounds and Agreements -/

section SpkAndOuterCoinDynamic

private theorem liftStaticC_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (liftStaticC c).queries w ws = c.queries w ws := by
  induction c <;> simp only [liftStaticC, Comp.queries, *]

private theorem patchIdsInComp_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (patchIdsInComp c).queries w ws = c.queries w ws := by
  induction c with
  | ret _ => rfl
  | bind c k ihc ihk => simp only [patchIdsInComp, Comp.queries, ihc, ihk]
  | _ => exact liftStaticC_queries_eq w ws _

private theorem comp_renameM_queries_local {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
    {t : Ty S} (c : Comp O' I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (Comp.renameM ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

/-- `dynPatchInitOnlyRed` preserves `totalQueries` identically (`=`) for arbitrary tag/sample
weights `(w, ws)`. -/
theorem dynPatchInitOnlyRed_totalQueries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (dynPatchInitOnlyRed L R₀).totalQueries w ws q = R₀.totalQueries w ws q := by
  dsimp only [dynPatchInitOnlyRed, Computational.Proofs.WordRAM.Session.DynIdsCompile.elimDynInitOnlyRed,
    Computational.Proofs.WordRAM.Session.DynIdsCompile.mkInitOnlyDynRed,
    Computational.Proofs.WordRAM.Session.DynIdBase.elimDynRed, CostedReduction.totalQueries]
  simp only [Comp.queries, comp_renameM_queries_local, elimDynComp_queries, patchIdsInComp_queries_eq,
    Nat.zero_add]

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted `wOpSamp` primitive queries of
`dynSpkLeakRedTier1`** across all `ℓ, qep, q : ℕ`. -/
theorem dynSpkLeakRedTier1_wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessBaseRed_totalQueries]
  have heq := liftRed_dynSpkLeakRedTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
    (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
    (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_spkLeakRed_wOpSamp_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  rw [liftSessBaseRed_totalQueries] at hstat
  dsimp only [v1SpkHaltedTier1] at hstat
  rw [mkSpkCostedRedsHalted_spkLeakRed] at hstat
  exact (le_of_eq heq).trans hstat

/-- **Unconditional `q + 1` bound on game-side `extractPtPrfBaseIface` queries of
`dynSpkLeakRedTier1`** across all `ℓ, qep, q : ℕ`. -/
theorem dynSpkLeakRedTier1_gameQueries_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  dsimp only [dynSpkLeakRedTier1]
  rw [dynPatchInitOnlyRed_totalQueries_eq]
  have h := v1SpkHaltedTier1_spkLeakRed_gameQueries_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  dsimp only [v1SpkHaltedTier1] at h
  rwa [mkSpkCostedRedsHalted_spkLeakRed] at h

/-- **Unconditional `AdvEq` congruence of `spkLeakRedU` on `dynSessionMapsAt`** (`0` open
hypotheses). -/
theorem dynSessionMapsAt_spkLeakRedU_congr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) (w q qep : ℕ) (idA idB : IdentityKey) (R : SessionRAMReds)
    {F F' : BitVec 256 → OracleComp (unifSpec + PtPrfG Pt) Bool}
    (hFF' : ∀ x, AdvEq (F x) (F' x)) :
    AdvEq ((dynSessionMapsAt P w q qep idA idB R).spk.spkLeakRedU F)
      ((dynSessionMapsAt P w q qep idA idB R).spk.spkLeakRedU F') :=
  runAdv_advEq P (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256) w (q + 1) (q + 1)
    (spkLeakRedUBudgetN q) R.spk.spkLeakRedU hFF' ()

/-- **Unconditional `AdvEq` agreement of `spkLeakRedU` on `dynSessionMapsAt (dynSessionRAMReds …)`**
against `dslMaps q (v1SessionRedsHaltedClamped …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_spkLeakRedU_agree {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams xSFig8
    let R_cl := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ F, (sessionClassesAbs Pt ℓ w n q).prfFam F →
      AdvEq ((dynSessionMapsAt P_args w q qep idA idB R_dyn).spk.spkLeakRedU F)
        ((dslMaps q R_cl).spk.spkLeakRedU F) := by
  intro hw0 P_args R_dyn R_cl F hF
  have hSessB :=
    v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hSpkB := hSessB.1.2.1
  have hClampedEq := v1SessionRedsHaltedClamped_spkLeakRedU ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hCost : (spkLeakRedUAtomicProg (Pt := Pt) ℓ).totalCost (q + 1) ≤ spkLeakRedUBudgetN q := by
    have h0 := hSpkB.1
    rwa [hClampedEq] at h0
  have hQOut : (spkLeakRedUAtomicProg (Pt := Pt) ℓ).totalQueries (fun _ => 1) (fun _ => 0)
      (q + 1) ≤ q + 1 := by
    have h0 := hSpkB.2.2.1
    rwa [hClampedEq] at h0
  dsimp only [dynSessionMapsAt, dynSpkMapsAt, R_dyn, dynSessionRAMReds,
    Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynSpkCompiledReds,
    dslMaps, spkDslMaps, evalSpkLeakRedU]
  rw [hClampedEq]
  exact compilePureRestAdv_runAdv (I := extractPtPrfBaseIface ℓ Pt) (aIn := BV256)
    (extractPtPrfBaseWireBij ℓ Pt) (extractPtPrfBase_fwdU ℓ Pt)
    (gameOf (PtPrfG Pt)) (0 : BitVec 256) hw0
    (q + 1) (q + 1) (spkLeakRedUBudgetN q)
    (sessionClassesAbs Pt ℓ w n q).prfFam
    (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT 0 w hw0)
    (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    hCost hQOut
    (spkLeakRedUAtomic_simHoles hLaw hPtFixed C K Dh encPt encT decT hWin hℓ hW) F hF

end SpkAndOuterCoinDynamic

/-! ## §3. Master Dynamic `SessionRAMLinkWAbs` & `#67 COMP-SESS-1` (`HeadlineClose.hSessFam`) Combiner -/

section MasterDynSessionLink

/-- **Dynamic Slice Bundle on `dynSessionMapsAt … (dynSessionRAMReds …)`** (`spqrStateSplitInlineInst`
and `spkLeakRedU` agreement + congruence already discharged internally). -/
structure DynSessionLinkSlices (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
    fun C K Dh encPt encT decT lam qep q j =>
      mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
  hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) :=
    fun C K Dh encPt encT decT lam qep q j =>
      mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        (atomicSpqrStateSplitTbl ℓ Pt w) n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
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
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
          (atomicSpqrStateSplitTbl ℓ Pt w)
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
        let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
          (atomicSpqrStateSplitTbl ℓ Pt w)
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

/-- Shared `WFits Pt ℓ` assembled from `DynSessionLinkSlices`. -/
@[expose] def dynAssembleWFits {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n : ℕ} {hWin : RAMWordWindow w}
    (S : DynSessionLinkSlices Pt ℓ w n hWin) (C : Crypto) (qep q : ℕ) : WFits Pt ℓ where
  f8 := sharedWF_f8 Pt ℓ w n q
  df := S.WF_df C qep q
  fs := sharedWF_fs Pt ℓ w n q
  pub := S.WF_pub C qep q
  slot := S.WF_slot C qep q
  wire := wireGameFit (lWire C protoSignalCodec ℓ)

/-- **Master `SessionRAMLinkWAbs` Combiner on `dynSessionRAMFamily`:**
rewrites `(dynSessionRAMFamily …).toMaps` to `dynSessionMapsAt … (dynSessionRAMReds …)` via
`dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt`, bridges `v1SpkHaltedTier1` to
`v1SessionRedsHaltedClamped` via `spkDslMaps_v1SpkHaltedTier1_eq_clamped`, and discharges
`spkLeakRedU` congruence/agreement, `pres`, `refuse`, and `adv` automatically. -/
theorem sessionRAMLinkWAbs_dynSessionRAMFamily {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (S : DynSessionLinkSlices Pt ℓ w n hWin) :
    let WF := dynAssembleWFits S
    SessionRAMLinkWAbs ℓ w n WF
      (dynSessionRAMFamily ℓ Pt w (pos_of_ramWordWindow hWin) n
        (atomicSpqrStateSplitTbl ℓ Pt w) S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n))
      (fun C qep q => relaxClassesWF (WF C qep q) (sessionClassesAbs Pt ℓ w n q)) := by
  let WF := dynAssembleWFits S
  have hw64 : 64 ≤ w := hWin.1
  let hw0 := pos_of_ramWordWindow hWin
  have hCongrR : ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        SessCongrW (WF C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
          (((dynSessionRAMFamily ℓ Pt w hw0 n (atomicSpqrStateSplitTbl ℓ Pt w)
              S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n))
            C K idA idB Dh encPt encT decT 0 qep q).toMaps
            (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep) := by
    intro C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    rw [dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt hw64 n C K idA idB Dh encPt encT decT 0
      qep q (atomicSpqrStateSplitTbl ℓ Pt w) S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)]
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
        rw [dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt hw64 n C K idA idB Dh encPt encT decT 0
          qep q (atomicSpqrStateSplitTbl ℓ Pt w) S.hop2PrgParams S.hop2PrfParams (dynFig8XS ℓ n)]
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
            spkLeakRedU := dynSessionMapsAt_spkLeakRedU_agree hLaw hPtFixed hWin hℓ hW
              C K idA idB Dh encPt encT decT (atomicSpqrStateSplitTbl ℓ Pt w)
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


end MasterDynSessionLink

/-! ## §4. Banked Chain Stage Bridges for `SC1` (`Step1Spec` / `Step2Spec` & `BankedPrefixLink`) -/

section BankedPrefixLinkBridges


/-- **Direct `SessionPrefixChainInLeafClasses` reducer for `SC1` (`BankedPrefixLink`):**
rewrites `(D w nIO hWin C K o.1.1 o.1.2.1 …).toMaps P_args w q qep` to
`dynSessionMapsAt P_args w q qep o.1.1 o.1.2.1 (dynSessionRAMReds …)`, so banks `4..11` link the
single `(idA, idB)`-independent `dynSessionRAMReds` bundle directly on `((o.1.1, o.1.2.1), x)`
without ever executing `prependConstIds` / `prependConstIds2`. -/
theorem sessionPrefixChainInLeafClasses_of_dynMaps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (hop2PrgF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hDyn :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
        (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
      ∀ (w n T_ki D_B c_pref : ℕ),
        let nAns := sessionGameAnsBound ℓ qep n
        let nIO := sessionIOBound ℓ qep n
        ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
        RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
        Fits w D_B →
        ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
          PrefixSessMPrimRAMWithin ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
            w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
          let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
          let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
          let T_H := sessionTimeH ℓ qep qInst T_ki n
          let D_H := sessionDescH D_sess D_B
          let c_H := c_pref + sessionPrimCap ℓ qep qInst
          let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
            (pos_of_ramWordWindow hWin) nIO qep q (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w nIO hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w nIO hWin C K Dh encPt encT decT 0 qep q)
            (dynFig8XS ℓ nIO q)
          SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
            (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
            (fun o => dynSessionMapsAt P_args w q qep o.1.1 o.1.2.1 R_dyn)
            A_sm_ram ∧
          ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
            SessionRAMLinkWAbs ℓ w nIO WF
              (dynSessionRAMFamily ℓ Pt w (pos_of_ramWordWindow hWin) nIO
                (atomicSpqrStateSplitTbl ℓ Pt w) (hop2PrgF w nIO hWin) (hop2PrfF w nIO hWin)
                (dynFig8XS ℓ nIO)) Kc ∧
            slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
            ∀ X, (Kc C qep q).slot X →
              ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀) :
    SessionPrefixChainInLeafClasses D_sess ℓ
      (fun w n hWin =>
        dynSessionRAMFamily ℓ Pt w (pos_of_ramWordWindow hWin) n
          (atomicSpqrStateSplitTbl ℓ Pt w) (hop2PrgF w n hWin) (hop2PrfF w n hWin)
          (dynFig8XS ℓ n)) := by
  intro hLaw hPtFixed P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqInst hq32
    w n T_ki D_B c_pref nAns nIO hWin hnMin hW hFitD St oa_ram A_sm_ram hPref
    MP P_args T_H D_H c_H
  have hEq :
      (fun o : PrefixCtx × St =>
        ((dynSessionRAMFamily ℓ Pt w (pos_of_ramWordWindow hWin) nIO
            (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w nIO hWin)
            (hop2PrfF w nIO hWin)
            (dynFig8XS ℓ nIO))
          C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps P_args w q qep) =
      (fun o : PrefixCtx × St =>
        dynSessionMapsAt P_args w q qep o.1.1 o.1.2.1
          (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
            nIO qep q (atomicSpqrStateSplitTbl ℓ Pt w)
            (hop2PrgF w nIO hWin C K Dh encPt encT decT 0 qep q)
            (hop2PrfF w nIO hWin C K Dh encPt encT decT 0 qep q)
            (dynFig8XS ℓ nIO q))) := by
    funext o
    exact dynSessionRAMFamily_toMaps_eq_dynSessionMapsAt hWin.1 nIO
      C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q
      (atomicSpqrStateSplitTbl ℓ Pt w)
      (hop2PrgF w nIO hWin)
      (hop2PrfF w nIO hWin)
      (dynFig8XS ℓ nIO)
  dsimp only []
  rw [hEq]
  exact hDyn hLaw hPtFixed P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqInst hq32
    w n T_ki D_B c_pref hWin hnMin hW hFitD oa_ram A_sm_ram hPref

end BankedPrefixLinkBridges

/-! ## §5. Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Satisfiability Witnesses -/

section SatisfiabilityWitnesses


end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.DynSessionBounded
