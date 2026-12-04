/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsCostedRedsInst appears in fsCompileOKR_of_instR / fsCompileSimR_of_instR
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import Assembly/Classes/qbClasses appear in public link theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import Fig8RedParams/OuterDFRedParams appear in SessionCompileParams
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import Fig8UnliftBoundHoles/OuterDFUnliftBoundHoles/SimHoles appear in SessionBoundHoles/SessionSimHoles
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import FsCompileCodeR/FsCompileOKR/FsCompileSimR/FsInstOKR/FsInstSimR appear in SessionCompileParams
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstSimRW appears in SessionSimHoles
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SpkRedParams/OuterCoinRedParams/BoundHoles/SimHoles appear in SessionCompileParams
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# Full `SessionRAMLink` and `SessionSecureRAM` instantiation from SC2 + SC3 + SC4

**Not trusted.** Combines the four macro-free (`RAMMacros.none`) word-RAM compile layers across the
entire Session reduction bundle (`v1SessionRedsHaltedClamped ℓ` → `SessionRAMReds`), with **zero**
remaining `hcost` or `qOut` holes across all 34 reductions:

* **FS-AEAD (`FsRAMReds`)**: SC2's `FsReSamp.compileFsRAMRedsR` + `FsSimW` (`fsRAMRedsOK_compileR`,
  `fsCompileOKR_of_instR`, and `FsInstSimRW` / `fsToMaps_agreeW_instR_session` discharging all 9
  `hcost` and `hY` obligations via `FsLiftCost` and `FsQueryCaps` whenever `R.fs = fsCostedRedsInst`).
* **Figure 8 (`Fig8RAMReds`) + outer `SessG` simulators & `DeliverForge` (`OuterDFCompiled`)**:
  SC3's `Fig8Compile` + `Fig8LiftCostsClamped` (`fig8RAMRedsOK_clamped`, `outerDF_advRedOK_clamped`,
  `fig8CompileAgree_clamped`, `outerDFCompileAgree_clamped`, discharging all 19 `hcost` bounds and
  all 22 `qOut` bounds unconditionally).
* **Signed pre-key (`SpkRAMReds`) + outer `rootKdfAsPrg` distinguishers (`OuterCoinCompiled`)**:
  SC4's `SpkCompile.compileSpkReds` and `compileOuterCoin` (`spkRAMRedsOK_compile`,
  `outerCoin_coinRedOK_compile`, `spkCompileAgree_of_holes`, `outerCoinCompileAgree_of_holes`,
  discharging all 6 `hcost` bounds and all 4 `hqOut` bounds unconditionally).
* **Adversary classes (`sessionClassesAt`)**: SC4's `ClassesInst` discharges `adv`, `refuse`, and the
  `qbClasses` half of `pres` unconditionally, and guards `natFitClassesAt` by `RAMWidthOK` so
  `SessionLinkHoles` is strictly satisfiable for all `(qep, q)` and reduces `Assembly.SessionRAMLink`
  solely to the leaf per-reduction compiler/simulation invariants and `SessPresNatFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Fig8Maps FsMaps SessAdv SessionMaps idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SessPrimArgs SessionRAMFamily
  SessionRAMReds SessionRAMRedsOK SessionSecureRAM SlotG fsQ sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds FsCostedReds fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow ramWireMax)
open ReductionDsl (fig8SmCodec fig8SmCodecDF fsaeadPubCodec fsaeadRatchetCodec slotOtccaCodec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.Assembly (SessionRAMLinkW)
open Computational.Proofs.WordRAM.Session.ClassesInst (Classes.inter SessPres.inter qbClasses
  qbClasses_adv qbClasses_refuse qbClasses_sessPres)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (Fig8CompileAgree Fig8RedParams
  OuterDFRedParams compileFig8Reds compileOuterDF)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftBoundHoles
  Fig8UnliftSimHoles OuterDFUnliftBoundHoles OuterDFUnliftSimHoles fig8CompileAgree_clamped
  fig8RAMRedsOK_clamped outerDFCompileAgree_clamped outerDF_advRedOK_clamped)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR FsCompileOKR FsCompileSimR
 FsInstOKR FsInstSimR FsMapsAgreeDEq compileFsRAMRedsR)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstSimRW fsToMaps_agreeW_instR_session)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq Classes Fig8AgreeW FsAgree FsAgreeW
  SessAgreeW SessCongrW SessPres WFits wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (fig8ChallSim_pres_natFit
  fig8PrivRedB_pres_natFit fsPubRed_pres_natFit fsSlotSaltRed_pres_natFit fsSlotWireRed_pres_natFit
  outerChallSimDF_pres_natFit)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinBoundHoles OuterCoinRedParams
 OuterCoinSimHoles SpkBoundHoles SpkRedParams SpkSimHoles compileOuterCoin compileSpkReds)

namespace Computational.Proofs.WordRAM.Session.LinkInst

/-! ## 1. Agreement & `fsCostedRedsInst` bridges -/

/-- Compiler code parameters across all 5 slices (`spk`, `fig8`, `fs`, `outerDF`, `outerCoin`) of a
single `SessionRAMReds` member at word width `w` (`0 < w`). -/
structure SessionCompileParams (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (w : ℕ) (hw : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  spk : SpkRedParams ℓ Pt C K Dh encPt encT decT lam
  fig8 : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam
  fs : FsCompileCodeR ℓ Pt C encT w hw
  outerDF : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam
  outerCoin : OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam

/-- **Compile `v1SessionRedsHaltedClamped` into a complete `SessionRAMReds` bundle** at word width
`w` (`0 < w`). -/
@[expose] def compileSessionReds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (P : SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT lam) :
    SessionRAMReds :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let dDF := compileOuterDF w R P.outerDF
  let dCoin := compileOuterCoin w R P.outerCoin
  { spk := compileSpkReds w R.spk P.spk
    fig8 := compileFig8Reds w R.fig8 P.fig8
    fs := compileFsRAMRedsR ℓ Pt C encT w hw P.fs R.fs
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := dCoin.epoch0Red
    uniformStartRed := dCoin.uniformStartRed
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- Family-indexed `SessionCompileParams` across all arguments of `SessionRAMFamily Pt`. -/
abbrev SessionFamilyParams (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (w : ℕ) (hw : 0 < w) : Type :=
  (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT lam

/-- **Compiled `SessionRAMFamily Pt`** built from `SessionFamilyParams`. -/
@[expose] def compileSessionFamily {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (PF : SessionFamilyParams ℓ Pt w hw) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    compileSessionReds hw C K idA idB Dh encPt encT decT lam qep q
      (PF C K idA idB Dh encPt encT decT lam qep q)

/-! ## 3. Full `SessionRAMRedsOK` and `MapsCongr.SessAgree` assembly -/

/-- Per-member resource-bound compiler holes for `compileSessionReds` (**zero `hcost` holes** across
all 34 reductions: `Spk`, `Fig8`, `Fs`, `OuterDF`, and `OuterCoin`). -/
structure SessionBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w) (n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (P : SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT lam) : Prop where
  spk :
    SpkBoundHoles w n q qep
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk P.spk
  fig8 :
    Fig8UnliftBoundHoles w n q (qep + 1)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 P.fig8
  fs :
    FsInstOKR w hw n (fsQ q) (qep + 1) P.fs (idsOf idA idB)
  outerDF :
    OuterDFUnliftBoundHoles w n qep q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P.outerDF
  outerCoin :
    OuterCoinBoundHoles w n qep q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P.outerCoin

/-- Per-member simulation holes for `compileSessionReds` at `lam = 0` on class `Kc` and answer-fit
bundle `WF : WFits Pt ℓ` (**zero `hcost` holes and zero `qOut` / `hY` holes** across all 34
reductions: `Spk`, `Fig8`, `Fs`, `OuterDF`, and `OuterCoin`; 100% satisfiable at `w = 64`). -/
structure SessionSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {w : ℕ} (hw : 0 < w)
    (WF : WFits Pt ℓ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (Kc : Classes Pt ℓ)
    (P : SessionCompileParams ℓ Pt w hw C K Dh encPt encT decT 0) : Prop where
  spk :
    SpkSimHoles hw q Kc.sess Kc.prfFam
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).spk P.spk
  fig8 :
    Fig8UnliftSimHoles WF w q (qep + 1) Kc.f8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8 P.fig8
  fs :
    FsInstSimRW (idOf := idsOf idA idB)
      (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
      WF w hw (fsQ q) P.fs Kc.fs Kc.pub Kc.slot
  outerDF :
    OuterDFUnliftSimHoles WF w qep q Kc.sess Kc.df
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q) P.outerDF
  outerCoin :
    OuterCoinSimHoles hw q Kc.sess
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q) P.outerCoin

/-- Intermediate game-query `.nat`-leaf width predicate bundle (`sess` and `prfFam` are `True`
because `e2eSessionCodec.Q` and `extractPtPrfCodec.Q` have no `.nat` leaves: see
`ClassesInst.natFieldsFit_e2eSession` and `natFieldsFit_extractPtPrf`). -/
@[expose] def natFitClasses (Pt : Type) [Zero Pt] (ℓ w : ℕ) : Classes Pt ℓ where
  sess _ := True
  f8 X := AllGameQueries (G := Fig8G Pt ℓ)
    (natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc) X
  df X := AllGameQueries (G := Fig8DFG Pt ℓ)
    (natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) X
  fs X := AllGameQueries (G := FsG Pt ℓ)
    (natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc) X
  pub X := AllGameQueries (G := FsPubG Pt ℓ)
    (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X
  slot X := AllGameQueries (G := SlotG Pt ℓ)
    (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc) X
  prfFam _ := True

/--Full adversary classes for `SessionRAMLink` inside `RAMWidthOK`: semantic game-query bounds +
`AllGameQueriesFit n` on `sess` (`qbClasses`) intersected with `natFitClasses Pt ℓ w`. -/
@[expose] def sessionClasses (Pt : Type) [Zero Pt] (ℓ w n q : ℕ) : Classes Pt ℓ :=
  Classes.inter (qbClasses Pt ℓ n q) (natFitClasses Pt ℓ w)

/-- `natFitClasses` guarded by `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, matching the
width hypothesis of `SessionRAMLink.ok` and `SessionRAMLink.agree` (outside `RAMWidthOK`, e.g. at
`q ≥ 2 ^ w`, unguarded `SessPres` would fail when reductions increment message/slot counters past
`2 ^ w`). -/
@[expose] def natFitClassesAt (Pt : Type) [Zero Pt] (ℓ w n qep q : ℕ) : Classes Pt ℓ where
  sess _ := True
  f8 X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).f8 X
  df X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).df X
  fs X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).fs X
  pub X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).pub X
  slot X := RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n → (natFitClasses Pt ℓ w).slot X
  prfFam _ := True

/-- Unconditional `SessionRAMLink.adv` for `sessionClasses`. -/
theorem sessionClasses_adv {Pt : Type} [Zero Pt] (ℓ w n q : ℕ)
    (X : SessAdv ℓ)
    (hq : MakesAtMostQueries X q) (hfit : AllGameQueriesFit n X) :
    (sessionClasses Pt ℓ w n q).sess X :=
  ⟨qbClasses_adv Pt ℓ n q X hq hfit, trivial⟩

/-- Unconditional `SessionRAMLink.refuse` for `sessionClasses`. -/
theorem sessionClasses_refuse {Pt : Type} [Zero Pt] (ℓ w n q : ℕ)
    (X : SessAdv ℓ)
    (h : (sessionClasses Pt ℓ w n q).sess X) :
    (sessionClasses Pt ℓ w n q).sess (refuseCorrB0 X) :=
  ⟨qbClasses_refuse Pt ℓ n q X h.1, trivial⟩

/-- Pure `.nat`-leaf preservation obligations across intermediate game codecs on `sessionClasses`
inputs (`spkLeakRed` is omitted because `(natFitClasses Pt ℓ w).prfFam` is `True`, and the
`qbClasses` half of every output is discharged automatically by `qbClasses_sessPres`). -/
structure SessPresNatFit {Pt : Type} [Zero Pt] (ℓ w n qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  pubRed : ∀ X, (sessionClasses Pt ℓ w n q).fs X → (natFitClasses Pt ℓ w).pub (M'.fs.pubRed X)
  multiRed : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRed la X)
  multiRedAuth : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRedAuth la X)
  slotSaltRed : ∀ j < fsSlotCount (fsQ q), ∀ X,
    (sessionClasses Pt ℓ w n q).slot X →
      (natFitClasses Pt ℓ w).slot
        (M'.fs.slotSaltRed (slotToHybridHopIndex (fsQ q) j) X)
  slotWireRed : ∀ j < fsSlotCount (fsQ q), ∀ X,
    (sessionClasses Pt ℓ w n q).slot X →
      (natFitClasses Pt ℓ w).slot
        (M'.fs.slotWireRed (slotToHybridHopIndex (fsQ q) j) X)
  challSim : ∀ X, (sessionClasses Pt ℓ w n q).f8 X → (natFitClasses Pt ℓ w).f8 (M'.fig8.challSim X)
  privRedB : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).f8 (M'.fig8.privRedB i X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q + 1, ∀ stage la X, (sessionClasses Pt ℓ w n q).f8 X →
        (natFitClasses Pt ℓ w).fs (M'.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPrivCoin i X)
  simFig8 : ∀ X, (sessionClasses Pt ℓ w n q).sess X → (natFitClasses Pt ℓ w).f8 (M'.simFig8 X)
  simDeliverForge : ∀ X, (sessionClasses Pt ℓ w n q).sess X →
    (natFitClasses Pt ℓ w).df (M'.simDeliverForge X)
  challSimDF : ∀ X, (sessionClasses Pt ℓ w n q).df X → (natFitClasses Pt ℓ w).df (M'.challSimDF X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q, ∀ stage la X, (sessionClasses Pt ℓ w n q).df X →
        (natFitClasses Pt ℓ w).fs (M'.B_fs_u stage la j tL par t X)

/-- Remaining 10 `.nat`-leaf preservation obligations in `SessPresNatFit` for
`v1SessionRedsHaltedClamped` after discharging `pubRed`, `slotSaltRed`, `slotWireRed`,
`fig8.challSim`, `fig8.privRedB`, and `challSimDF` unconditionally in `SessPresNatFitProofs`. -/
structure SessPresNatFitRest {Pt : Type} [Zero Pt] (ℓ w n qep q : ℕ)
    (M' : SessionMaps Pt ℓ) : Prop where
  multiRed : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRed la X)
  multiRedAuth : ∀ la X, (sessionClasses Pt ℓ w n q).pub X →
    (natFitClasses Pt ℓ w).slot (M'.fs.multiRedAuth la X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q + 1, ∀ stage la X, (sessionClasses Pt ℓ w n q).f8 X →
        (natFitClasses Pt ℓ w).fs (M'.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i < (qep + 1) + 1, ∀ X, (sessionClasses Pt ℓ w n q).f8 X →
    (natFitClasses Pt ℓ w).fs (M'.fig8.redFSPrivCoin i X)
  simFig8 : ∀ X, (sessionClasses Pt ℓ w n q).sess X → (natFitClasses Pt ℓ w).f8 (M'.simFig8 X)
  simDeliverForge : ∀ X, (sessionClasses Pt ℓ w n q).sess X →
    (natFitClasses Pt ℓ w).df (M'.simDeliverForge X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la X,
    (sessionClasses Pt ℓ w n q).df X →
      (natFitClasses Pt ℓ w).fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      ∀ j < q, ∀ stage la X, (sessionClasses Pt ℓ w n q).df X →
        (natFitClasses Pt ℓ w).fs (M'.B_fs_u stage la j tL par t X)

/-- Positive word width from `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem pos_of_ramWordWindow {w : ℕ} (hWin : RAMWordWindow w) : 0 < w := by
  have h64 := hWin.1
  omega

/-- **Leaf compiler/cost/width obligations instantiating `SessionRAMLinkW` at `(w, n)`
(`w = 64` compatible).**

### Satisfiability argument (at `w = 64`, `RAMWordWindow w`, `RAMMacros.none`, fixed-width `Pt`)
* `PF`: macro-free inline `ExtCode` / `ExtCodeC` (`CompMFTable`, `FsExtCode`,
  `UnifSampRandAtomic.atomicSampCodeR`) and `RedCode` / `RedCode2` (`Native/SessLay` +
  `Native/SerI` + `Native/SessQuerySer` + `Native/SessAnsBridge`, using fixed `k`-bit point
  encodings on `Pt`, e.g. `k = 256` for `X25519Pt`) at `B = 35` (`28 ≤ B ≤ 35`,
  `23 * w + 30 ≤ 4446 ≤ 4480 = 128 * B` across the entire `RAMWordWindow w` `64 ≤ w ≤ 192`).
* `WF` & `wireFit`: take `(WF C qep q).f8` / `.df` / `.fs` / `.pub` / `.slot` to bound `.nat`
  counter leaves in intermediate game answers by `< 2 ^ w` and skipped-key / ciphertext list lengths
  within `< 2 ^ w` (`SessLay` + `SessAnsBridge`), and take
  `(WF C qep q).wire := wireGameFit (lWire C protoSignalCodec ℓ)` (whose `lWire` ciphertexts have
  byte length `≤ 128 + ℓ < 2 ^ 64` when `ℓ < 10 ^ 6`), discharging `wireFit` by `id`.
* `boundHoles` & `simHoles`: per-reduction `CompileSim` / `CompileSim2` halting, `descBits < 2 ^ 64`,
  `tStep ≤ ramTime`, and `Reach`-guarded `compileRedB_eval_eqR_stateful_q` simulation invariants —
  **all 34 lifted `totalCost` (`hcost`) and output-query (`qOut` / `hY`) obligations are discharged
  unconditionally** (`Fs` via `fsCompileOKR_of_instR`, `Fig8` / `OuterDF` via `Fig8LiftCostsClamped`,
  and `Spk` / `OuterCoin` via `SpkCompile`), with `Q` along `Reach` dropping unreachable `SessOp`
  tags and bounding `SpqrChainV` lengths `< 2 ^ 32 < 2 ^ w`.
* `congrW`: on `compileSessionReds`, for any `X, X'` with `AdvEqW WF_G X X'` and
  `X' ∈ sessionClasses Pt ℓ w n q`, `X'` makes `≤ qF` game queries all satisfying `Q_in`, so under
  any `ImplWFit WF_W` challenger `X` has zero probability of issuing a query outside `Q_in` or past
  `qF` before receiving a non-`WF_G` answer, while along `Reach` + `Q_in` + `ImplWFit WF_W` the
  compiled phase preserves `InvN`/`Reach` and emits answers in `WF_G`.
* `natFitPres`: under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` and on `sessionClasses`
  inputs (`MakesAtMostQueries X q` / `MakesAtMostQueries X (fsQ q)` plus `.nat` leaves `< 2 ^ w`),
  6 of the 16 `SessPresNatFit` obligations (`pubRed`, `slotSaltRed`, `slotWireRed`,
  `fig8.challSim`, `fig8.privRedB`, `challSimDF`) are discharged unconditionally by
  `SessPresNatFitProofs`, and for the remaining 10 obligations (`SessPresNatFitRest`) `q + 4 < 2 ^ w`
  and every epoch/message/slot `.nat` leaf emitted by `v1SessionRedsHaltedClamped` is either
  forwarded verbatim from an input query (`< 2 ^ w`) or bounded by a clamped reduction counter
  (`≤ max (q + 4) (2 ^ 32) < 2 ^ 64 ≤ 2 ^ w`). -/
structure SessionLinkHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) where
  /-- Concrete compiler code parameters across the Session family. -/
  PF : SessionFamilyParams ℓ Pt w (pos_of_ramWordWindow hWin)
  /-- Intermediate/wire oracle answer-fit invariants at `(C, qep, q)`. -/
  WF : Crypto → ℕ → ℕ → WFits Pt ℓ
  /-- `(WF C qep q).wire` contains `wireGameFit (lWire C protoSignalCodec ℓ)`. -/
  wireFit : ∀ C qep q t y, wireGameFit (lWire C protoSignalCodec ℓ) t y → (WF C qep q).wire t y
  /-- Per-member `SessionRAMRedsOK` compiler/cost obligations under `RAMWidthOK`. -/
  boundHoles : ∀ C K idA idB Dh encPt encT decT lam qep q,
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionBoundHoles (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam qep q
        (PF C K idA idB Dh encPt encT decT lam qep q)
  /-- `WF`-indexed congruence of `compileSessionReds.toMaps` at `lam = 0` under `RAMWidthOK`. -/
  congrW : ∀ C K idA idB Dh encPt encT decT qep q,
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessCongrW (WF C qep q) (sessionClasses Pt ℓ w n q) qep q
        ((compileSessionReds (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT decT 0 qep q
          (PF C K idA idB Dh encPt encT decT 0 qep q)).toMaps
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep)
  /-- Per-member `reSampR` + `WF`-indexed simulation obligations at `lam = 0` under `RAMWidthOK`. -/
  simHoles : ∀ C K idA idB Dh encPt encT decT qep q,
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessionSimHoles (pos_of_ramWordWindow hWin) (WF C qep q) C K idA idB Dh encPt encT decT qep q
        (sessionClasses Pt ℓ w n q) (PF C K idA idB Dh encPt encT decT 0 qep q)
  /-- Preservation of the remaining 10 `.nat`-leaf width bounds (`< 2 ^ w`) across intermediate
  game codecs on `sessionClasses` inputs under `RAMWidthOK` (`qbClasses` query caps are discharged
  automatically by `qbClasses_sessPres`, and 6 of the 16 `SessPresNatFit` fields are discharged
  unconditionally by `SessPresNatFitProofs`). -/
  natFitPres : ∀ C K idA idB Dh encPt encT decT qep q,
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
      SessPresNatFitRest ℓ w n qep q
        (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q))

end Computational.Proofs.WordRAM.Session.LinkInst
