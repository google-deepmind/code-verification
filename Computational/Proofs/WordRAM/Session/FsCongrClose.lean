/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCongrDsl  -- proof-setup: allow-public-import FsCongrW, FsRamCongrHoles, and dslMaps appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW, FsInstAdv2SimRW, FsInstCoin2SimRW, FsInstSimRW, and RedHoles2NYBT appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import FsCongrResidual, FsSimResidual, FsSlice, and fsCompileCodeInst appear in public signatures
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsWireSurj

/-!
# `FsSlice.congr_fs` Closure (`#39 SESS-FS-10`) from Phase-Granular Simulation (`Session/FsCongrClose`)

**Not trusted.** Eliminates any separate congruence residual (`FsCongrResidual` / `FsSlice.congr_fs`)
by deriving **both** halves of `FsSlice.congr_fs` — the compiled Word-RAM `toMaps` `FsCongrW` and the
pure-DSL `dslMaps` `FsCongrW` — directly from the 9-reduction phase-granular simulation bundle
`FsPhaseSimRW` (5 `FsInstAdv1SimRW` + 2 `FsCoin2PhaseSimRW` + 2 `FsAdv2PhaseSimRW`), mirroring
`Fig8WFitProofs.fig8_slice_congrW_clamped` (`#50 SESS-FIG8-11`):

1. **Phase-granular 2-stage simulation bundles (`§1`)**:
   * `FsAdv2PhaseSimRW` (with `.toInstSimRW : FsAdv2PhaseSimRW → FsInstAdv2SimRW`) and
     `FsCoin2PhaseSimRW` (with `.toInstSimRW : FsCoin2PhaseSimRW → FsInstCoin2SimRW` and
     `.toCongrSim`), exposing `Q` and per-phase `compQFit` so both `FsInstSimRW` and
     `FsRamCongrHoles` consume a single proof per reduction.
   * `FsPhaseSimRW` (and `.toFsInstSimRW : FsPhaseSimRW → FsInstSimRW`).
2. **Compiled + DSL `FsSlice.congr_fs` closure (`§2`)**:
   * `fsRamCongrHoles_of_phaseSim` & `congr_fs_compiled_of_phaseSim`: combine `FsPhaseSimRW` with
     `FsCongrDsl.{pubRed,slotSaltRed,lSaltRed,slotWireRed,lWireRed}_dslRedWFit`,
     `FsCongrDsl.{prgRedZero,prgRedAuth}_dsl2CoinStepWF`,
     `FsCongrDsl.{multiRed,multiRedAuth}_dsl2StepWF`,
     `FsSimW.{prgRedZeroR,prgRedAuthR,multiRedR,multiRedAuthR}_handlePost_zero`, and
     `FsAtomicBounds.fsCostedRedsInst_bounds` to construct `FsRamCongrHoles` and hence compiled
     `FsCongrW`.
   * `fs_slice_congrW_of_phaseSim` & `fsSliceOfPhaseSim`: pair compiled `FsCongrW` with
     `FsCongrDsl.congr_fs_dsl_session`, closing `#39 SESS-FS-10` (`FsCongrResidual`) from
     simulation alone, plus `fsSliceOfRemainingSim` plugging in `FsSimPubInst.pubRed_instSimRW`
     (`#30 SESS-FS-1`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoVerification.E2E (Bytes FsPubAdv SlotAdv idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advDflt
  advWire2 coinDflt coinWire2 fsQ gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec GameWireCodec LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow)
open ReductionDsl (BV256 GameCodec Iface TwoStageCostedReduction atomicFsOps atomicSig)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv2Code fsLiftRest2 fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsWF_pub fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (congr_fs_dsl_session lSaltRed_dslRedWFit
  lWireRed_dslRedWFit multiRedAuth_dsl2StepWF multiRed_dsl2StepWF prgRedAuth_dsl2CoinStepWF
  prgRedZero_dsl2CoinStepWF pubRed_dslRedWFit ramAdv2CongrOK_of_phaseHoles
  ramCoin2CongrOK_of_phaseHoles slotSaltRed_dslRedWFit slotWireRed_dslRedWFit)
open Computational.Proofs.WordRAM.Session.FsCongrInst (FsRamCongrHoles congr_fs_ram_of_holes
  fsWF_pub_default fsWF_slot_default ramAdv1CongrOK_of_instSimRW sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR FsCompileCodeR coinOnlyBaseIfaceR
  compileFsRAMRedsR fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R fsSampFn fsaeadPubWireSurjR
  saltPrfWireSurjR slotOtccaWireSurjR wireOtccaSurjR)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pubRed_instSimRW)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries FsInstAdv1SimRW FsInstAdv2SimRW
  FsInstCoin2SimRW FsInstSimRW RedHoles2NYBT multiRedAuthR_handlePost_zero multiRedR_handlePost_zero
  prgRedAuthR_handlePost_zero prgRedZeroR_handlePost_zero)
open Computational.Proofs.WordRAM.Session.FsSliceInst (FsCongrResidual FsSimResidual
  fsSliceOfResidual)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubTargetIface_fwdU
  saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (FsSlice sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (FsCongrW WFits wireGameFit)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)

namespace Computational.Proofs.WordRAM.Session.FsCongrClose

/-! ## 1. Phase-granular 2-stage simulation bundles (`FsAdv2PhaseSimRW`, `FsCoin2PhaseSimRW`) -/

/-- Phase-granular 2-stage assumption-target simulation bundle (`multiRed`, `multiRedAuth`),
exposing `Q : ∀ g', (J.dom g').denote → Prop` and 6-phase `compQFit A Q` so both `FsSimW`
(`.toInstSimRW`) and `FsCongrInst` (`RamAdv2CongrAt`) consume a single shared proof. -/
structure FsAdv2PhaseSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit
      .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let R_lift := fsLiftRest2 ℓ Pt P.C P.encT W I R
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J)
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R_lift.σ.denote → Prop)
      (InvP : G.Domain → RAMSnapshot numRegs → R_lift.π.denote → R_lift.σ.denote → Prop)
      (Reach1 Reach2 : Nat → R_lift.σ.denote → Prop)
      (ReachP : G.Domain → R_lift.π.denote → R_lift.σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYBT _ _ _ _ J _ G Cd .unit .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC R_lift cd.rc
      ((advWire2 ℓ Pt W g () ()).withBridges (wireBridgeT J) (wireBridgeT J))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF () ∧
    compQFit A Q R_lift.init (.cons () .nil) ∧
    (∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
      compQFit A Q R_lift.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n s b, n ≤ qF → Reach1 n s →
      compQFit A Q R_lift.chDone (.cons s (.cons b .nil))) ∧
    (∀ t pv s y, Q_in t → YOK y → ReachP t pv s →
      compQFit A Q R_lift.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
      compQFit A Q R_lift.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n s b y, YOK y → n ≤ qF → Reach2 n s →
      compQFit A Q R_lift.finish (.cons s (.cons b (.cons y .nil)))) ∧
    (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
    (∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W (J.enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' (J.dec (.inl (.inl o)) x' u)) ∧
    (∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W (J.enc (.inr r) x')),
        A (.inr r) x' (J.dec (.inr r) x' u)) ∧
    (∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X ∧
      AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → Q g' x')
        (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false))

/-- Project `FsAdv2PhaseSimRW` to `FsSimW.FsInstAdv2SimRW`. -/
theorem FsAdv2PhaseSimRW.toInstSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {ιW κ : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)] {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireSurj W I}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {w qF : Nat}
    {cd : FsAdv2Code ℓ Pt P.C P.encT W I}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit
      .unit .bool}
    (h : FsAdv2PhaseSimRW P WFit hI g K_in w qF cd R) :
    FsInstAdv2SimRW P WFit hI g K_in w qF cd R where
  hB := h.hB
  hwB := h.hwB
  sim := by
    let J := fsPadIface ℓ Pt P.C P.encT W I
    obtain ⟨enc, A, Q_in, YOK, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP,
      hy, hh, _, _, _, _, _, _, hdflt, hPrimInl, hPrimRest, hChal, hK⟩ := h.sim
    refine ⟨enc, A, Q_in, YOK, fun i => ∀ g' x', J.enc g' x' = i → Q g' x',
      Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, ?_, ?_, ?_, hK⟩
    · intro g' x' hQT
      exact hdflt g' x' (hQT g' x' rfl)
    · intro g' x' hQT hpq u hu
      have hq : Q g' x' := hQT g' x' rfl
      rcases g' with (o | (⟨_, hs⟩ | g₀)) | r
      · exact hPrimInl o x' hq u hu
      · exact nomatch hs
      · exfalso
        obtain ⟨pq, heq⟩ := hpq
        have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']
          rfl
        rw [he] at heq
        cases heq
      · exact hPrimRest r x' hq u hu
    · intro g₀ x' hQT y hwf
      have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
        change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
        rw [hI.enc_eq g₀ x']
        rfl
      exact hChal g₀ x' (hQT (.inl (.inr (.inr g₀))) x' he) y hwf

/-- Phase-granular 2-stage coin-target simulation bundle (`prgRedZero`, `prgRedAuth`), with uniform
`(enc, A, Q_in, YOK, Q)` outside `∀ rc : BitVec 256 × BitVec 256` so `FsCongrInst`
(`RamCoin2CongrAt`) receives a single `rc`-independent `Q_in`. -/
structure FsCoin2PhaseSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)
      G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim :
    let J := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let R_lift := fsLiftCoin2R ℓ Pt P.C P.encT w hw R
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J)
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop),
    YOK () ∧
    (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (coinDflt ℓ Pt (J.enc g' x')))) ∧
    (∀ g' x', Q g' x' →
      ∀ u ∈ support (P.simCoin (J.enc g' x')), A g' x' (J.dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X) ∧
    ∀ rc : BitVec 256 × BitVec 256,
      ∃ (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R_lift.σ.denote → Prop)
        (InvP : G.Domain → RAMSnapshot numRegs → R_lift.π.denote → R_lift.σ.denote → Prop)
        (Reach1 Reach2 : Nat → R_lift.σ.denote → Prop)
        (ReachP : G.Domain → R_lift.π.denote → R_lift.σ.denote → Prop),
      @RedHoles2NYBT _ _ _ _ J _ G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool
        (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
        cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC R_lift cd.rc
        ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
      compQFit A Q R_lift.init (.cons rc .nil) ∧
      (∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
        compQFit A Q R_lift.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach1 n s →
        compQFit A Q R_lift.chDone (.cons s (.cons b .nil))) ∧
      (∀ t pv s y, Q_in t → YOK y → ReachP t pv s →
        compQFit A Q R_lift.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
        compQFit A Q R_lift.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b y, YOK y → n ≤ qF → Reach2 n s →
        compQFit A Q R_lift.finish (.cons s (.cons b (.cons y .nil)))) ∧
      (∀ X, K_in X →
        AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → Q g' x')
          (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false))

/-- Project `FsCoin2PhaseSimRW` to `FsSimW.FsInstCoin2SimRW`. -/
theorem FsCoin2PhaseSimRW.toInstSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w : ℕ} {hw : 0 < w} {qF : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)
      G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (h : FsCoin2PhaseSimRW P g K_in w hw qF cd R) :
    FsInstCoin2SimRW P g K_in w hw qF cd R where
  hB := h.hB
  hwB := h.hwB
  sim rc := by
    let J := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    obtain ⟨enc, A, Q_in, YOK, Q, hy, hdflt, himpl, hK, hrc⟩ := h.sim
    obtain ⟨Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, _, _, _, _, _, _, hQT⟩ := hrc rc
    refine ⟨enc, A, Q_in, YOK, fun i => ∀ g' x', J.enc g' x' = i → Q g' x',
      Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh,
      fun g' x' hq => hdflt g' x' (hq g' x' rfl),
      fun g' x' hq u hu => himpl g' x' (hq g' x' rfl) u hu,
      fun X hX => ⟨hK X hX, hQT X hX⟩⟩

/-- Project `FsCoin2PhaseSimRW` to the uniform `Q_in` + per-`rc` `hSim` witness shape consumed by
`ramCoin2CongrOK_of_phaseHoles`. -/
theorem FsCoin2PhaseSimRW.toCongrSim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w : ℕ} {hw : 0 < w} {qF : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)
      G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (h : FsCoin2PhaseSimRW P g K_in w hw qF cd R) :
    let J := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let R_lift := fsLiftCoin2R ℓ Pt P.C P.encT w hw R
    ∃ Q_in : G.Domain → Prop,
      (∀ X, K_in X → AllGameQueries Q_in X) ∧
      ∀ rc : BitVec 256 × BitVec 256,
        ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
          (A : AnsPred J) (YOK : Unit → Prop)
          (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
          (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R_lift.σ.denote → Prop)
          (InvP : G.Domain → RAMSnapshot numRegs → R_lift.π.denote → R_lift.σ.denote → Prop)
          (Reach1 Reach2 : Nat → R_lift.σ.denote → Prop)
          (ReachP : G.Domain → R_lift.π.denote → R_lift.σ.denote → Prop),
        YOK () ∧
        @RedHoles2NYBT _ _ _ _ J _ G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool
          (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
          cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC R_lift cd.rc
          ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT J) (wireBridgeT J))
          Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
        compQFit A Q R_lift.init (.cons rc .nil) ∧
        (∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
          compQFit A Q R_lift.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ t pv s y, Q_in t → YOK y → ReachP t pv s →
          compQFit A Q R_lift.resume (.cons s (.cons pv (.cons y .nil)))) ∧
        (∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
          compQFit A Q R_lift.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (coinDflt ℓ Pt (J.enc g' x')))) ∧
        (∀ g' x', Q g' x' →
          ∀ u ∈ support (P.simCoin (J.enc g' x')), A g' x' (J.dec g' x' u)) := by
  obtain ⟨enc, A, Q_in, YOK, Q, hy, hdflt, himpl, hK, hrc⟩ := h.sim
  refine ⟨Q_in, hK, fun rc => ?_⟩
  obtain ⟨Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, hi, hpre, _, hres, hpost, _, _⟩ := hrc rc
  exact ⟨enc, A, YOK, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP,
    hy, hh, hi, hpre, hres, hpost, hdflt, himpl⟩

/-- **9-reduction phase-granular simulation bundle (`FsPhaseSimRW`)**: strengthens the 4 two-stage
fields of `FsInstSimRW` to `FsCoin2PhaseSimRW` / `FsAdv2PhaseSimRW` so both `FsInstSimRW` and
`FsRamCongrHoles` follow immediately without any separate congruence proof. -/
structure FsPhaseSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (WF : WFits Pt ℓ) (w : ℕ) (hw : 0 < w) (qR : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsInstAdv1SimRW P WF.pub (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) K_fs w qR cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2PhaseSimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero
          (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsAdv2PhaseSimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotSaltRed
          (slotToHybridHopIndex qR j)))
  lSaltRed : FsInstAdv1SimRW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotWireRed
          (slotToHybridHopIndex qR j)))
  lWireRed : FsInstAdv1SimRW P WF.wire (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2PhaseSimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth
          (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsAdv2PhaseSimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la))

/-- Project `FsPhaseSimRW` to `FsSimW.FsInstSimRW`. -/
theorem FsPhaseSimRW.toFsInstSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {idOf : Party → IdentityKey}
    {P : SessPrimArgs ℓ Pt} {WF : WFits Pt ℓ} {w : ℕ} {hw : 0 < w} {qR : ℕ}
    {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    {K_fs : FsAdv Pt ℓ → Prop} {K_pub : FsPubAdv Pt ℓ → Prop} {K_slot : SlotAdv Pt ℓ → Prop}
    (h : FsPhaseSimRW (idOf := idOf) P WF w hw qR cd K_fs K_pub K_slot) :
    FsInstSimRW (idOf := idOf) P WF w hw qR cd K_fs K_pub K_slot where
  pubRed := h.pubRed
  prgRedZero j hj := (h.prgRedZero j hj).toInstSimRW
  multiRed la := (h.multiRed la).toInstSimRW
  slotSaltRed := h.slotSaltRed
  lSaltRed := h.lSaltRed
  slotWireRed := h.slotWireRed
  lWireRed := h.lWireRed
  prgRedAuth j hj := (h.prgRedAuth j hj).toInstSimRW
  multiRedAuth la := (h.multiRedAuth la).toInstSimRW

/-! ## 2. Compiled + DSL `FsSlice.congr_fs` Closure (`#39 SESS-FS-10`) -/

private theorem allGameQueries_true {κ : Type} {G : OracleSpec κ}
    (X : OracleComp (unifSpec + G) Bool) : AllGameQueries (fun _ => True) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    rcases qy with u | _
    · exact fun v => ih v
    · exact ⟨trivial, fun v => ih v⟩

/-- Assemble `FsRamCongrHoles` across all 9 FS reductions from `FsPhaseSimRW`. -/
theorem fsRamCongrHoles_of_phaseSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    {cd : FsCompileCodeR ℓ Pt C encT w (pos_of_ramWordWindow hWin)}
    (hs : FsPhaseSimRW (idOf := idsOf idA idB)
      (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
      { f8 := WF_f8
        df := WF_df
        fs := sharedWF_fs Pt ℓ w n q
        pub := fsWF_pub Pt ℓ w q
        slot := fsWF_slot Pt ℓ w
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
      w (pos_of_ramWordWindow hWin) (fsQ q) cd
      (sessionClassesAbs Pt ℓ w n q).fs
      (sessionClassesAbs Pt ℓ w n q).pub
      (sessionClassesAbs Pt ℓ w n q).slot) :
    FsRamCongrHoles
      (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
      { f8 := WF_f8
        df := WF_df
        fs := sharedWF_fs Pt ℓ w n q
        pub := fsWF_pub Pt ℓ w q
        slot := fsWF_slot Pt ℓ w
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
      (sessionClassesAbs Pt ℓ w n q)
      w (pos_of_ramWordWindow hWin) (fsQ q) (qep + 1) cd
      (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  let P := (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
  have hb :=
    fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) (qep + 1)
  refine
    { dflt_fs := sharedWF_fs_default ℓ w n q
      dflt_pub := fsWF_pub_default ℓ w q
      dflt_slot := fsWF_slot_default ℓ w
      pubRed := ramAdv1CongrOK_of_instSimRW (atomicSampR_deq w hw0)
        (fsaeadPubWireSurjR ℓ Pt w hw0) (fsaeadPubTargetIface_fwdU ℓ Pt) rfl hs.pubRed
        (fun _ hX => hX.2.1) (pubRed_dslRedWFit hWin hℓ hq32 hW C idA idB encT (fsQ q))
        hb.1.2.2.1 hb.1.1
      prgRedZero := fun j hj => by
        obtain ⟨Q_in, hKIn, hSimRc⟩ := (hs.prgRedZero j hj).toCongrSim
        exact ramCoin2CongrOK_of_phaseHoles (hs.prgRedZero j hj).hB (hs.prgRedZero j hj).hwB
          hSimRc hKIn (fun X _ => allGameQueries_true X)
          (prgRedZero_dsl2CoinStepWF hw64 hℓ hq32 C idA idB encT
            (slotToHybridHopIndex (fsQ q) j))
          (prgRedZeroR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) _)
          (hb.2.1 j hj).1
      multiRed := fun la => by
        obtain ⟨enc, A, Q_in, YOK, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP,
          hy, hh, hQi, hQpre, _, hQres, hQpost, _, hdflt, hPrimInl, hPrimRest, hChal, hK⟩ :=
          (hs.multiRed la).sim
        exact ramAdv2CongrOK_of_phaseHoles (atomicSampR_deq w hw0)
          (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
          (hs.multiRed la).hB (hs.multiRed la).hwB hy hh hQi hQpre hQres hQpost
          hdflt hPrimInl hPrimRest hChal (fun X hX => (hK X hX).1)
          (fun X _ => allGameQueries_true X)
          (multiRed_dsl2StepWF hw64 hℓ hq32 C idA idB encT la)
          (multiRedR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
          (hb.2.2.1 la).2.2.1 (hb.2.2.1 la).1
      slotSaltRed := fun j hj => ramAdv1CongrOK_of_instSimRW (atomicSampR_deq w hw0)
        (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
        (hs.slotSaltRed j hj) (fun X _ => allGameQueries_true X)
        (slotSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q)
          (slotToHybridHopIndex (fsQ q) j))
        (hb.2.2.2.1 j hj).2.2.1 (hb.2.2.2.1 j hj).1
      lSaltRed := ramAdv1CongrOK_of_instSimRW (atomicSampR_deq w hw0)
        (saltPrfWireSurjR ℓ Pt w hw0) (saltPrfTargetIface_fwdU ℓ Pt) rfl hs.lSaltRed
        (fun X _ => allGameQueries_true X)
        (lSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q))
        hb.2.2.2.2.1.2.2.1 hb.2.2.2.2.1.1
      slotWireRed := fun j hj => ramAdv1CongrOK_of_instSimRW (atomicSampR_deq w hw0)
        (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
        (hs.slotWireRed j hj) (fun X _ => allGameQueries_true X)
        (slotWireRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q)
          (slotToHybridHopIndex (fsQ q) j))
        (hb.2.2.2.2.2.1 j hj).2.2.1 (hb.2.2.2.2.2.1 j hj).1
      lWireRed := ramAdv1CongrOK_of_instSimRW (atomicSampR_deq w hw0)
        (wireOtccaSurjR ℓ Pt w hw0) (wireOtccaTargetIface_fwdU ℓ Pt) rfl hs.lWireRed
        (fun _ hX => hX.2.1) (lWireRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q))
        hb.2.2.2.2.2.2.1.2.2.1 hb.2.2.2.2.2.2.1.1
      prgRedAuth := fun j hj => by
        obtain ⟨Q_in, hKIn, hSimRc⟩ := (hs.prgRedAuth j hj).toCongrSim
        exact ramCoin2CongrOK_of_phaseHoles (hs.prgRedAuth j hj).hB (hs.prgRedAuth j hj).hwB
          hSimRc hKIn (fun X _ => allGameQueries_true X)
          (prgRedAuth_dsl2CoinStepWF hw64 hℓ hq32 C idA idB encT
            (slotToHybridHopIndex (fsQ q) j))
          (prgRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) _)
          (hb.2.2.2.2.2.2.2.1 j hj).1
      multiRedAuth := fun la => by
        obtain ⟨enc, A, Q_in, YOK, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP,
          hy, hh, hQi, hQpre, _, hQres, hQpost, _, hdflt, hPrimInl, hPrimRest, hChal, hK⟩ :=
          (hs.multiRedAuth la).sim
        exact ramAdv2CongrOK_of_phaseHoles (atomicSampR_deq w hw0)
          (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
          (hs.multiRedAuth la).hB (hs.multiRedAuth la).hwB hy hh hQi hQpre hQres hQpost
          hdflt hPrimInl hPrimRest hChal (fun X hX => (hK X hX).1)
          (fun X _ => allGameQueries_true X)
          (multiRedAuth_dsl2StepWF hw64 hℓ hq32 C idA idB encT la)
          (multiRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
          (hb.2.2.2.2.2.2.2.2 la).2.2.1 (hb.2.2.2.2.2.2.2.2 la).1 }

/-- Compiled Word-RAM `FsCongrW` on `((compileFsRAMRedsR ... R.fs).toMaps ...)` from `FsPhaseSimRW`. -/
theorem congr_fs_compiled_of_phaseSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    {cd : FsCompileCodeR ℓ Pt C encT w (pos_of_ramWordWindow hWin)}
    (hs : FsPhaseSimRW (idOf := idsOf idA idB)
      (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
      { f8 := WF_f8
        df := WF_df
        fs := sharedWF_fs Pt ℓ w n q
        pub := fsWF_pub Pt ℓ w q
        slot := fsWF_slot Pt ℓ w
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
      w (pos_of_ramWordWindow hWin) (fsQ q) cd
      (sessionClassesAbs Pt ℓ w n q).fs
      (sessionClassesAbs Pt ℓ w n q).pub
      (sessionClassesAbs Pt ℓ w n q).slot) :
    let wf : WFits Pt ℓ :=
      { f8 := WF_f8
        df := WF_df
        fs := sharedWF_fs Pt ℓ w n q
        pub := fsWF_pub Pt ℓ w q
        slot := fsWF_slot Pt ℓ w
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2))
      ((compileFsRAMRedsR ℓ Pt C encT w (pos_of_ramWordWindow hWin) cd R.fs).toMaps
        (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w (fsQ q) (qep + 1)) := by
  intro wf R
  have hRfs : R.fs = fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q) :=
    v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  rw [hRfs]
  exact congr_fs_ram_of_holes
    (fsRamCongrHoles_of_phaseSim hWin hℓ hq32 hW WF_f8 WF_df C K idA idB Dh encPt encT decT hs)

/-- Session-level phase-granular simulation obligation for `fsCompileCodeInst` at
`fsWF_pub` / `fsWF_slot`. -/
@[expose] def FsPhaseSimResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := fsWF_pub Pt ℓ w q
            slot := fsWF_slot Pt ℓ w
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        FsPhaseSimRW (idOf := idsOf idA idB)
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
          wf w (pos_of_ramWordWindow hWin) (fsQ q)
          (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q)
          (sessionClassesAbs Pt ℓ w n q).fs
          (sessionClassesAbs Pt ℓ w n q).pub
          (sessionClassesAbs Pt ℓ w n q).slot

/-- Project `FsPhaseSimResidual` to `FsSimResidual`. -/
theorem fsSimResidual_of_phaseSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} {hWin : RAMWordWindow w}
    (hSim : FsPhaseSimResidual Pt ℓ w n hWin) :
    FsSimResidual Pt ℓ w n hWin :=
  fun hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    (hSim hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW).toFsInstSimRW

/-- **Combined `FsSlice.congr_fs` closer (`#39 SESS-FS-10`)**: proves BOTH compiled `toMaps` and
pure-DSL `dslMaps` congruence (`FsCongrResidual`) from `FsPhaseSimResidual` alone. -/
theorem fs_slice_congrW_of_phaseSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hSim : FsPhaseSimResidual Pt ℓ w n hWin) :
    FsCongrResidual Pt ℓ w n hWin :=
  fun hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    ⟨congr_fs_compiled_of_phaseSim hWin hℓ hq32 hW WF_f8 WF_df C K idA idB Dh encPt encT decT
        (hSim hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW),
      congr_fs_dsl_session hWin hℓ hq32 hW WF_f8 WF_df C K idA idB Dh encPt encT decT⟩

/-- Assemble `LinkSlices.FsSlice` from `FsPhaseSimResidual` alone (zero congruence residual). -/
@[expose] def fsSliceOfPhaseSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (hSim : FsPhaseSimResidual Pt ℓ w n hWin) :
    FsSlice (Pt := Pt) ℓ w n hWin :=
  fsSliceOfResidual ℓ w n hWin (fsSimResidual_of_phaseSim hSim) (fs_slice_congrW_of_phaseSim hWin hSim)

/-- Remaining 8 simulation leaves (`SESS-FS-2..9`, with `#30 SESS-FS-1` `pubRed_instSimRW` and
`#39 SESS-FS-10` `congr_fs` both discharged). -/
structure FsRemainingSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (WF : WFits Pt ℓ) (w : ℕ) (hw : 0 < w) (qR : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) : Prop where
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2PhaseSimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero
          (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsAdv2PhaseSimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotSaltRed
          (slotToHybridHopIndex qR j)))
  lSaltRed : FsInstAdv1SimRW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotWireRed
          (slotToHybridHopIndex qR j)))
  lWireRed : FsInstAdv1SimRW P WF.wire (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2PhaseSimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth
          (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsAdv2PhaseSimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la))

/-- Session-level residual over `FsRemainingSimRW` (`SESS-FS-2..9` only). -/
@[expose] def FsRemainingSimResidual (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
      (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
      C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let wf : WFits Pt ℓ :=
          { f8 := WF_f8
            df := WF_df
            fs := sharedWF_fs Pt ℓ w n q
            pub := fsWF_pub Pt ℓ w q
            slot := fsWF_slot Pt ℓ w
            wire := wireGameFit (lWire C protoSignalCodec ℓ) }
        FsRemainingSimRW (idOf := idsOf idA idB)
          (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
          wf w (pos_of_ramWordWindow hWin) (fsQ q)
          (fsCompileCodeInst ℓ Pt C idA idB encT w (pos_of_ramWordWindow hWin) n q)
          (sessionClassesAbs Pt ℓ w n q).pub
          (sessionClassesAbs Pt ℓ w n q).slot

/-- Discharge the `pubRed` (`#30 SESS-FS-1`) field of `FsPhaseSimResidual` via
`FsSimPubInst.pubRed_instSimRW`. -/
theorem fsPhaseSimResidual_of_remainingSim {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hRem : FsRemainingSimResidual Pt ℓ w n hWin) :
    FsPhaseSimResidual Pt ℓ w n hWin :=
  fun hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    let hr := hRem hLaw hPtF hn WF_f8 WF_df C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    { pubRed := pubRed_instSimRW hWin hLaw hPtF hn C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
      prgRedZero := hr.prgRedZero
      multiRed := hr.multiRed
      slotSaltRed := hr.slotSaltRed
      lSaltRed := hr.lSaltRed
      slotWireRed := hr.slotWireRed
      lWireRed := hr.lWireRed
      prgRedAuth := hr.prgRedAuth
      multiRedAuth := hr.multiRedAuth }

/-- Assemble `LinkSlices.FsSlice` with `#30 SESS-FS-1` (`pubRed_instSimRW`) and `#39 SESS-FS-10`
(`congr_fs`) discharged. -/
@[expose] def fsSliceOfRemainingSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (hRem : FsRemainingSimResidual Pt ℓ w n hWin) :
    FsSlice (Pt := Pt) ℓ w n hWin :=
  fsSliceOfPhaseSim ℓ w n hWin (fsPhaseSimResidual_of_remainingSim hWin hRem)

end Computational.Proofs.WordRAM.Session.FsCongrClose
