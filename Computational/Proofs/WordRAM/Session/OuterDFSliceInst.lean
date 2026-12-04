/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in outerDFParams default
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import ckaSessQueryCode_tight, prngSessQueryCode_tight, fsSessQueryCode_tight, f8ChalQC_tight, mkSessQueryCodeOfChal_cap, and mkSessQueryCodeAll_cap appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import OuterDFSlice, RAMWordWindow, sessionClassesAbs, sharedWF_df, fig8AnsCap, fig8DFAnsCap, and fsAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import OuterDFDslFitHoles and outerDF_slice_congrW_clamped appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs  -- proof-setup: allow-public-import OuterDFMultiFsCoreFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import sessSpqrExtCode, dfChalAnsA_at, and fig8ChalAnsA_at appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap and *_opCap QueryCodes/AnsPreds appear in outerDFParams and exported RedGenOK1 theorems
public import Computational.Specifications.Session.AbstractInSec  -- proof-setup: allow-public-import sessionStepTimeMax appears in fig8/outerDF/outerSess stepTime theorems
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKit
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

/-!
# Concrete `OuterDFRedParams`, Tight `67`-Slope `QueryCode`s, Session-Width `RedGenOK1 35`, and `LinkSlices.OuterDFSlice` Assembly (`Session/OuterDFSliceInst`, AR)

**Not trusted.** Bridges `OuterDFChalAt` + `OuterDFSimHooks` + `OuterDFPhaseCap` + `Fig8TightCodecs`
+ `OuterDFReachWFFs` + `OuterDFCongrW` to `LinkSlices.OuterDFSlice`:

1. **Unconditional `Fits w` answer-cap discharges (`§1`)**:
   * `fits_outerPrimCap`, `fits_fig8AnsCap`, `fits_fig8DFAnsCap`, `fits_fsAnsCap`,
     `fits_fig8CapNat`, and `fits_fsCapNat` under the exact `LinkSlices.OuterDFSlice` hypotheses
     (`RAMWordWindow w`, `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`, and
     `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`), valid across both Regime A (`w = 64`) and
     Regime B (`w = 192`, `n = 2 ^ 130`, `q = 2 ^ 30`).
2. **Tight `67`-slope `QueryCode`s (`dfChalQC_tight`, `dfSessQueryCode_tight`,
   `f8SessQueryCodeAll_tight`, `dfSessQueryCodeAll_tight`) & session-width `RedGenOK1 35` (`§2`)**:
   * Evaluates primitive-tag answer deserialization at `outerPrimCap ℓ = 18 * ℓ + 2 ^ 23` (`0 * n`
     slope) across all 32 primitive tags (including `.spqrChainAddEpoch`), uses `ndesTD65`
     (`67 * capTag g₀`) on list-free challenger tags, and reuses `f8ChalQC_at` / `dfChalQC_at`
     (`0 * n` slope, `bPost w = 35`) on `.cr`, keeping `gQ`, `lQ`, `rQ` definitionally equal (`rfl`)
     to the underlying `QueryCode`s.
   * Proves `RedGenOK1 35` at `RAMMacros.none` (`64 ≤ w ≤ 192`) across all 9 `OuterDF` families on
     `v1SessionRedsHaltedClamped` (`simFig8`, `simDeliverForge`, `challSimDF`, `B_cka`, `B_prng`,
     `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`).
3. **Concrete `outerDFParams` (`OuterDFRedParams`) & `LinkSlices.OuterDFSlice` assembly (`§3–§4`)**:
   * Supplies concrete `outerDFParams`, `WF_df := sharedWF_df`, and `WF_df_sub`, and discharges
     both RAM `toMaps` and pure-DSL `dslMaps` halves of `congr_outerDF` via
     `OuterDFCongrW.outerDF_slice_congrW_clamped` +
     `OuterDFReachWFFs.v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core`.
-/

public section

set_option autoImplicit false

open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG SessPrimArgs fsQ
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction FSAEADTag GameCodec PlainT SMTag SMTagDF Ty atomicFig8Ops
  atomicPureOps atomicSessionOps atomicSig ckaTargetIface fig8CtOfV fig8CtT fig8SmIface
  fig8SmIfaceDF fsaeadHeaderIface lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_fig8Ct_layEnc
  sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  regQ_ge13)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (mkSessQueryCodeOfChal_queryR)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8ChalAnsA_at
  fig8ChalAnsA_at_prim fig8DFCod_adm_ne_cr fsCapNat fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFRedParams
  fig8ToSessOps liftSessBaseRed reSampEC sessBaseIface sessReSampFn
  sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (OuterDFUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB primAddAnsBits reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8NativeRedCode fig8SmDFCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (ckaSessQueryCode_tight f8ChalQC_tight
  f8ChalQC_tight_ok fig8RedGenOK1_cka_tight fig8RedGenOK1_fs_tight fig8RedGenOK1_prng_tight
  fsSessQueryCode_tight mkSessQueryCodeAll_cap mkSessQueryCodeAll_cap_ok mkSessQueryCodeOfChal_cap
  mkSessQueryCodeOfChal_cap_okOn_at ndesTD65 prngSessQueryCode_tight sessTag_primOKC_capNat_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fig8SmWireBij fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (SessionFamilyParams compileSessionReds
  pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (OuterDFCongrW OuterDFSlice fig8AnsCap
  fig8DFAnsCap fsAnsCap sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48
  sessionClassesAbs sharedWF_df sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (WFits)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at dfChalAnsA_at_prim
  dfChalQC_at dfChalQC_at_ok dfChalQC_at_rQ_le f8ChalQC_at f8ChalQC_at_cr_primOKC f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCodeAll_opCap_ok
  dfSessQueryCode_opCap f8SessQueryCodeAll_opCap f8SessQueryCodeAll_opCap_ok fig8ChalAnsA_opCap
  fig8RedGenOK1_cka_opCap fig8RedGenOK1_df_opCap fig8RedGenOK1_fs_opCap fig8RedGenOK1_prng_opCap
  fits_ckaPrngAnsCap fits_sessOpAnsCap fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeAll_opCap_queryR mkSessQueryCodeOfChal_opCap_queryR prngChalAnsA_opCap
  prngSessQueryCode_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (outerDF_slice_congrW_clamped)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (sessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFs (OuterDFMultiFsCoreFit
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_B_cka_redOps
  v1SessionRedsHaltedClamped_B_cka_u_redOps v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps v1SessionRedsHaltedClamped_B_prng_redOps
  v1SessionRedsHaltedClamped_B_prng_u_redOps v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessRedGenOK1_spqrExtCode
  sessSpqrExtCode v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

namespace Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-! ## §1. Unconditional `Fits w` Answer-Cap Discharges -/

/-- Uniform primitive-answer bit-length cap (`18 * ℓ + 2 ^ 23`, `0 * n` slope, matching
`SessLiftSOK.sessAdvSimHoles_of_redHolesRB`). -/
@[expose] def outerPrimCap (ℓ : ℕ) : ℕ := 18 * ℓ + 2 ^ 23

theorem fits_outerPrimCap {ℓ w : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) : Fits w (outerPrimCap ℓ) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hlt : outerPrimCap ℓ < 2 ^ 64 := by dsimp only [outerPrimCap]; omega
  exact lt_of_lt_of_le hlt hpow

theorem fits_fig8CapNat {w : ℕ} (hWin : RAMWordWindow w) : Fits w fig8CapNat := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hlt : fig8CapNat < 2 ^ 64 := by dsimp only [fig8CapNat]; omega
  exact lt_of_lt_of_le hlt hpow

theorem fits_fsCapNat {w : ℕ} (hWin : RAMWordWindow w) : Fits w fsCapNat := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hlt : fsCapNat < 2 ^ 64 := by dsimp only [fsCapNat]; omega
  exact lt_of_lt_of_le hlt hpow

private theorem two_n_ans_fits {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w (2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  have hslot : n ≤ sessQueryMaxSlot ℓ n := by
    dsimp only [sessQueryMaxSlot]
    omega
  have hle : 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    have h2 : 2 ≤ 1024 * w := by omega
    have hsum : 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
        2 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by omega
    exact hsum.trans (Nat.mul_le_mul_right _ h2)
  exact lt_of_le_of_lt hle h48

theorem fits_fig8AnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : SMTag) :
    Fits w (fig8AnsCap ℓ q n g₀) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cr =>
      have hlt : fig8AnsCap ℓ q n .cr < 2 ^ 64 := by dsimp only [fig8AnsCap]; omega
      exact lt_of_lt_of_le hlt hpow
  | tr | ch => exact fits_mono h2n (by dsimp only [fig8AnsCap]; omega)
  | dl | ij => exact fits_mono h2n (by dsimp only [fig8AnsCap]; omega)

theorem fits_fig8DFAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : SMTagDF) :
    Fits w (fig8DFAnsCap ℓ q n g₀) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cr =>
      have hlt : fig8DFAnsCap ℓ q n .cr < 2 ^ 64 := by dsimp only [fig8DFAnsCap]; omega
      exact lt_of_lt_of_le hlt hpow
  | tr | ch => exact fits_mono h2n (by dsimp only [fig8DFAnsCap]; omega)
  | dl | ij | df => exact fits_mono h2n (by dsimp only [fig8DFAnsCap]; omega)

theorem fits_fsAnsCap {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : FSAEADTag) : Fits w (fsAnsCap ℓ q n g₀) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have h2n := two_n_ans_fits hWin hℓ hW
  cases g₀ with
  | cs =>
      have hlt : fsAnsCap ℓ q n .cs < 2 ^ 64 := by dsimp only [fsAnsCap]; omega
      exact lt_of_lt_of_le hlt hpow
  | cr =>
      have hlt : fsAnsCap ℓ q n .cr < 2 ^ 64 := by dsimp only [fsAnsCap]; omega
      exact lt_of_lt_of_le hlt hpow
  | tr | ch => exact fits_mono h2n (by dsimp only [fsAnsCap]; omega)
  | dl | ij => exact fits_mono h2n (by dsimp only [fsAnsCap]; omega)

/-! ## §2. Tight `67`-Slope `QueryCode`s and Session-Width `RedGenOK1 35` -/

/-- Tight challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`): `67 * capTag g₀` (`ndesTD65`)
on `.tr`, `.ch`, `.dl`, `.ij`, `.df` and `(dfChalQC_at ...).XQ .cr` (`0 * n` slope, `bPost w = 35`)
on `.cr`. -/
@[expose] def dfChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let base := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let xq : (g₀ : SMTagDF) → ((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ
    | .tr => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .tr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .tr
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt) w (capTag .tr) + 12
    | .ch => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ch x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ch
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt) w (capTag .ch) + 12
    | .dl => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .dl x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .dl
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt) w (capTag .dl) + 12
    | .ij => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ij x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ij
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt) w (capTag .ij) + 12
    | .df => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .df
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .df (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .df x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .df
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .df) hnt) w (capTag .df) + 12
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

/-- Tight flat-primitive `QueryCode` on `Fig8DFG Pt ℓ` (`challSimDF`). -/
@[expose] def dfSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_tight w hw0 capTag capNat)

/-- Tight challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with `ndesTD65` (`67 * capTag g₀`)
on `.tr | .ch | .dl | .ij` and `OuterDFChalAt.f8ChalQC_at.XQ .cr` (`bPost w = 35` on `w ≤ 192`,
giving `9000 * capTag .cr`) on `.cr`, with `gQ`, `lQ`, `rQ` definitionally equal to
`f8ChalQC_tight`. -/
@[expose] def f8ChalQC_tight35 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let crBase := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ
    lQ := base.lQ
    rQ := base.rQ
    XQ := fun
      | .cr => crBase.XQ .cr
      | g₀ => base.XQ g₀ }

/-- Tight all-tag `QueryCode` on `Fig8G Pt ℓ` (`simFig8`, including `.spqrChainAddEpoch`). -/
@[expose] def f8SessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_tight35 w hw0 capTag capNat)

/-- Tight all-tag `QueryCode` on `Fig8DFG Pt ℓ` (`simDeliverForge`, including
`.spqrChainAddEpoch`). -/
@[expose] def dfSessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_tight w hw0 capTag capNat)

theorem f8SessQueryCodeAll_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_queryR hw0 (by omega) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀
    have heq : (SessOpAnsCap.f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ =
        (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ := by
      cases g₀ <;> rfl
    omega

theorem dfSessQueryCodeAll_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_queryR hw0 (by omega) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    dsimp only [SessOpAnsCap.dfChalQC_tight]
    have := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀; omega

theorem dfSessQueryCode_opCap_queryR {ℓ w capNat C_R : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hC : 32 ≤ C_R) (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by omega) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
    dsimp only [SessOpAnsCap.dfChalQC_tight]
    have := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag g₀; omega


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

local notation "sEnc" => aEnc ℓ Pt

/-- Session-width `RedGenOK1 35` for `challSimDF` on `v1SessionRedsHaltedClamped` at
`sessOpAnsCap ℓ`. -/
theorem challSimDF_redGenOK1_session [Inhabited Pt]
 {n : ℕ} (hWin : RAMWordWindow w)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (sEnc)
      (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0
        (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  fig8RedGenOK1_df_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_fig8DFAnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLaw (ptBitsOf_spec hPtF).2 _
    (v1SessionRedsHaltedClamped_challSimDF_redOps C K idA idB Dh encPt encT decT lam qep q)

/-- Session-width `RedGenOK1 35` for `B_cka_u` on `v1SessionRedsHaltedClamped` at `sessOpAnsCap ℓ`. -/
theorem B_cka_u_redGenOK1_session [Inhabited Pt]
 (hWin : RAMWordWindow w)
 (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (tL : Option ℕ) (par : Bool) (hℓ : ℓ < 10 ^ 6) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f)
      _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (sEnc)
      (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)))
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_outerPrimCap hWin hℓ))
    (fits_ckaPrngAnsCap hWin.1) hLaw (ptBitsOf_spec hPtF).2 _
    (v1SessionRedsHaltedClamped_B_cka_u_redOps C K idA idB Dh encPt encT decT lam qep q tL par)

/-! ## §3. Concrete `outerDFParams` (`OuterDFRedParams`) -/

end AutoVars

/-- Frame base `FB` above all packed phase inputs (`≤ sessQueryMaxF8 ℓ n`). -/
@[expose] def outerFB (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n + 64

/-- Persistent heap base `HB` (`2 ^ 36` frame slots above `outerFB`). -/
@[expose] def outerHB (ℓ n : ℕ) : ℕ := outerFB ℓ n + 2 ^ 36

/-- Shared frame destination slot (`2 < 4`). -/
@[expose] def outerDst : ℕ := 4

@[expose] def outerSessTD (n : ℕ) : ℕ := 70 * n + 2 ^ 20
@[expose] def outerSessTS (ℓ : ℕ) : ℕ := 4096 * ℓ + 2 ^ 32
@[expose] def outerSessXI (ℓ : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 36
@[expose] def outerSessXS (ℓ n q : ℕ) : ℕ := 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)
@[expose] def outerSessXF : ℕ := 2 ^ 25

@[expose] def outerDFTD (ℓ n : ℕ) : ℕ := 136 * n + 4096 * ℓ + 2 ^ 32
@[expose] def outerDFTS (ℓ n q : ℕ) : ℕ :=
  if q = 0 then 2048 else 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2)
@[expose] def outerDFXI (ℓ q : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 32 * (q + 2)
@[expose] def outerDFXS (ℓ n q : ℕ) : ℕ := 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)
@[expose] def outerDFXF : ℕ := 2 ^ 25

/-- **Concrete `OuterDFRedParams` bundle for `LinkSlices.OuterDFSlice.outerDF`** across all 9
`OuterDF` families (`simFig8`, `simDeliverForge`, `challSimDF`, `B_cka`, `B_prng`, `B_fs`,
`B_cka_u`, `B_prng_u`, `B_fs_u`) at `B = 35`, `RAMMacros.none`, `sessOpAnsCap ℓ`, and direct
`nativeRC` (zero `+ 2 ^ 25` offset) across both Regime A (`w = 64`) and Regime B (`w = 192`,
`n = 2 ^ 130`, `q = 2 ^ 30`). -/
@[expose] noncomputable def outerDFParams {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let FB := outerFB ℓ n
  let HB := outerHB ℓ n
  let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let E_pure := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_simF8 := sessBaseExtCodeC w hw0
    (f8SessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
  let EC_simDF := sessBaseExtCodeC w hw0
    (dfSessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
  let EC_df := sessBaseExtCodeC w hw0
    (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
  let EC_cka := sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
  let EC_prng := sessBaseExtCodeC w hw0 (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
  let EC_fs := sessBaseExtCodeC w hw0 (fsSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
  let ccSess := sessPhaseCodecCode ℓ Pt w hw0 FB (outerSessTD n) (outerSessTS ℓ)
  let ccDF := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
  let xSI := outerSessXI ℓ
  let xSS := outerSessXS ℓ n q
  let xSF := outerSessXF
  let xDI := outerDFXI ℓ q
  let xDS := outerDFXS ℓ n q
  let xDF := outerDFXF
  { simFig8 :=
      let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R.simFig8
      { B := 35, E := E_spqr, EC := EC_simF8, rc := nativeRC E_spqr EC_simF8 RL ccSess FB HB outerDst xSI xSS xSF }
    simDeliverForge :=
      let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) R.simDeliverForge
      { B := 35, E := E_spqr, EC := EC_simDF, rc := nativeRC E_spqr EC_simDF RL ccSess FB HB outerDst xSI xSS xSF }
    challSimDF :=
      let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R.challSimDF)
      { B := 35, E := E_pure, EC := EC_df, rc := nativeRC E_pure EC_df RL ccDF FB HB outerDst xDI xDS xDF }
    B_cka := fun tL t =>
      let RL := liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT (R.B_cka tL t))
      { B := 35, E := E_pure, EC := EC_cka, rc := nativeRC E_pure EC_cka RL ccDF FB HB outerDst xDI xDS xDF }
    B_prng := fun tL t =>
      let RL := liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT (R.B_prng tL t))
      { B := 35, E := E_pure, EC := EC_prng, rc := nativeRC E_pure EC_prng RL ccDF FB HB outerDst xDI xDS xDF }
    B_fs := fun stage la j tL t =>
      let RL := liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (R.B_fs stage la j tL t))
      { B := 35, E := E_pure, EC := EC_fs, rc := nativeRC E_pure EC_fs RL ccDF FB HB outerDst xDI xDS xDF }
    B_cka_u := fun tL par =>
      let RL := liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT (R.B_cka_u tL par))
      { B := 35, E := E_pure, EC := EC_cka, rc := nativeRC E_pure EC_cka RL ccDF FB HB outerDst xDI xDS xDF }
    B_prng_u := fun tL par t =>
      let RL := liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT (R.B_prng_u tL par t))
      { B := 35, E := E_pure, EC := EC_prng, rc := nativeRC E_pure EC_prng RL ccDF FB HB outerDst xDI xDS xDF }
    B_fs_u := fun stage la j tL par t =>
      let RL := liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (R.B_fs_u stage la j tL par t))
      { B := 35, E := E_pure, EC := EC_fs,
        rc := nativeRC E_pure EC_fs RL ccDF FB HB outerDst xDI xDS xDF } }

/-! ## §4. `LinkSlices.OuterDFSlice` Constructor -/

/-! ## §5. `hWidth` for the concrete `outerDFParams` (`outerHB = outerFB + 2 ^ 36`)

Uniform per-phase frame budgets `Δ` (mirroring `Fig8RedParamsInst.fig8Delta`, with the same
per-phase static DSL cost cap `2 ^ 40 * (q + 2)`), and `Fits w (Hmax outerHB Δ q + tS)` for both
the `fig8NativeRedCode` families (`outerDFTD`/`outerDFTS`/`outerDFXS`) and the `nativeRC`
session families (`outerSessTD`/`outerSessTS`/`outerSessXS`), from the exact slice hypotheses. -/

/-- Per-phase static DSL cost cap (as `Fig8RedParamsInst.fig8PhaseCostCap`). -/
@[expose] def outerPhaseCostCap (q : ℕ) : ℕ := 2 ^ 40 * (q + 2)

/-- Uniform per-phase frame budget `Δ` of the `fig8NativeRedCode` (DF/pure) families. -/
@[expose] def outerDFDelta (ℓ n q : ℕ) : ℕ := outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q)

/-- Uniform per-phase frame budget `Δ` of the `nativeRC` session families. -/
@[expose] def outerSessDelta (ℓ n q : ℕ) : ℕ := outerSessTD n + (35 * outerPhaseCostCap q + outerSessXS ℓ n q)

open Computational.Proofs.WordRAM.Compile.Phase (Hmax) in
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64) in
/-- **`hWidth` for the DF/pure families** of `outerDFParams`. -/
theorem outerDF_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q) := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hw64 : 64 ≤ w := hWin.1
  show Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q < 2 ^ w
  have hTS : outerDFTS ℓ n q ≤ 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2) := by unfold outerDFTS; split_ifs <;> omega
  refine lt_of_le_of_lt (Nat.add_le_add_left hTS _) ?_
  dsimp only [Hmax, outerHB, outerFB, outerDFDelta, outerDFTD, outerPhaseCostCap, outerDFXS, sessQueryMaxF8]
  have hw' : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
  have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le ℓ, Nat.zero_le (q * ℓ),
    Nat.zero_le (q * n), Nat.zero_le n]

open Computational.Proofs.WordRAM.Compile.Phase (Hmax) in
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64) in
/-- **`hWidth` for the session families** of `outerDFParams`. -/
theorem outerSess_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerSessDelta ℓ n q) q + outerSessTS ℓ) := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hw64 : 64 ≤ w := hWin.1
  show Hmax (outerHB ℓ n) (outerSessDelta ℓ n q) q + outerSessTS ℓ < 2 ^ w
  dsimp only [Hmax, outerHB, outerFB, outerSessDelta, outerSessTD, outerPhaseCostCap,
    outerSessXS, outerSessTS, sessQueryMaxF8]
  have hw' : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
  have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le ℓ, Nat.zero_le (q * ℓ),
    Nat.zero_le (q * n), Nat.zero_le n]

open OracleSpec in
open _root_.ReductionDsl (Iface Ops Sig) in
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC) in
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode) in
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOverhead) in
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode) in
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN) in
/-- Exact `phaseOverhead` sum for `SpkExtCode.nativeRC` (`initPCN` + `q * handlePCN` + `finishPCN`). -/
theorem nativeRC_phaseOverhead_sum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF q : ℕ) :
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    phaseOverhead rc.init + q * phaseOverhead rc.step + phaseOverhead rc.fin =
      (q + 2) * (cc.tD + cc.tS) + xI + q * xS + xF + (27 + 15 * q) := by
  simp only [nativeRC, initPCN, handlePCN, finishPCN, phaseOverhead]
  ring

private theorem le_of_add_eq {a b c : ℕ} (h : a + b = c) : a ≤ c := h ▸ Nat.le_add_right a b

open CryptoGames.LibsignalSession (maxForwardJumps) in
open CryptoVerification.E2E (ratchetCostBudgetN) in
private theorem ratchetCostBudgetN_lower {q qep : ℕ} :
    6639471968256 * (q + 1) ^ 2 ≤ 64836 * ratchetCostBudgetN q (qep + 1) := by
  have hF : 25001 ≤ maxForwardJumps + (Nat.log 2 (qep + 1) + 1) := by
    have hJ : maxForwardJumps = 25000 := rfl
    omega
  unfold ratchetCostBudgetN
  have hM := Nat.mul_le_mul_left (64836 * 2 ^ 12 * (q + 1) ^ 2) hF
  have hEq1 : 6639471968256 * (q + 1) ^ 2 = 64836 * 2 ^ 12 * (q + 1) ^ 2 * 25001 := by ring
  have hEq2 : 64836 * 2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1)) =
        64836 * (2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 (qep + 1) + 1))) := by ring
  rw [hEq1, ← hEq2]
  exact hM

open CryptoVerification.E2E (ratchetCostBudgetN) in
open CryptoVerification.E2E (ratchetCostBudgetN) in
/-- **Exact `SessAdvUnliftBoundHoles.hover` fit (`cX = 64836`, `cW = 1024`, `c0 = 0`) for
`outerDFParams` DF/pure families** across all `q`, `qep`, `n`, `ℓ < 10 ^ 6` (worst case `q = 1`:
ratio `0.9507`). -/
theorem outerDF_phaseOverhead_le_ratchetCostBudgetN {ℓ qep q n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    (q + 2) * (outerDFTD ℓ n + outerDFTS ℓ n q) + outerDFXI ℓ q + q * outerDFXS ℓ n q + outerDFXF + (27 + 15 * q) ≤
      64836 * ratchetCostBudgetN q (qep + 1) + 1024 * (q + 1) * (n + 1) := by
  have hR := ratchetCostBudgetN_lower (q := q) (qep := qep)
  have hℓ6 : ℓ ≤ 10 ^ 6 := hℓ.le
  rcases q with _ | m
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXS, outerDFXF]
    simp only [↓reduceIte]
    have hN : 272 * n ≤ 1024 * (0 + 1) * (n + 1) := by omega
    have hSplit : (0 + 2) * (136 * n + 4096 * ℓ + 2 ^ 32 + 2048) + (2 ^ 20 * ℓ + 2 ^ 32 * (0 + 2)) +
          0 * (600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (0 + 2)) + 2 ^ 25 + (27 + 15 * 0) =
        272 * n +
          (2 * (4096 * ℓ + 2 ^ 32 + 2048) + (2 ^ 20 * ℓ + 2 ^ 32 * 2) + 2 ^ 25 + 27) := by ring
    have hNonN : 2 * (4096 * ℓ + 2 ^ 32 + 2048) + (2 ^ 20 * ℓ + 2 ^ 32 * 2) + 2 ^ 25 + 27 ≤
        2 * (4096 * 10 ^ 6 + 2 ^ 32 + 2048) + (2 ^ 20 * 10 ^ 6 + 2 ^ 32 * 2) + 2 ^ 25 + 27 :=
      Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4096 hℓ6) _) _))
            (Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ 20) hℓ6) _)) _) _
    have hId : 2 * (4096 * 10 ^ 6 + 2 ^ 32 + 2048) + (2 ^ 20 * 10 ^ 6 + 2 ^ 32 * 2) + 2 ^ 25 + 27 ≤
        6639471968256 * (0 + 1) ^ 2 :=
      le_of_add_eq (b := 5565490540517) (by ring)
    rw [hSplit, Nat.add_comm (64836 * _)]
    exact Nat.add_le_add hN (hNonN.trans (hId.trans hR))
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXS, outerDFXF]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hC1 : (m + 1 + 2) * (4096 * ℓ + 2 ^ 32 + (8192 * ℓ + 2 ^ 40 * (m + 1 + 2))) ≤
        (m + 3) * (4096 * 10 ^ 6 + 2 ^ 32 + (8192 * 10 ^ 6 + 2 ^ 40 * (m + 3))) :=
      Nat.mul_le_mul_left (m + 3)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4096 hℓ6) _)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 8192 hℓ6) _))
    have hXI : 2 ^ 20 * ℓ + 2 ^ 32 * (m + 3) ≤ 2 ^ 20 * 10 ^ 6 + 2 ^ 32 * (m + 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ 20) hℓ6) _
    have hC2 : (m + 1) * (2 ^ 20 * ℓ + 2 ^ 42 * (m + 1 + 2)) ≤ (m + 1) * (2 ^ 20 * 10 ^ 6 + 2 ^ 42 * (m + 3)) :=
      Nat.mul_le_mul_left (m + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ 20) hℓ6) _)
    have hN : ((m + 3) * 336 + (m + 1) * 600) * n ≤ 1024 * (m + 1 + 1) * (n + 1) := by
      have hN0 : ((m + 3) * 336 + (m + 1) * 600) * n ≤ (1024 * (m + 2)) * n :=
        Nat.mul_le_mul_right n (le_of_add_eq (b := 88 * m + 440) (by ring))
      have hN1 : (1024 * (m + 2)) * n ≤ 1024 * (m + 1 + 1) * (n + 1) :=
        le_of_add_eq (b := 1024 * (m + 2)) (by ring)
      exact hN0.trans hN1
    have hSplit : (m + 1 + 2) * (136 * n + 4096 * ℓ + 2 ^ 32 + (200 * n + 8192 * ℓ + 2 ^ 40 * (m + 1 + 2))) +
          (2 ^ 20 * ℓ + 2 ^ 32 * (m + 1 + 2)) +
          (m + 1) * (600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (m + 1 + 2)) + 2 ^ 25 + (27 + 15 * (m + 1)) =
        ((m + 3) * 336 + (m + 1) * 600) * n +
          ((m + 1 + 2) * (4096 * ℓ + 2 ^ 32 + (8192 * ℓ + 2 ^ 40 * (m + 1 + 2))) +
            (2 ^ 20 * ℓ + 2 ^ 32 * (m + 3)) +
            (m + 1) * (2 ^ 20 * ℓ + 2 ^ 42 * (m + 1 + 2)) + 2 ^ 25 + (27 + 15 * (m + 1))) := by ring
    have hNonN : (m + 1 + 2) * (4096 * ℓ + 2 ^ 32 + (8192 * ℓ + 2 ^ 40 * (m + 1 + 2))) +
          (2 ^ 20 * ℓ + 2 ^ 32 * (m + 3)) +
          (m + 1) * (2 ^ 20 * ℓ + 2 ^ 42 * (m + 1 + 2)) + 2 ^ 25 + (27 + 15 * (m + 1)) ≤
        (m + 3) * (4096 * 10 ^ 6 + 2 ^ 32 + (8192 * 10 ^ 6 + 2 ^ 40 * (m + 3))) +
          (2 ^ 20 * 10 ^ 6 + 2 ^ 32 * (m + 3)) +
          (m + 1) * (2 ^ 20 * 10 ^ 6 + 2 ^ 42 * (m + 3)) + 2 ^ 25 + (27 + 15 * (m + 1)) :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hC1 hXI) hC2) _) _
    have hId : (m + 3) * (4096 * 10 ^ 6 + 2 ^ 32 + (8192 * 10 ^ 6 + 2 ^ 40 * (m + 3))) +
          (2 ^ 20 * 10 ^ 6 + 2 ^ 32 * (m + 3)) +
          (m + 1) * (2 ^ 20 * 10 ^ 6 + 2 ^ 42 * (m + 3)) + 2 ^ 25 + (27 + 15 * (m + 1)) ≤
        6639471968256 * (m + 1 + 1) ^ 2 :=
      le_of_add_eq (b := 1141913829376 * m ^ 2 + 1299178127345 * m + 1308324331478) (by ring)
    rw [hSplit, Nat.add_comm (64836 * _)]
    exact Nat.add_le_add hN (hNonN.trans (hId.trans hR))

end Computational.Proofs.WordRAM.Session.OuterDFSliceInst
