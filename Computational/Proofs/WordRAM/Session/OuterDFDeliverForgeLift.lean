/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmDFRed, clampDFRed, and clampDFFsRed appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import fig8SrcRDFT and fig8AdaptRDF appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK and combinators appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch, fig8SmDFCodecCode, fig8SmRTSer, and fig8SmRSerCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, ckaSessQueryCode_tight, prngSessQueryCode_tight, fsSessQueryCode_tight, and ndesTD65 appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import SessOK.of_sokd, liftReC, liftReE, and liftReC_renameM re-exported for C8B/C7C
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 and fig8DFQueryFit appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import dfChalAnsA_at, dfChalQC_at, and fsChalQC_at appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import RedOps witnesses appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SOKD, sessGateHooks, sessDynKit, dynX_sess_le_of_sokd, and sessAdvSimHoles_of_redHolesRB appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB and nativeRC appear in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKit

/-!
# Tight `Fig8DFG` Codecs, `< 250 * n` `XQ` Bounds, `DFSimPkg`, & `NatCodecHolesRB` Bridge (`OuterDFDeliverForgeLift`)

**Not trusted.** Provides the complete reusable `DeliverForge` compilation & simulation kit for
`HeadlineSession.v1SessionRedsHaltedClamped`:

* **§1 `Fig8DFRMatch`, `Fig8DFROutBound` (via `Sum.elim`), & Tight `192 * n` Split-Arm `SerNatOKP`**:
  distinguishes arm 0 (`.tr`/`.ch`, `0 * n`), arm 1 (`.dl`/`.ij`/`.df`, `2 * n`), and arm 2
  (`.cr`, `0 * n`) on `(fig8SmRTSer w).bits`, proving `fig8SmRSerCode_serNatOKP_outBound` via
  `Fig8TightCodecs.fig8SmRSerCode_serNatOKP_split` plus `fig8DFRMatch_fig8AdaptRDF`.
* **§2 Tight `Fig8DFG` Challenger `QueryCode` (`dfChalQC_tight`, `dfSessQueryCode_tight`, `dfSessQueryCodeAll_tight`)**:
  mirrors `Fig8TightCodecs.f8ChalQC_tight` with `67 * capTag g₀` (`ndesTD65`) on `.tr`, `.ch`,
  `.dl`, `.ij`, `.df` and `(dfChalQC_at …).XQ .cr` on `.cr` (`0 * n` slope, `bPost w = 35`),
  discharging `fig8RedGenOK1_df_tight`, `sessRedGenOK1_fig8DF_tight`, `QueryR`, and `ExtRC`.
* **§3 Tight `< 250 * n` Query-Weight (`XQ + 6`) Bounds**:
  proves `< 100`-slope `XQ + 6` bounds across `mkSessQueryCodeOfChal_cap` (`97 * |q| + 2002 * cap`),
  `mkSessQueryCodeAll_cap`, `ckaSessQueryCode_tight`, `prngSessQueryCode_tight`,
  `fsChalQC_tight` / `fsSessQueryCode_tight` (`97 * |q| + 68 * capTag g₀` on `g₀ ≠ .cr`), and
  `dfChalQC_tight` / `dfSessQueryCode_tight` (`97 * |q| + 68 * capTag g₀` on `g₀ ≠ .cr` and
  `97 * |q| + 7200 * capTag .cr` on `.cr` at `w ≤ 192`).
* **§4 `SessOK.of_sokd`, `liftReC` / `liftReE` (`liftReC_renameM`), `DFSimPkg`, Combinators, & Generic `NatCodecHolesRB` → `SessAdvUnliftSimHoles` Bridge**:
  connects `DFSimPkg` directly to `NatCodecHolesRB`, `RedHolesRB`, and `SessAdvUnliftSimHoles` on
  `fig8SmDFCodecCode` + `nativeRC` using `fig8SmDFCodecCode_step_desOK_tight` (`67 * |encode t|`)
  and `fig8SmRSerCode_serNatOKP_outBound` (`192 * n`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG SessPrimArgs advWire gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg
  RAMMacros RAMProgram packBits)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (BV256 CKATag Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops PRNGTag
  PlainT SMTagDF Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface fig8CtOfV
  fig8CtT fig8SmCodec fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface liftRen lpubOfV lpubT
  prngTargetIface smRrDec smRrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptRDF fig8SrcRDFT)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampDFRed dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 RedHolesRB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (Frame layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm prngCod_adm sLay_fig8Ct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc
  spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt ptBitsOf sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer ckaChalSer_bits_inr
  ckaDom_tyFlat curveOpDomSer curveOpDomSer_bits fig8SmDFChalPrefix fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat flatTimeConst fsaeadChalPrefix fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr fsaeadHeaderDom_tyFlat grpOpDomSer grpOpDomSer_bits
  prefixedFlatSer prefixedFlatSer_time_le prngChalPrefix prngChalSer prngChalSer_bits_inr
  prngDom_tyFlat ptDecDomSer
  ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits
  sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits spqrFlatOpDomSer
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer
  symOpDomSer_bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (cka_gsuppFiniteAll
  mkSessQueryCodeOfChal_queryR sessBaseExtCodeC_extRC sessDynKit sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr fig8CapNat fig8CrRawStT
  fig8CrRawT fig8CrRawT_adm fig8DFCod_adm_ne_cr fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams fig8ToSessOps liftSessBaseRed
  reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8ToSessOps_redOps fig8UnliftedOpB mkNativeChalQueryCode mkSessRedParams primAddAnsBits
  reSampQC reSamp_liftFig8_queriesIn_flat reSamp_liftSessBaseRed_redOps sessBaseExtCodeC
  sessFlatTag sessPureExtCode sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch assoc6Val
  assoc6Val_fig8SmDFQLOfQ assocSumVal fig8DFRMatch_inl_none fig8NativeRedCode fig8SmDFCodecCode
  fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmDFR_decR_eq_rdec fig8SmRSerCode
  fig8SmRSerLen fig8SmRTSer fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none
  fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP natLeavesFit_fig8SmDFQLOfQ
  nativeWire_decodeOut_eq phaseDesCode_bool_desOK phaseDesCode_unit_desOK
  valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (ckaSessQueryCode_tight
  fig8SmDFCodecCode_step_desOK_tight fig8SmRSerCode_serNatOKP_split fig8SmRTSerBound fsChalQC_tight
  fsSessQueryCode_tight layConst65 layConst65_sLayPt_eq mkSessQueryCodeAll_cap
  mkSessQueryCodeOfChal_cap mkSessQueryCodeOfChal_cap_okOn_at ndesTD65 primTagXQCap
  prngSessQueryCode_tight sLayPtC65 sessRedGenOK1_allTags_cap sessTag_primOKC_capNat_tight
  tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ ckaWireBij fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fsHdrToQ fsaeadHeaderWireBij prngToQ prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost dfChalAnsA_at dfChalAnsA_at_prim
  dfChalQC_at dfChalQC_at_ok dfChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessAdvSimHoles_of_redHolesRB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)

/-! ## §1. `Fig8DFRMatch`, `Fig8DFROutBound` (via `Sum.elim`), & Tight `192 * n` Split-Arm `SerNatOKP` -/

section OutputMatchAndBits

theorem fig8DFRMatch_inr_inl_none {ℓ : ℕ} {Pt : Type} (q : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch q (.inr (.inl none)) := Or.inr (Or.inl rfl)

theorem fig8DFRMatch_inr_inr_none {ℓ : ℕ} {Pt : Type} (q : (Fig8DFG Pt ℓ).Domain) :
    Fig8DFRMatch q (.inr (.inr none)) := Or.inr (Or.inr (Or.inl rfl))

/-- Per-arm bit-length bound on `(fig8SmRTSer w).bits r`:
* arm 0 (`.tr`/`.ch`, `Option Fig8C`): `≤ 48 * ℓ + 2 ^ 26` (`0 * n`),
* arm 1 (`.dl`/`.ij`/`.df`, `Option (SM.RecvResult …)`): `≤ 2 * n + 48 * ℓ + 2 ^ 26`,
* arm 2 (`.cr`, `Option PartyState`): `≤ 48 * ℓ + 2 ^ 28 * (q + 2)` (`0 * n`). -/
@[expose] def Fig8DFROutBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    (fig8SmCodecDF ℓ Pt).R.denote → Prop
  | .inl ct? =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 26
  | .inr (.inl rr?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤ 2 * n + 48 * ℓ + 2 ^ 26
  | .inr (.inr st?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤ 48 * ℓ + 2 ^ 28 * (q + 2)

theorem Fig8DFROutBound.bits_length_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodecDF ℓ Pt).R.denote} (h : Fig8DFROutBound w n q r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r).length ≤
      2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) := by
  match r, h with
  | .inl _, h => exact h.trans (by omega)
  | .inr (.inl _), h => exact h.trans (by omega)
  | .inr (.inr _), h => exact h.trans (by omega)

/-- Canonical tight step-deserialization budget (`67 * sessQueryMaxF8 ℓ n + w + 2200`) for
`fig8SmDFCodecCode`. -/
@[expose] def dfStepTD (ℓ w n : ℕ) : ℕ := 67 * sessQueryMaxF8 ℓ n + w + 2200

/-- Canonical tight step-serialization budget (`192 * n + …`) for `fig8SmDFCodecCode` under
`Fig8DFROutBound`. -/
@[expose] def dfStepTS (ℓ w n q : ℕ) : ℕ :=
  192 * n +
    2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) +
    96 * (48 * ℓ + 2 ^ 26) + 2048

theorem Fig8DFROutBound.tSerBound_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodecDF ℓ Pt).R.denote} (h : Fig8DFROutBound w n q r) :
    fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ dfStepTS ℓ w n q := by
  match r, h with
  | .inl _, h =>
      dsimp only [fig8SmRTSerBound, dfStepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inl _), h =>
      dsimp only [fig8SmRTSerBound, dfStepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inr _), h =>
      dsimp only [fig8SmRTSerBound, dfStepTS]
      have hm := Nat.mul_le_mul_left (9 * w + 160) h
      have hd : 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) =
          2 * ((9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2))) := Nat.mul_assoc _ _ _
      omega

theorem fig8DFROutBound_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl none) := by
  dsimp only [Fig8DFROutBound]
  rw [fig8SmRTSer_bits_inl_none]
  simp only [List.length_cons, List.length_nil]
  omega

theorem fig8DFROutBound_inr_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl none)) := by
  dsimp only [Fig8DFROutBound]
  rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (Option.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        fun (pv, m) => (lpubOfV pv, m)) none)).length = 1 := rfl
  rw [h1]
  omega

theorem fig8DFROutBound_inr_inr_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) := by
  dsimp only [Fig8DFROutBound]
  rw [fig8SmRTSer_bits_arm2]
  have h1 : (BitCodec.encode (Option.map (ReductionDsl.fig8StOfV (ℓ := ℓ) (Pt := Pt)) none)).length = 1 := rfl
  rw [h1]
  omega

/-- **Regime B `192 * n`-slope `SerNatOKP` for `fig8SmRSerCode`** under `Fig8DFROutBound`:
delegates directly to `Fig8TightCodecs.fig8SmRSerCode_serNatOKP_split`. -/
theorem fig8SmRSerCode_serNatOKP_outBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w n q : ℕ} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : ℕ}
    {P : (fig8SmCodecDF ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (hOut : ∀ r, P r → Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
    (htS : dfStepTS ℓ w n q ≤ tS) (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  fig8SmRSerCode_serNatOKP_split (spec := spec) hw
    (fun r hr => (hOut r hr).tSerBound_le.trans htS) hc

end OutputMatchAndBits

/-! ## §2. Tight `Fig8DFG` Challenger `QueryCode` (`dfChalQC_tight`, `dfSessQueryCode_tight`) -/

section TightDFQueryCode

/-- Tight challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`): `67 * capTag g₀` (`ndesTD65`)
on `.tr`, `.ch`, `.dl`, `.ij`, `.df` and `(dfChalQC_at …).XQ .cr` on `.cr` (`0 * n` slope,
`bPost w = 35` on `w ≤ 192`). -/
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

/-- Tight flat-tag `QueryCode` for `Fig8DFG` reductions (`challSimDF`). -/
@[expose] def dfSessQueryCode_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

/-- Tight all-tag `QueryCode` for `Fig8DFG` reductions including `.spqrChainAddEpoch`
(`simDeliverForge`). -/
@[expose] def dfSessQueryCodeAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
    (dfChalQC_tight w hw0 capTag capNat)

end TightDFQueryCode

/-! ## §3. Tight `< 250 * n` Query-Weight (`XQ + 6`) Bounds -/

section QueryWeightBounds

/-- Per-tag linear query-extra specification on `qc : QueryCode (sessBaseIface …)`:
`prim_le` bounds primitive tags by `K_q * |encode q| + C_prim`, and `chal_le` bounds challenger tag
`g₀` by `K_q * |encode q| + wChal g₀`. -/
structure QueryWeightBnd {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (K_q C_prim : ℕ) (wChal : I.Tag → ℕ) : Prop where
  prim_le : ∀ (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
      (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote),
    (∀ g₀, g ≠ .inr (.inr g₀)) → qc.XQ g x + 6 ≤ K_q * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length + C_prim
  chal_le : ∀ (g₀ : I.Tag) (x : (I.dom g₀).denote),
    qc.XQ (.inr (.inr g₀)) x + 6 ≤
      K_q * (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length + wChal g₀

/-- `Pt`- and `ℓ`-independent `layK` recursive formula for `sLayPt ℓ Pt t h`. -/
@[expose] def sLayPtK {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → ℕ
  | .unit => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => sLayPtK t + 35
  | .prod t u => sLayPtK t + sLayPtK u + 12
  | .sum t u => sLayPtK t + sLayPtK u + 38
  | .list t => sLayPtK t + 47
  | .tbl _ => 0

theorem layK_sLayPt_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layK (sLayPt ℓ Pt t h) = sLayPtK t
  | .unit, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .bool, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .nat, _, _ => by simp [sLayPt, layK, sLayPtK]
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, aFramePt, Option.getD, layK, Frame.size, sLayPtK]
  | .opt t, h, ha => by
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h ha]
  | .prod t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h.1 h1, layK_sLayPt_eq u h.2 h2]
  | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h.1 h1, layK_sLayPt_eq u h.2 h2]
  | .list t, h, ha => by
      simp only [sLayPt, layK, sLayPtK, layK_sLayPt_eq t h ha]
  | .tbl _, h, _ => h.elim

theorem crPostExpr_cost_le {ℓ : ℕ} {Pt : Type} (cap : ℕ) :
    (crPostExpr (ℓ := ℓ) (Pt := Pt) cap).cost ≤ 160 * cap + 200 := by
  have hb1 : ReductionDsl.bits 1 = 1 := rfl
  simp only [crPostExpr, Expr.cost, hb1]
  omega

/-- Sharp `97 * |encode q| + (K_cod + 2) * cap` bound on `primTagXQCap` (with ZERO `K_cod * |q|`
cross-term because `ndesTD` is evaluated at `cap` rather than `|q| + cap`). -/
theorem primTagXQCap_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) {K_cod C_ser M_q : ℕ}
    (hMq : 2 * M_q + 1 ≤ 97) (hK : sLayPtK ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤ K_cod)
    (hSer : S0.time x ≤ M_q * (BitCodec.encode
      ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length + C_ser) :
    primTagXQCap hI w cap S0 (adm_noTbl _ ha) x + 6 ≤
      97 * (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (K_cod + 2) * cap + K_cod + 2 * C_ser + w + 64 := by
  dsimp only [sessBaseIface] at *
  set qlen := (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length
  let L := sLayPt ℓ Pt ((Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)
  have hlayK : layK L ≤ K_cod := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact hK
  have hndes : ndesTD L w cap ≤ (K_cod + 1) * cap + K_cod + 1 + w + 16 := by
    dsimp only [ndesTD]
    have hm : (layK L + 1) * (cap + 1) ≤ (K_cod + 1) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
    have hd : (K_cod + 1) * (cap + 1) = (K_cod + 1) * cap + K_cod + 1 := by ring
    omega
  have h2Ser : 2 * S0.time x + qlen ≤ 97 * qlen + 2 * C_ser := by
    have hm : (2 * M_q + 1) * qlen ≤ 97 * qlen := Nat.mul_le_mul_right qlen hMq
    have hd2 : (2 * M_q + 1) * qlen = 2 * (M_q * qlen) + qlen := by ring
    omega
  have hcap2 : cap + (K_cod + 1) * cap = (K_cod + 2) * cap := by ring
  dsimp only [primTagXQCap]
  change 2 * (5 + S0.time x + 5) + (qlen + cap) + 4 + ndesTD L w cap + 12 + 6 ≤ _
  omega

/-- Closed arithmetic upper bound on `flatTimeConst` avoiding `navCode` / `RAMInstr` unfolding. -/
@[expose] def flatTimeUpper {S : Sig} : Ty S → ℕ → ℕ
  | .unit, _ => 0
  | .bool, d => 2 * d + 13
  | .nat, d => 2 * d + 42
  | .base _, d => 2 * d + 18
  | .opt t, d => 2 * d + 19 + flatTimeUpper t (d + 1)
  | .prod t u, d => flatTimeUpper t (d + 1) + flatTimeUpper u (d + 1)
  | .sum t u, d => 2 * d + 20 + max (flatTimeUpper t (d + 1)) (flatTimeUpper u (d + 1))
  | .list _, _ | .tbl _, _ => 0

private theorem flatTimeConst_le_upper {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π
      simp only [flatTimeConst, flatTimeUpper]
      omega
  | .opt t, π => by
      have h1 := navCode_length_le π
      have h2 := flatTimeConst_le_upper t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper t (π ++ [false])
      have h2 := flatTimeConst_le_upper u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have h0 := navCode_length_le π
      have h1 := flatTimeConst_le_upper t (π ++ [true])
      have h2 := flatTimeConst_le_upper u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

private theorem sessDomSer_time_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessionPrim.SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) {C_f : ℕ}
    (hC : flatTimeUpper (sessDomTy ℓ Pt o) 0 ≤ C_f) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length + C_f := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) x
  have hc0 : flatTimeConst (sessDomTy ℓ Pt o) [] ≤ C_f := (flatTimeConst_le_upper (sessDomTy ℓ Pt o) []).trans hC
  exact ht.trans (Nat.add_le_add_left hc0 _)

/-- **Universal `97 * |encode q| + (3002 * cap + w + 8000)` bound** on ALL primitive tags of
`mkSessQueryCodeOfChal_cap` (including `.spqrChainAddEpoch`). -/
theorem mkSessQueryCodeOfChal_cap_prim_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeOfChal_cap hI w hw0 cap chalQC).XQ g x + 6 ≤ 97 * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * cap + w + 8000) := by
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · cases o
    have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
      (by simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
          Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
          Option.get_some, sLayPtK]; omega)
      (by
        have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) .ptEnc rfl x
          (C_f := 1000) (by simp only [flatTimeUpper]; omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) x) :=
          ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time x ≤ _
        rwa [hb] at ht)
    exact h1.trans (by omega)
  · have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (symCod_adm o) x
      (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
      (by
        cases o <;>
          simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
            Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.symTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
            Option.get_some, sLayPtK] <;>
          omega)
      (by
        have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (.sym o) rfl x
          (C_f := 1000) (by cases o <;> simp only [flatTimeUpper] <;> omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym o) rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) x) :=
          symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym o) rfl).time x ≤ _
        rwa [hb] at ht)
    exact h1.trans (by omega)
  · have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inr o)), h⟩)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (grpCod_adm o) x
      (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
      (by
        cases o <;>
          simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
            Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
            Option.get_some, sLayPtK] <;>
          omega)
      (by
        have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (.grp o) rfl x
          (C_f := 1000) (by cases o <;> simp only [flatTimeUpper] <;> omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp o) rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inr o)), h⟩) x) :=
          grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp o) rfl).time x ≤ _
        rwa [hb] at ht)
    exact h1.trans (by omega)
  · cases o
    have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
      (by simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
          Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
          Option.get_some, sLayPtK]; omega)
      (by
        have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) .ptDec rfl x
          (C_f := 1000) (by simp only [flatTimeUpper]; omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptDec rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) x) :=
          ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptDec rfl).time x ≤ _
        rwa [hb] at ht)
    exact h1.trans (by omega)
  · cases o with
    | decEncCheck =>
        have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
          (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) rfl x
          (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
          (by simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
              Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
              Option.get_some, sLayPtK]; omega)
          (by
            have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (.curve .decEncCheck)
              rfl x (C_f := 1000) (by simp only [flatTimeUpper]; omega)
            have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.curve .decEncCheck) rfl).bits x =
                BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                  (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) x) :=
              curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x
            change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.curve .decEncCheck) rfl).time x ≤ _
            rwa [hb] at ht)
        exact h1.trans (by omega)
    | checkRatchetKeyOnCurve =>
        have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
          (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) rfl x
          (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
          (by simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inl, sessTblL,
              Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Option.map_some,
              Option.get_some, sLayPtK]; omega)
          (by
            have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w)
              (.curve .checkRatchetKeyOnCurve) rfl x (C_f := 1000)
              (by simp only [flatTimeUpper]; omega)
            have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
                (.curve .checkRatchetKeyOnCurve) rfl).bits x =
                BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                  (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) x) :=
              curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x
            change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
              (.curve .checkRatchetKeyOnCurve) rfl).time x ≤ _
            rwa [hb] at ht)
        exact h1.trans (by omega)
  · by_cases ho : spqrOpFlat o = true
    · have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inl ⟨.inr o, h⟩)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (spqrCod_adm o) x
        (K_cod := 3000) (C_ser := 1500) (M_q := 48) (by decide)
        (by
          change sLayPtK (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o) ≤ 3000
          cases o <;> simp only [sLayPtK] <;> omega)
        (by
          have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (.spqr o) ho x
            (C_f := 1500) (by
              cases o <;> first
                | exact Bool.noConfusion ho
                | (simp only [flatTimeUpper]; omega))
          have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.spqr o) ho).bits x =
              BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                (.inl ⟨.inr o, h⟩) x) :=
            spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x
          change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.spqr o) ho).time x ≤ _
          rwa [hb] at ht)
      unfold mkSessQueryCodeOfChal_cap
      dsimp only
      simp only [ho, ↓reduceDIte]
      exact h1.trans (by omega)
    · unfold mkSessQueryCodeOfChal_cap
      dsimp only
      simp only [ho, Bool.false_eq_true, ↓reduceDIte]
      omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · have h1 := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inr (.inl ⟨.base .pt, h⟩))
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
        (K_cod := 3000) (C_ser := 1000) (M_q := 48) (by decide)
        (by
          simp only [Fig8Compile.sessPtIface, withOpQ, Sum.elim_inr, Sum.elim_inl, sLayPtK]
          omega)
        (by
          have ht := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) .samplePt rfl x
            (C_f := 1000) (by simp only [flatTimeUpper]; omega)
          have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .samplePt rfl).bits x =
              BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                (.inr (.inl ⟨.base .pt, h⟩)) x) :=
            samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
          change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .samplePt rfl).time x ≤ _
          rwa [hb] at ht)
      exact h1.trans (by omega)
  · exact (hprim g₀ rfl).elim

/-- Tight `XQ + 6` bound for `ckaSessQueryCode_tight` challenger tags (`97 * |q| + 2002 * cap`). -/
theorem ckaSessQueryCode_tight_chal_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote) :
    (ckaSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 cap).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr ((ckaWireBij ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length +
        (2002 * cap + w + 6000) := by
  let S0 := ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have ha := ckaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  have hK : sLayPtK ((ckaTargetIface ℓ Pt).cod g₀) ≤ 2000 := by
    cases g₀ <;> simp only [sLayPtK] <;> omega
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ ckaChalPrefix g₀) ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀) x
    have hc : flatTimeConst ((ckaTargetIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper ((ckaTargetIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ ckaChalPrefix g₀)
      ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ ckaChalPrefix g₀)
      ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  let codT := (ckaTargetIface ℓ Pt).cod g₀
  let L := sLayPt ℓ Pt codT (adm_noTbl _ ha)
  have hlayK : layK L ≤ 2000 := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact hK
  let Lx := (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + cap
  have hndes : ndesTD L w cap ≤ 2001 * cap + 2001 + w + 16 := by
    dsimp only [ndesTD]
    have hm : (layK L + 1) * (cap + 1) ≤ 2001 * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD L w cap + 12 + 6 ≤
    97 * (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + (2002 * cap + w + 6000)
  dsimp only [Lx]
  omega

/-- Closed `QueryWeightBnd` instance for `ckaSessQueryCode_tight`. -/
theorem ckaSessQueryCode_tight_weightBnd {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    QueryWeightBnd (ckaWireBij ℓ Pt)
      (ckaSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 cap)
      97 (3002 * cap + w + 8000) (fun _ => 2002 * cap + w + 6000) := by
  constructor
  · intro g x hg
    dsimp only [ckaSessQueryCode_tight]
    exact mkSessQueryCodeOfChal_cap_prim_XQ_le (ckaWireBij ℓ Pt) hw0 _ g hg x
  · intro g₀ x
    exact ckaSessQueryCode_tight_chal_XQ_le hw0 g₀ x

/-- Tight `XQ + 6` bound for `prngSessQueryCode_tight` challenger tags (`97 * |q| + 2002 * cap`). -/
theorem prngSessQueryCode_tight_chal_XQ_le {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (g₀ : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 cap).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length +
        (2002 * cap + w + 6000) := by
  let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have ha := prngCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  have hK : sLayPtK ((prngTargetIface ℓ Pt).cod g₀) ≤ 2000 := by
    cases g₀ <;> simp only [sLayPtK] <;> omega
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (prngToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ prngChalPrefix g₀) ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀) x
    have hc : flatTimeConst ((prngTargetIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper ((prngTargetIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  let codT := (prngTargetIface ℓ Pt).cod g₀
  let L := sLayPt ℓ Pt codT (adm_noTbl _ ha)
  have hlayK : layK L ≤ 2000 := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact hK
  let Lx := (BitCodec.encode (.inr (prngToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + cap
  have hndes : ndesTD L w cap ≤ 2001 * cap + 2001 + w + 16 := by
    dsimp only [ndesTD]
    have hm : (layK L + 1) * (cap + 1) ≤ 2001 * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD L w cap + 12 + 6 ≤
    97 * (BitCodec.encode (.inr (prngToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + (2002 * cap + w + 6000)
  dsimp only [Lx]
  omega

/-- Closed `QueryWeightBnd` instance for `prngSessQueryCode_tight`. -/
theorem prngSessQueryCode_tight_weightBnd {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    QueryWeightBnd (prngWireBij ℓ Pt)
      (prngSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 cap)
      97 (3002 * cap + w + 8000) (fun _ => 2002 * cap + w + 6000) := by
  constructor
  · intro g x hg
    dsimp only [prngSessQueryCode_tight]
    exact mkSessQueryCodeOfChal_cap_prim_XQ_le (prngWireBij ℓ Pt) hw0 _ g hg x
  · intro g₀ x
    exact prngSessQueryCode_tight_chal_XQ_le hw0 g₀ x

/-- Per-tag challenger weight for `fsChalQC_tight` (`68 * capTag g₀` on all 5 list-free tags
`.tr | .ch | .cs | .dl | .ij`, and `2002 * capTag .cr` on `.cr` where `capTag .cr` is `0 * n`). -/
@[expose] def fsTightChalWeight (w : ℕ) (capTag : FSAEADTag → ℕ) : FSAEADTag → ℕ
  | .cr => 2002 * capTag .cr + w + 6000
  | g₀ => 68 * capTag g₀ + w + 6000

private theorem fsChalQC_tight_XQ_le_noList {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) (g₀ : FSAEADTag) (hne : g₀ ≠ .cr)
    (hnl : tyNoList ((fsaeadHeaderIface ℓ Pt).cod g₀) = true)
    (hC65 : sLayPtC65 ((fsaeadHeaderIface ℓ Pt).cod g₀) ≤ 2000) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (hSer : (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
      48 * (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + 1000) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
        fsTightChalWeight w capTag g₀ := by
  have ha := fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  let L := sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ ha)
  have hL65 : layConst65 L ≤ 2000 := by
    dsimp only [L]
    rw [layConst65_sLayPt_eq _ _ ha]
    exact hC65
  have hwgt : fsTightChalWeight w capTag g₀ = 68 * capTag g₀ + w + 6000 := by
    cases g₀ <;> first | rfl | exact absurd rfl hne
  let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  let Lx := (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) :
    (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + capTag g₀
  change 2 * (5 + S0.time x + 5) + Lx + 4 +
    (if tyNoList ((fsaeadHeaderIface ℓ Pt).cod g₀) = true then ndesTD65 L w (capTag g₀)
      else ndesTD L w (capTag g₀)) + 12 + 6 ≤
    _
  rw [hwgt, hnl]
  simp only [↓reduceIte]
  dsimp only [S0, Lx, ndesTD65]
  omega

/-- Tight `XQ + 6` bound across all 6 tags of `fsChalQC_tight`. -/
theorem fsChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
        fsTightChalWeight w capTag g₀ := by
  let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fsaeadChalPrefix g₀) ((fsaeadHeaderIface ℓ Pt).dom g₀)
      (fsaeadHeaderDom_tyFlat g₀) x
    have hc : flatTimeConst ((fsaeadHeaderIface ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper ((fsaeadHeaderIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix g₀)
      ((fsaeadHeaderIface ℓ Pt).dom g₀) (fsaeadHeaderDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix g₀)
      ((fsaeadHeaderIface ℓ Pt).dom g₀) (fsaeadHeaderDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  cases g₀ with
  | tr =>
      exact fsChalQC_tight_XQ_le_noList hw0 capTag .tr (by decide) rfl (by simp only [sLayPtC65]; omega) x hSer
  | ch =>
      exact fsChalQC_tight_XQ_le_noList hw0 capTag .ch (by decide) rfl (by simp only [sLayPtC65]; omega) x hSer
  | cs =>
      exact fsChalQC_tight_XQ_le_noList hw0 capTag .cs (by decide) rfl (by simp only [sLayPtC65]; omega) x hSer
  | dl =>
      exact fsChalQC_tight_XQ_le_noList hw0 capTag .dl (by decide) rfl (by simp only [sLayPtC65]; omega) x hSer
  | ij =>
      exact fsChalQC_tight_XQ_le_noList hw0 capTag .ij (by decide) rfl (by simp only [sLayPtC65]; omega) x hSer
  | cr =>
      have ha := fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) .cr
      let codCr := (fsaeadHeaderIface ℓ Pt).cod .cr
      let L := sLayPt ℓ Pt codCr (adm_noTbl _ ha)
      have hnl : tyNoList codCr = false := rfl
      have hK : sLayPtK codCr ≤ 2000 := by
        dsimp only [codCr, fsaeadHeaderIface]
        simp only [sLayPtK]
        omega
      have hlayK : layK L ≤ 2000 := by
        dsimp only [L]
        rw [layK_sLayPt_eq _ _ ha]
        exact hK
      have hndes : ndesTD L w (capTag .cr) ≤ 2001 * capTag .cr + 2001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK L + 1) * (capTag .cr + 1) ≤ 2001 * (capTag .cr + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      let Lx := (BitCodec.encode (.inr (fsHdrToQ ℓ Pt .cr x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + capTag .cr
      change 2 * (5 + S0.time x + 5) + Lx + 4 +
        (if tyNoList codCr = true then ndesTD65 L w (capTag .cr) else ndesTD L w (capTag .cr)) +
        12 + 6 ≤
        97 * (BitCodec.encode (.inr (fsHdrToQ ℓ Pt .cr x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
        (2002 * capTag .cr + w + 6000)
      rw [hnl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Lx]
      omega

/-- Closed `QueryWeightBnd` instance for `fsSessQueryCode_tight`. -/
theorem fsSessQueryCode_tight_weightBnd {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) :
    QueryWeightBnd (fsaeadHeaderWireBij ℓ Pt)
      (fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)
      97 (3002 * capPrim + w + 8000) (fsTightChalWeight w capTag) := by
  constructor
  · intro g x hg
    dsimp only [fsSessQueryCode_tight]
    exact mkSessQueryCodeOfChal_cap_prim_XQ_le (fsaeadHeaderWireBij ℓ Pt) hw0
      (fsChalQC_tight w hw0 capTag capNat) g hg x
  · intro g₀ x
    exact fsChalQC_tight_XQ_le (capNat := capNat) hw0 capTag g₀ x

/-- Per-tag challenger weight for `dfChalQC_tight` (`68 * capTag g₀` on `.tr | .ch | .dl | .ij | .df`
and `9000 * capTag .cr` on `.cr` at `w ≤ 192`). -/
@[expose] def dfTightChalWeight (w : ℕ) (capTag : SMTagDF → ℕ) : SMTagDF → ℕ
  | .cr => 9000 * capTag .cr + w + 60000
  | g₀ => 68 * capTag g₀ + w + 6000

private theorem dfChalQC_tight_XQ_le_ne_cr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (hC65 : sLayPtC65 ((fig8SmIfaceDF ℓ Pt).cod g₀) ≤ 2000) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote)
    (hSer : (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀).time x ≤
      48 * (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + 1000) :
    let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12 + 6 ≤
      97 * (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length +
        dfTightChalWeight w capTag g₀ := by
  intro S0 hnt Lx
  have ha := fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne
  let L := sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) hnt
  have hL65 : layConst65 L ≤ 2000 := by
    dsimp only [L]
    rw [layConst65_sLayPt_eq _ _ ha]
    exact hC65
  have hwgt : dfTightChalWeight w capTag g₀ = 68 * capTag g₀ + w + 6000 := by
    cases g₀ <;> first | rfl | exact absurd rfl hne
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD65 L w (capTag g₀) + 12 + 6 ≤ _
  dsimp only [S0, Lx, ndesTD65]
  rw [hwgt]
  omega

/-- Tight `XQ + 6` bound across all 6 tags of `dfChalQC_tight` (`97 * |encode q|` slope across ALL
6 tags, since `.cr` queries encode a single `Party` in 4 bits). -/
theorem dfChalQC_tight_XQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) (g₀ : SMTagDF)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length +
        dfTightChalWeight w capTag g₀ := by
  let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fig8SmDFChalPrefix g₀) ((fig8SmIfaceDF ℓ Pt).dom g₀) (fig8SmDFDom_tyFlat g₀) x
    have hc : flatTimeConst ((fig8SmIfaceDF ℓ Pt).dom g₀) [] ≤ 1000 :=
      (flatTimeConst_le_upper ((fig8SmIfaceDF ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmDFChalPrefix g₀)
      ((fig8SmIfaceDF ℓ Pt).dom g₀) (fig8SmDFDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fig8SmDFChalPrefix g₀)
      ((fig8SmIfaceDF ℓ Pt).dom g₀) (fig8SmDFDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  cases g₀ with
  | tr =>
      exact dfChalQC_tight_XQ_le_ne_cr capTag .tr (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | ch =>
      exact dfChalQC_tight_XQ_le_ne_cr capTag .ch (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | dl =>
      exact dfChalQC_tight_XQ_le_ne_cr capTag .dl (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | ij =>
      exact dfChalQC_tight_XQ_le_ne_cr capTag .ij (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | df =>
      exact dfChalQC_tight_XQ_le_ne_cr capTag .df (by decide) (by simp only [sLayPtC65]; omega) x hSer
  | cr =>
      have hqCr : (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length = 4 := by
        cases x <;> rfl
      have hK : sLayPtK (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) ≤ 3000 := by
        simp only [sLayPtK]
        omega
      let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
        (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .cr
      let Lcr := sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      have hlayK : layK Lcr ≤ 3000 := by
        dsimp only [Lcr]
        rw [layK_sLayPt_eq _ _ fig8CrRawT_adm]
        exact hK
      have hndes : ndesTD Lcr w Lx ≤ 3001 * Lx + 3001 + w + 16 := by
        dsimp only [ndesTD]
        have hm : (layK Lcr + 1) * (Lx + 1) ≤ 3001 * (Lx + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hbP : bPost w = 35 := by unfold bPost; simp [hw192]
      have hcost := crPostExpr_cost_le (ℓ := ℓ) (Pt := Pt) (capTag .cr)
      have hpost : bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost ≤
          5600 * capTag .cr + 7000 := by
        rw [hbP]
        have hm := Nat.mul_le_mul_left 35 hcost
        omega
      change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD Lcr w Lx + 12 +
        bPost w * (crPostExpr (ℓ := ℓ) (Pt := Pt) (capTag .cr)).cost + 6 + 6 ≤
        97 * (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length +
        (9000 * capTag .cr + w + 60000)
      dsimp only [Lx] at hndes ⊢
      omega

/-- Closed `QueryWeightBnd` instance for `dfSessQueryCode_tight`. -/
theorem dfSessQueryCode_tight_weightBnd {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) : QueryWeightBnd (fig8SmDFWireBij ℓ Pt)
      (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)
      97 (3002 * capPrim + w + 8000) (dfTightChalWeight w capTag) := by
  constructor
  · intro g x hg
    dsimp only [dfSessQueryCode_tight]
    exact mkSessQueryCodeOfChal_cap_prim_XQ_le (fig8SmDFWireBij ℓ Pt) hw0
      (dfChalQC_tight w hw0 capTag capNat) g hg x
  · intro g₀ x
    exact dfChalQC_tight_XQ_le hw0 hw192 capTag g₀ x

end QueryWeightBounds

/-! ## §4. Re-exported `LiftReC` Combinators, `DFSimPkg`, & Generic `NatCodecHolesRB` → `SessAdvUnliftSimHoles` Bridge -/

abbrev liftReC := @Computational.Proofs.WordRAM.Session.LiftReC.liftReC
abbrev liftReE := @Computational.Proofs.WordRAM.Session.LiftReC.liftReE
abbrev liftReC_bind := @Computational.Proofs.WordRAM.Session.LiftReC.liftReC_bind
abbrev exprOps_renameM := @Computational.Proofs.WordRAM.Session.LiftReC.exprOps_renameM
abbrev compOps_renameM := @Computational.Proofs.WordRAM.Session.LiftReC.compOps_renameM
abbrev liftReC_renameM := @Computational.Proofs.WordRAM.Session.LiftReC.liftReC_renameM
abbrev liftReE_renameM := @Computational.Proofs.WordRAM.Session.LiftReC.liftReE_renameM
abbrev SessOK.of_sokd := @Computational.Proofs.WordRAM.Session.LiftReC.SessOK.of_sokd

section DFSimPkgAndBridge

private theorem valFitsW_assoc6Val {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t0 t1 t2 t3 t4 t5 : Ty S} (v : (Ty.sum (Ty.sum (Ty.sum (Ty.sum (Ty.sum t0 t1) t2) t3) t4) t5).denote)
    (h : ValFitsW w enc (.sum (.sum (.sum (.sum (.sum t0 t1) t2) t3) t4) t5) v) :
    ValFitsW w enc (.sum t0 (.sum t1 (.sum t2 (.sum t3 (.sum t4 t5))))) (assoc6Val v) := by
  rcases v with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> exact h

/-- `ValFitsW w` on `(fig8SmCodecDF ℓ Pt).qenc t` from `natFieldsFit w` and `Fits w |encode t|`. -/
theorem valFitsW_qenc_of_natFieldsFit_and_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain) (hnf : natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t)
    (hfit : Fits w (BitCodec.encode t).length) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
  have hlay := fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t
  have h0 : ValFitsW w (aEnc ℓ Pt) (fig8SmDFQL ℓ Pt) (fig8SmDFQLOfQ t) :=
    valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)
      (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf) (by rwa [hlay])
  rw [← assoc6Val_fig8SmDFQLOfQ t]
  exact valFitsW_assoc6Val (fig8SmDFQLOfQ t) h0

/-- Complete simulation package for a `fig8ToSessOps` `DeliverForge` reduction `R₀`:
bundles `Reach`, `qinVal`, `reachVal`, `reachInit`, `reachStep`, `fitsInit`, `fitsStep`, `fitsFin`,
`xInit`, `xStep`, `xFin`, `Fig8DFRMatch`, `Fig8DFROutBound`, and `((fig8SmRTSer w).bits v.1).length`,
parametric in `qc : QueryCode` and `Ans : AnsPred`. -/
structure DFSimPkg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (qFuel xI xS xF : ℕ) (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) where
  Reach : ℕ → R₀.σ.denote → Prop
  qinVal : ∀ t, Q_in t →
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t)
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  reachInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons () .nil)), Reach qFuel v.2
  reachStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∀ k s, k < qFuel → Reach (k + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Reach k v.2
  fitsInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons () .nil)
  fitsStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
  fitsFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))
  xInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.init X ∧ X (.cons () .nil) ≤ xI
  xStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.handle X ∧
      ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
        ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
        X (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ≤ xS
  xFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.finish X ∧
      ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s → X (.cons s (.cons b .nil)) ≤ xF
  outMatch :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ 2 * n + 48 * ℓ + 2 ^ 28 * (q + 2)

/-- Monotonicity of `DFSimPkg` in `(xI, xS, xF)`. -/
def DFSimPkg.mono_bounds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} {hw0 : 0 < w} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {qFuel xI xS xF xI' xS' xF' : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀)
    (hxI : xI ≤ xI') (hxS : xS ≤ xS') (hxF : xF ≤ xF') :
    DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI' xS' xF' R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit := pkg.reachInit
  reachStep := pkg.reachStep
  fitsInit := pkg.fitsInit
  fitsStep := pkg.fitsStep
  fitsFin := pkg.fitsFin
  xInit :=
    let ⟨X, hX, hb⟩ := pkg.xInit
    ⟨X, hX, hb.trans hxI⟩
  xStep :=
    let ⟨X, hX, hb⟩ := pkg.xStep
    ⟨X, hX, fun k t s hk ht hR hs hq => (hb k t s hk ht hR hs hq).trans hxS⟩
  xFin :=
    let ⟨X, hX, hb⟩ := pkg.xFin
    ⟨X, hX, fun k s b hk hR hs => (hb k s b hk hR hs).trans hxF⟩
  outMatch := pkg.outMatch

/-- **Master `SessOK → DFSimPkg` constructor**: builds `DFSimPkg` directly from `RedOps`,
`GsuppFiniteAll`, and `SessOK` certificates on `init`, `handle`, and `finish`. -/
noncomputable def DFSimPkg.of_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ} (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (Reach : ℕ → R₀.σ.denote → Prop)
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (hReachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I (by omega) R₀.init)
      (fun _ v => Reach qFuel v.2) xI)
    (hHandle : ∀ k < qFuel, ∀ t, Q_in t → SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.handle)
        (fun _ v => Reach k v.2 ∧ Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) xS)
    (hFin : ∀ k ≤ qFuel, SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega) R₀.finish)
        (fun _ _ => True) xF) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  let hw0 : 0 < w := by omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  let kit := sessDynKit hw64 hw192 RAMMacros.none hfin qc
  have hRops := reSamp_liftSessBaseRed_redOps f (fig8ToSessOps_redOps K decT hOps₀)
  { Reach := Reach
    qinVal := hQinVal
    reachVal := hReachVal
    reachInit := fun v hv => hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
    reachStep := fun k s hk hR t ht v hv =>
      ((hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachVal (k + 1) s (by omega) hR, hQinVal t ht, trivial⟩ v hv).1
    fitsInit := hInit.fits (.cons () .nil) trivial ⟨trivial, trivial⟩
    fitsStep := fun k t s hk ht hR hs hq =>
      (hHandle k hk t ht).fits (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩
    fitsFin := fun k s b hk hR hs => (hFin k hk).fits (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩
    xInit :=
      let ⟨XI, hXI, hbI⟩ := kit.xVD R_re.init
      ⟨XI, hXI, (hbI _ (sitesOK_of_compOps Ans R_re.init _ hRops.1)).trans
        (hInit.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩)⟩
    xStep :=
      let ⟨XS, hXS, hbS⟩ := kit.xVD R_re.handle
      ⟨XS, hXS, fun k t s hk ht hR hs hq =>
        (hbS _ (sitesOK_of_compOps Ans R_re.handle _ hRops.2.1)).trans
          ((hHandle k hk t ht).dyn (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩)⟩
    xFin :=
      let ⟨XF, hXF, hbF⟩ := kit.xVD R_re.finish
      ⟨XF, hXF, fun k s b hk hR hs =>
        (hbF _ (sitesOK_of_compOps Ans R_re.finish _ hRops.2.2)).trans
          ((hFin k hk).dyn (.cons s (.cons b .nil)) hR ⟨hs, trivial, trivial⟩)⟩
    outMatch := fun k t s hk ht hR hs hq v hv =>
      let ⟨_, hm, hob⟩ :=
        (hHandle k hk t ht).post (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hs, hq, trivial⟩ v hv
      ⟨hm, hob, hob.bits_length_le⟩ }

/-- Closed `DFSimPkg` for `dummyFig8SmDFRed` (`xI = 0`, `xS = 0`, `xF = 0`). -/
noncomputable def dummyFig8SmDFRed_dfSimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (n q : ℕ)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (qFuel : ℕ) : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel 0 0 0
      (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  DFSimPkg.of_sessOK hw64 hw192 hfin qc
    (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp I)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
    (fun _ _ => True) hQinVal (fun _ _ _ _ => trivial)
    (SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
    (fun _ _ t _ =>
      SessOK.ret Ans _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => ⟨trivial, fig8DFRMatch_inl_none t, fig8DFROutBound_inl_none w n q⟩)
        (fun _ _ _ => le_rfl))
    (fun _ _ =>
      SessOK.ret Ans _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))

/-- `clampDFRed` combinator for `DFSimPkg`. -/
def clampDFRed_dfSimPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ} (qep_c : ℕ)
    (base : Option ℕ → ℕ → CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (dummy : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (tL : Option ℕ) (t : ℕ) (hbase : t < qep_c + 2 →
      DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
        (base tL t))
    (hdummy : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF dummy) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
      (clampDFRed qep_c base dummy tL t) := by
  have _ := hw64
  unfold clampDFRed
  split_ifs with ht
  · exact hbase ht
  · exact hdummy

/-- **Generic `DFSimPkg → NatCodecHolesRB` assembly** on `fig8SmDFCodecCode` + `nativeRC` using
`fig8SmDFCodecCode_step_desOK_tight` (`67 * |encode t|`) and `fig8SmRSerCode_serNatOKP_outBound`
(`192 * n`, with `0 < qFuel`-guarded `dfStepTS` so `tS = 2048` works at `qFuel = 0`!). -/
theorem dfSimPkg_to_natCodecHolesRB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀) (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS) (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS)) (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    let cc := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) () ()).withBridge (wireBridgeT J_re))
      pkg.Reach () qFuel := by
  intro hw0 J f J_re BR E_sess EC_re R_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hccTS : cc.tS = tS := rfl
  obtain ⟨XI, hXI, hbI⟩ := pkg.xInit
  obtain ⟨XS, hXS, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF, hbF⟩ := pkg.xFin
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2200 ≤ tD := by dsimp only [dfStepTD] at htD; omega
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := pkg.fitsInit
      fitsStep := fun k t _ s hk ht _ hR =>
        pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR => pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := pkg.reachInit
      reachStep := pkg.reachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_unit_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD (by omega)
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode ())
      rw [encode_unit_length] at hpk
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, encode_unit_length]
        exact Nat.two_pow_pos w
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step
          R_re.handle) 0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hfit : Fits w (BitCodec.encode t).length := lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode t).length + w + 2124 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [dfStepTD] at htD
            omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, encode_bool_length]
        omega
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen .unit + 5)))
  · intro k t s hk ht hR
    have hs := pkg.reachVal (k + 1) s (by omega) hR
    have hqv := pkg.qinVal t ht
    refine ⟨fun r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => ⟨(pkg.outMatch k t s hk ht hR hs hqv v hv).1, (pkg.outMatch k t s hk ht hR hs hqv v hv).2.1⟩,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      have hm := (pkg.outMatch k t s hk ht hR hs hqv v hv).1
      exact fig8SmDFR_decR_eq_rdec hLawfulPt w t v.1 hm
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_, fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

/-- **Generic `DFSimPkg → SessAdvUnliftSimHoles` assembly** for any `fig8ToSessOps` `DeliverForge`
reduction compiled with `p : SessRedParams` whose `p.B = 35`, `p.E = sessPureExtCode …`,
`p.EC = sessBaseExtCodeC w hw0 qc`, and `p.rc = nativeRC … cc FB HB dst xI xS xF` (covering both
`nativeRC` directly and `fig8NativeRedCode` via `pkg.mono_bounds`!). -/
theorem dfSimPkg_to_sessAdvSimHoles {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ} (AdvOK : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool → Prop)
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hp :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      let cc := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
      p.B = 35 ∧ p.E = E_sess ∧ reSampEC f p.EC = EC_re ∧
        p.rc = nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀) (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS) (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS)) (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hPrimA : ∀ g' x' y, (∀ g₀, g' ≠ .inr (.inr g₀)) →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (18 * ℓ + 2 ^ 23) g' x' y →
      Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X → IsQueryBoundP X (fun q => q.isRight = true) qFuel ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8DFG Pt ℓ)) w qFuel AdvOK p
      (fig8ToSessOps K decT R₀) := by
  let hw0 : 0 < w := by omega
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hpB, hpE, hpEC, hprc⟩ := hp
  have hNat := dfSimPkg_to_natCodecHolesRB hw64 hw192 hLawfulPt hPt hI R₀ pkg hGen hQin hQMaxFit
    htD htS_min htS hLay hWidth hΔ
  have hRB := hNat.toRB (by decide) (by omega)
  exact sessAdvSimHoles_of_redHolesRB hI (gameOf (Fig8DFG Pt ℓ)) hw64 hw192 AdvOK p hpB
    (fig8ToSessOps K decT R₀) Ans Q_in (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R₀.σ k snap s) pkg.Reach (by
      dsimp only
      rw [hpB, hpE, hpEC, hprc]
      exact hRB)
    hPrimA hPt512 hChDflt hChWFit hAdv

end DFSimPkgAndBridge

/-! ## §5. Concrete Regime A (`w = 64`) and Regime B (`w = 192`, `n = 2 ^ 130`) Satisfiability Witnesses -/

section SatisfiabilityWitnesses

/-- Regime A (`w = 64`, `n = 2 ^ 20`, `q = 2 ^ 10`, `ℓ = 256`) satisfiability witness for `DFSimPkg`. -/
noncomputable example (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Unit)
    (encPt : Unit → Bytes) (encT : Unit → PublicKey) (decT : PublicKey → Option Unit) :
    DFSimPkg C K Dh encPt encT decT () (ckaTargetIface 256 Unit) 64 (by decide) (2 ^ 20) (2 ^ 10)
      (sessWireAnsA (ckaWireBij 256 Unit) (18 * 256 + 2 ^ 23))
      (ckaSessQueryCode_tight 64 (by decide) (18 * 256 + 2 ^ 23))
      (fun t => natFieldsFit 64 (fig8SmCodecDF 256 Unit).Q (fig8SmCodecDF 256 Unit).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 256 (2 ^ 20))
      (2 ^ 10) 0 0 0
      (dummyFig8SmDFRed 256 C Dh encPt encT () (withAtomicSmp (ckaTargetIface 256 Unit))) :=
  dummyFig8SmDFRed_dfSimPkg (by decide) (by decide) C K Dh encPt encT decT ()
    (ckaTargetIface 256 Unit) (2 ^ 20) (2 ^ 10) (cka_gsuppFiniteAll lawfulBitCodec_unit _)
    (ckaSessQueryCode_tight 64 (by decide) (18 * 256 + 2 ^ 23)) _ (fun t ⟨hnf, hlen⟩ =>
      valFitsW_qenc_of_natFieldsFit_and_fits t hnf (by unfold Fits sessQueryMaxF8 at *; omega))
    (2 ^ 10)

/-- Regime B (`w = 192`, `n = 2 ^ 130`, `q = 2 ^ 30`, `ℓ = 256`) satisfiability witness for `DFSimPkg`. -/
noncomputable example (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Unit)
    (encPt : Unit → Bytes) (encT : Unit → PublicKey) (decT : PublicKey → Option Unit) :
    DFSimPkg C K Dh encPt encT decT () (ckaTargetIface 256 Unit) 192 (by decide) (2 ^ 130) (2 ^ 30)
      (sessWireAnsA (ckaWireBij 256 Unit) (18 * 256 + 2 ^ 23))
      (ckaSessQueryCode_tight 192 (by decide) (18 * 256 + 2 ^ 23))
      (fun t => natFieldsFit 192 (fig8SmCodecDF 256 Unit).Q (fig8SmCodecDF 256 Unit).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 256 (2 ^ 130))
      (2 ^ 30) 0 0 0
      (dummyFig8SmDFRed 256 C Dh encPt encT () (withAtomicSmp (ckaTargetIface 256 Unit))) :=
  dummyFig8SmDFRed_dfSimPkg (by decide) (by decide) C K Dh encPt encT decT ()
    (ckaTargetIface 256 Unit) (2 ^ 130) (2 ^ 30) (cka_gsuppFiniteAll lawfulBitCodec_unit _)
    (ckaSessQueryCode_tight 192 (by decide) (18 * 256 + 2 ^ 23)) _ (fun t ⟨hnf, hlen⟩ =>
      valFitsW_qenc_of_natFieldsFit_and_fits t hnf (by unfold Fits sessQueryMaxF8 at *; omega))
    (2 ^ 30)

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
