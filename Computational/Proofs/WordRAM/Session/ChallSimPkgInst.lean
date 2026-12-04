/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimAdapters  -- proof-setup: allow-public-import clamped_challSim_fig8SimPkg and clamped_privRedB_fig8SimPkg appear in exported results
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns and SessAdvUnliftSimHoles appear in exported Fig8SimPkg and SessAdvUnliftSimHoles results
public import Computational.Proofs.WordRAM.Session.ChallSimQueryCerts  -- proof-setup: allow-public-import f8TightChalWeight appears in exported step bounds
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Concrete `Fig8SimPkg` instantiations for `#40` (`challSim`) and `#41` (`privRedB i`) (`ChallSimPkgInst`, C7B)

**Not trusted.** Discharges every single obligation of `SmHandlerCerts` against the **REAL**
Figure-8 `fig8CertAns` (`fig8ChalAnsA_at w (fig8PrimCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat`), the
**REAL** `fig8QC` (`f8SessQueryCode_tight`), non-empty **`smCtOK`**, sharp **`ptEq`** query weight
(`27 * fig8PrimCap ℓ` via `primTagXQCap_XQ_le`), and **`0 * n` slope** `lctEq` pure-op weight
(`deliverLctEqBound (48 * ℓ + 2 ^ 25 + 2 ^ 16) w`).

## Exact per-arm dynamic extra cost (under `64 ≤ w ≤ 192`, `ℓ < 10 ^ 6`, `hPt : ∀ p, |encode p| ≤ 512`)
* **`init`**: `2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + 6 = 443,400 ≤ fig8XI ℓ q`.
* **`finish`**: `0 ≤ fig8XF = 2 ^ 25`.
* **`.tr` arm**: `0 * n` slope (`97 * (sessSendMaxF8 ℓ + 270) + 68 * (48 * ℓ + 2^25 + 2^16) + 192 + 6000 ≤ 2^20 * ℓ + 2^32 * (q + 2)`).
* **`.ch` arm** (`send` — includes `lBlank ℓ` duplication in `privRedB` & `plainDefault`):
  `0 * n` slope (`≤ 2^20 * ℓ + 2^32 * (q + 2)`).
* **`.dl` arm** (`deliver` + `q` `mInTransitE` iterations of `ptEq` + `lctEq`):
  `Bdl ≤ 330 * n + 6756 * ℓ + 2^32`, `BptEq + Blct ≤ 2^30` (`ℓ < 10^6`) ⇒
  `Bdl + q * (BptEq + Blct) ≤ 330 * n + 2^20 * ℓ + 2^34 * (q + 2)`.
* **`.ij` arm**: `330 * n + 6756 * ℓ + 2^32 ≤ 330 * n + 2^20 * ℓ + 2^34 * (q + 2)`.
* **`.cr` arm**: `0 * n` slope (`tightW_q_chal` currently gives `97 * 3 + 39000 * 2^28 * (q + 2) + w + 60000 ≤ 2^44 * (q + 2)` under the `(w + 28)` factor of `f8ChalQC_tight`; when AR tightens `f8ChalQC_tight` to `bPost = 35`, `Bcr ≤ 2^42 * (q + 2)`).

## Main exports
* `smCtOK` & **`smCtOK_nonempty`**: explicit non-vacuity showing `∃ c : Fig8C Pt, smCtOK ℓ w c`.
* **`smRealCerts_of_cr`** & **`smRealCerts`**: genuine `SmHandlerCerts` instance on `fig8CertAns`
  and `sessDynKit hw64 hw192 RAMMacros.none hfin (fig8QC …)`.
* **`challSim_fig8SimPkg_of_cr` / `privRedB_fig8SimPkg_of_cr`**: real `Fig8SimPkg` at
  `xI = fig8XI ℓ q`, `xS = max (330 * n + 2 ^ 20 * ℓ + 2 ^ 34 * (q + 2)) Bcr`, `xF = fig8XF`.
* **`challSim_fig8SimPkg_ruled` / `privRedB_fig8SimPkg_ruled`**: directly at the COORD-ruled
  budget `fig8XSRuled ℓ n q := 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)` given a single `.cr` bound
  `∀ p, (fig8QC …).XQ (.inr (.inr .cr)) p + 6 ≤ 2 ^ 42 * (q + 2)`.
* **`challSim_fig8SimPkg_concrete` / `privRedB_fig8SimPkg_concrete`**: unconditional (zero extra
  `.cr` hypothesis!), using SC3's `tightW_q_chal` (`xS := 330 * n + 2 ^ 20 * ℓ + 2 ^ 44 * (q + 2)`).
* **Genuine Regime A (`w = 64, ℓ = 64, n = 2 ^ 20, q = 100, qep = 105`) and Regime B (`w = 192, ℓ = 64, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`) non-vacuous witnesses** on the REAL `fig8CertAns`, REAL `fig8QC`, `RAMWidthOK`, non-empty `smCtOK`, real `hLctEq`, and `challSim`/`privRedB` packages.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoGames.SM (partyDec partyEnc partyEnc_partyDec smCodec)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (SMTag atomicFig8Ops atomicSig fig8CtOfV fig8CtT fig8CtV fig8SmCodec
  fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimPkgInst

open Computational.Proofs.ReductionDsl.Fig8Atomic (fig8CtOfV_fig8CtV lpubOfV_lpubV)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (encode_listBitVec8_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (grpCod_adm)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst grpOpDomSer
  grpOpDomSer_bits prefixedFlatSer_time_le regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.ChallSimAdapters (clamped_challSim_fig8SimPkg
  clamped_privRedB_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.ChallSimEqCt (LctEqOK SmSrcSig ptEqTag)
open Computational.Proofs.WordRAM.Session.ChallSimHandlerLib (SmMirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmHandlerCerts SmQOk SmSrcIface
  smHandleBudget smSendBudget)
open Computational.Proofs.WordRAM.Session.ChallSimPosts (fig8ROutBound_and_tail_of_ans_cr
  fig8ROutBound_of_ans_ch fig8ROutBound_of_ans_dl fig8ROutBound_of_ans_ij
  fig8ROutBound_of_ans_tr)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8SessQueryCode_opCap_chal_XQ_le
  f8TightChalWeight tightW_q_chal)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface
  sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8QC fig8RedParamsInst
  fig8XF fig8XI fig8XS)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_challSim fig8SimHCost_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns fig8SimInst_challSim
  fig8SimInst_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8QueryFit sessQueryMaxF8
  sessSendMaxF8 sessionClassesAbs sharedWF_f8)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (primTagXQCap_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8_gsuppFiniteAll_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap)
open SessionPrim (sessPrimSpec)

/-! ## §1. Concrete per-tag bounds and ruled budget -/

/-- Non-`.cr` ceiling for `challSim` / `privRedB` (`330 * n + 2 ^ 20 * ℓ + 2 ^ 34 * (q + 2)` —
well below `fig8XS ℓ n q = 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`). -/
@[expose] def smNonCrBound (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 34 * (q + 2)

/-- Per-tag dynamic query-weight ceiling for `.tr` under `fig8QC`. -/
@[expose] def smBtr (ℓ w n q : ℕ) : ℕ :=
  97 * (sessSendMaxF8 ℓ + 270) + f8TightChalWeight w (fig8AnsCap ℓ q n) .tr

/-- Per-tag dynamic query-weight ceiling for `.ch` under `fig8QC` (allows `lBlank` doubling). -/
@[expose] def smBch (ℓ w n q : ℕ) : ℕ :=
  97 * (2 * sessSendMaxF8 ℓ + 270) + f8TightChalWeight w (fig8AnsCap ℓ q n) .ch

/-- Per-tag dynamic query-weight ceiling for `.dl` under `fig8QC`. -/
@[expose] def smBdl (ℓ w n q : ℕ) : ℕ :=
  97 * (sessQueryMaxF8 ℓ n + 16) + f8TightChalWeight w (fig8AnsCap ℓ q n) .dl

/-- Per-tag dynamic query-weight ceiling for `.ij` under `fig8QC`. -/
@[expose] def smBij (ℓ w n q : ℕ) : ℕ :=
  97 * (sessQueryMaxF8 ℓ n + 16) + f8TightChalWeight w (fig8AnsCap ℓ q n) .ij

/-- Current unconditional `.cr` dynamic query-weight ceiling via SC3's `tightW_q_chal`. -/
@[expose] def smBcrTight (ℓ w n q : ℕ) : ℕ :=
  97 * 3 + f8TightChalWeight w (fig8AnsCap ℓ q n) .cr

/-- Sharp `ptEq` per-call dynamic query-weight ceiling (`sessOpAnsCap ℓ (.grp .ptEq) = 1024`). -/
@[expose] def smBptEq (_ℓ w : ℕ) : ℕ :=
  194 * 512 + 27 * 1024 + w + 3273

/-- Stored ciphertext-comparison (`lctEq`) pure-op work ceiling (`0 * n` slope!). -/
@[expose] def smBlct (ℓ w : ℕ) : ℕ :=
  1377 * (((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / w + 1) + 1377 * 76

/-- Dynamic pure-op work ceiling for `AtomicPureOp.plainDefault`. -/
@[expose] def smBblank (ℓ : ℕ) : ℕ :=
  2754 * (ℓ / 32) + 8262

/-! ## §2. Admissibility predicates (`smMsgOK`, `smCtOK`, `smQ*Ok`) + non-emptiness -/

/-- Message well-fittedness (`ValFitsW` matching `fSortSM .msg`). -/
@[expose] def smMsgOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (m : LibsignalMsgPublicPart × Plain ℓ) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m)

/-- Real, **non-empty** stored-ciphertext predicate: `ValFitsW` + wire length ≤ `48*ℓ + 2^25 + 2^16`. -/
@[expose] def smCtOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (c : Fig8C Pt) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c) ∧
    (BitCodec.encode c).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16

@[expose] def smQTrOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (qTr : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)) : Prop :=
  smMsgOK (Pt := Pt) w qTr.2.1 ∧ (BitCodec.encode qTr.2.1).length ≤ sessSendMaxF8 ℓ

@[expose] def smQChOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (qCh : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256)) : Prop :=
  smMsgOK (Pt := Pt) w qCh.2.1 ∧ smMsgOK (Pt := Pt) w qCh.2.2.1 ∧
    (BitCodec.encode qCh.2.1).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode qCh.2.2.1).length ≤ sessSendMaxF8 ℓ

@[expose] def smQDlOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (n : ℕ)
    (qDl : Bool × Fig8C Pt) : Prop :=
  (BitCodec.encode qDl.2).length ≤ sessQueryMaxF8 ℓ n

@[expose] def smQIjOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (n : ℕ)
    (qIj : Bool × Fig8C Pt) : Prop :=
  (BitCodec.encode qIj.2).length ≤ sessQueryMaxF8 ℓ n

private theorem encode_plain_len (ℓ : ℕ) (p : Plain ℓ) :
    (BitCodec.encode p).length = 8 * ℓ :=
  encode_plain_length ℓ p

/-- `lBlank ℓ` preserves the exact wire bit-length of `LibsignalMsgPublicPart × Plain ℓ`. -/
theorem encode_lBlank_length (ℓ : ℕ) (m : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ m)).length = (BitCodec.encode m).length := by
  rcases m with ⟨pub, p⟩
  change (BitCodec.encode pub ++ BitCodec.encode (default : Plain ℓ)).length =
    (BitCodec.encode pub ++ BitCodec.encode p).length
  rw [List.length_append, List.length_append, encode_plain_len, encode_plain_len]

/-- `lBlank ℓ` preserves `smMsgOK w` (replacing only the fixed-length `Plain ℓ` payload). -/
theorem smMsgOK_lBlank {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {m : LibsignalMsgPublicPart × Plain ℓ} (h : smMsgOK (Pt := Pt) w m) :
    smMsgOK (Pt := Pt) w (lBlank ℓ m) := by
  rcases m with ⟨pub, p⟩
  refine ⟨h.1, ?_⟩
  change Fits w (BitCodec.encode (default : Plain ℓ)).length
  have h2 : Fits w (BitCodec.encode p).length := h.2
  rwa [encode_plain_len, ← encode_plain_len ℓ p]

private theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

private theorem encode_opt_bv256_len (r : Option (BitVec 256)) :
    (BitCodec.encode r).length ≤ 257 := by
  cases r with
  | none => decide
  | some v =>
      change (true :: BitCodec.encode v).length ≤ 257
      have hv : (BitCodec.encode v).length = 256 := by
        change (List.ofFn (fun i : Fin 256 => v.getLsbD i.val)).length = 256
        exact List.length_ofFn
      rw [List.length_cons, hv]

private theorem encode_toQ_tr_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (p : Bool) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .tr
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .tr) (p, m, r))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤
      (BitCodec.encode m).length + 270 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .tr
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) =
      .inl (.inl (.inl (.inl (ReductionDsl.boolToParty p, m, r)))) := by
    rcases m with ⟨pub, pl⟩
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, lpubOfV_lpubV]
    cases p <;> cases r <;> rfl
  rw [heq]
  have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := encode_party_len _
  have hr : (BitCodec.encode r).length ≤ 257 := encode_opt_bv256_len r
  have hL : (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (.inr (.inl (.inl (.inl (.inl (ReductionDsl.boolToParty p, m, r))))))).length =
      5 + (BitCodec.encode (ReductionDsl.boolToParty p)).length +
        (BitCodec.encode m).length + (BitCodec.encode r).length := by
    simp only [BitCodec.encode, List.length_cons, List.length_append]
    omega
  omega

private theorem encode_toQ_ch_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (p : Bool) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .ch
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤
      (BitCodec.encode m₀).length + (BitCodec.encode m₁).length + 270 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .ch
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) =
      .inl (.inl (.inl (.inr (ReductionDsl.boolToParty p, m₀, m₁, r)))) := by
    rcases m₀ with ⟨pub0, pl0⟩; rcases m₁ with ⟨pub1, pl1⟩
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, lpubOfV_lpubV]
    cases p <;> cases r <;> rfl
  rw [heq]
  have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := encode_party_len _
  have hr : (BitCodec.encode r).length ≤ 257 := encode_opt_bv256_len r
  have hL : (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (.inr (.inl (.inl (.inl (.inr (ReductionDsl.boolToParty p, m₀, m₁, r))))))).length =
      5 + (BitCodec.encode (ReductionDsl.boolToParty p)).length +
        (BitCodec.encode m₀).length + (BitCodec.encode m₁).length +
        (BitCodec.encode r).length := by
    simp only [BitCodec.encode, List.length_cons, List.length_append]
    omega
  omega

private theorem encode_toQ_dl_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (p : Bool) (c : Fig8C Pt) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .dl
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .dl) (p, c))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤
      (BitCodec.encode c).length + 16 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .dl
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .dl) (p, c)) =
      .inl (.inl (.inr (ReductionDsl.boolToParty p, c))) := by
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, fig8CtOfV_fig8CtV]
  rw [heq]
  have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := encode_party_len _
  have hL : (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (.inr (.inl (.inl (.inr (ReductionDsl.boolToParty p, c)))))).length =
      4 + (BitCodec.encode (ReductionDsl.boolToParty p)).length +
        (BitCodec.encode c).length := by
    change (true :: false :: false :: true ::
      (BitCodec.encode (ReductionDsl.boolToParty p) ++ BitCodec.encode c)).length = _
    simp only [List.length_cons, List.length_append]
    omega
  omega

private theorem encode_toQ_ij_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (p : Bool) (c : Fig8C Pt) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .ij
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .ij) (p, c))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤
      (BitCodec.encode c).length + 16 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .ij
      (Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt)
        (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .ij) (p, c)) =
      .inl (.inr (ReductionDsl.boolToParty p, c)) := by
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, fig8CtOfV_fig8CtV]
  rw [heq]
  have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := encode_party_len _
  have hL : (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (.inr (.inl (.inr (ReductionDsl.boolToParty p, c))))).length =
      3 + (BitCodec.encode (ReductionDsl.boolToParty p)).length +
        (BitCodec.encode c).length := by
    change (true :: false :: true ::
      (BitCodec.encode (ReductionDsl.boolToParty p) ++ BitCodec.encode c)).length = _
    simp only [List.length_cons, List.length_append]
    omega
  omega

private theorem encode_sessOp_ptEq_len :
    (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length ≤ 31 := by
  have h1 : (BitCodec.encode (1 : ℕ)).length ≤ 2 * ReductionDsl.bits 1 + 2 := encode_nat_length_le 1
  have h2 : (BitCodec.encode (4 : ℕ)).length ≤ 2 * ReductionDsl.bits 4 + 2 := encode_nat_length_le 4
  have hb1 : ReductionDsl.bits 1 ≤ 2 := by decide
  have hb4 : ReductionDsl.bits 4 ≤ 4 := by decide
  have hidx : SessionPrim.grpOpList.idxOf ReductionDsl.AtomicGroupOp.ptEq = 4 := by decide
  have heq : (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length =
      (BitCodec.encode (1 : ℕ)).length +
        (BitCodec.encode (SessionPrim.grpOpList.idxOf ReductionDsl.AtomicGroupOp.ptEq)).length := by
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf
      ReductionDsl.AtomicGroupOp.ptEq)).length = _
    rw [List.length_append]
  rw [heq, hidx]
  omega

/-- Wire-length bound on the `.ptEq` primitive query (`Fig8G` interface). -/
private theorem ptEq_query_bitLen_le_f8 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (p₁ p₂ : Pt) :
    (BitCodec.encode
      ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8SmWireBij ℓ Pt)).toQ
        (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length ≤
      (BitCodec.encode p₁).length + (BitCodec.encode p₂).length + 32 := by
  have hop := encode_sessOp_ptEq_len
  have hpair : (BitCodec.encode (p₁, p₂)).length =
      (BitCodec.encode p₁).length + (BitCodec.encode p₂).length := by
    change (BitCodec.encode p₁ ++ BitCodec.encode p₂).length = _
    exact List.length_append
  have hq : (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (.inl ⟨.grp .ptEq, (p₁, p₂)⟩)).length =
      1 + (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length +
        (BitCodec.encode (p₁, p₂)).length := by
    change (false :: (BitCodec.encode (SessionPrim.SessOp.grp .ptEq) ++
      BitCodec.encode (p₁, p₂))).length = _
    simp only [List.length_cons, List.length_append]
    omega
  change (BitCodec.encode (α := (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
    (.inl ⟨.grp .ptEq, (p₁, p₂)⟩)).length ≤ _
  rw [hq, hpair]
  omega

/-- Sharp `.ptEq` dynamic query weight (`27 * fig8PrimCap ℓ`) under `fig8QC` (`Fig8G` mirror of
C8B's `tightW_q_ptEq_le`). -/
theorem tightW_q_ptEq_f8_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (p₁ p₂ : Pt) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fig8QC C K Dh encPt encT decT lam w hw0 n q)).W.q
      (ptEqTag (W := Fig8G Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt)) (p₁, p₂) ≤
      smBptEq ℓ w := by
  have hser : (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq).time (p₁, p₂) ≤
      48 * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8SmWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length + 40 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([false] ++ sessOpTagBits (.grp .ptEq)) (sessDomTy ℓ Pt (.grp .ptEq))
      (sessDom_tyFlat (.grp .ptEq) rfl) (p₁, p₂)
    have hfl : flatTimeConst (sessDomTy ℓ Pt (.grp .ptEq)) [] ≤ 40 := by
      have h1 := navCode_length_le [false]
      have h2 := navCode_length_le [true]
      simp only [sessDomTy, flatTimeConst, List.nil_append, List.length_singleton] at *
      omega
    have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).bits
        (p₁, p₂) =
        BitCodec.encode
          ((sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
            (fig8SmWireBij ℓ Pt)).toQ
            (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂)) :=
      grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq (p₁, p₂)
    change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).time (p₁, p₂) ≤ _
    rw [← hb]
    exact ht.trans (Nat.add_le_add_left hfl _)
  have hxq := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (cap := 1024)
    (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩)
    (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq) (grpCod_adm .ptEq) (p₁, p₂)
    (K_cod := 25) (C_ser := 40) (M_q := 48) (by decide)
    (by change sLayPtK (ℓ := ℓ) (Pt := Pt) .bool ≤ 25; simp only [sLayPtK]; exact le_rfl)
    hser
  have hlen := ptEq_query_bitLen_le_f8 (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) p₁ p₂
  have hp1 := hPt p₁
  have hp2 := hPt p₂
  refine hxq.trans ?_
  dsimp only [smBptEq]
  omega

/-- Every byte in the inner wire slice of `c : Fig8C Pt` costs 9 bits in `BitCodec.encode c`. -/
theorem fig8Ct_bytes_len_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (c : Fig8C Pt) :
    9 * (toDenSM ℓ Pt .ct c).2.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
  rcases c with ⟨hdr, m, ⟨body, tag⟩, salt⟩
  change 9 * body.length + 1 ≤ (BitCodec.encode (hdr, m, (body, tag), salt)).length
  have hbv : (BitCodec.encode body).length = 9 * body.length + 1 :=
    encode_listBitVec8_length body
  have hprod : (BitCodec.encode (hdr, m, (body, tag), salt)).length =
      (BitCodec.encode hdr).length + (BitCodec.encode m).length +
        (BitCodec.encode body).length + (BitCodec.encode tag).length +
        (BitCodec.encode salt).length := by
    simp only [BitCodec.encode, List.length_append]
    omega
  omega

/-- `LctEqOK` discharge against `sessDynKit … (fig8QC …)` at `smBlct ℓ w` (`0 * n` slope!). -/
private theorem lctEqOK_fig8 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      A)
    (c₁ c₂ : Fig8C Pt)
    (hc₁ : (BitCodec.encode c₁).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hc₂ : (BitCodec.encode c₂).length ≤ sessQueryMaxF8 ℓ n) :
    LctEqOK (by omega)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W
      (toDenSM ℓ Pt .ct c₁) (toDenSM ℓ Pt .ct c₂) (smBlct ℓ w) := by
  have hb1 : 9 * (toDenSM ℓ Pt .ct c₁).2.2.1.1.length + 1 ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 :=
    (fig8Ct_bytes_len_le_encode (ℓ := ℓ) c₁).trans hc₁
  have hb2 : 9 * (toDenSM ℓ Pt .ct c₂).2.2.1.1.length + 1 ≤ sessQueryMaxF8 ℓ n :=
    (fig8Ct_bytes_len_le_encode (ℓ := ℓ) c₂).trans hc₂
  have hb1Len : (toDenSM ℓ Pt .ct c₁).2.2.1.1.length ≤ (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 := by omega
  have hb2Len : (toDenSM ℓ Pt .ct c₂).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 := by omega
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hTerm : 2048 * (w + 1) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have h2 : 2048 * (w + 1) ≤ 2048 * (w + 1) * (q + 3) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right (n + 1) h2
  have hwn : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + sessQueryMaxF8 ℓ n / 9 / 32 + 10) < 2 ^ w := by
    dsimp only [sessQueryMaxF8]
    have hconst : 16 * 192 * ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 / 32 +
        (36 * 10 ^ 6 + 2 ^ 22) / 9 / 32 + 12) < 2 ^ 50 := by decide
    have hq0 : 2 ^ 50 ≤ 2 ^ 50 * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hlin : 16 * w * (2 * n / 9 / 32 + 2) ≤ 2048 * (w + 1) * (n + 1) := by
      have : 2 * n / 9 / 32 ≤ n := by omega
      nlinarith
    have hc1 : (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10 ≤
        (48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * 10 ^ 6 + 2 ^ 22) / 9 / 32 + 12 := by omega
    have hmul : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) ≤
        16 * 192 * ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * 10 ^ 6 + 2 ^ 22) / 9 / 32 + 12) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hc1
    have hdiv : (2 * n + 36 * ℓ + 2 ^ 22) / 9 / 32 ≤ 2 * n / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 2 := by
      omega
    have hpart1 : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) <
        2 ^ 50 * (q + 2) := lt_of_le_of_lt hmul (lt_of_lt_of_le hconst hq0)
    have hsplit : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (2 * n + 36 * ℓ + 2 ^ 22) / 9 / 32 + 10) ≤
        16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) +
          16 * w * (2 * n / 9 / 32 + 2) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hsum : 2 ^ 50 * (q + 2) + 2048 * (w + 1) * (q + 3) * (n + 1) ≤
        2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) :=
      Nat.add_le_add_right (Nat.le_add_right _ _) _
    exact lt_of_le_of_lt hsplit (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hpart1 (hlin.trans hTerm))
      (hsum.trans (le_of_lt hHead)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change opFitsK * w *
      ((1 + ((toDenSM ℓ Pt .ct c₁).2.2.1.1.length + 31) / 32 + 1 +
        ((toDenSM ℓ Pt .ct c₂).2.2.1.1.length + 31) / 32 + 1 + 1) + 1) < 2 ^ w
    change 16 * w * _ < 2 ^ w
    have hlo1 : ((toDenSM ℓ Pt .ct c₁).2.2.1.1.length + 31) / 32 ≤
        (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + 1 := by omega
    have hlo2 : ((toDenSM ℓ Pt .ct c₂).2.2.1.1.length + 31) / 32 ≤
        sessQueryMaxF8 ℓ n / 9 / 32 + 1 := by omega
    have hm := Nat.mul_le_mul_left (16 * w) (show
        (1 + ((toDenSM ℓ Pt .ct c₁).2.2.1.1.length + 31) / 32 + 1 +
          ((toDenSM ℓ Pt .ct c₂).2.2.1.1.length + 31) / 32 + 1 + 1) + 1 ≤
          (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + sessQueryMaxF8 ℓ n / 9 / 32 + 10 by omega)
    exact lt_of_le_of_lt hm hwn
  · change 16 * w * ((1 + 1 + 1 + 1) + 1) < 2 ^ w
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192))
      (lt_of_lt_of_le (by decide : 16 * 192 * 5 < 2 ^ 64) hpow)
  · change 16 * w * ((1 + 1 + 1 + 1) + 1) < 2 ^ w
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192))
      (lt_of_lt_of_le (by decide : 16 * 192 * 5 < 2 ^ 64) hpow)
  · have hmin : min (toDenSM ℓ Pt .ct c₁).2.2.1.1.length (toDenSM ℓ Pt .ct c₂).2.2.1.1.length ≤
        (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 :=
      (Nat.min_le_left _ _).trans hb1Len
    have hdiv : min (toDenSM ℓ Pt .ct c₁).2.2.1.1.length (toDenSM ℓ Pt .ct c₂).2.2.1.1.length / w ≤
        (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / w :=
      Nat.div_le_div_right hmin
    have hb : (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W.f
        (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))
        ((toDenSM ℓ Pt .ct c₁).2.2.1.1, (toDenSM ℓ Pt .ct c₂).2.2.1.1) ≤
        1377 * 64 + 1377 * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / w + 1) := by
      change 1377 * (32 + 32) +
        1377 * (min (toDenSM ℓ Pt .ct c₁).2.2.1.1.length (toDenSM ℓ Pt .ct c₂).2.2.1.1.length / w + 1) ≤ _
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.succ_le_succ hdiv)) _
    have hu : (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W.f
        (.inl (.inl (.inl (.inl .u64Eq)))) ((toDenSM ℓ Pt .ct c₁).2.2.1.2, (toDenSM ℓ Pt .ct c₂).2.2.1.2) ≤
        1377 * 6 := by
      change 1377 * 2 + 1377 * (1 + 1 + 1 + 1) ≤ 1377 * 6
      exact le_rfl
    have hv : (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W.f
        (.inl (.inl (.inl (.inl .bv256Eq)))) ((toDenSM ℓ Pt .ct c₁).2.2.2, (toDenSM ℓ Pt .ct c₂).2.2.2) ≤
        1377 * 6 := by
      change 1377 * 2 + 1377 * (1 + 1 + 1 + 1) ≤ 1377 * 6
      exact le_rfl
    have hsum : _ ≤ 1377 * 64 + 1377 * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / w + 1) + 1377 * 6 + 1377 * 6 :=
      Nat.add_le_add (Nat.add_le_add hb hu) hv
    exact hsum.trans (by dsimp only [smBlct]; ring_nf; exact le_rfl)

/-- Dynamic pure-op cost of `AtomicPureOp.plainDefault` under `sessDynKit`. -/
private theorem plainDefault_work_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))
      A) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W.f
      (.inl (.inl (.inl (.inl ReductionDsl.AtomicPureOp.plainDefault)))) () ≤ smBblank ℓ := by
  change 1377 * (ℓ / 32 + 2) + 1377 * (1 + (ℓ / 32 + 1)) ≤ 2754 * (ℓ / 32) + 8262
  omega

/-- Extract `SmQOk` from the incoming bridge query predicate `fig8QinOf`. -/
private theorem smQOk_of_fig8QinOf {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) ∧
      SmQOk (smQTrOk (ℓ := ℓ) (Pt := Pt) w) (smQChOk (ℓ := ℓ) (Pt := Pt) w)
        (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (smQIjOk (ℓ := ℓ) (Pt := Pt) n) (fun _ => True)
        ((smCodec Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) := by
  have hQ := fig8QinOf_hQin t ht
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hFitLen : Fits w (BitCodec.encode t).length := by
    have hl : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := hQ.2
    dsimp only [sessQueryMaxF8] at hl
    have h2 : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have : 1 ≤ (w + 1) * (q + 3) := by nlinarith
      nlinarith
    have h3 : 36 * ℓ + 2 ^ 22 ≤ 36 * 10 ^ 6 + 2 ^ 22 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 36 (le_of_lt hℓ)) _
    have h3' : 36 * 10 ^ 6 + 2 ^ 22 < 2 ^ 50 := by decide
    have h4 : 2 ^ 50 ≤ 2 ^ 50 * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hsum : 2 * n + 36 * ℓ + 2 ^ 22 <
        2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
      linarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2)]
    exact lt_of_le_of_lt hl (lt_trans hsum hHead)
  have hVal : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) :=
    fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 hFitLen
  refine ⟨hVal, ?_⟩
  rcases ht with ⟨_, hfit⟩
  rcases t with (((⟨p, m, r⟩ | ⟨p, m₀, m₁, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · have hm : (BitCodec.encode m).length ≤ sessSendMaxF8 ℓ := by
      have hl : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inl (.inl (p, m, r)))))).length ≤ sessSendMaxF8 ℓ := hfit
      have henc : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inl (.inl (p, m, r)))))).length =
          4 + (BitCodec.encode p).length + (BitCodec.encode m).length +
            (BitCodec.encode r).length := by
        change (false :: false :: false :: false ::
          (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length = _
        simp only [List.length_cons, List.length_append]
        omega
      omega
    exact ⟨hVal.2.1, hm⟩
  · have hm : (BitCodec.encode m₀).length + (BitCodec.encode m₁).length ≤ sessSendMaxF8 ℓ := by
      have hl : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))).length ≤ sessSendMaxF8 ℓ := hfit
      have henc : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))).length =
          4 + (BitCodec.encode p).length + (BitCodec.encode m₀).length +
            (BitCodec.encode m₁).length + (BitCodec.encode r).length := by
        change (false :: false :: false :: true ::
          (BitCodec.encode p ++ (BitCodec.encode m₀ ++
            (BitCodec.encode m₁ ++ BitCodec.encode r)))).length = _
        simp only [List.length_cons, List.length_append]
        omega
      omega
    exact ⟨hVal.2.1, hVal.2.2.1, (Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
  · have hc : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hl : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inr (p, c))))).length ≤ sessQueryMaxF8 ℓ n := hfit
      have henc : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inl (.inr (p, c))))).length =
          3 + (BitCodec.encode p).length + (BitCodec.encode c).length := by
        change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
        simp only [List.length_cons, List.length_append]
        omega
      omega
    exact hc
  · have hc : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hl : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inr (p, c)))).length ≤ sessQueryMaxF8 ℓ n := hfit
      have henc : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain)
          (.inl (.inr (p, c)))).length =
          2 + (BitCodec.encode p).length + (BitCodec.encode c).length := by
        change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length = _
        simp only [List.length_cons, List.length_append]
        omega
      omega
    exact hc
  · trivial

/-! ## §4. Real `SmHandlerCerts` instantiation on `fig8CertAns` & `fig8QC` -/

/-- Canonical `GsuppFiniteAll` certificate for `fig8CertAns` on the resampled Figure-8 interface. -/
theorem fig8Hfin {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hLawfulPt : LawfulBitCodec Pt) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q) :=
  f8_gsuppFiniteAll_opCap (ℓ := ℓ) (w := w) (capNat := fig8CapNat) (capMax := fig8PrimCap ℓ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hLawfulPt (sessOpAnsCap_le_primCap ℓ) (fig8AnsCap ℓ q n)
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)

/-- Genuine, non-degenerate **`SmHandlerCerts`** instance on the REAL **`fig8CertAns`**
(`fig8ChalAnsA_at`) and REAL **`sessDynKit … (fig8QC …)`**, with non-empty **`smCtOK`**,
parametric only in the `.cr` query-weight bound `Bcr` (so both current `39000 * 2^28 * (q+2)` and
AR's upcoming `bPost = 35` tightened `≤ 2^42 * (q+2)` plug in immediately). -/
theorem smRealCerts_of_cr {ℓ w n qep q Bcr : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey)
    (hCr : ∀ p : Bool,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr) :
    SmHandlerCerts (ℓ := ℓ) (w := w) (n := n) (q := q) (qep := min qep (q + 4) + 1)
      (B₀ := fig8CapNat) (pos_of_ramWordWindow hWin)
      (fig8CertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fig8Hfin (ℓ := ℓ) (n := n) (q := q) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hLawfulPt)
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      idOf
      (smMsgOK (ℓ := ℓ) (Pt := Pt) w) (smCtOK (ℓ := ℓ) (Pt := Pt) w)
      (smQTrOk (ℓ := ℓ) (Pt := Pt) w) (smQChOk (ℓ := ℓ) (Pt := Pt) w)
      (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (smQIjOk (ℓ := ℓ) (Pt := Pt) n) (fun _ => True)
      (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q) Bcr
      (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) 6 := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q) :=
    fig8Hfin (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt
  refine
    { hw64 := hw64
      hw192 := hw192
      hℓ := hℓ
      reg := SmMirrorRegime.of_hW hw64 hW (Nat.succ_le_succ (min_le_right qep (q + 4)))
        (by decide : fig8CapNat ≤ 2 ^ 60)
      hBit := le_rfl
      hBlankW := plainDefault_work_le hw64 hw192 hfin
      hPtEq := fun ⟨p₁, p₂⟩ => tightW_q_ptEq_f8_le hw64 hw192 hw0 hfin hPt p₁ p₂
      hMsgTr := fun _ _ _ h => h.1
      hMsgCh := fun _ _ _ _ h => ⟨h.1, h.2.1⟩
      hBlankTr := fun _ _ _ _ b h => by
        cases b
        · exact ⟨⟨h.1, h.2.2.1⟩, ⟨smMsgOK_lBlank h.1, by rw [encode_lBlank_length]; exact h.2.2.1⟩⟩
        · exact ⟨⟨h.2.1, h.2.2.2⟩,
            ⟨smMsgOK_lBlank h.2.1, by rw [encode_lBlank_length]; exact h.2.2.2⟩⟩
      hBlankCh := fun _ _ _ _ b h => by
        cases b
        · exact ⟨smMsgOK_lBlank h.1, h.1, by rw [encode_lBlank_length]; exact h.2.2.1, h.2.2.1⟩
        · exact ⟨smMsgOK_lBlank h.2.1, h.2.1,
            by rw [encode_lBlank_length]; exact h.2.2.2, h.2.2.2⟩
      hTrQ := fun p m r h =>
        tightW_q_chal hw64 hw192 hw0 hfin .tr _
          ((encode_toQ_tr_le p m r).trans (Nat.add_le_add_right h.2 270))
      hTrA := fun _ _ _ y _ hy => by
        refine ⟨hy.2.1, ?_, fig8ROutBound_of_ans_tr (capPrim := 0) hy⟩
        rintro c rfl
        refine ⟨hy.2.1, ?_⟩
        have hlen : (BitCodec.encode (some (fig8CtOfV (fig8CtV c)))).length ≤
            fig8AnsCap ℓ q n .tr := hy.1
        rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hlen
        have hopt : (BitCodec.encode c).length ≤ (BitCodec.encode (some c)).length := by
          change (BitCodec.encode c).length ≤ (true :: BitCodec.encode c).length
          simp
        exact hopt.trans hlen
      hChQ := fun p m₀ m₁ r h =>
        tightW_q_chal hw64 hw192 hw0 hfin .ch _
          ((encode_toQ_ch_le p m₀ m₁ r).trans (by
            have hm0 : (BitCodec.encode m₀).length ≤ sessSendMaxF8 ℓ := h.2.2.1
            have hm1 : (BitCodec.encode m₁).length ≤ sessSendMaxF8 ℓ := h.2.2.2
            exact Nat.add_le_add_right (by omega) 270))
      hChA := fun _ _ _ _ y _ hy => by
        refine ⟨hy.2.1, ?_, fig8ROutBound_of_ans_ch (capPrim := 0) hy⟩
        rintro c rfl
        refine ⟨hy.2.1, ?_⟩
        have hlen : (BitCodec.encode (some (fig8CtOfV (fig8CtV c)))).length ≤
            fig8AnsCap ℓ q n .ch := hy.1
        rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hlen
        have hopt : (BitCodec.encode c).length ≤ (BitCodec.encode (some c)).length := by
          change (BitCodec.encode c).length ≤ (true :: BitCodec.encode c).length
          simp
        exact hopt.trans hlen
      hDlQ := fun p c h =>
        tightW_q_chal hw64 hw192 hw0 hfin .dl _
          ((encode_toQ_dl_le p c).trans (Nat.add_le_add_right h 16))
      hDlA := fun _ _ y _ hy => ⟨hy.2.1, fig8ROutBound_of_ans_dl (capPrim := 0) hy⟩
      hLctEq := fun c₁ c₂ hc₁ ⟨_, hc₂⟩ =>
        lctEqOK_fig8 hw64 hw192 hℓ hW hfin c₁ c₂ hc₁.2 hc₂
      hIjQ := fun p c h =>
        tightW_q_chal hw64 hw192 hw0 hfin .ij _
          ((encode_toQ_ij_le p c).trans (Nat.add_le_add_right h 16))
      hIjA := fun _ _ y _ hy => by
        refine ⟨hy.2.1, fig8ROutBound_of_ans_ij (capPrim := 0) hy, ?_⟩
        rintro t' i' m rfl
        have hnat := hy.2.2
        exact ⟨Nat.lt_succ_iff.mp hnat.1, Nat.lt_succ_iff.mp hnat.2.1⟩
      hCrQ := fun p _ => hCr p
      hCrA := fun _ y _ hy =>
        ⟨hy.2.1, (fig8ROutBound_and_tail_of_ans_cr (capPrim := 0) hy).1,
          (fig8ROutBound_and_tail_of_ans_cr (capPrim := 0) hy).2⟩ }

/-- Unconditional `SmHandlerCerts` instance on `fig8CertAns` and `fig8QC` using SC3's
`tightW_q_chal` for `.cr` (`smBcrTight`). -/
theorem smRealCerts {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) :
    SmHandlerCerts (ℓ := ℓ) (w := w) (n := n) (q := q) (qep := min qep (q + 4) + 1)
      (B₀ := fig8CapNat) (pos_of_ramWordWindow hWin)
      (fig8CertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fig8Hfin (ℓ := ℓ) (n := n) (q := q) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hLawfulPt)
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      idOf
      (smMsgOK (ℓ := ℓ) (Pt := Pt) w) (smCtOK (ℓ := ℓ) (Pt := Pt) w)
      (smQTrOk (ℓ := ℓ) (Pt := Pt) w) (smQChOk (ℓ := ℓ) (Pt := Pt) w)
      (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (smQIjOk (ℓ := ℓ) (Pt := Pt) n) (fun _ => True)
      (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q) (smBcrTight ℓ w n q)
      (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) 6 :=
  smRealCerts_of_cr hWin hℓ hW hLawfulPt hPt idOf fun p => by
    have hqlen : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .cr p) :
        (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by
      cases p <;> rfl
    exact tightW_q_chal hWin.1 hWin.2 (pos_of_ramWordWindow hWin)
      (fig8Hfin (ℓ := ℓ) (n := n) (q := q) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hLawfulPt)
      .cr p (le_of_eq hqlen)

/-! ## §5. Arithmetic budget lemmas (`init`, non-`.cr`, ruled, concrete) -/

theorem smInitBudget_le_fig8XI (ℓ q : ℕ) :
    2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + 6 ≤ fig8XI ℓ q := by
  dsimp only [fig8XI]
  have hc : 2 * (1377 * 64 + 1377 * 32 + 1377 * 33 + 1377 * 32) + 6 ≤ 2 ^ 32 * 2 := by decide
  have hq : 2 ^ 32 * 2 ≤ 2 ^ 32 * (q + 2) := Nat.mul_le_mul_left _ (by omega)
  exact (hc.trans hq).trans (Nat.le_add_left _ _)

theorem smNonCr_le_bound {ℓ w n q : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (realEpoch : Option ℕ) :
    max (max (max (smBtr ℓ w n q)
      (smSendBudget (smBtr ℓ w n q) (smBch ℓ w n q) (smBblank ℓ) realEpoch))
      (smBdl ℓ w n q + q * (smBptEq ℓ w + smBlct ℓ w))) (smBij ℓ w n q) ≤
      smNonCrBound ℓ n q := by
  have hBtr : smBtr ℓ w n q ≤ smNonCrBound ℓ n q := by
    dsimp only [smBtr, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]
    have h1 : 97 * (36 * ℓ + 2 ^ 20 + 270) + (68 * (48 * ℓ + 2 ^ 25 + 2 ^ 16) + w + 6000) =
        6756 * ℓ + w + (97 * (2 ^ 20 + 270) + 68 * (2 ^ 25 + 2 ^ 16) + 6000) := by ring
    rw [h1]
    have hℓ' : 6756 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by decide)
    have hc : w + (97 * (2 ^ 20 + 270) + 68 * (2 ^ 25 + 2 ^ 16) + 6000) ≤ 2 ^ 34 * 2 := by
      have : 192 + (97 * (2 ^ 20 + 270) + 68 * (2 ^ 25 + 2 ^ 16) + 6000) ≤ 2 ^ 34 * 2 := by decide
      linarith
    have hq2 : 2 ^ 34 * 2 ≤ 2 ^ 34 * (q + 2) := Nat.mul_le_mul_left _ (by omega)
    linarith [Nat.zero_le (330 * n)]
  have hBch : smBch ℓ w n q + smBblank ℓ ≤ smNonCrBound ℓ n q := by
    dsimp only [smBch, smBblank, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]
    have hdiv : ℓ / 32 ≤ ℓ := Nat.div_le_self _ _
    have hℓ' : 97 * (2 * 36 * ℓ) + 68 * (48 * ℓ) + 2754 * (ℓ / 32) ≤ 2 ^ 20 * ℓ := by
      have : 97 * (2 * 36) + 68 * 48 + 2754 ≤ 2 ^ 20 := by decide
      nlinarith
    have hc : 97 * (2 * 2 ^ 20 + 270) + 68 * (2 ^ 25 + 2 ^ 16) + w + 6000 + 8262 ≤ 2 ^ 34 * 2 := by
      have : 97 * (2 * 2 ^ 20 + 270) + 68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000 + 8262 ≤ 2 ^ 34 * 2 := by
        decide
      linarith
    have hq2 : 2 ^ 34 * 2 ≤ 2 ^ 34 * (q + 2) := Nat.mul_le_mul_left _ (by omega)
    linarith [Nat.zero_le (330 * n)]
  have hle : smBtr ℓ w n q ≤ smBch ℓ w n q := by
    dsimp only [smBtr, smBch, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]
    have : 97 * (36 * ℓ + 2 ^ 20 + 270) ≤ 97 * (2 * (36 * ℓ + 2 ^ 20) + 270) :=
      Nat.mul_le_mul_left 97 (by omega)
    linarith
  have hSend : smSendBudget (smBtr ℓ w n q) (smBch ℓ w n q) (smBblank ℓ) realEpoch ≤
      smNonCrBound ℓ n q := by
    cases realEpoch with
    | none =>
        dsimp only [smSendBudget]
        exact hBtr
    | some _ =>
        dsimp only [smSendBudget]
        have hmax : max (smBch ℓ w n q) (smBtr ℓ w n q) ≤ smBch ℓ w n q := max_le le_rfl hle
        exact (Nat.add_le_add_left hmax _).trans (by rw [Nat.add_comm]; exact hBch)
  have hBlct : smBlct ℓ w ≤ smBlct ℓ 64 := by
    dsimp only [smBlct]
    have hd : ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / w ≤
        ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / 64 :=
      Nat.div_le_div_left hw64 (by decide)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 1377 (Nat.succ_le_succ hd)) _
  have hIter : smBptEq ℓ w + smBlct ℓ w ≤ 2 ^ 30 := by
    have h64 : smBlct ℓ 64 ≤ 200000000 := by
      dsimp only [smBlct]
      have hdiv : ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / 64 ≤
          ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9) / 64 :=
        Nat.div_le_div_right (Nat.div_le_div_right
          (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul_left 48 (le_of_lt hℓ)) _) _))
      have hnum : 1377 * (((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9) / 64 + 1) + 1377 * 76 ≤
          200000000 := by decide
      linarith
    have hpt : smBptEq ℓ w ≤ 720000000 := by
      dsimp only [smBptEq]
      have hnum : 194 * 512 + 27 * 1024 + 192 + 3273 ≤ 720000000 := by decide
      linarith
    have : 720000000 + 200000000 ≤ 2 ^ 30 := by decide
    linarith
  have hBdl : smBdl ℓ w n q ≤ 330 * n + 6756 * ℓ + 2 ^ 32 := by
    dsimp only [smBdl, f8TightChalWeight, fig8AnsCap, sessQueryMaxF8]
    have hnum : 97 * (2 ^ 22 + 16) + 68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000 ≤ 2 ^ 32 := by decide
    linarith
  have hDl : smBdl ℓ w n q + q * (smBptEq ℓ w + smBlct ℓ w) ≤ smNonCrBound ℓ n q := by
    have hqIter : q * (smBptEq ℓ w + smBlct ℓ w) ≤ q * 2 ^ 30 := Nat.mul_le_mul_left q hIter
    dsimp only [smNonCrBound]
    have hℓ' : 6756 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by decide)
    have hmul : 2 ^ 32 + q * 2 ^ 30 ≤ 2 ^ 34 * (q + 2) := by
      have : 2 ^ 34 * (q + 2) = 16 * 2 ^ 30 * q + 8 * 2 ^ 32 := by ring
      linarith
    linarith
  have hBij : smBij ℓ w n q ≤ smNonCrBound ℓ n q := by
    dsimp only [smBij, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessQueryMaxF8]
    have hℓ' : 6756 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by decide)
    have hnum : 97 * (2 ^ 22 + 16) + 68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000 ≤ 2 ^ 34 * 2 := by decide
    have hq2 : 2 ^ 34 * 2 ≤ 2 ^ 34 * (q + 2) := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact max_le (max_le (max_le hBtr hSend) hDl) hBij

/-- Tight `.cr` dynamic query-weight ceiling (`≤ 2 ^ 42 * (q + 2)` across ALL `w ≤ 192` via
`bPost w = 35` in `f8ChalQC_tight35`). -/
theorem smBcrTight_le_pow42 {ℓ w n q : ℕ} (hw192 : w ≤ 192) :
    smBcrTight ℓ w n q ≤ 2 ^ 42 * (q + 2) := by
  dsimp only [smBcrTight, f8TightChalWeight, fig8AnsCap]
  have h1 : 8700 * (2 ^ 28 * (q + 2)) = (8700 * 2 ^ 28) * (q + 2) := by ring
  have h2 : 2 ^ 42 * (q + 2) = (16384 * 2 ^ 28) * (q + 2) := by ring
  have h3 : 97 * 3 + w + 60000 ≤ (7684 * 2 ^ 28) * (q + 2) := by
    have : 7684 * 2 ^ 28 ≤ (7684 * 2 ^ 28) * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hsmall : 97 * 3 + w + 60000 ≤ 7684 * 2 ^ 28 :=
      (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) _).trans (by decide)
    exact hsmall.trans this
  rw [h2]
  have h4 : 8700 * (2 ^ 28 * (q + 2)) + (7684 * 2 ^ 28) * (q + 2) =
      (16384 * 2 ^ 28) * (q + 2) := by ring
  linarith

/-- **Closed `.cr` query-weight theorem (`hCr` discharged unconditionally for ALL `w` in
`RAMWordWindow`, including `w = 192`!)**: `(fig8QC …).XQ (.inr (.inr .cr)) p + 6 ≤ 2 ^ 42 * (q + 2)`. -/
theorem fig8QC_cr_XQ_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (p : Bool) :
    (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ 2 ^ 42 * (q + 2) := by
  have hqlen : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .cr p) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by
    cases p <;> rfl
  have h1 := f8SessQueryCode_opCap_chal_XQ_le (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capNat := fig8CapNat)
    (pos_of_ramWordWindow hWin) hWin.2 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) .cr p
  rw [hqlen] at h1
  exact h1.trans (smBcrTight_le_pow42 (ℓ := ℓ) (n := n) hWin.2)

theorem smHandleBudget_of_cr_le {ℓ w n q Bcr : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (realEpoch : Option ℕ) :
    smHandleBudget q (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q) Bcr
      (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) realEpoch ≤
      max (smNonCrBound ℓ n q) Bcr := by
  have h1 := smNonCr_le_bound (n := n) (q := q) hw64 hw192 hℓ realEpoch
  dsimp only [smHandleBudget]
  exact max_le
    (le_trans (max_le (max_le (le_max_left _ _ |>.trans (le_max_left _ _))
      (le_max_right _ _ |>.trans (le_max_left _ _)))
      (le_max_right _ _)) (le_trans (le_max_left _ _) (h1.trans (le_max_left _ _))))
    (max_le (le_trans (le_max_right _ _) (h1.trans (le_max_left _ _))) (le_max_right _ _))

theorem smHandleBudget_le_fig8XS {ℓ w n q : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (realEpoch : Option ℕ) :
    smHandleBudget q (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q)
      (smBcrTight ℓ w n q) (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) realEpoch ≤
      fig8XS ℓ n q := by
  refine (smHandleBudget_of_cr_le hw64 hw192 hℓ realEpoch).trans (max_le ?_ ?_)
  · dsimp only [smNonCrBound, fig8XS]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _)
      (Nat.mul_le_mul_right (q + 2) (by decide))
  · exact (smBcrTight_le_pow42 hw192).trans (Nat.le_add_left _ _)

/-! ## §6. Zero-residual `#40` (`challSim`) and `#41` (`privRedB i`) `Fig8SimPkg` + `SessAdvUnliftSimHoles` -/

/-- **`#40` (`challSim`) `Fig8SimPkg`** at `xI := fig8XI ℓ q`, `xS := max (smNonCrBound ℓ n q) Bcr`,
`xF := fig8XF`, for any `.cr` bound `hCr` (on the REAL `fig8CertAns`, REAL `fig8QC`, REAL `fig8QinOf`). -/
noncomputable def challSim_fig8SimPkg_of_cr {ℓ w n qep q Bcr : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hCr : ∀ p : Bool,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (max (smNonCrBound ℓ n q) Bcr) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim :=
  clamped_challSim_fig8SimPkg hWin.1 hWin.2 idA idB
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts_of_cr hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB) hCr)
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (smInitBudget_le_fig8XI ℓ q)
    (smHandleBudget_of_cr_le hWin.1 hWin.2 hℓ none)

/-- **`#40` (`challSim`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `Fig8RedParamsInst.fig8XS`
(`600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`), valid for ALL `w` in `RAMWordWindow` (including
`w = 192`) with **ZERO `hCr` hypothesis**! Slots verbatim into `Fig8SimPkgs.challSim`. -/
noncomputable def challSim_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim :=
  clamped_challSim_fig8SimPkg hWin.1 hWin.2 idA idB
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB))
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (smInitBudget_le_fig8XI ℓ q)
    (smHandleBudget_le_fig8XS hWin.1 hWin.2 hℓ none)

private theorem fits_epoch_of_hW {ℓ w n qep q i : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hi : i < min qep (q + 4) + 2) : Fits w i := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hmin : min qep (q + 4) ≤ q + 4 := min_le_right _ _
  have hlt : min qep (q + 4) + 2 ≤ 2 ^ 50 * (q + 2) := by
    have h3 : q + 6 ≤ 3 * (q + 2) := by omega
    have h50 : 3 ≤ 2 ^ 50 := by decide
    exact (Nat.add_le_add_right hmin 2).trans (h3.trans (Nat.mul_le_mul_right (q + 2) h50))
  exact lt_of_lt_of_le hi
    (hlt.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (le_of_lt hHead))))

/-- **`#41` (`privRedB i`) `Fig8SimPkg`** at `xI := fig8XI ℓ q`, `xS := max (smNonCrBound ℓ n q) Bcr`,
`xF := fig8XF`, for every `i < qep + 1 + 1`. -/
noncomputable def privRedB_fig8SimPkg_of_cr {ℓ w n qep q Bcr : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hCr : ∀ p : Bool,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (max (smNonCrBound ℓ n q) Bcr) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) :=
  clamped_privRedB_fig8SimPkg hWin.1 hWin.2 idA idB i
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts_of_cr hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB) hCr)
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (fun hlt => fits_epoch_of_hW hWin.1 hW hlt)
    (smInitBudget_le_fig8XI ℓ q)
    (smHandleBudget_of_cr_le hWin.1 hWin.2 hℓ (some i))
    (fun _ => hi)

/-- **`#41` (`privRedB i`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `Fig8RedParamsInst.fig8XS`
(`600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`), valid for ALL `w` in `RAMWordWindow` (including
`w = 192`) with **ZERO `hCr` hypothesis**! Slots verbatim into `Fig8SimPkgs.privRedB`. -/
noncomputable def privRedB_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) :=
  clamped_privRedB_fig8SimPkg hWin.1 hWin.2 idA idB i
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB))
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (fun hlt => fits_epoch_of_hW hWin.1 hW hlt)
    (smInitBudget_le_fig8XI ℓ q)
    (smHandleBudget_le_fig8XS hWin.1 hWin.2 hℓ (some i))
    (fun _ => hi)

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- Machine-checked `RAMWidthOK` witness for **Regime A** (`w = 64, ℓ = 64, n = 2 ^ 20, q = 100, qep = 105`). -/
theorem regimeA_hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) :=
  ramWidthOK_of_mul_lt_pow (by decide)

/-- Machine-checked `RAMWidthOK` witness for **Regime B** (`w = 192, ℓ = 64, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`). -/
theorem regimeB_hW :
    RAMWidthOK 192 (2 * sessionRAMTimeMax 64 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) :=
  ramWidthOK_of_mul_lt_pow (by decide)

end Computational.Proofs.WordRAM.Session.ChallSimPkgInst
