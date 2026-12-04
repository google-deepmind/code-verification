/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8RedParamsInst and concrete QC parameters appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessionClassesAbs, sharedWF_f8, and sharedWF_fs appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsSimCertOfPkg and fsCertAns appear in exposed bodies and signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import ckaCertAns, prngCertAns, ckaSimCertOfPkg, prngSimCertOfPkg appear in signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and Fig8UnliftSimHoles appear in signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap and sessOpAnsCap appear in the signature of fig8CertAns
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmWireBij and friends appear in signatures
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodesSim
import Computational.Proofs.WordRAM.Session.Fig8RedNodesCka
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.LibsignalCli.HeadlineSession

/-!
# `Fig8SimResidual` assembly: every field reduced to `{pkg, hCost}` (`Session/Fig8SimResidualInst`, C7B)

**Not trusted.** Reduces `Fig8SliceInst.Fig8SimResidual` (FIG8 #40–#49) to exactly two
per-reduction inputs per `Fig8UnliftSimHoles` field:

* `pkg` — a `Fig8SimBridge.Fig8SimPkg` at the field's concrete answer predicate / query code
  (`fig8CertAns`/`fig8QC`, `ckaCertAns`/`ckaQC`, `prngCertAns`/`prngQC`, `fsCertAns`/`fsQC`);
* `hCost` — the per-phase static cost bound `≤ fig8PhaseCostCap q` of the re-sampled lifted
  reduction (`Fig8HCost`, supplied by C7C's `Fig8SimHCost`).

Everything else is discharged here:

* `Ans`, `qc`, `hGen`, `hPrimA`, `hChDflt`, `hChWFit` via the per-interface certificate wrappers
  (`fig8SimCertOfPkg` (§1, new: `fig8SmIface`), `fsSimCertOfPkg`, `ckaSimCertOfPkg`,
  `prngSimCertOfPkg`);
* `hOps` (`RedOps fig8UnliftedOpB`) via `Fig8AstOps.clamped_fig8_<field>_redOps`;
* `hLay3` via the structural source-node bound `compNodes ≤ fig8SrcNodes` of every phase, from
  `fig8CostedBounds q (qep + 1)` of the clamped bundle (`v1SessionRedsHaltedClamped_bounded`) and
  the slice width hypothesis at `qep` (`Fig8RedNodes.compNodes_phases_le_fig8SrcNodes_of_le`; the
  bundle is bounded at `qep + 1`, one above the width hypothesis, so the `_of_bounds` lemmas with
  a shared `qep` do not apply directly) (§2).

§3 gives one theorem per field (`fig8SimInst_<field>`); §4 packages the per-field inputs as
`Fig8SimPkgs` (data) and `Fig8SimHCosts` (Prop) keyed to the `Fig8UnliftSimHoles` guards at
`qep + 1`, and proves `Fig8SimResidual` from them (`fig8SimResidual_of_pkgs`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSession (fig8CostedBounds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Iface atomicFig8Ops atomicSig ckaTargetIface fig8SmCodec
  fig8SmIface fsaeadHeaderIface prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimResidualInst

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles
  Fig8UnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8QC fig8RedParamsInst fig8TD fig8TS fig8XF fig8XI fig8XS fsQC
  mkFig8SimRedParams prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8Sim_of_cert
  fig8Sim_of_simCert)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fits_fig8PrimCap fsCertAns
  fsSimCertOfPkg sessAnsPred_opCap_hPrimA)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns ckaSimCertOfPkg
  prngCertAns prngSimCertOfPkg)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap fig8RedGenOK1_f8_opCap
  fits_sessOpAnsCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fsHLay3_of_srcNodes
  compNodes_phases_le_fig8SrcNodes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8RedNodesSim (fig8HLay3_of_srcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedNodesCka (ckaHLay3_of_srcNodes
  prngHLay3_of_srcNodes)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_challSim_redOps
  clamped_fig8_privRedB_redOps clamped_fig8_redCKAAuth_redOps clamped_fig8_redPRNGAuth_redOps
  clamped_fig8_redFSAuth_redOps clamped_fig8_redCKAPriv_redOps clamped_fig8_redCKAPrivU_redOps
  clamped_fig8_redPRNGPriv_redOps clamped_fig8_redFSPriv_redOps
  clamped_fig8_redFSPrivCoin_redOps)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessionClassesAbs sharedWF_f8
  sharedWF_f8_dflt sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat)

open Computational.Proofs.WordRAM.Session.MapsCongr (WFits)

/-! ## §1. `Fig8SimCert` for the `Fig8G` / `fig8SmIface` family (`challSim`, `privRedB`) -/

/-- `default` (`none`) on `Fig8G Pt ℓ` coincides with `OracleRangeCodec.dflt t` and satisfies
`sharedWF_f8`. -/
theorem sharedWF_f8_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    sharedWF_f8 Pt ℓ w n q t default := by
  have heq : (default : (Fig8G Pt ℓ).Range t) = OracleRangeCodec.dflt (G := Fig8G Pt ℓ) t := by
    rcases t with ((((_ | _) | _) | _) | _) <;> rfl
  rw [heq]
  exact sharedWF_f8_dflt ℓ w n q t

/-- The `Fig8G` answer predicate used by the `challSim` / `privRedB` certificates
(`fig8ChalAnsA_opCap` at `sessOpAnsCap ℓ`). -/
@[expose] def fig8CertAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w n q : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat

/-- **`Fig8SimPkg` → `SessAdvUnliftSimHoles` for a `Fig8G` (`fig8SmIface`) reduction** at
`fig8CertAns` (`fig8ChalAnsA_opCap` / `sessOpAnsCap ℓ`) and `fig8QC` (`f8SessQueryCode_opCap`). -/
theorem fig8Sim_of_pkg_opCap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {WFit : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_f8 Pt ℓ w n q t y)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀)
    (hLay3 :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0
        (fig8QC C K Dh encPt encT decT lam w hw0 n q))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R₀))
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish))
    (hCost :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R₀))
      R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
        R_re.finish.cost ≤ fig8PhaseCostCap q) :
    SessAdvUnliftSimHoles WFit (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      (mkFig8SimRedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)
        (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
        (fig8TD ℓ w n) (fig8TS ℓ w n q) (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (fig8XI ℓ q)
        (fig8XS ℓ n q) fig8XF R₀)
      (fig8ToSessOps K decT R₀) :=
  fig8Sim_of_cert hWin hℓ hW hLawfulPt hPtF (fig8SmWireBij ℓ Pt)
    (fig8CertAns C K Dh encPt encT decT lam w n q)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) R₀
    (fig8RedGenOK1_f8_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_fig8PrimCap hWin hℓ))
      (fits_fig8AnsCap hWin hℓ hq32 hW) (fits_fig8CapNat hWin) hLawfulPt
      (ptBitsOf_spec hPtF).2 R₀ hOps)
    (sessAnsPred_opCap_hPrimA (fig8SmWireBij ℓ Pt) _)
    (fun g₀ x' => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' default
      (sharedWF_f8_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y
      (hWF _ y hy))
    pkg hLay3 hCost

/-! ## §2. The `hCost` shape and clamped source-node bounds -/

/-- **Per-phase static cost bound** (the `hCost` argument of `fig8Sim_of_simCert`): each phase of
the re-sampled lifted reduction costs at most `fig8PhaseCostCap q`. -/
@[expose] def Fig8HCost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (q : ℕ) {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R₀))
  R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
    R_re.finish.cost ≤ fig8PhaseCostCap q

section Clamped

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ} (hWin : RAMWordWindow w)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (qep q : ℕ)

omit [BitCodec Pt] [Inhabited Pt] in
/-- The clamped Figure-8 bundle is `fig8CostedBounds` at `qep + 1`. -/
theorem clamped_fig8_bounds :
    fig8CostedBounds q (qep + 1)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 :=
  (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).2.1

end Clamped

/-! ## §3. Per-field `SessAdvUnliftSimHoles` from `{pkg, hCost}` -/

section Fields

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLawfulPt : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

include hℓ hW hLawfulPt hPtF

/-- **`challSim` (#40)** from `{pkg, hCost}`. -/
theorem fig8SimInst_challSim (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {WFit : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_f8 Pt ℓ w n q t y)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim)
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim) :
    SessAdvUnliftSimHoles WFit (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      (fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).challSim
      (fig8ToSessOps K decT
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim) :=
  fig8Sim_of_pkg_opCap hWin hℓ hq32 hW hLawfulPt hPtF hWF _
    (clamped_fig8_challSim_redOps ℓ C K idA idB Dh encPt encT decT lam qep q) pkg
    (fig8HLay3_of_srcNodes (n := n) (q := q) (K := K) (decT := decT) hWin _
      (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
        (clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).1))
    hCost

/-- **`privRedB i` (#41)** from `{pkg, hCost}`, for every `i < qep + 2`. -/
theorem fig8SimInst_privRedB (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {WFit : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_f8 Pt ℓ w n q t y) (i : ℕ) (hi : i < qep + 1 + 1)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i))
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i)) :
    SessAdvUnliftSimHoles WFit (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).privRedB i)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i)) :=
  fig8Sim_of_pkg_opCap hWin hℓ hq32 hW hLawfulPt hPtF hWF _
    (clamped_fig8_privRedB_redOps ℓ C K idA idB Dh encPt encT decT lam qep q i) pkg
    (fig8HLay3_of_srcNodes (n := n) (q := q) (K := K) (decT := decT) hWin _
      (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
        ((clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).2.1 i hi)))
    hCost


/-- **`redFSAuth stage la j tL t` (#47)** from `{pkg, hCost}`. -/
theorem fig8SimInst_redFSAuth
    {WFit : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_fs Pt ℓ w n q t y)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q + 1)
    (stage la : Bool)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t))
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t)) :
    SessAdvUnliftSimHoles WFit (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).redFSAuth stage la j tL t)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
          stage la j tL t)) :=
  fig8Sim_of_simCert hWin hℓ hW hLawfulPt hPtF (fsaeadHeaderWireBij ℓ Pt) _
    (fsSimCertOfPkg hWin hℓ hW hLawfulPt hPtF hWF _
      (clamped_fig8_redFSAuth_redOps ℓ C K idA idB Dh encPt encT decT lam qep q stage la j tL t)
      pkg
      (fsHLay3_of_srcNodes (n := n) (q := q) (K := K) (decT := decT) hWin _
        (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
          ((clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).2.2.2.2.1
            tL htL t ht j hj stage la))))
    hCost

/-- **`redCKAPriv tL i` (#44)** from `{pkg, hCost}`. -/
theorem fig8SimInst_redCKAPriv (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i))
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)) :
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).redCKAPriv tL i)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)) :=
  fig8Sim_of_simCert hWin hℓ hW hLawfulPt hPtF (ckaWireBij ℓ Pt) _
    (ckaSimCertOfPkg hWin hℓ hLawfulPt hPtF _ _
      (clamped_fig8_redCKAPriv_redOps ℓ C K idA idB Dh encPt encT decT lam qep q tL i) pkg
      (ckaHLay3_of_srcNodes (n := n) (K := K) (decT := decT) hWin _
        (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
          ((clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).2.2.2.2.2.1
            i hi tL htL))))
    hCost

/-- **`redCKAPrivU tL i` (#45)** from `{pkg, hCost}`. -/
theorem fig8SimInst_redCKAPrivU (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i))
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)) :
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).redCKAPrivU tL i)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)) :=
  fig8Sim_of_simCert hWin hℓ hW hLawfulPt hPtF (ckaWireBij ℓ Pt) _
    (ckaSimCertOfPkg hWin hℓ hLawfulPt hPtF _ _
      (clamped_fig8_redCKAPrivU_redOps ℓ C K idA idB Dh encPt encT decT lam qep q tL i) pkg
      (ckaHLay3_of_srcNodes (n := n) (K := K) (decT := decT) hWin _
        (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
          ((clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).2.2.2.2.2.2.1
            i hi tL htL))))
    hCost

/-- **`redPRNGPriv tL i` (#46)** from `{pkg, hCost}`. -/
theorem fig8SimInst_redPRNGPriv (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i))
    (hCost : Fig8HCost hWin q C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)) :
    SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).redPRNGPriv tL i)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)) :=
  fig8Sim_of_simCert hWin hℓ hW hLawfulPt hPtF (prngWireBij ℓ Pt) _
    (prngSimCertOfPkg hWin hℓ hLawfulPt hPtF _ _
      (clamped_fig8_redPRNGPriv_redOps ℓ C K idA idB Dh encPt encT decT lam qep q tL i) pkg
      (prngHLay3_of_srcNodes (n := n) (K := K) (decT := decT) hWin _
        (compNodes_phases_le_fig8SrcNodes_of_le (le_refl _) hWin hW
          ((clamped_fig8_bounds C K idA idB Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.1
            i hi tL htL))))
    hCost


end Fields

/-! ## §4. Per-field package records and the `Fig8SimResidual` assembly -/

section Assembly

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Type of the `Fig8SimPkgs.challSim` field (factored out so it elaborates separately). -/
abbrev fig8SimPkgsChallSimT (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
    (pos_of_ramWordWindow hWin) n q (fig8CertAns C K Dh encPt encT decT lam w n q)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim

/-- Type of the `Fig8SimPkgs.privRedB` field (factored out so it elaborates separately). -/
abbrev fig8SimPkgsPrivRedBT (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  ∀ i < qep + 1 + 1, Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
    (pos_of_ramWordWindow hWin) n q (fig8CertAns C K Dh encPt encT decT lam w n q)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i)

/-- Type of the `Fig8SimPkgs.redFSAuth` field (factored out so it elaborates separately). -/
abbrev fig8SimPkgsRedFSAuthT (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2), ∀ j < q + 1, ∀ stage la : Bool,
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t)

/-- Type of the `Fig8SimPkgs.redFSPriv` field (factored out so it elaborates separately). -/
abbrev fig8SimPkgsRedFSPrivT (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  ∀ i < qep + 1 + 1,
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i)

/-- Type of the `Fig8SimPkgs.redFSPrivCoin` field (factored out so it elaborates separately). -/
abbrev fig8SimPkgsRedFSPrivCoinT (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  ∀ i < qep + 1 + 1,
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)

/-- **Per-field `Fig8SimPkg` families** for the clamped Figure-8 bundle at the `Fig8SimFor`
quantifier point (guards at `qep + 1`, i.e. `Fig8UnliftSimHoles … (qep + 1)`). The FS fields unify `fsCertAns` against
the `reSampI` answer type; the heavy field types are factored into the `fig8SimPkgs*T`
abbreviations above so that each elaborates as its own declaration. -/
structure Fig8SimPkgs (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) where
  challSim : fig8SimPkgsChallSimT ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q
  privRedB : fig8SimPkgsPrivRedBT ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2),
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t)
  redFSAuth : fig8SimPkgsRedFSAuthT ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q
  redCKAPriv : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)
  redCKAPrivU : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)
  redPRNGPriv : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)
  redFSPriv : fig8SimPkgsRedFSPrivT ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q
  redFSPrivCoin : fig8SimPkgsRedFSPrivCoinT ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q

/-- **Per-field `hCost` facts** (`Fig8HCost`) for the clamped Figure-8 bundle, same guards as
`Fig8SimPkgs`. -/
structure Fig8SimHCosts (ℓ w : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) : Prop where
  challSim : Fig8HCost hWin q C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim
  privRedB : ∀ i < qep + 1 + 1, Fig8HCost hWin q C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    Fig8HCost hWin q C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2),
    Fig8HCost hWin q C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2), ∀ j < q + 1, ∀ stage la : Bool,
    Fig8HCost hWin q C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t)
  redCKAPriv : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8HCost hWin q C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)
  redCKAPrivU : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8HCost hWin q C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)
  redPRNGPriv : ∀ i < qep + 1 + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    Fig8HCost hWin q C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 1 + 1,
    Fig8HCost hWin q C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 1 + 1,
    Fig8HCost hWin q C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)


end Assembly

end Computational.Proofs.WordRAM.Session.Fig8SimResidualInst
