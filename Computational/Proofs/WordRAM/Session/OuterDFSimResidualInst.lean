/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFRedNodes  -- proof-setup: allow-public-import OuterDFSliceInst/outerFB/outerHB/outerDst and v1Clamped_*_hLay appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfStepTD, dfStepTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import OuterDFUnliftSimHoles, SessAdvUnliftSimHoles, OuterDFRedParams appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaPrngAnsCap, and *_opCap AnsPreds/QueryCodes appear in exported signatures
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `OuterDFUnliftSimHoles` assembly: DF families reduced to `{pkg, hCost}` (`OuterDFSimResidualInst`)

**Not trusted.** The `OuterDF` counterpart of `Session/Fig8SimResidualInst` (C7B): reduces the 7
lifted `fig8ToSessOps` families of `OuterDFUnliftSimHoles` (`challSimDF`, `B_cka2/3`, `B_prng2/3`,
`B_fs2/3`, `B_cka_u`, `B_prng_u`, `B_fs_u` — leaves `SESS-ODF-3..9`, `#53–#59`) to two clean
per-reduction inputs each:

* `pkg` — a `OuterDFDeliverForgeLift.DFSimPkg` at the field's concrete `Ans` / `QueryCode` and the
  class-derived guard `outerDFQinOf Pt ℓ w n`, **parametric in `xDI xDS xDF`** so any pending
  `outerDFTD` / `outerDFXS` resize requires zero rework;
* `hCost` — the per-phase static cost bound `OuterDFHCost`
  (`≤ outerPhaseCostCap q = 2 ^ 40 * (q + 2)`).

Everything else is discharged here:

* `hGen` (`RedGenOK1 35`) via `OuterDFSliceInst.*_redGenOK1_session`;
* `hLay` (`LayoutOK outerFB outerHB outerDst` + `sessQueryMaxF8 + 4 ≤ outerHB`) via
  `OuterDFRedNodes.v1Clamped_*_hLay`;
* `hQin`, `hQMaxFit`, `hAdv` from `(sessionClassesAbs Pt ℓ w n q).df`;
* `hPrimA`, `hChDflt`, `hChWFit` from the per-interface lemmas (`dfChalAnsA_at_prim`,
  `dfDefault_chalAns_at`, `sharedWF_df_imp_dfChalAnsA_at`, `cka_sessWireAnsA_chal`,
  `prng_sessWireAnsA_chal`, `fsChalAnsA_at_prim`, `sharedWF_fs_imp_fsChalAnsA_at`,
  `sharedWF_fs_default`);
* `htS` (`0 < q → dfStepTS ℓ w n q ≤ outerDFTS ℓ n q`) and `htS_min` (`142 ≤ outerDFTS ℓ n q`);
* `hp` (`nativeRC` directly, matching `fig8NativeRedCode ... xI xS xF` at `x + 2 ^ 25` via `rfl`,
  plus `SpkSessQuery.nativeRC_reSampR_eq`).

The assembly is parameterized by explicit `(tD tS xDI xDS xDF : ℕ)` (`outerDFParamsAt`, defeq to
`OuterDFSliceInst.outerDFParams` at `(outerDFXI + 2 ^ 25, outerDFXS + 2 ^ 25, outerDFXF + 2 ^ 25)`).

LEAVES: none (no `sorry`, no axioms beyond `[propext, Classical.choice, Quot.sound]`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction GameCodec Iface Ty atomicFig8Ops atomicPureOps atomicSessionOps
  atomicSig ckaTargetIface fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (SessOp)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFRedParams SessRedParams fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode
  sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (OuterDFUnliftSimHoles
  SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmDFCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij
  fig8SmWireBij fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.MapsCongr (WFits)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fig8DFQueryFit
  fsAnsCap sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8
  sessionClassesAbs sharedWF_df sharedWF_fs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfDefault_chalAns_at
  sharedWF_df_imp_dfChalAnsA_at sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg
  dfSimPkg_to_natCodecHolesRB dfStepTD dfStepTS)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (sessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (v1Clamped_B_cka_u_hLay v1Clamped_challSimDF_hLay)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (B_cka_u_redGenOK1_session challSimDF_redGenOK1_session outerDFParams outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB outerPhaseCostCap outerPrimCap outerSessTD outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_chalAns_opCap dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  dfSessQueryCode_opCap f8SessQueryCodeAll_opCap fsChalAnsA_opCap fsSessQueryCode_opCap
  prngChalAnsA_opCap prngSessQueryCode_opCap prng_chalAns_opCap sessAdvSimHoles_of_redHolesRB_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

/-! ## §1. Class-derived DF query guard, `qMaxFit`, and `dfStepTS` -/

/-- Exact per-query guard implied by `(sessionClassesAbs Pt ℓ w n q).df`: `.nat` leaves `< 2 ^ w`,
`< 2 ^ 60` (for additive slack before index arithmetic), and the per-tag `fig8DFQueryFit ℓ n`
bit-length cap. -/
@[expose] def outerDFQinOf (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ) :
    (Fig8DFG Pt ℓ).Domain → Prop :=
  fun t =>
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
    fig8DFQueryFit ℓ n t ∧
    natFieldsFit 60 (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t

/-- Discharges the `hQin` side condition of `dfSimPkg_to_sessAdvSimHoles` for `outerDFQinOf`. -/
theorem outerDFQinOf_hQin {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} : ∀ t, outerDFQinOf Pt ℓ w n t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := by
  intro t ⟨h1, h2, _⟩
  refine ⟨h1, ?_⟩
  rcases t with (((((_ | _) | _) | _) | _) | _) <;>
    { simp only [fig8DFQueryFit, sessSendMaxF8, sessQueryMaxF8] at h2 ⊢; omega }

private theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α}
    (hp : AllGameQueries P oa) (hq : AllGameQueries Q oa) : AllGameQueries (fun t => P t ∧ Q t) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact fun v => ih v (hp v) (hq v)
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact ⟨⟨hp.1, hq.1⟩, fun y => ih y (hp.2 y) (hq.2 y)⟩

/-- Discharges `hAdv` from `(sessionClassesAbs Pt ℓ w n q).df X`. -/
theorem outerDFClass_hAdv {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ} :
    ∀ X, (sessionClassesAbs Pt ℓ w n q).df X →
      IsQueryBoundP X (fun t => t.isRight = true) q ∧
        AllGameQueries (outerDFQinOf Pt ℓ w n) X := by
  intro X hX
  obtain ⟨⟨hq, hnat⟩, hfit, hnat60⟩ := hX
  refine ⟨hq.of_imp fun t ht => by cases t <;> [cases ht; rfl],
    allGameQueries_and hnat (allGameQueries_and hfit hnat60)⟩

/-- `Fits w (sessQueryMaxF8 ℓ n)` from the `OuterDFSlice` width hypothesis. -/
theorem outerDF_qMaxFit {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w (sessQueryMaxF8 ℓ n) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw1 : 1 ≤ w := by have := hWin.1; omega
  show sessQueryMaxF8 ℓ n < 2 ^ w
  have hle : sessQueryMaxF8 ℓ n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxF8, sessQueryMaxSlot]; omega
  have hmul : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- `142 ≤ outerDFTS ℓ n q` for all `ℓ n q`. -/
theorem outerDFTS_ge_142 (ℓ n q : ℕ) : 142 ≤ outerDFTS ℓ n q := by unfold outerDFTS; split_ifs <;> omega

/-- `dfStepTS ℓ w n q ≤ outerDFTS ℓ n q` whenever `w ≤ 192`, `ℓ < 10 ^ 6`, and `0 < q`. -/
theorem dfStepTS_le_outerDFTS {ℓ w n q : ℕ} (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hq : 0 < q) : dfStepTS ℓ w n q ≤ outerDFTS ℓ n q := by
  have hne : q ≠ 0 := by omega
  simp only [dfStepTS, outerDFTS, hne, ↓reduceIte]
  have hmul : 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 3776 * (48 * ℓ + 2 ^ 28 * (q + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  have he26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have he28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have he40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have h1 : 3776 * (48 * ℓ + 268435456 * (q + 2)) = 181248 * ℓ + 1013612281856 * (q + 2) := by ring
  rw [he28] at hmul
  rw [he26, he28, he40]
  nlinarith

private theorem fig8DFAnsCap_pos (ℓ q n : ℕ) (g₀ : ReductionDsl.SMTagDF) : 1 ≤ fig8DFAnsCap ℓ q n g₀ := by
  cases g₀ <;> dsimp only [fig8DFAnsCap] <;> omega

/-! ## §2. `OuterDFHCost` and parametric `outerDFParamsAt` -/

/-- Per-phase static cost bound `≤ outerPhaseCostCap q = 2 ^ 40 * (q + 2)` on the lifted
re-sampled reduction `reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))`. -/
abbrev OuterDFHCost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (q : ℕ) {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  R_re.init.cost ≤ outerPhaseCostCap q ∧
  R_re.handle.cost ≤ outerPhaseCostCap q ∧
  R_re.finish.cost ≤ outerPhaseCostCap q

/-- Parametric `OuterDFRedParams` with caller-supplied `(tD, tS, xDI, xDS, xDF)` on the 7 DF/pure
families using `nativeRC` directly and per-`SessOp` `sessOpAnsCap ℓ` + `ckaPrngAnsCap = 2048`.
Matches `OuterDFSliceInst.outerDFParams` at `(outerDFTD ℓ n, outerDFTS ℓ n q, outerDFXI ℓ q,
outerDFXS ℓ n q, outerDFXF)` (`rfl`). -/
@[expose] noncomputable def outerDFParamsAt {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q tD tS xDI xDS xDF : ℕ) : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam :=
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
  let ccDF := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  { simFig8 :=
      let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R.simFig8
      { B := 35, E := E_spqr, EC := EC_simF8,
        rc := nativeRC E_spqr EC_simF8 RL ccSess FB HB outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
    simDeliverForge :=
      let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) R.simDeliverForge
      { B := 35, E := E_spqr, EC := EC_simDF,
        rc := nativeRC E_spqr EC_simDF RL ccSess FB HB outerDst
          (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF }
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

/-- Frame-slack accounting helper for `nativeRC`-direct DF extra budgets `(xDI, xDS, xDF)`. -/
@[expose] def OuterDFBudgetOK (ℓ w n q tD tS xDI xDS xDF Δ : ℕ) : Prop :=
  dfStepTD ℓ w n ≤ tD ∧
  142 ≤ tS ∧
  (0 < q → dfStepTS ℓ w n q ≤ tS) ∧
  Fits w (Hmax (outerHB ℓ n) Δ q + tS) ∧
  tD + (35 * outerPhaseCostCap q + xDI) ≤ Δ ∧
  tD + (35 * outerPhaseCostCap q + xDS) ≤ Δ ∧
  tD + (35 * outerPhaseCostCap q + xDF) ≤ Δ

private theorem mkDelta3 {q tD xDI xDS xDF Δ cI cS cF : ℕ} (hI : tD + (35 * outerPhaseCostCap q + xDI) ≤ Δ)
    (hS : tD + (35 * outerPhaseCostCap q + xDS) ≤ Δ) (hF : tD + (35 * outerPhaseCostCap q + xDF) ≤ Δ)
    (hc : cI ≤ outerPhaseCostCap q ∧ cS ≤ outerPhaseCostCap q ∧ cF ≤ outerPhaseCostCap q) :
    tD + (35 * cI + xDI) ≤ Δ ∧ tD + (35 * cS + xDS) ≤ Δ ∧ tD + (35 * cF + xDF) ≤ Δ :=
  ⟨(Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hc.1) _) _).trans hI,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hc.2.1) _) _).trans hS,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hc.2.2) _) _).trans hF⟩

private theorem ptLen_le_512 {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, hlen⟩ := hPtF
  intro p; rw [hlen p]; exact hk

private theorem sessAnsPred_opCap_prim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x' : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g' = some o)
    (hy : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI (capOp o) g' x' y) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g' x' y := by
  rcases g' with g₁ | (g₂ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]; exact hy
  · rcases g₂ with ⟨s, h⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · injection ho with hEq; subst hEq; exact hy
  · cases ho

/-- Per-`SessOp` `sessOpAnsCap ℓ` variant of `dfSimPkg_to_sessAdvSimHoles`. -/
theorem dfSimPkg_to_sessAdvSimHoles_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (AdvOK : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool → Prop) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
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
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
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
  have hRB := hNat.toRB (by decide)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 23 hw192) 30).trans (by decide : 23 * 192 + 30 ≤ 128 * 35))
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (Fig8DFG Pt ℓ)) hw64 hw192 AdvOK p hpB
    (fig8ToSessOps K decT R₀) Ans Q_in (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R₀.σ k snap s) pkg.Reach (by
      dsimp only
      rw [hpB, hpE, hpEC, hprc]
      exact hRB)
    hPrimA hPt512 hChDflt hChWFit hAdv

/-! ## §3. Per-field `DFSimPkg` + `OuterDFHCost` → `SessAdvUnliftSimHoles` -/

/-- Canonical `DFSimPkg` alias for `#53` (`challSimDF`). -/
abbrev DFPkgChallSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q xDI xDS xDF : ℕ) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (dfSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF

/-- Canonical `DFSimPkg` alias for `#54`/`#57` (`B_cka`, `B_cka_u`). -/
abbrev DFPkgCka {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

/-- Canonical `DFSimPkg` alias for `#55`/`#58` (`B_prng`, `B_prng_u`). -/
abbrev DFPkgPrng {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

/-- Canonical `DFSimPkg` alias for `#56`/`#59` (`B_fs`, `B_fs_u`). -/
abbrev DFPkgFs {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

section PerField

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q tD tS xDI xDS xDF Δ : ℕ}

/-- **`#53` `SESS-ODF-3` (`challSimDF`)** `SessAdvUnliftSimHoles` from `{pkg, hCost}`. -/
theorem outerDFInst_challSimDF (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hBdg : OuterDFBudgetOK ℓ w n q tD tS xDI xDS xDF Δ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y)
    (pkg : DFPkgChallSim ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q xDI xDS xDF)
    (hCost : OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF) :
    SessAdvUnliftSimHoles WF_df (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).df
      (outerDFParamsAt ℓ w (pos_of_ramWordWindow hWin) n extraTbl
        C K idA idB Dh encPt encT decT lam qep q tD tS xDI xDS xDF).challSimDF
      (fig8ToSessOps K decT (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).challSimDF) := by
  have hw0 := pos_of_ramWordWindow hWin
  obtain ⟨htD, htS_min, htS, hWidth, hΔI, hΔS, hΔF⟩ := hBdg
  have hPtSpec := ptBitsOf_spec hPtF
  exact dfSimPkg_to_sessAdvSimHoles_opCap hWin.1 hWin.2 hLaw hPtSpec.2 (ptLen_le_512 hPtF)
    (fig8SmDFWireBij ℓ Pt) (sessionClassesAbs Pt ℓ w n q).df
    (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) _ _ _
    ⟨rfl, rfl, rfl, (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm⟩
    pkg
    (challSimDF_redGenOK1_session hWin hLaw hPtF C K idA idB Dh encPt encT decT lam hℓ hq32 hW)
    outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS
    (v1Clamped_challSimDF_hLay C K idA idB Dh encPt encT decT lam hWin hW) hWidth (mkDelta3 hΔI hΔS hΔF hCost)
    (sessAnsPred_opCap_prim (fig8SmDFWireBij ℓ Pt) (sessOpAnsCap ℓ) _)
    (fun g₀ x' => dfDefault_chalAns_at (capPrim := 0) (fig8DFAnsCap_pos ℓ q n) g₀ x')
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y (hWF _ y hy))
    outerDFClass_hAdv

/-- **`#57` `SESS-ODF-7` (`B_cka_u`)** `SessAdvUnliftSimHoles`. -/
theorem outerDFInst_B_cka_u (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hBdg : OuterDFBudgetOK ℓ w n q tD tS xDI xDS xDF Δ) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (pkg : DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par))
    (hCost : OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)) :
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).df
      ((outerDFParamsAt ℓ w (pos_of_ramWordWindow hWin) n extraTbl
        C K idA idB Dh encPt encT decT lam qep q tD tS xDI xDS xDF).B_cka_u tL par)
      (fig8ToSessOps K decT ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).B_cka_u tL par)) := by
  have hw0 := pos_of_ramWordWindow hWin
  obtain ⟨htD, htS_min, htS, hWidth, hΔI, hΔS, hΔF⟩ := hBdg
  have hPtSpec := ptBitsOf_spec hPtF
  have h512 := ptLen_le_512 hPtF
  exact dfSimPkg_to_sessAdvSimHoles_opCap hWin.1 hWin.2 hLaw hPtSpec.2 h512
    (ckaWireBij ℓ Pt) (sessionClassesAbs Pt ℓ w n q).df
    (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) _ _ _
    ⟨rfl, rfl, rfl, (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm⟩
    pkg
    (B_cka_u_redGenOK1_session hWin hLaw hPtF C K idA idB Dh encPt encT decT lam tL par hℓ)
    outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS
    (v1Clamped_B_cka_u_hLay C K idA idB Dh encPt encT decT lam hWin hW tL htL par)
    hWidth (mkDelta3 hΔI hΔS hΔF hCost)
    (sessAnsPred_opCap_prim (ckaWireBij ℓ Pt) (sessOpAnsCap ℓ) _)
    (fun g₀ x' => cka_chalAns_opCap h512 (sessOpAnsCap ℓ) g₀ x' default)
    (fun g₀ x' y _ => cka_chalAns_opCap h512 (sessOpAnsCap ℓ) g₀ x' y) outerDFClass_hAdv

end PerField

/-! ## §4. Bundled `OuterDFSimPkgs` / `OuterDFSimHCosts` & `OuterDFUnliftSimHoles` assembly -/

section Assembly

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- Per-field `DFSimPkg` inputs for the 7 lifted DF families (`#53–#59`), parametric in
`(xDI, xDS, xDF)`. -/
structure OuterDFSimPkgs (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q xDI xDS xDF : ℕ) where
  challSimDF : DFPkgChallSim ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q xDI xDS xDF
  B_cka2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2),
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 2)) t)
  B_prng2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2),
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 2)) t)
  B_fs2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t)
  B_cka3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2),
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 3)) t)
  B_prng3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2),
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 3)) t)
  B_fs3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2),
      DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
      DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).B_fs_u stage la j tL par t)

/-- Per-field `OuterDFHCost` inputs for the 7 lifted DF families (`#53–#59`). -/
structure OuterDFSimHCosts (ℓ w : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) : Prop where
  challSimDF : OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF
  B_cka2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2),
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 2)) t)
  B_prng2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2),
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 2)) t)
  B_fs2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 2)) t)
  B_cka3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2),
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka (some (t - 3)) t)
  B_prng3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2),
    OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng (some (t - 3)) t)
  B_fs3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j (some (t - 3)) t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    OuterDFHCost hWin q (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2),
      OuterDFHCost hWin q (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
      OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).B_fs_u stage la j tL par t)

end Assembly

end Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
