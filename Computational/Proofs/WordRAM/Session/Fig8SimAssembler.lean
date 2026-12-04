/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import mkFig8SimRedParams and the §1 constants appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessionClassesAbs and fig8QueryFit appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap and sessOpOfBaseTag appear in public signatures
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Native.SessLayPt

/-!
# Generic `Fig8SimPkg` → `SessAdvUnliftSimHoles` assembler at the concrete Fig8 parameters
(`Session/Fig8SimAssembler`, C7C)

**Not trusted.** `fig8Sim_of_cert` discharges every `Fig8SimBridge.fig8SimPkg_to_sessAdvSimHoles`
hypothesis that is *uniform* in the reduction `R₀` at the concrete `Fig8RedParamsInst` parameters
(`mkFig8SimRedParams` with `fig8TD`/`fig8TS`/`fig8FB`/`fig8HB`/`fig8Dst`/`fig8XI`/`fig8XS`/`fig8XF`):

* `hp` (`mkFig8SimRedParams_hp`), `hQMaxFit`, `htD`, `htS_min`, `htS`, `hLay.4`, `hWidth`, `hΔ`
  (from the exact `Fig8Slice` width hypothesis `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`,
  so `q` is the `RAMWidthOK`-clamped session fuel: Proto S1 / SAUD-1 watch);
* `hQin` and `hAdv`, with `Q_in := fig8QinOf` (`natFieldsFit w` ∧ `fig8QueryFit ℓ n`), **taken
  from the adversary class itself**: `(sessionClassesAbs Pt ℓ w n q).f8` enforces
  `MakesAtMostQueries X q` (`qbClasses`), `AllGameQueries (natFieldsFit w …)` (`natFitClasses`) and
  `AllGameQueries (fig8QueryFit ℓ n)` (`queryFitClasses`; `|enc t| ≤ sessQueryMaxF8 ℓ n`).

The remaining per-reduction inputs are bundled as the explicit certificate arguments `pkg`
(`Fig8SimPkg`), `hLay3` (three `LayoutOK`s) and `hCost` (per-phase static cost
`≤ fig8PhaseCostCap q`), plus the per-family `hGen` / `hPrimA` / `hChDflt` / `hChWFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Iface atomicFig8Ops atomicSessionOps atomicSig fig8SmCodec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimAssembler

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode
  sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8TD fig8TS fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB fig8_hQMaxFit
  fig8_htD fig8_htS fig8_hWidth fig8_hΔ mkFig8SimRedParams mkFig8SimRedParams_hp)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg fig8SimPkg_to_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessAdvSimHoles_of_redHolesRB_opCap
  sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit sessQueryMaxF8 sessSendMaxF8
  sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)

/-! ## §1. Class-derived game-query guard -/

/-- Game-query guard enforced by `(sessionClassesAbs Pt ℓ w n q).f8`: `.nat` leaves `< 2 ^ w` and
the per-tag `fig8QueryFit ℓ n` bit-length cap. -/
@[expose] def fig8QinOf (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ) :
    (Fig8G Pt ℓ).Domain → Prop :=
  fun t => natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ fig8QueryFit ℓ n t

/-- The bridge's `hQin` for `fig8QinOf`. -/
theorem fig8QinOf_hQin {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} :
    ∀ t, fig8QinOf Pt ℓ w n t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := by
  intro t ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rcases t with (((_ | _) | _) | _) | _ <;>
    { simp only [fig8QueryFit, sessSendMaxF8, sessQueryMaxF8] at h2 ⊢; omega }

private theorem allGameQueries_and' {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α}
    (hp : AllGameQueries P oa) (hq : AllGameQueries Q oa) :
    AllGameQueries (fun t => P t ∧ Q t) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact fun v => ih v (hp v) (hq v)
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact ⟨⟨hp.1, hq.1⟩, fun y => ih y (hp.2 y) (hq.2 y)⟩

/-- **The bridge's `hAdv` from the actual adversary class** `(sessionClassesAbs Pt ℓ w n q).f8`
(query fuel `q`, `Q_in := fig8QinOf Pt ℓ w n`). -/
theorem fig8Class_hAdv {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ} :
    ∀ X, (sessionClassesAbs Pt ℓ w n q).f8 X →
      IsQueryBoundP X (fun t => t.isRight = true) q ∧ AllGameQueries (fig8QinOf Pt ℓ w n) X := by
  intro X hX
  obtain ⟨⟨hq, hnat⟩, hfit, _, _⟩ := hX
  refine ⟨?_, allGameQueries_and' hnat hfit⟩
  have hq' : CryptoGames.SM.MakesAtMostQueries X q := hq
  unfold CryptoGames.SM.MakesAtMostQueries at hq'
  exact hq'.of_imp fun t ht => by cases t <;> [cases ht; rfl]

/-! ## §2. Generic assembler -/

/-- **Generic `Fig8SimPkg` → `SessAdvUnliftSimHoles` at the concrete `Fig8RedParamsInst`
parameters**, for the actual adversary class `(sessionClassesAbs Pt ℓ w n q).f8` and query fuel
`q`, under the exact `Fig8Slice` hypotheses. -/
theorem fig8Sim_of_cert {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hGen :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT R₀))))
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀)
    (hLay3 :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish))
    (hCost :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
        R_re.finish.cost ≤ fig8PhaseCostCap q) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8G Pt ℓ)) w q (sessionClassesAbs Pt ℓ w n q).f8
      (mkFig8SimRedParams C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) qc
        (fig8TD ℓ w n) (fig8TS ℓ w n q) (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (fig8XI ℓ q)
        (fig8XS ℓ n q) fig8XF R₀)
      (fig8ToSessOps K decT R₀) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hPt := (ptBitsOf_spec hPtF).2
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hlen⟩ := hPtF
    exact fun p => (hlen p).trans_le hk
  obtain ⟨hL1, hL2, hL3⟩ := hLay3
  obtain ⟨hC1, hC2, hC3⟩ := hCost
  obtain ⟨hpB, hpE, hpEC, hprc⟩ := mkFig8SimRedParams_hp C K Dh encPt encT decT lam I w hw0 qc
    (fig8TD ℓ w n) (fig8TS ℓ w n q) (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (fig8XI ℓ q)
    (fig8XS ℓ n q) fig8XF R₀
  have hNat := fig8SimPkg_to_natCodecHolesRB (Δ := fig8Delta ℓ w n q) hWin.1 hWin.2 hLawfulPt hPt
    hI R₀ pkg hGen fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n)
    (fig8TS_ge_142 ℓ w n q) (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩
    (fig8_hWidth hWin hℓ hW) (fig8_hΔ hC1 hC2 hC3)
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (Fig8G Pt ℓ)) hWin.1 hWin.2
    (sessionClassesAbs Pt ℓ w n q).f8 _ hpB (fig8ToSessOps K decT R₀) Ans (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (fig8HB ℓ n) (fig8Delta ℓ w n q) q R₀.σ k snap s)
    pkg.Reach
    (by
      dsimp only
      rw [hpB, hpE, hpEC, hprc]
      exact hRB)
    hPrimA hPt512 hChDflt hChWFit fig8Class_hAdv

/-! ## §3. Per-reduction certificate record (shared C7B/C7C interface) -/

/-- **Per-reduction certificate** for `fig8Sim_of_cert`: every reduction-specific hypothesis
except the per-phase static cost bound `hCost` (supplied separately by `Fig8PhaseCost`).
Fields are exactly `Ans`, `qc`, `hGen`, `hPrimA`, `hChDflt`, `hChWFit`, `pkg`, `hLay3` of
`fig8Sim_of_cert`, with the same parameters. -/
structure Fig8SimCert {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (hI : WireBij W I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) where
  Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  hGen :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀)))
  hPrimA : ∀ g' x' y o,
    sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (I := I) g' = some o →
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
    Ans g' x' y
  hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default)
  hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
    WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)
  pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc
    (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀
  hLay3 :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish)

/-- `fig8Sim_of_cert` from a `Fig8SimCert` record plus the per-phase cost bound. -/
theorem fig8Sim_of_simCert {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (c : Fig8SimCert (n := n) (q := q) (K := K) (decT := decT) hWin WFit hI R₀)
    (hCost :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
        R_re.finish.cost ≤ fig8PhaseCostCap q) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8G Pt ℓ)) w q (sessionClassesAbs Pt ℓ w n q).f8
      (mkFig8SimRedParams C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) c.qc
        (fig8TD ℓ w n) (fig8TS ℓ w n q) (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (fig8XI ℓ q)
        (fig8XS ℓ n q) fig8XF R₀)
      (fig8ToSessOps K decT R₀) :=
  fig8Sim_of_cert hWin hℓ hW hLawfulPt hPtF hI c.Ans c.qc R₀ c.hGen c.hPrimA c.hChDflt c.hChWFit
    c.pkg c.hLay3 hCost

end Computational.Proofs.WordRAM.Session.Fig8SimAssembler
