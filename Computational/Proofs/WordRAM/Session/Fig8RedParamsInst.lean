/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8SimPkg, fig8StepTD, and fig8StepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8, fig8AnsCap, and fsAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import f8SessQueryCode_opCap, fsSessQueryCode_opCap, ckaSessQueryCode_opCap, prngSessQueryCode_opCap, ckaPrngAnsCap, and sessOpAnsCap appear in public signatures
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Concrete `Fig8RedParams` for `LinkSlices.Fig8Slice` (`Session/Fig8RedParamsInst`, C7C)

**Not trusted.** Supplies the concrete compiler parameters consumed by
`Fig8SimBridge.fig8SimPkg_to_sessAdvSimHoles`:

* **§1 Constants.** `fig8PrimCap = 18 * ℓ + 2 ^ 23`, the frame/heap layout `fig8FB` / `fig8HB` /
  `fig8Dst`, the tight codec budgets `fig8TD = fig8StepTD`, `fig8TS = fig8StepTS`, the native extra
  budgets `fig8XI` / `fig8XS` / `fig8XF`, the per-phase static cost cap `fig8PhaseCostCap` and the
  uniform frame budget `fig8Delta`. None of them depends on `qep`, on the epoch index `i`, or on
  `t`; they depend on `ℓ`, `w`, `n` and the (already `RAMWidthOK`-bounded) `q` only, so the
  `qep = 2 ^ 100` escape (Proto S1) cannot inflate them.
* **§2 Skeleton.** `mkFig8SimRedParams` (`B = 35`, `sessPureExtCode`, `sessBaseExtCodeC qc`,
  `nativeRC` on `fig8SmCodecCode`) and `mkFig8SimRedParams_hp`, which discharges the bridge's
  `hp` argument by `rfl` + `nativeRC_reSampR`.
* **§3 Concrete bundle.** `fig8RedParamsInst` with per-`SessOp` `_opCap` `QueryCode`s per
  family (`Fig8G`: `f8SessQueryCode_opCap`, `FsG`: `fsSessQueryCode_opCap`, `CkaG`:
  `ckaSessQueryCode_opCap`, `PrngG`: `prngSessQueryCode_opCap`) at `sessOpAnsCap ℓ` and
  `ckaPrngAnsCap = 2048` / `fsAnsCap` / `fig8AnsCap`.
* **§4 Budget discharges.** `fig8_hLayHB`, `fig8_hQMaxFit`, `fig8_htD`, `fig8_htS`, `fig8_hΔ`
  (from a per-phase static cost cap) and `fig8_hWidth` (`Fits w (Hmax fig8HB fig8Delta q + fig8TS)`)
  from the exact `Fig8Slice` hypotheses, valid both at `w = 64` and at `w = 192`, `n = 2 ^ 130`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Iface atomicFig8Ops atomicSig ckaTargetIface fig8SmCodec
  fig8SmIface fsaeadHeaderIface prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8RedParamsInst

open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (Fig8RedParams SessRedParams fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap prngSessQueryCode_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

/-! ## §1. Constants -/

/-- Uniform primitive-answer bit-length cap (`18 * ℓ + 2 ^ 23`, `0 * n` slope; SC3 lock). -/
@[expose] def fig8PrimCap (ℓ : ℕ) : ℕ := 18 * ℓ + 2 ^ 23

/-- Frame base `FB` (query slot `sessQueryMaxF8 ℓ n` plus `64` words of slack). -/
@[expose] def fig8FB (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n + 64

/-- Persistent heap base `HB` (`2 ^ 36` frame slots above `fig8FB`). Design constant, sized so
that `C_R * (32 * (2 ^ 24 + 2 ^ 12 * 192)) + 4 ≤ 2 ^ 36` for every query-code factor `C_R ≤ 32`
(`fsQC`/`ckaQC`/`prngQC`: `C_R = 7`; `fig8QC`: `C_R = 32`). The per-phase source node bound
`2 ^ 24 + 2 ^ 12 * 192` (and `≤ 32×` after the session lift) is proved for the fields covered by
`Fig8RedNodes`; for other fields it is the target, not yet a proved fact. -/
@[expose] def fig8HB (ℓ n : ℕ) : ℕ := fig8FB ℓ n + 2 ^ 36

/-- Shared frame destination slot. -/
@[expose] def fig8Dst : ℕ := 4

/-- Step deserialization budget (exactly the bridge's canonical `fig8StepTD`). -/
@[expose] def fig8TD (ℓ w n : ℕ) : ℕ := fig8StepTD ℓ w n

/-- Step serialization budget (exactly the bridge's canonical `fig8StepTS`, `≥ 2048 ≥ 142`). -/
@[expose] def fig8TS (ℓ w n q : ℕ) : ℕ := fig8StepTS ℓ w n q

/-- Native `init` extra budget. -/
@[expose] def fig8XI (ℓ q : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 32 * (q + 2)

/-- Native `handle` extra budget (`600 * n` slope, matching `outerDFXS`). -/
@[expose] def fig8XS (ℓ n q : ℕ) : ℕ := 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

/-- Native `finish` extra budget. -/
@[expose] def fig8XF : ℕ := 2 ^ 25

/-- Per-phase static DSL cost cap (`init`, `handle`, `finish` of the resampled lifted reduction):
linear in `q`, independent of `n`, `qep`, `i`, `t`. -/
@[expose] def fig8PhaseCostCap (q : ℕ) : ℕ := 2 ^ 40 * (q + 2)

/-- Uniform per-phase frame budget `Δ`. -/
@[expose] def fig8Delta (ℓ w n q : ℕ) : ℕ :=
  fig8TD ℓ w n + (35 * fig8PhaseCostCap q + fig8XS ℓ n q)

/-! ## §2. Generic Skeleton -/

/-- Canonical `SessRedParams` (`B = 35`, `fig8SmCodecCode`, `nativeRC`) for a `fig8ToSessOps`
`Fig8G` reduction `R₀` on target interface `I` with query code `qc`. -/
@[expose] def mkFig8SimRedParams {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (tD tS FB HB dst xI xS xF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) :
    SessRedParams ℓ Pt W C K Dh encPt encT decT lam I :=
  mkSessRedParams w hw0 qc
    (nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (sessBaseExtCodeC w hw0 qc)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      (fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) FB HB dst xI xS xF)

/-- **The bridge's `hp` argument for `mkFig8SimRedParams`** (`rfl` + `nativeRC_reSampR`). -/
theorem mkFig8SimRedParams_hp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (tD tS FB HB dst xI xS xF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) :
    let p := mkFig8SimRedParams C K Dh encPt encT decT lam I w hw0 qc tD tS FB HB dst xI xS xF R₀
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let cc := fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    p.B = 35 ∧ p.E = E_sess ∧ reSampEC f p.EC = EC_re ∧
      p.rc = nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF := by
  intro p f E_sess EC_re R_re cc
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc)
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    cc FB HB dst xI xS xF).symm

/-! ## §3. Concrete `Fig8RedParams` -/

/-- `Fig8G` challenger query code (`bPost = 35` `.cr` tightening + per-op `sessOpAnsCap`). -/
@[expose] def fig8QC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  f8SessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat

/-- `FsG` challenger query code (per-op `sessOpAnsCap ℓ` + `fsAnsCap ℓ q n`). -/
@[expose] def fsQC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  fsSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat

/-- `CkaG` query code (per-op `sessOpAnsCap ℓ` + `ckaPrngAnsCap = 2048`). -/
@[expose] def ckaQC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  letI : Inhabited Pt := ⟨0⟩
  ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap

/-- `PrngG` query code (per-op `sessOpAnsCap ℓ` + `ckaPrngAnsCap = 2048`). -/
@[expose] def prngQC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap

/-- **Concrete `Fig8RedParams` for `LinkSlices.Fig8Slice.fig8`** (all 10 fields): one
`mkFig8SimRedParams` per field, on the field's reduction in
`(v1SessionRedsHaltedClamped … qep q).fig8`, with the §1 constants. -/
@[expose] noncomputable def fig8RedParamsInst {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    Fig8RedParams ℓ Pt C K Dh encPt encT decT lam :=
  let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8
  let tD := fig8TD ℓ w n
  let tS := fig8TS ℓ w n q
  let FB := fig8FB ℓ n
  let HB := fig8HB ℓ n
  let xI := fig8XI ℓ q
  let xS := fig8XS ℓ n q
  let xF := fig8XF
  { challSim := mkFig8SimRedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      (fig8QC C K Dh encPt encT decT lam w hw0 n q) tD tS FB HB fig8Dst xI xS xF R.challSim
    privRedB := fun i => mkFig8SimRedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      (fig8QC C K Dh encPt encT decT lam w hw0 n q) tD tS FB HB fig8Dst xI xS xF (R.privRedB i)
    redCKAAuth := fun tL => mkFig8SimRedParams C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 (ckaQC C K Dh encPt encT decT lam w hw0) tD tS FB HB fig8Dst xI xS xF
      (R.redCKAAuth tL)
    redPRNGAuth := fun tL t => mkFig8SimRedParams C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngQC C K Dh encPt encT decT lam w hw0) tD tS FB HB fig8Dst
      xI xS xF (R.redPRNGAuth tL t)
    redFSAuth := fun stage la j tL t => mkFig8SimRedParams C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q) tD tS FB HB
      fig8Dst xI xS xF (R.redFSAuth stage la j tL t)
    redCKAPriv := fun tL i => mkFig8SimRedParams C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 (ckaQC C K Dh encPt encT decT lam w hw0) tD tS FB HB fig8Dst xI xS xF
      (R.redCKAPriv tL i)
    redCKAPrivU := fun tL i => mkFig8SimRedParams C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaQC C K Dh encPt encT decT lam w hw0) tD tS FB HB fig8Dst
      xI xS xF (R.redCKAPrivU tL i)
    redPRNGPriv := fun tL i => mkFig8SimRedParams C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngQC C K Dh encPt encT decT lam w hw0) tD tS FB HB fig8Dst
      xI xS xF (R.redPRNGPriv tL i)
    redFSPriv := fun i => mkFig8SimRedParams C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q) tD tS FB HB fig8Dst xI xS xF
      (R.redFSPriv i)
    redFSPrivCoin := fun i => mkFig8SimRedParams C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q) tD tS FB HB
      fig8Dst xI xS xF (R.redFSPrivCoin i) }

/-! ## §4. Budget Discharges (exact `Fig8Slice` hypotheses) -/

theorem fig8TS_ge_142 (ℓ w n q : ℕ) : 142 ≤ fig8TS ℓ w n q := by
  dsimp only [fig8TS, fig8StepTS]
  omega

theorem fig8_htD (ℓ w n : ℕ) : fig8StepTD ℓ w n ≤ fig8TD ℓ w n := le_refl _

theorem fig8_htS (ℓ w n q qFuel : ℕ) : 0 < qFuel → fig8StepTS ℓ w n q ≤ fig8TS ℓ w n q :=
  fun _ => le_refl _

theorem fig8_hLayHB (ℓ n : ℕ) : sessQueryMaxF8 ℓ n + 4 ≤ fig8HB ℓ n := by
  dsimp only [fig8HB, fig8FB]
  omega

/-- `xI ≤ xS` and `xF ≤ xS`, so one `Δ` covers all three phases. -/
theorem fig8XI_le_XS (ℓ n q : ℕ) : fig8XI ℓ q ≤ fig8XS ℓ n q := by
  dsimp only [fig8XI, fig8XS]
  linarith [Nat.zero_le n, Nat.zero_le q]

theorem fig8XF_le_XS (ℓ n q : ℕ) : fig8XF ≤ fig8XS ℓ n q := by
  dsimp only [fig8XF, fig8XS]
  linarith [Nat.zero_le n, Nat.zero_le q, Nat.zero_le ℓ]

/-- **`hΔ` from the per-phase static cost cap** (`35 * cost ≤ 35 * fig8PhaseCostCap q`). -/
theorem fig8_hΔ {ℓ w n q cI cS cF : ℕ}
    (hI : cI ≤ fig8PhaseCostCap q) (hS : cS ≤ fig8PhaseCostCap q) (hF : cF ≤ fig8PhaseCostCap q) :
    fig8TD ℓ w n + (35 * cI + fig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
    fig8TD ℓ w n + (35 * cS + fig8XS ℓ n q) ≤ fig8Delta ℓ w n q ∧
    fig8TD ℓ w n + (35 * cF + fig8XF) ≤ fig8Delta ℓ w n q := by
  have h1 := fig8XI_le_XS ℓ n q
  have h2 := fig8XF_le_XS ℓ n q
  dsimp only [fig8Delta]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `Fits w (sessQueryMaxF8 ℓ n)` from the `Fig8Slice` width hypothesis. -/
theorem fig8_hQMaxFit {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (sessQueryMaxF8 ℓ n) := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hm : 1 ≤ (w + 1) * (q + 3) := Nat.mul_pos (by omega) (by omega)
  have hm' := Nat.mul_le_mul_right (n + 1) hm
  have hn : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by linarith
  show sessQueryMaxF8 ℓ n < 2 ^ w
  dsimp only [sessQueryMaxF8]
  linarith [Nat.zero_le (q * q), Nat.zero_le q]

/-- **`hWidth` for the concrete parameters**: `Fits w (Hmax fig8HB fig8Delta q + fig8TS)` from the
exact `Fig8Slice` hypotheses (`RAMWordWindow w`, `ℓ < 10 ^ 6`, `RAMWidthOK w (2 *
sessionRAMTimeMax ℓ qep q n) n`), via `sessionRAMTimeMax_fits_headroom64`. -/
theorem fig8_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q) := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  show Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q < 2 ^ w
  dsimp only [Hmax, fig8HB, fig8FB, fig8Delta, fig8TD, fig8StepTD, fig8PhaseCostCap, fig8XS,
    fig8TS, fig8StepTS, sessQueryMaxF8]
  -- `n`-terms
  have hw' : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hnQ : 194 * n + (q + 2) * (734 * n) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    nlinarith [Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n]
  -- `ℓ`- and `w`-terms (bounded constants)
  have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
  have hwQ : w * (q + 2) ≤ 192 * (q + 2) := Nat.mul_le_mul_right _ hw192
  have hwℓ : w * ℓ ≤ 192 * 10 ^ 6 := Nat.mul_le_mul hw192 hℓ.le
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le ℓ, Nat.zero_le (q * ℓ),
    Nat.zero_le (w * q), Nat.zero_le n]

/-! ## §5. Kernel-checked `w = 192, ℓ = 999,999` spot checks (`q = 0` & `q = 2 ^ 30`) and Regime A/B `fig8XS` witnesses -/

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n :=
  Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)


/-- **Regime A (`w = 64, ℓ = 64, n = 2 ^ 20, q = 100, qep = 105`) witness at `fig8XS`**. -/
theorem witness_regimeA_fig8XS :
    RAMWordWindow 64 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) ∧
    Fits 64 (Hmax (fig8HB 64 (2 ^ 20)) (fig8Delta 64 64 (2 ^ 20) 100) 100 +
      fig8TS 64 64 (2 ^ 20) 100) := by
  have hWin : RAMWordWindow 64 := ⟨le_rfl, by decide⟩
  have hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) :=
    ramWidthOK_of_mul_lt_pow (by decide)
  exact ⟨hWin, hW, fig8_hWidth hWin (by norm_num) hW⟩

/-- **Regime B (`w = 192, ℓ = 999,999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`) witness at
`fig8XS`**. -/
theorem witness_regimeB_fig8XS :
    RAMWordWindow 192 ∧
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    Fits 192 (Hmax (fig8HB 999999 (2 ^ 130)) (fig8Delta 999999 192 (2 ^ 130) (2 ^ 30)) (2 ^ 30) +
      fig8TS 999999 192 (2 ^ 130) (2 ^ 30)) := by
  have hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
  have hW : RAMWidthOK 192
      (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) :=
    ramWidthOK_of_mul_lt_pow (by decide)
  exact ⟨hWin, hW, fig8_hWidth hWin (by norm_num) hW⟩

end Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
