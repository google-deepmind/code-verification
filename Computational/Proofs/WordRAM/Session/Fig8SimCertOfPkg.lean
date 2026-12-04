/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import Fig8SimCert, fig8QinOf appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA_at and fsCapNat appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fsChalAnsA_opCap, sessAnsPred_opCap, sessOpAnsCap, and sessOpOfBaseTag appear in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_fs and fsAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import RedOps appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsCongrInst  -- proof-setup: allow-public-import sharedWF_fs_default used in the exposed body of fsSimCertOfPkg
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8AstOps
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compNodes appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import compSize appears in public signatures

/-!
# `Fig8SimCert` from a `Fig8SimPkg` (`Session/Fig8SimCertOfPkg`, C7B)

**Not trusted.** Builds the per-reduction certificate `Fig8SimAssembler.Fig8SimCert` from a
`Fig8SimPkg` plus the per-reduction structural facts, discharging every field that is uniform in
the reduction `R₀`:

* `Fig8SimCert.ofPkg` (§1): generic constructor (any target interface `I`), taking `Ans`/`qc`,
  `hGen`, the three answer-predicate facts, `pkg` and `hLay3`;
* `fsSimCertOfPkg` (§2): the **`FsG` / `fsaeadHeaderIface` family** (`redFSPriv`, `redFSPrivCoin`,
  `redFSAuth`) at the concrete `Fig8RedParamsInst.fsQC` query code and
  `Ans := fsChalAnsA_at w (fig8PrimCap ℓ) (fsAnsCap ℓ q n) fsCapNat`.
  `Ans`, `qc`, `hPrimA`, `hChDflt`, `hChWFit` (for any `WFit ⊆ sharedWF_fs`) and `hGen` (from
  `RedOps fig8UnliftedOpB R₀` via `fig8RedGenOK1_fs_tight`) are discharged here; the caller supplies
  only `hOps`, `pkg` and `hLay3`.
  The answer-cap `Fits w` side conditions are derived from the exact `Fig8Slice` hypotheses
  (`RAMWordWindow w`, `ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`), with no
  extra `q < 2 ^ 32` hypothesis (`fits_fsAnsCap_slice`).
* `fig8HLay3_of_nodes` / `fig8HLay3_of_compSize` (§3): generic `hLay3` from a `QueryR C_R`
  bound (`7 ≤ C_R`), `C_R * N + 4 ≤ 2 ^ 36` and per-phase `compNodes`/`compSize ≤ N`;
  `fsHLay3_of_nodes` specializes it to `fsQC` (`C_R = 7`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow)
open ReductionDsl (CostedReduction Iface atomicFig8Ops atomicSessionOps atomicSig fig8SmCodec
  fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.Interface (compSize)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fits_fsCapNat fsCapNat
  sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB reSampQC sessBaseExtCodeC
  sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Dst fig8FB fig8HB fig8PrimCap
  fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (Fig8SimCert fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8RedGenOK1_fs_opCap fits_sessOpAnsCap
  fsChalAnsA_opCap mkSessQueryCodeOfChal_opCap_queryR sessAnsPred_opCap sessOpAnsCap
  sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)

/-! ## §1. Generic constructor -/

/-- **Generic `Fig8SimCert` constructor** from a `Fig8SimPkg` and the remaining per-reduction
facts (any target interface `I` / answer-fit `WFit`). Per-family wrappers (§2) discharge the
`R₀`-uniform fields. -/
@[expose] def Fig8SimCert.ofPkg {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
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
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish)) :
    Fig8SimCert (n := n) (q := q) (K := K) (decT := decT) hWin WFit hI R₀ where
  Ans := Ans
  qc := qc
  hGen := hGen
  hPrimA := hPrimA
  hChDflt := hChDflt
  hChWFit := hChWFit
  pkg := pkg
  hLay3 := hLay3

/-! ## §2. `FsG` family (`redFSPriv`, `redFSPrivCoin`, `redFSAuth`) -/

/-- `fsAnsCap` is dominated by the `sessionRAMTimeMax_fits_headroom64` left-hand side. -/
theorem fsAnsCap_le_headroom {ℓ w n q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (g₀ : ReductionDsl.FSAEADTag) :
    fsAnsCap ℓ q n g₀ ≤
      2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hn : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have hX : 1 ≤ (w + 1) * (q + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 * n ≤ 2048 * 1 * (n + 1) := by omega
      _ ≤ 2048 * ((w + 1) * (q + 3)) * (n + 1) := by gcongr
      _ = 2048 * (w + 1) * (q + 3) * (n + 1) := by ring
  have hq : 2 ^ 26 ≤ 2 ^ 50 * (q + 2) := by
    have : (2 : ℕ) ^ 26 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by decide)
    nlinarith
  cases g₀ with
  | cs => dsimp only [fsAnsCap]; nlinarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2)]
  | cr =>
      dsimp only [fsAnsCap]
      have : 2 ^ 25 * (fsQ q + 1) ≤ 2 ^ 50 * (q + 2) := by nlinarith
      nlinarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2),
        Nat.zero_le (2048 * (w + 1) * (q + 3) * (n + 1))]
  | tr | ch =>
      dsimp only [fsAnsCap]
      nlinarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2),
        Nat.zero_le (2048 * (w + 1) * (q + 3) * (n + 1))]
  | dl | ij =>
      dsimp only [fsAnsCap]
      nlinarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2)]

/-- `Fits w (fsAnsCap ℓ q n g₀)` from the exact `Fig8Slice` hypotheses (no `q < 2 ^ 32` side
condition). -/
theorem fits_fsAnsCap_slice {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g₀ : ReductionDsl.FSAEADTag) :
    Fits w (fsAnsCap ℓ q n g₀) :=
  lt_of_le_of_lt (fsAnsCap_le_headroom hWin.1 hℓ g₀)
    (sessionRAMTimeMax_fits_headroom64 hWin.1 hW)

/-- `Fits w (fig8PrimCap ℓ)` for `ℓ < 10 ^ 6`, `64 ≤ w`. -/
theorem fits_fig8PrimCap {ℓ w : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (fig8PrimCap ℓ) := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hlt : fig8PrimCap ℓ < 2 ^ 64 := by dsimp only [fig8PrimCap]; omega
  exact lt_of_lt_of_le hlt hpow

/-- Generic `hPrimA` discharge for any `sessAnsPred_opCap hI (sessOpAnsCap ℓ) A_chal`. -/
theorem sessAnsPred_opCap_hPrimA {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x' : _) (y : _)
    (o : SessionPrim.SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g' = some o)
    (hy : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ) A_chal g' x' y := by
  rcases g' with g₁ | (g₂ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]; exact hy
  · dsimp only [sessAnsPred_opCap]
    have ho' : o = .samplePt := by
      rcases g₂ with ⟨s, h⟩
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact Option.some.inj ho.symm
    subst ho'
    exact hy
  · cases ho

/-- The `FsG` answer predicate used by every `redFS*` certificate
(`fsChalAnsA_opCap` at `sessOpAnsCap ℓ`). -/
@[expose] def fsCertAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w n q : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat

/-- **`Fig8SimCert` for an `FsG` (`fsaeadHeaderIface`) reduction** from `RedOps`, a `Fig8SimPkg`
at `fsCertAns` / `fsQC`, and the three layout facts. `WFit` is any answer-fit predicate contained
in `sharedWF_fs Pt ℓ w n q`. -/
@[expose] def fsSimCertOfPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {WFit : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WFit t y → sharedWF_fs Pt ℓ w n q t y)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀)
    (hLay3 :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0
        (fsQC C K Dh encPt encT decT lam w hw0 n q))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish)) :
    Fig8SimCert (n := n) (q := q) (K := K) (decT := decT) hWin WFit (fsaeadHeaderWireBij ℓ Pt)
      R₀ :=
  Fig8SimCert.ofPkg hWin WFit (fsaeadHeaderWireBij ℓ Pt) R₀
    (fsCertAns C K Dh encPt encT decT lam w n q)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8RedGenOK1_fs_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_fig8PrimCap hWin hℓ))
      (fits_fsAnsCap_slice hWin hℓ hW) (fits_fsCapNat (by have := hWin.1; omega)) hLawfulPt
      (ptBitsOf_spec hPtF).2 R₀ hOps)
    (sessAnsPred_opCap_hPrimA (fsaeadHeaderWireBij ℓ Pt) _)
    (fun g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' default
      (sharedWF_fs_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ (le_refl _) x' y (hWF _ y hy))
    pkg hLay3

/-! ## §3. Generic `hLay3` producer (frame-window layout from a per-phase node bound) -/

/-- **Generic `hLay3`** for any `Fig8SimCert`: the three `LayoutOK fig8FB fig8HB fig8Dst
(compReq …)` facts from a `QueryR C_R` bound on the re-sampled query code (`7 ≤ C_R`), a node
budget `N` with `C_R * N + 4 ≤ 2 ^ 36`, and per-phase `compNodes ≤ N` (via
`Fig8AstOps.sess_compReq_le_nodes`). -/
theorem fig8HLay3_of_nodes {ℓ w n C_R N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hC : 7 ≤ C_R) (hN : C_R * N + 4 ≤ 2 ^ 36)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        qc))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hNodes :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
  intro hw0 f E_sess EC_re R_re
  have hI : compNodes R_re.init ≤ N := hNodes.1
  have hH : compNodes R_re.handle ≤ N := hNodes.2.1
  have hF : compNodes R_re.finish ≤ N := hNodes.2.2
  clear hNodes
  have hI' : compReq E_sess EC_re R_re.init ≤ C_R * compNodes R_re.init :=
    sess_compReq_le_nodes hWin.1 hC qc hqc R_re.init
  have hH' : compReq E_sess EC_re R_re.handle ≤ C_R * compNodes R_re.handle :=
    sess_compReq_le_nodes hWin.1 hC qc hqc R_re.handle
  have hF' : compReq E_sess EC_re R_re.finish ≤ C_R * compNodes R_re.finish :=
    sess_compReq_le_nodes hWin.1 hC qc hqc R_re.finish
  have mI := Nat.mul_le_mul_left C_R hI
  have mH := Nat.mul_le_mul_left C_R hH
  have mF := Nat.mul_le_mul_left C_R hF
  have h36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;>
    simp only [fig8FB, fig8HB, fig8Dst] <;> omega


/-- **`hLay3` for an `FsG` reduction** at `fsQC` (`C_R = 7`) from per-phase `compNodes ≤ N`,
`7 * N + 4 ≤ 2 ^ 36`; exactly the `hLay3` argument of `fsSimCertOfPkg`. -/
theorem fsHLay3_of_nodes {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hN : 7 * N + 4 ≤ 2 ^ 36)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hNodes :
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) :=
  fig8HLay3_of_nodes hWin le_rfl hN (fsQC C K Dh encPt encT decT lam w _ n q)
    (mkSessQueryCodeOfChal_opCap_queryR _ (by omega) (fsaeadHeaderWireBij ℓ Pt) _
      (fun _ => by change 1 + 2 ≤ 7; omega))
    R₀ hNodes

/-! ### Satisfiability witnesses for the `2 ^ 36` frame budget

`hN` is free of `w`, `n`, `q`, `qep`. At both regime A (`w = 64`, `n = 2 ^ 20`) and regime B
(`w = 192`, `n = 2 ^ 130`) the word window holds, and the candidate lifted budget
`N = 32 * (2 ^ 24 + 2 ^ 12 * 192)` satisfies `C_R * N + 4 ≤ 2 ^ 36` at the largest query-code
factor in use, `C_R = 32` (`fig8QC`), hence also at `C_R = 7`. These are satisfiability witnesses
only: whether a given field's phases actually satisfy `compNodes ≤ N` is a separate per-field
lemma (see `Fig8RedNodes`). -/


end Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg
