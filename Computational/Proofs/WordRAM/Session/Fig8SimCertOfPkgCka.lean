/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import Fig8SimCert.ofPkg, fits_fig8PrimCap and Fig8SimCert appear in public signatures and exposed bodies
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import ckaQC and prngQC appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij and prngWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap, prngChalAnsA_opCap, ckaPrngAnsCap, and sessOpAnsCap appear in public signatures
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `Fig8SimCert` for the `CkaG` / `PrngG` families (`Session/Fig8SimCertOfPkgCka`, C7C)

**Not trusted.** The `CkaG` (`ckaTargetIface`: `redCKAAuth`, `redCKAPriv`, `redCKAPrivU`) and
`PrngG` (`prngTargetIface`: `redPRNGAuth`, `redPRNGPriv`) counterparts of C7B's
`Fig8SimCertOfPkg.fsSimCertOfPkg`, built on the generic `Fig8SimCert.ofPkg`:

* `Ans := sessWireAnsA hI (fig8PrimCap ℓ)` with `hI := ckaWireBij ℓ Pt` / `prngWireBij ℓ Pt`, and
  `qc := ckaQC … w hw0` / `prngQC … w hw0` (the SC3 Regime-B locks in `Fig8RedParamsInst`).
* `hGen` comes from `fig8RedGenOK1_cka_tight` / `fig8RedGenOK1_prng_tight`, using `RedOps`.
* `hPrimA` holds definitionally, since `fig8PrimCap ℓ = 18 * ℓ + 2 ^ 23`.
* `ckaHLay3_of_nodes` / `prngHLay3_of_nodes` (§3): the `hLay3` argument from per-phase
  `compNodes ≤ N` (`7 * N + 4 ≤ 2 ^ 36`), via C7B's `fig8HLay3_of_nodes` at `C_R = 7` and
  `ckaQC_queryR` / `prngQC_queryR` (the tight codes share `rQ` with `ckaSessQueryCode` /
  `prngSessQueryCode`).
* `hChDflt` and `hChWFit` hold for **every** challenger answer, by the answer-length lemmas
  `cka_sessWireAnsA_chal` / `prng_sessWireAnsA_chal`. Every `CkaG` / `PrngG` range value encodes
  in at most `2 ^ 17 ≤ fig8PrimCap ℓ` bits (`SessLiftSOK.cka_range_bits_le` /
  `prng_range_bits_le`). So `WFit` is arbitrary and needs no `sharedWF` containment.

The caller supplies only `hOps`, `pkg` and `hLay3`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8G PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMWordWindow)
open ReductionDsl (CostedReduction atomicFig8Ops atomicSig ckaTargetIface fig8SmCodec
  prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryR)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB reSampQC
  sessBaseExtCodeC sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Dst fig8FB fig8HB
  fig8PrimCap fig8XF fig8XI fig8XS prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (Fig8SimCert fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fig8HLay3_of_nodes fits_fig8PrimCap
  sessAnsPred_opCap_hPrimA)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  cka_chalAns_opCap fig8RedGenOK1_cka_opCap fig8RedGenOK1_prng_opCap fits_ckaPrngAnsCap
  fits_sessOpAnsCap mkSessQueryCodeOfChal_opCap_queryR prngChalAnsA_opCap prng_chalAns_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (cka_range_bits_le prng_range_bits_le)

/-! ## §1. Answer-length lemmas (every challenger answer) -/


/-- **`CkaG` answer length**: every challenger answer `ckaWireBij.ansBack g₀ x y` satisfies
`sessWireAnsA (ckaWireBij ℓ Pt) cap` for `2 ^ 17 ≤ cap` (`Pt` encodes in `≤ 512` bits). -/
theorem cka_sessWireAnsA_chal {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap : 2 ^ 17 ≤ cap)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₀ : (ckaTargetIface ℓ Pt).Tag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote)
    (y : (CkaG Pt).Range ((ckaWireBij ℓ Pt).toQ g₀ x)) :
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (ckaWireBij ℓ Pt) cap (.inr (.inr g₀)) x
      ((ckaWireBij ℓ Pt).ansBack g₀ x y) := by
  change ((OracleRangeCodec.codec (G := CkaG Pt) _).encode
    ((ckaWireBij ℓ Pt).ansFwd g₀ x ((ckaWireBij ℓ Pt).ansBack g₀ x y))).length ≤ cap
  rw [(ckaWireBij ℓ Pt).fwd_back g₀ x y]
  exact (cka_range_bits_le hPt _ y).trans hcap

/-- **`PrngG` answer length**: every challenger answer `prngWireBij.ansBack g₀ x y` satisfies
`sessWireAnsA (prngWireBij ℓ Pt) cap` for `2 ^ 17 ≤ cap`. -/
theorem prng_sessWireAnsA_chal {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hcap : 2 ^ 17 ≤ cap)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₀ : (prngTargetIface ℓ Pt).Tag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote)
    (y : (PrngG Pt).Range ((prngWireBij ℓ Pt).toQ g₀ x)) :
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (prngWireBij ℓ Pt) cap (.inr (.inr g₀)) x
      ((prngWireBij ℓ Pt).ansBack g₀ x y) := by
  change ((OracleRangeCodec.codec (G := PrngG Pt) _).encode
    ((prngWireBij ℓ Pt).ansFwd g₀ x ((prngWireBij ℓ Pt).ansBack g₀ x y))).length ≤ cap
  rw [(prngWireBij ℓ Pt).fwd_back g₀ x y]
  exact (prng_range_bits_le _ y).trans hcap

/-! ## §2. Certificates -/

/-- The `CkaG` answer predicate used by every `redCKA*` certificate
(`ckaChalAnsA_opCap` at `sessOpAnsCap ℓ` and `ckaPrngAnsCap = 2048`). -/
@[expose] def ckaCertAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap

/-- The `PrngG` answer predicate used by every `redPRNG*` certificate
(`prngChalAnsA_opCap` at `sessOpAnsCap ℓ` and `ckaPrngAnsCap = 2048`). -/
@[expose] def prngCertAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap

/-- **`Fig8SimCert` for a `CkaG` (`ckaTargetIface`) reduction**, built from `RedOps`, a
`Fig8SimPkg` at `ckaCertAns` / `ckaQC`, and the three layout facts. `WFit` is arbitrary. -/
@[expose] def ckaSimCertOfPkg {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WFit : ∀ t : (CkaG Pt).Domain, (CkaG Pt).Range t → Prop)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀)
    (hLay3 :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0
        (ckaQC C K Dh encPt encT decT lam w hw0))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish)) :
    Fig8SimCert (n := n) (q := q) (K := K) (decT := decT) hWin WFit (ckaWireBij ℓ Pt) R₀ :=
  Fig8SimCertOfPkg.Fig8SimCert.ofPkg hWin WFit (ckaWireBij ℓ Pt) R₀
    (ckaCertAns C K Dh encPt encT decT lam)
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fig8RedGenOK1_cka_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_fig8PrimCap hWin hℓ))
      (fits_ckaPrngAnsCap hWin.1) hLawfulPt (ptBitsOf_spec hPtF).2 R₀ hOps)
    (sessAnsPred_opCap_hPrimA (ckaWireBij ℓ Pt) _)
    (fun g₀ x' => cka_chalAns_opCap
      (fun p => ((ptBitsOf_spec hPtF).2 p).trans_le (ptBitsOf_spec hPtF).1)
      (sessOpAnsCap ℓ) g₀ x' default)
    (fun g₀ x' y _ => cka_chalAns_opCap
      (fun p => ((ptBitsOf_spec hPtF).2 p).trans_le (ptBitsOf_spec hPtF).1)
      (sessOpAnsCap ℓ) g₀ x' y)
    pkg hLay3

/-- **`Fig8SimCert` for a `PrngG` (`prngTargetIface`) reduction**, built from `RedOps`, a
`Fig8SimPkg` at `prngCertAns` / `prngQC`, and the three layout facts. `WFit` is arbitrary. -/
@[expose] def prngSimCertOfPkg {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WFit : ∀ t : (PrngG Pt).Domain, (PrngG Pt).Range t → Prop)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF R₀)
    (hLay3 :
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0
        (prngQC C K Dh encPt encT decT lam w hw0))
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish)) :
    Fig8SimCert (n := n) (q := q) (K := K) (decT := decT) hWin WFit (prngWireBij ℓ Pt) R₀ :=
  Fig8SimCertOfPkg.Fig8SimCert.ofPkg hWin WFit (prngWireBij ℓ Pt) R₀
    (prngCertAns C K Dh encPt encT decT lam)
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fig8RedGenOK1_prng_opCap hWin.1 hWin.2 (fits_sessOpAnsCap (fits_fig8PrimCap hWin hℓ))
      (fits_ckaPrngAnsCap hWin.1) hLawfulPt (ptBitsOf_spec hPtF).2 R₀ hOps)
    (sessAnsPred_opCap_hPrimA (prngWireBij ℓ Pt) _)
    (fun g₀ x' => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' default)
    (fun g₀ x' y _ => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' y)
    pkg hLay3

/-! ## §3. `QueryR` and `hLay3` at `ckaQC` / `prngQC` -/

/-- `QueryR C_R` (`3 ≤ C_R`) for the re-sampled `ckaQC`. -/
theorem ckaQC_queryR {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (ckaQC C K Dh encPt encT decT lam w hw0)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC (ckaWireBij ℓ Pt) _
    (fun _ => by change 1 + 2 ≤ C_R; omega)

/-- `QueryR C_R` (`3 ≤ C_R`) for the re-sampled `prngQC`. -/
theorem prngQC_queryR {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (prngQC C K Dh encPt encT decT lam w hw0)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC (prngWireBij ℓ Pt) _
    (fun _ => by change 1 + 2 ≤ C_R; omega)

/-- **`hLay3` for a `CkaG` reduction** at `ckaQC` (`C_R = 7`) from per-phase `compNodes ≤ N`,
`7 * N + 4 ≤ 2 ^ 36`. This is exactly the `hLay3` argument of `ckaSimCertOfPkg`. -/
theorem ckaHLay3_of_nodes {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hN : 7 * N + 4 ≤ 2 ^ 36)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hNodes :
      let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (ckaQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) :=
  fig8HLay3_of_nodes hWin le_rfl hN (ckaQC C K Dh encPt encT decT lam w _)
    (ckaQC_queryR _ (by omega)) R₀ hNodes

/-- **`hLay3` for a `PrngG` reduction** at `prngQC` (`C_R = 7`) from per-phase `compNodes ≤ N`,
`7 * N + 4 ≤ 2 ^ 36`. This is exactly the `hLay3` argument of `prngSimCertOfPkg`. -/
theorem prngHLay3_of_nodes {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hN : 7 * N + 4 ≤ 2 ^ 36)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hNodes :
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (prngQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) :=
  fig8HLay3_of_nodes hWin le_rfl hN (prngQC C K Dh encPt encT decT lam w _)
    (prngQC_queryR _ (by omega)) R₀ hNodes

end Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
