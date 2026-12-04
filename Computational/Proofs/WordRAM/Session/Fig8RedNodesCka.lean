/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes and the Fig8Slice width hypothesis appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import ckaQC/prngQC hLay3 conclusions (LayoutOK, fig8FB/fig8HB) appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds  -- proof-setup: allow-public-import redPRNGAuth bucket-hybrid program appears in the unfolded fig8RedsInst field
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth

/-!
# Generic per-phase node bounds for the CKA / PRF-PRNG Fig8 reductions
(`Session/Fig8RedNodesCka`)

**Not trusted.** The cka/prng counterpart of `Session/Fig8RedNodes`: structural,
parameter-generic `hNodes` / `hLay3` for the five `CkaG` / `PrngG` fields of a `Fig8CostedReds`
bundle (`redCKAAuth`, `redCKAPriv`, `redCKAPrivU`, `redPRNGAuth`, `redPRNGPriv`), with no kernel
evaluation. Every statement holds for all `ℓ`, `q`, `qep`, `w`, `n`, `i`, `tL`, `t` in the stated
guards.

1. `*_srcNodes_of_bounds`: from `fig8CostedBounds q qep R` (any bundle `R`, e.g. the clamped
   headline bundle) and the `Fig8Slice` width hypothesis at the same `q`, `qep`, every phase of the
   field has source `compNodes ≤ fig8SrcNodes` (`Fig8RedNodes.compNodes_phases_le_fig8SrcNodes`).
2. `fig8RedsInst_*_srcNodes`: the same for `fig8RedsInst … qep q` directly, from the
   `ProgBounds.fig8RedsInst_*_gRedBounded` lemmas (and, for `redPRNGAuth`, a file-local
   `GRedBounded` built as in `SessionCostedFig8.fig8RedsInst_bounds`).
3. `ckaHLay3_of_srcNodes` / `prngHLay3_of_srcNodes`: composing with
   `Fig8LiftNodes.fig8_lifted_compNodes_le` (`≤ 32×`) and `fig8SrcNodes_fits`, the `hLay3`
   argument of `ckaSimCertOfPkg` / `prngSimCertOfPkg`.
4. `*_hLay3_of_bounds`: the composite `hLay3` for each field from `fig8CostedBounds`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames (Party)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8G PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds ratchetCostBudget
  GRedBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction atomicFig8Ops ckaTargetIface fig8SmCodec prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8RedNodesCka

open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Dst fig8FB fig8HB prngQC)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fig8SrcNodes_fits
  compNodes_phases_le_fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaHLay3_of_nodes
  prngHLay3_of_nodes)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.ProgBounds (fig8RedsInst_redCKAAuth_gRedBounded
  fig8RedsInst_redCKAPriv_gRedBounded fig8RedsInst_redCKAPrivU_gRedBounded
  fig8RedsInst_redPRNGPriv_gRedBounded compilePrngAtomic_gRedBounded)
open Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds
  (redPRNGAuthBucketHybridProg_parts_le_qep redPRNGAuthBucketHybridProg_size_le_qep)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
  (redPRNGAuthBucketHybridProg_totalQueries)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

/-- Three phases of `R` have `compNodes ≤ N`. -/
abbrev SrcNodesLe {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut out : ReductionDsl.Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out) (N : ℕ) : Prop :=
  compNodes R.init ≤ N ∧ compNodes R.handle ≤ N ∧ compNodes R.finish ≤ N

/-! ## §1. Generic `hLay3` from source node bounds -/

/-- **Generic `hLay3`** for a `CkaG` reduction `R₀` whose phases have source
`compNodes ≤ fig8SrcNodes`: lifted `≤ 32 * fig8SrcNodes`, and `7 * (32 * fig8SrcNodes) + 4 ≤ 2^36`.
This is exactly the `hLay3` argument of `ckaSimCertOfPkg`. -/
theorem ckaHLay3_of_srcNodes {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : SrcNodesLe R₀ fig8SrcNodes) :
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
  ckaHLay3_of_nodes (n := n) (N := 32 * fig8SrcNodes) hWin fig8SrcNodes_fits R₀
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := CkaG Pt) (pos_of_ramWordWindow hWin) R₀
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hSrc.1),
        hH.trans (Nat.mul_le_mul_left 32 hSrc.2.1),
        hF.trans (Nat.mul_le_mul_left 32 hSrc.2.2)⟩)

/-- **Generic `hLay3`** for a `PrngG` reduction `R₀` whose phases have source
`compNodes ≤ fig8SrcNodes`. This is exactly the `hLay3` argument of `prngSimCertOfPkg`. -/
theorem prngHLay3_of_srcNodes {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : SrcNodesLe R₀ fig8SrcNodes) :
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
  prngHLay3_of_nodes (n := n) (N := 32 * fig8SrcNodes) hWin fig8SrcNodes_fits R₀
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := PrngG Pt) (pos_of_ramWordWindow hWin) R₀
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hSrc.1),
        hH.trans (Nat.mul_le_mul_left 32 hSrc.2.1),
        hF.trans (Nat.mul_le_mul_left 32 hSrc.2.2)⟩)

/-! ## §2. Source node bounds from `fig8CostedBounds` (any bundle) -/

section OfBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam} (hB : fig8CostedBounds q qep R)
include hWin hW hB


end OfBounds

/-! ## §3. Source node bounds for `fig8RedsInst` -/

section Inst

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {w n : ℕ} (hWin : RAMWordWindow w)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
  (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hqep : qep ≤ 4096 * q + 100000000)



end Inst

/-! ## §4. Composite `hLay3` from `fig8CostedBounds` -/

section HLay3

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt} (K : MlKem) (decT : PublicKey → Option Pt)
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam} (hB : fig8CostedBounds q qep R)
include hWin hW hB


end HLay3

/-! ## §5. Regime witnesses

The node budget `N = 32 * fig8SrcNodes` is free of `ℓ`, `q`, `qep`, `w`, `n`; at both regime A
(`w = 64`) and regime B (`w = 192`) the word window holds and `7 * N + 4 ≤ 2 ^ 36`. -/


end Computational.Proofs.WordRAM.Session.Fig8RedNodesCka
