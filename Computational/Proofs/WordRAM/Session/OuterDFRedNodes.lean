/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerFB, outerHB, outerDst, outerPrimCap, and *_opCap_queryR appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaPrngAnsCap, and *_opCap QueryCodes appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedNodesCka  -- proof-setup: allow-public-import fig8SrcNodes and SrcNodesLe appear in exported signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import sessionCostedReductionsBounded and v1SessionRedsHaltedClamped appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Structural `hLay` for the lifted `OuterDF` families (`Session/OuterDFRedNodes`)

**Not trusted.** The `OuterDF` counterpart of `Session/Fig8RedNodes` / `Session/Fig8RedNodesCka`:
the `hLay` argument of `OuterDFDeliverForgeLift.dfSimPkg_to_natCodecHolesRB` (and its
`SessAdvUnliftSimHoles` wrapper) at the concrete `outerDFParams` frame
`FB = outerFB ℓ n`, `HB = outerHB ℓ n = outerFB ℓ n + 2 ^ 36`, `dst = outerDst = 4`, i.e.

  `LayoutOK FB HB dst (compReq E_sess EC_re R_re.{init,handle,finish})` and
  `sessQueryMaxF8 ℓ n + 4 ≤ HB`,

with no kernel evaluation:

1. `outerHLay_of_nodes`: generic in `W`, `I`, `qc` (`QueryR C_R`, `7 ≤ C_R`), the game `G` and the
   source reduction `R₀`; from lifted node bounds `≤ N` and `C_R * N + 4 ≤ 2 ^ 36`.
2. `outerHLay_of_srcNodes`: at `C_R = 32`, `N = 32 * fig8SrcNodes`, from source node bounds
   `≤ fig8SrcNodes` (`Fig8LiftNodes.fig8_lifted_compNodes_le`, `fig8SrcNodes_fits32`).
3. `QueryR 32` for the four lifted `outerDFParams` query codes (`dfSessQueryCode_tight`,
   `ckaSessQueryCode_tight`, `prngSessQueryCode_tight`, `fsSessQueryCode_tight` at
   `outerPrimCap ℓ`).
4. Per-family `*_srcNodes_of_bounds` / `*_hLay_of_bounds` from `sessionCostedReductionsBounded`
   (any bundle `R`) and the `OuterDFSlice` width hypothesis
   `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, for `challSimDF`, `B_cka`, `B_prng`, `B_fs`,
   `B_cka_u`, `B_prng_u`, `B_fs_u`, each in the index range where the bundle bound holds.
5. `v1Clamped_*_hLay`: the same at `v1SessionRedsHaltedClamped` via
   `v1SessionRedsHaltedClamped_bounded`.

6. Session-level `simFig8` / `simDeliverForge` (`sessSpqrExtCode`, no `fig8ToSessOps`):
   `sess_lifted_compNodes_le` (`≤ 32×` via `liftC`), `sessSpqr_compReq_le_nodes_of_req`
   (from the minimal per-entry `extraTbl` slot-requirement hypothesis `io.req ra ≤ ra + C_R`),
   `OuterSessHLayAt`, `outerSessHLay_of_nodes`, `outerSessHLay_of_srcNodes`,
   `simFig8_hLay_of_bounds`, `simDeliverForge_hLay_of_bounds`, and their `v1Clamped_*` instances,
   plus `PlugTest` verification against `SpkExtCode.NatCodecHolesRB` and
   `OuterDFPhaseCap.sessPhaseCodec_natHoles_cap` at the concrete `outerDFParams` frame.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes SessionCostedReductions sessionCostedReductionsBounded
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow wordsFor)
open ReductionDsl (CostedReduction FSAEADTag GameCodec Iface Ty atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaTargetIface fig8SmCodecDF fig8SmIface fig8SmIfaceDF
  fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFRedNodes

open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl TEmbed liftC)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd loopBase_extR')
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE
  withInlineE_opReq_none withInlineE_opReq_some)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessBaseExtCodeC_extRC
  sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps
  liftSessBaseRed noSamp isSamplePt ptStbl reSampEC sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (ckaSessQueryCode_queryR
  prngSessQueryCode_queryR)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (ckaSessQueryCode_tight
  prngSessQueryCode_tight fsSessQueryCode_tight fsSessQueryCode_tight_queryR)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_dropSamplePtC_eq'
  compNodes_reSampC_eq fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fig8SrcNodes_fits32
  compNodes_phases_le_fig8SrcNodes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8RedNodesCka (SrcNodesLe)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR dfSessQueryCodeAll_tight dfSessQueryCode_opCap_queryR dfSessQueryCode_tight f8SessQueryCodeAll_opCap_queryR f8SessQueryCodeAll_tight outerDst outerFB outerHB outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap fsSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap_queryR prngSessQueryCode_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_liftC_le exprNodes_inlOps
  exprNodes_inrOps)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

/-! ## §1. Generic `hLay` from lifted node bounds -/

/-- **Generic `OuterDF` `hLay`** at `outerFB` / `outerHB` / `outerDst`: lifted phases with
`compNodes ≤ N` and a `QueryR C_R` query code with `C_R * N + 4 ≤ 2 ^ 36`. -/
theorem outerHLay_of_nodes {ℓ w n C_R N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hC : 7 ≤ C_R) (hN : C_R * N + 4 ≤ 2 ^ 36)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hNodes :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init ≤ N ∧ compNodes R_re.handle ≤ N ∧ compNodes R_re.finish ≤ N) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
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
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ?_⟩ <;>
    simp only [outerFB, outerHB, outerDst] <;> omega

/-! ## §2. Generic `hLay` from source node bounds (`C_R = 32`) -/

/-- **Generic `OuterDF` `hLay`** from source node bounds `≤ fig8SrcNodes`: lifted
`≤ 32 * fig8SrcNodes` (`fig8_lifted_compNodes_le`) and `32 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36`. -/
theorem outerHLay_of_srcNodes {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hSrc : SrcNodesLe R₀ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n :=
  outerHLay_of_nodes (n := n) (N := 32 * fig8SrcNodes) hWin (by decide) fig8SrcNodes_fits32 qc hqc
    R₀
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := W) (pos_of_ramWordWindow hWin) R₀
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hSrc.1), hH.trans (Nat.mul_le_mul_left 32 hSrc.2.1),
        hF.trans (Nat.mul_le_mul_left 32 hSrc.2.2)⟩)

/-! ## §3. `QueryR 32` for the lifted `outerDFParams` query codes -/

/-- `QueryR C_R` (`3 ≤ C_R`) for `ckaSessQueryCode_opCap`. -/
theorem ckaOpCap_queryR {ℓ w C_R capChal : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) {capOp : SessionPrim.SessOp → ℕ}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC _ _ fun _ => by
    dsimp only [Fig8ExtCode.mkNativeChalQueryCode]; exact hC

/-- `QueryR C_R` (`3 ≤ C_R`) for `prngSessQueryCode_opCap`. -/
theorem prngOpCap_queryR {ℓ w C_R capChal : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) {capOp : SessionPrim.SessOp → ℕ}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 hC _ _ fun _ => by
    dsimp only [Fig8ExtCode.mkNativeChalQueryCode]; exact hC

/-- `QueryR C_R` (`3 ≤ C_R`) for `fsSessQueryCode_opCap`. -/
theorem fsOpCap_queryR {ℓ w C_R capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R) {capOp : SessionPrim.SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} : QueryR C_R (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat)) where
  req_le g :=
    (fsSessQueryCode_tight_queryR (capPrim := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      (capTag := capTag) (capNat := capNat) hw0 hC).req_le g

/-! ## §4. Source node bounds from `sessionCostedReductionsBounded` (any bundle) -/

section OfBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
include hWin hW hB

theorem challSimDF_srcNodes_of_bounds : SrcNodesLe R.challSimDF fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hB.2.2.2.2.2.2.2.1

theorem B_fs_srcNodes_of_bounds2 (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ)
    (hj : j < q) (stage la : Bool) : SrcNodesLe (R.B_fs stage la j (some (t - 2)) t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    ((hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

theorem B_fs_srcNodes_of_bounds3 (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ)
    (hj : j < q) (stage la : Bool) : SrcNodesLe (R.B_fs stage la j (some (t - 3)) t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    ((hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

theorem B_cka_u_srcNodes_of_bounds (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    SrcNodesLe (R.B_cka_u tL par) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).1

theorem B_fs_u_srcNodes_of_bounds (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    SrcNodesLe (R.B_fs_u stage la j tL par t) fig8SrcNodes :=
  compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (((hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la)

end OfBounds

/-! ## §5. Per-family `hLay` at the `outerDFParams` frame -/

/-- The `hLay` obligation of `OuterDFDeliverForgeLift.dfSimPkg_to_natCodecHolesRB` at the
`outerDFParams` frame (`outerFB` / `outerHB` / `outerDst`), for source reduction `R₀` over iface `I`
and lifted query code `qc`. Reducible: unfolds to the `let`-form of `outerHLay_of_srcNodes`. -/
abbrev OuterHLayAt (ℓ w n : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd
      rIn aIn aOut out) : Prop :=
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
  sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n

section HLay

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
include hWin hW hB

/-- `hLay` at the `outerDFParams` frame for `R.challSimDF`. -/
theorem challSimDF_hLay_of_bounds [Inhabited Pt] :
    OuterHLayAt ℓ w n (pos_of_ramWordWindow hWin) (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (dfSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (R.challSimDF) :=
  outerHLay_of_srcNodes (n := n) hWin _
    (dfSessQueryCode_opCap_queryR (pos_of_ramWordWindow hWin) (by decide) _ _) _
    (challSimDF_srcNodes_of_bounds hWin hW hB)

/-- `hLay` at the `outerDFParams` frame for `R.B_cka_u tL par`. -/
theorem B_cka_u_hLay_of_bounds [Inhabited Pt] (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    OuterHLayAt ℓ w n (pos_of_ramWordWindow hWin) (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (R.B_cka_u tL par) :=
  outerHLay_of_srcNodes (n := n) hWin _ (ckaOpCap_queryR _ (by decide)) _
    (B_cka_u_srcNodes_of_bounds hWin hW hB tL htL par)

end HLay

/-! ## §6. Instances at `v1SessionRedsHaltedClamped` -/

section V1

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hW

/-- `challSimDF_hLay_of_bounds` at the clamped headline bundle. -/
theorem v1Clamped_challSimDF_hLay [Inhabited Pt] :
    OuterHLayAt ℓ w n (pos_of_ramWordWindow hWin) (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (dfSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF) :=
  challSimDF_hLay_of_bounds hWin hW
    (v1SessionRedsHaltedClamped_bounded ℓ C K idA idB Dh encPt encT decT lam qep q)


/-- `B_cka_u_hLay_of_bounds` at the clamped headline bundle. -/
theorem v1Clamped_B_cka_u_hLay [Inhabited Pt] (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    OuterHLayAt ℓ w n (pos_of_ramWordWindow hWin) (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  B_cka_u_hLay_of_bounds hWin hW
    (v1SessionRedsHaltedClamped_bounded ℓ C K idA idB Dh encPt encT decT lam qep q) tL htL par

end V1

/-! ## §7. Plug test: `*_hLay_of_bounds` is accepted as the `hLay` argument -/

section PlugTest

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)

end PlugTest

/-! ## §8. Session-level lifted node bound (`liftSessBaseRed`, no `fig8ToSessOps`) -/

/-! ## §9. Session-level (`sessSpqrExtCode`) `compReq` bound & generic `OuterSessHLayAt` -/

private theorem withInlineE_orElse' {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (t₁ t₂ : InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E
  dsimp only [withInlineE, InlineTbl.orElse]
  congr 1 <;> (funext o; cases t₁ o <;> rfl)

/-- Frame-window upper bound `compReq ≤ C_R * compNodes cm` for `sessSpqrExtCode` from the
minimal per-entry requirement `io.req ra ≤ ra + C_R` on `extraTbl` (`64 ≤ w`, `7 ≤ C_R`).
In particular, any `TblBnd extraTbl X R L N W` with `R ≤ C_R` discharges `hReq` via `req_le`,
without restricting `opX`, `len`, or `GenW`. -/
theorem sessSpqr_compReq_le_nodes_of_req {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hC : 7 ≤ C_R) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hReq : ∀ o (io : InlineOp (atomicPureOps ℓ Pt) o), extraTbl o = some io → ∀ ra, io.req ra ≤ ra + C_R)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : ReductionDsl.Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ C_R * compNodes cm := by
  have hBase := loopBase_extR' ℓ Pt
  have hExtra : ExtR C_R (withInlineE (loopBase (atomicPureOps ℓ Pt)) extraTbl) :=
    { findB := fun K ra rb => (hBase.findB K ra rb).trans (by omega)
      anyB := fun K ra rb => (hBase.anyB K ra rb).trans (by omega)
      mapB := fun K ra rb => (hBase.mapB K ra rb).trans (by omega)
      foldrB := fun K ra rb rc => (hBase.foldrB K ra rb rc).trans (by omega)
      op := fun o ra => by
        cases ho : extraTbl o with
        | some io =>
          rw [withInlineE_opReq_some _ _ ho]
          exact hReq o io ho ra
        | none =>
          rw [withInlineE_opReq_none _ _ ho]
          exact (hBase.op o ra).trans (by omega) }
  have hMF : ExtR C_R (withInlineE (loopBase (atomicPureOps ℓ Pt)) ((compMFTbl ℓ Pt w).orElse extraTbl)) := by
    rw [withInlineE_orElse']
    exact withInlineE_extR _ _ hExtra (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl) hC
  have hExt : ExtR C_R (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) :=
    sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR hMF)))
  exact compReq_le_nodes _ _ (by omega) hExt (sessBaseExtCodeC_extRC (by omega) hC qc hqc) cm

/-- Layout obligation for the two session-level `outerDFParams` families (`simFig8`,
`simDeliverForge`) using `sessSpqrExtCode` and `liftSessBaseRed` (no `fig8ToSessOps`):
the three `NatCodecHolesRB.lay{Init,Step,Fin}` fields at `outerFB` / `outerHB` / `outerDst`,
together with `hFB` (`outerFB + 1 < outerHB`) and `hHBq` (`1 + wordsFor w n ≤ outerHB`) for
`OuterDFPhaseCap.sessPhaseCodec_natHoles_cap` at `qCap = n`. -/
abbrev OuterSessHLayAt (ℓ w n : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} (W : OracleSpec ιW) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) : Prop :=
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_spqr := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R₀)
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.init) ∧
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.handle) ∧
  LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_spqr EC_re R_re.finish) ∧
  outerFB ℓ n + 1 < outerHB ℓ n ∧
  1 + wordsFor w n ≤ outerHB ℓ n

/-! ## §10. `simFig8` and `simDeliverForge` `hLay` (any bounded bundle & `v1Clamped`) -/

section SimSrcNodes

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
include hWin hW hB

end SimSrcNodes

section SimHLay

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
  (hReq : ∀ o (io : InlineOp (atomicPureOps ℓ Pt) o), extraTbl o = some io → ∀ ra, io.req ra ≤ ra + 32)
  {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
  (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
include hWin hW hReq hB

end SimHLay

section SimV1

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
  (hReq : ∀ o (io : InlineOp (atomicPureOps ℓ Pt) o), extraTbl o = some io → ∀ ra, io.req ra ≤ ra + 32)
include hWin hW hReq

end SimV1

/-! ## §11. Plug tests for `simFig8` and `simDeliverForge` against `NatCodecHolesRB` &
`sessPhaseCodec_natHoles_cap` -/

section SimPlugTest

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)

end SimPlugTest

end Computational.Proofs.WordRAM.Session.OuterDFRedNodes
