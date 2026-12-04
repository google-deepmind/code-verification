/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes, fsHLay3_of_srcNodes and the Fig8Slice width hypothesis appear in exported signatures
public import Computational.Proofs.SessionCostedFig8  -- proof-setup: allow-public-import fig8RedsInst_bounds (fig8CostedBounds of fig8RedsInst) is the source of the exported instances
import Computational.Proofs.WordRAM.Session.Fig8WireBij

/-!
# Per-phase node bounds and `hLay3` for `challSim`, `privRedB`, `redFSAuth`
(`Session/Fig8RedNodesSim`)

**Not trusted.** Structural, parameter-generic, with no kernel evaluation:

1. `fig8HLay3_of_srcNodes`: a `Fig8G` / `fig8SmIface` reduction with source phases
   `compNodes ≤ fig8SrcNodes` satisfies the `hLay3` argument at `fig8QC` (`C_R = 32`,
   `f8SessQueryCode_tight_queryR`), via `Fig8LiftNodes.fig8_lifted_compNodes_le` (`≤ 32×`) and
   `Fig8RedNodes.fig8SrcNodes_fits32` (`32 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36`).
2. `*_srcNodes_of_bounds`, `*_hLay3_of_bounds`: for any bundle `R` with `fig8CostedBounds q qep R`
   (e.g. `fig8RedsInst`, or the clamped bundle via `SessionCostedHalt.clampFig8CostedReds_bounds`),
   for `challSim`, `privRedB i` (`fig8QC`) and `redFSAuth stage la j tL t` (`fsQC`). Each takes
   exactly the side conditions of the corresponding `fig8CostedBounds` conjunct.
3. `fig8RedsInst_*_hLay3`: the instances at `fig8RedsInst … qep q`, from
   `CryptoVerification.LibsignalSession.fig8RedsInst_bounds` (side condition
   `hqep : qep ≤ 4096 * q + 100000000`; see `Fig8RedNodes.hqep_of_clamp` for its satisfiability).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames (Party)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds fig8RedsInst_bounds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction atomicFig8Ops fig8SmCodec fig8SmIface fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.Fig8RedNodesSim

open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Dst fig8FB fig8HB fig8QC fsQC)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes fig8SrcNodes_fits32
  compNodes_phases_le_fig8SrcNodes fsHLay3_of_srcNodes)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fig8HLay3_of_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (f8ChalQC_at f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35
  mkSessQueryCodeOfChal_opCap_queryR)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

/-! ## §1. Generic `hLay3` at `fig8QC` (`C_R = 32`) -/

/-- **Generic `hLay3`** for a `Fig8G` / `fig8SmIface` reduction `R₀` whose phases have source
`compNodes ≤ fig8SrcNodes`: lifted `≤ 32 * fig8SrcNodes`, and
`32 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36` (`fig8QC` has `C_R = 32`). -/
theorem fig8HLay3_of_srcNodes {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0
      (fig8QC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R₀))
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) :=
  fig8HLay3_of_nodes (n := n) (C_R := 32) (N := 32 * fig8SrcNodes) hWin (by omega)
    fig8SrcNodes_fits32 (fig8QC C K Dh encPt encT decT lam w _ n q)
    (mkSessQueryCodeOfChal_opCap_queryR (pos_of_ramWordWindow hWin) (by omega)
      (fig8SmWireBij ℓ Pt) _ fun g₀ => by
        have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
          (pos_of_ramWordWindow hWin) (fig8AnsCap ℓ q n) g₀
        have heq : (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
            (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ =
            (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
              (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ := by
          cases g₀ <;> rfl
        omega) R₀
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := Fig8G Pt ℓ) (pos_of_ramWordWindow hWin) R₀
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

/-! ## §3. Composite `hLay3` from `fig8CostedBounds` -/

section HLay3

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {ℓ : ℕ} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt} (K : MlKem) (decT : PublicKey → Option Pt)
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  {R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam} (hB : fig8CostedBounds q qep R)
include hWin hW hB



end HLay3

/-! ## §4. Instances on `fig8RedsInst` -/

section Inst

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
  (codec : SignalMessageProtoCodec) {ℓ : ℕ} (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (K : MlKem) (decT : PublicKey → Option Pt)
  {w n qep q : ℕ} (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hqep : qep ≤ 4096 * q + 100000000)
include hWin hW hqep



end Inst

end Computational.Proofs.WordRAM.Session.Fig8RedNodesSim
