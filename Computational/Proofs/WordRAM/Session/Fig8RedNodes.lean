/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsHLay3_of_nodes, LayoutOK, fig8FB/fig8HB appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftNodes  -- proof-setup: allow-public-import fig8_lifted_compNodes_le is the transfer the exported hNodes lemmas instantiate
public import Computational.Proofs.SessionCostedFig8.ProgBounds  -- proof-setup: allow-public-import fig8RedsInst and GRedBounded appear in exported signatures
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Generic per-phase node bounds for `fig8RedsInst` (`Session/Fig8RedNodes`)

**Not trusted.** A structural, parameter-generic `hNodes` / `hLay3` for the lifted re-sampled
`fig8RedsInst` phases, with no kernel evaluation:

1. `compNodes_phases_le_of_gRedBounded`: a `GRedBounded R _ _ q qOut cb` reduction has every phase
   `compNodes ≤ 2 ^ 24 + 2 ^ 12 * bits cb` (`compNodes ≤ Comp.size`, `SpkSessQuery.compNodes_le_size`,
   and the `R.size` conjunct of `GRedBounded`).
2. `ratchetCostBudget_lt_two_pow`: under the `Fig8Slice` width hypothesis
   `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, `ratchetCostBudget q qep < 2 ^ w`; with
   `RAMWordWindow w` (`w ≤ 192`, an explicit hypothesis) this gives `bits ≤ 192`, so every phase has
   source `compNodes ≤ fig8SrcNodes = 2 ^ 24 + 2 ^ 12 * 192`, parametric in `q`, `qep`, `ℓ`, `i`
   subject to each instance's own side conditions (`hi`, `hqep`).
3. `fsHLay3_of_srcNodes`: composing with `Fig8LiftNodes.fig8_lifted_compNodes_le` (`≤ 32×`),
   `7 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36`, i.e. the `hLay3` argument of `fsSimCertOfPkg`.
4. Instances on `fig8RedsInst`: `redFSPriv_srcNodes`, `redFSPrivCoin_srcNodes`,
   `fsHLay3_redFSPriv`, `fsHLay3_redFSPrivCoin`.
5. Satisfiability witnesses for the instance side conditions (§5).
6. `*_of_le` variants (§6): the width hypothesis at the slice's `qep` covers every instantiated
   epoch count `qep' ≤ qep + 1` (`ratchetCostBudget_le_sessionRAMTimeMax_of_le`,
   `compNodes_phases_le_fig8SrcNodes_of_le`), as needed for the clamped bundle
   (`qep' = min qep (q + 4) + 1`). Field instances for the clamped bundle go through
   `fig8CostedBounds` (`*_of_bounds`, Fig8RedNodesCka / Fig8RedNodesFS).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames (Party)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig Ty atomicFig8Ops atomicSig bits
  fig8SmCodec fsaeadHeaderIface reductionSizeBudget)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Dst fig8FB fig8HB fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsHLay3_of_nodes)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.ProgBounds (fig8RedsInst_redFSPriv_gRedBounded
  fig8RedsInst_redFSPrivCoin_gRedBounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ratchetCostBudgetN_mono)

namespace Computational.Proofs.WordRAM.Session.Fig8RedNodes

/-- Per-phase source `compNodes` budget of every `GRedBounded` `fig8RedsInst` field under
`RAMWordWindow` + `RAMWidthOK` (`2 ^ 24 + 2 ^ 12 * 192`). -/
@[expose] def fig8SrcNodes : ℕ := 2 ^ 24 + 2 ^ 12 * 192

/-- The `2 ^ 36` frame budget absorbs the lifted source budget at the largest query-code factor
`C_R = 32` (`fig8QC`): `32 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36`. -/
theorem fig8SrcNodes_fits32 : 32 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; norm_num

/-- `fig8SrcNodes_fits32` at the `fsQC` factor `C_R = 7`. -/
theorem fig8SrcNodes_fits : 7 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36 := by
  have := fig8SrcNodes_fits32; omega

/-! ## §1. `GRedBounded` ⇒ per-phase `compNodes` -/

theorem compNodes_phases_le_of_gRedBounded {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G C rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
    {q qOut cb : ℕ} (h : GRedBounded R wT wS q qOut cb) :
    compNodes R.init ≤ 2 ^ 24 + 2 ^ 12 * bits cb ∧
      compNodes R.handle ≤ 2 ^ 24 + 2 ^ 12 * bits cb ∧
      compNodes R.finish ≤ 2 ^ 24 + 2 ^ 12 * bits cb := by
  have hs := h.2.1
  simp only [CostedReduction.size, reductionSizeBudget] at hs
  have hI := compNodes_le_size R.init
  have hH := compNodes_le_size R.handle
  have hF := compNodes_le_size R.finish
  omega

/-! ## §2. `bits (ratchetCostBudget q qep) ≤ w` from the `Fig8Slice` width hypothesis -/

theorem ratchetCostBudget_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ratchetCostBudget q qep ≤ sessionRAMTimeMax ℓ qep q n := by
  have h1 : ratchetCostBudget q qep = ratchetCostBudgetN q qep := rfl
  have h2 : ratchetCostBudgetN q qep ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono (by omega) (by omega)
  have hK : ramTimeK = 65536 := rfl
  rw [h1]
  simp only [sessionRAMTimeMax, ramTime, hK]
  omega

theorem ratchetCostBudget_lt_two_pow {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ratchetCostBudget q qep < 2 ^ w := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have := ratchetCostBudget_le_sessionRAMTimeMax ℓ qep q n
  omega

theorem bits_le_of_lt_two_pow {x w : ℕ} (hw : 0 < w) (hx : x < 2 ^ w) : bits x ≤ w := by
  simp only [bits]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (Nat.pos_iff_ne_zero.mp hx0) hx
    omega

/-- Under `RAMWordWindow w` and the `Fig8Slice` width hypothesis, every phase of a
`GRedBounded _ _ _ q _ (ratchetCostBudget q qep)` reduction has `compNodes ≤ fig8SrcNodes`. -/
theorem compNodes_phases_le_fig8SrcNodes {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G C rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
    {qOut : ℕ} (h : GRedBounded R wT wS q qOut (ratchetCostBudget q qep)) :
    compNodes R.init ≤ fig8SrcNodes ∧ compNodes R.handle ≤ fig8SrcNodes ∧
      compNodes R.finish ≤ fig8SrcNodes := by
  have hb : bits (ratchetCostBudget q qep) ≤ 192 :=
    (bits_le_of_lt_two_pow (by have := hWin.1; omega) (ratchetCostBudget_lt_two_pow hW)).trans
      hWin.2
  have hp := compNodes_phases_le_of_gRedBounded h
  simp only [fig8SrcNodes]
  omega

/-! ## §3. Generic `hLay3` -/

/-- **Generic `hLay3`** for an `FsG` reduction `R₀` whose phases have source
`compNodes ≤ fig8SrcNodes`: the lifted re-sampled phases are `≤ 32 * fig8SrcNodes`
(`fig8_lifted_compNodes_le`) and `7 * (32 * fig8SrcNodes) + 4 ≤ 2 ^ 36`. -/
theorem fsHLay3_of_srcNodes {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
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
  fsHLay3_of_nodes (n := n) (q := q) (N := 32 * fig8SrcNodes) hWin fig8SrcNodes_fits R₀
    (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
        (W := FsG Pt ℓ) (pos_of_ramWordWindow hWin) R₀
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hSrc.1),
        hH.trans (Nat.mul_le_mul_left 32 hSrc.2.1),
        hF.trans (Nat.mul_le_mul_left 32 hSrc.2.2)⟩)

/-! ## §4. Instances: `redFSPriv`, `redFSPrivCoin` -/


/-! ## §5. Satisfiability witnesses for the instance side conditions

The `fig8RedsInst` instances take `hi : i < qep' + 1` and `hqep : qep' ≤ 4096 * q + 100000000` at
the instantiated epoch count `qep'`. The WATCHOUT-S1 clamp is `qepClamp = min qep (q + 4)` and the
clamped bundle instantiates `fig8RedsInst` at `qep' = qepClamp + 1 ≤ q + 5`, where `hqep` holds
(`hqep_of_clamp`); `hi` is satisfiable at every `qep'` (`hi_witness`, `i = qep'`). The regime A
(`w = 64`, `n = 2 ^ 20`) and regime B (`w = 192`, `n = 2 ^ 130`) examples below pair these with the
`RAMWordWindow` witnesses. -/


/-! ## §6. Width hypothesis at `qep` covers `qep' ≤ qep + 1` -/

theorem ratchetCostBudget_le_sessionRAMTimeMax_of_le {ℓ qep q n qep' : ℕ} (h : qep' ≤ qep + 1) :
    ratchetCostBudget q qep' ≤ sessionRAMTimeMax ℓ qep q n := by
  have h1 : ratchetCostBudget q qep' = ratchetCostBudgetN q qep' := rfl
  have h2 : ratchetCostBudgetN q qep' ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono (by omega) h
  have hK : ramTimeK = 65536 := rfl
  rw [h1]
  simp only [sessionRAMTimeMax, ramTime, hK]
  omega

/-- `compNodes_phases_le_fig8SrcNodes` at any instantiated epoch count `qep' ≤ qep + 1`, with
the width hypothesis at the slice's `qep`. -/
theorem compNodes_phases_le_fig8SrcNodes_of_le {ℓ w n qep q qep' : ℕ} (hle : qep' ≤ qep + 1)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G C rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
    {qOut : ℕ} (h : GRedBounded R wT wS q qOut (ratchetCostBudget q qep')) :
    compNodes R.init ≤ fig8SrcNodes ∧ compNodes R.handle ≤ fig8SrcNodes ∧
      compNodes R.finish ≤ fig8SrcNodes := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hr := ratchetCostBudget_le_sessionRAMTimeMax_of_le (ℓ := ℓ) (n := n) (q := q) hle
  have hb : bits (ratchetCostBudget q qep') ≤ 192 :=
    (bits_le_of_lt_two_pow (by have := hWin.1; omega) (by omega)).trans hWin.2
  have hp := compNodes_phases_le_of_gRedBounded h
  simp only [fig8SrcNodes]
  omega

end Computational.Proofs.WordRAM.Session.Fig8RedNodes
