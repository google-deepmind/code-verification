/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8PhaseCostCap, liftSessBaseRed and the Fig8 reduction families appear in public signatures
public import Computational.Proofs.SessionCostedFig8.ProgBounds  -- proof-setup: allow-public-import compCostW / fig8AtomicStepBound and the compile*Atomic wrappers appear in public signatures
public import Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds  -- proof-setup: allow-public-import redPRNGAuthBucketHybridProg_parts_le_qep
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import clampFig8CostedReds / dummyFig8CostedReds appear in public signatures
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Per-phase static cost bound `hCost` for the Fig8 reductions (`Session/Fig8PhaseCost`, C7C)

**Not trusted.** `Fig8SimAssembler.fig8Sim_of_cert` needs, for each Fig8 reduction `R₀`, the
per-phase bound

  `(reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))).{init,handle,finish}.cost ≤
    fig8PhaseCostCap q = 2 ^ 40 * (q + 2)`.

This file proves it with **no `qep`/`tL`/`i`/`t` dependence** in the cap (SAUD-1 watch), via:

* `§1` generic: `reSampR` and `inlOpsC` preserve phase cost, `dropSamplePtC` preserves it, and
  `liftC` multiplies it by at most `20` (`fig8_hCost_of_phaseLe`);
* `§2` per-wrapper: `compile{Sm,Cka,Prng,Fs}Atomic R` has every phase `≤ fig8AtomicStepBound q qep`
  from the existing `*_parts_le` weighted-cost lemmas (`compilePureAuxRed_phaseLe`, `guardRed`);
* `§3` per field of `fig8RedsInst` (all fields except the Multi-FS router `redFSAuth`);
* `§4` the epoch clamp: every field of `(v1SessionRedsHaltedClamped … qep q).fig8` (again except
  `redFSAuth`) has phases `≤ fig8SrcCap q = fig8AtomicStepBound q (q + 5)` for **every** `qep`
  (dummy branches included), and `20 * fig8SrcCap q ≤ 2 ^ 40 * (q + 2)` once `q < 2 ^ 192`
  (`twenty_fig8SrcCap_le`). `fig8_hCost_of_srcCap` packages this as the `hCost` conclusion.

**Open:** `redFSAuth` (`compileFsMultiAtomic`, router #47) is not covered here.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open SessionPrim (sessPrimSpec)
open ReductionDsl (Sig Ty Ops Iface GameCodec Expr Comp CostedReduction atomicFig8Ops
  atomicSessionOps atomicSig bits)

namespace Computational.Proofs.WordRAM.Session.Fig8PhaseCost

open Computational.Proofs.ReductionDsl.OpQuery (liftC liftC_cost_le liftRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters compCostW
  compilePureAuxRed compilePureAuxComp_cost_le callAdaptR_cost)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR cost_reSampC)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsC inlOpsC_cost inlOpsRed
  liftSessBaseRed dropSamplePtC_cost sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  postLe_sessTblL)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PhaseCostCap)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  ckaOpMacro_cost_le)
open Computational.Proofs.SessionCostedFig8.BucketPRNGProgBounds
  (redPRNGAuthBucketHybridProg_parts_le_qep)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle ckaSampMacro
  compileCkaAtomic compileFsAtomic compilePrngAtomic compileSmAtomic fig8AdaptQ_cost
  fig8AdaptR_cost fig8CkaOpsShallow fig8RedsInst fig8SmOpsShallow fig8SplitIn_cost fsPureAuxBundle
  fsSampMacro prngPureAuxBundle prngSampMacro smOpMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.ProgBounds (challSimProg_parts_le
  privRedBProg_parts_le redCKAAuthBucketProg_parts_le redCKAPrivUProg_parts_le
  redFSPrivUniCoinProg_parts_le redFSPrivUniProg_parts_le)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt dummyFig8SmRed
  dummyFig8CostedReds)
open CryptoVerification.E2E (v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_fig8 idsOf)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (smOpC smSampC smQueryC ckaOpC ckaSampC
  ckaQueryC prngQueryC fsQueryC)

/-! ## §0. Per-phase predicate -/

/-- All three phases of `R` have static cost `≤ X`. -/
@[expose] def PhaseLe {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out) (X : ℕ) : Prop :=
  R.init.cost ≤ X ∧ R.handle.cost ≤ X ∧ R.finish.cost ≤ X

theorem PhaseLe.mono {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G C rIn aIn aOut out} {X Y : ℕ} (h : PhaseLe R X) (hXY : X ≤ Y) :
    PhaseLe R Y :=
  ⟨h.1.trans hXY, h.2.1.trans hXY, h.2.2.trans hXY⟩

/-! ## §1. The lift chain: `hCost` from a phase bound on `R₀` -/

/-- **`hCost` of `fig8Sim_of_cert` from a phase bound on the source reduction.** -/
theorem fig8_hCost_of_phaseLe {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    {X : ℕ} (h : PhaseLe R₀ X) (hX : 20 * X ≤ fig8PhaseCostCap q) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q := by
  intro hw0 f R_re
  obtain ⟨hi, hh, hf⟩ := h
  have hc := atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hP := postLe_sessTblL ℓ Pt W C K Dh encPt encT decT lam
  have e1 := liftC_cost_le (I := withAtomicSmp I)
    (E := Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I) hc hP
    (inlOpsC (inlOpsC R₀.init))
  have e2 := liftC_cost_le (I := withAtomicSmp I)
    (E := Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I) hc hP
    (inlOpsC (inlOpsC R₀.handle))
  have e3 := liftC_cost_le (I := withAtomicSmp I)
    (E := Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I) hc hP
    (inlOpsC (inlOpsC R₀.finish))
  simp only [inlOpsC_cost] at e1 e2 e3
  simp only [R_re, reSampR, cost_reSampC]
  refine ⟨?_, ?_, ?_⟩
  · exact (dropSamplePtC_cost _ _).trans_le (e1.trans (by omega))
  · exact (dropSamplePtC_cost _ _).trans_le (e2.trans (by omega))
  · exact (dropSamplePtC_cost _ _).trans_le (e3.trans (by omega))

/-! ## §2. Generic compiled-wrapper phase bounds -/

/-- Per-phase version of `compilePureAuxRed_totalCost_le`, in the `*_parts_le` form. -/
theorem compilePureAuxRed_phaseLe {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOp : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hSamp : ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQuery : ∀ g, (M.queryMacro g).cost + 2 ≤ qC g) {X : ℕ}
    (hIF : compCostW opC sC qC R.init + compCostW opC sC qC R.finish + 100000 ≤ X ∧
      compCostW opC sC qC R.handle + 200000 ≤ X)
    (hs : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000)
    (hq : A.adaptQ.cost + A.adaptR.cost ≤ 100000) :
    PhaseLe (compilePureAuxRed M A R) X := by
  have hi := compilePureAuxComp_cost_le M opC sC qC hOp hSamp hQuery R.init
  have hh := compilePureAuxComp_cost_le M opC sC qC hOp hSamp hQuery R.handle
  have hf := compilePureAuxComp_cost_le M opC sC qC hOp hSamp hQuery R.finish
  obtain ⟨h1, h2⟩ := hIF
  refine ⟨?_, ?_, ?_⟩
  · simp only [compilePureAuxRed, Comp.cost, Comp.renameM_cost, Expr.renameM_cost, Expr.cost]
    omega
  · simp only [compilePureAuxRed, Comp.cost, Comp.renameM_cost, Expr.renameM_cost, callAdaptR_cost,
      Expr.cost]
    omega
  · simp only [compilePureAuxRed, Comp.cost, Comp.renameM_cost, Expr.renameM_cost, Expr.cost]
    omega

/-- `guardRed` phase bound: the real branch under the guard, the dummy branch otherwise. -/
theorem guardRed_phaseLe {P : Prop} [Decidable P]
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out) {X : ℕ}
    (hR : P → PhaseLe realR X)
    (hD : dfltAIn.cost + 3 ≤ X ∧ dfltR.cost + 3 ≤ X ∧ dfltOut.cost + 1 ≤ X) :
    PhaseLe (guardRed P realR dfltAIn dfltR dfltOut) X := by
  unfold guardRed
  split_ifs with hP
  · exact hR hP
  · obtain ⟨d1, d2, d3⟩ := hD
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [dummyRed, Expr.wkClosed, Comp.cost, Expr.cost, Expr.renameM_cost] <;> omega

/-! ### Compiled-wrapper phase bounds (`compile{Sm,Cka,Prng,Fs}Atomic`) -/

section Wrappers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : CryptoGames.LibsignalSession.Crypto) (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
  (idOf : CryptoGames.Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt)

set_option maxRecDepth 100000 in
theorem compileSmAtomic_phaseLe
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIface Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) Unit (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.SM.smCodec Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) Unit (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      .unit .unit .bool .bool)
    (q qep : ℕ)
    (hparts : compCostW smOpC smSampC smQueryC R.init + compCostW smOpC smSampC smQueryC R.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R)
      (fig8AtomicStepBound q qep) := by
  unfold compileSmAtomic
  refine guardRed_phaseLe _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R smOpC smSampC smQueryC ?_ ?_ ?_ hparts ?_ ?_
    · intro o
      have h1 := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
      have h2 := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT
          lam
      have h3 := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT
          lam
      cases o <;> simp only [smPureAuxBundle, smOpMacro, smOpC, Expr.cost] <;> omega
    · intro s
      cases s <;> simp [smPureAuxBundle, smSampMacro, smSampC, Comp.cost,
        Expr.cost]
    · intro g
      cases g <;> simp [smQueryC, Comp.cost, Expr.cost] <;> omega
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]
      omega
    · have h1 := fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
      simp
      omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]
    omega

set_option maxRecDepth 100000 in
theorem compileCkaAtomic_phaseLe (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC ckaQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC ckaQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC ckaQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fig8AtomicStepBound q qep) := by
  unfold compileCkaAtomic
  refine guardRed_phaseLe _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R (ckaOpC B0) ckaSampC ckaQueryC ?_ ?_ ?_ hparts ?_ ?_
    · exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
    · intro s
      cases s <;> simp [ckaPureAuxBundle, ckaSampMacro, ckaSampC, Comp.cost,
        Expr.cost, ReductionDsl.AtomicUnifBase.cost]
    · intro g
      cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost]
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]
      omega
    · have h1 := fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
      simp
      omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]
    omega

set_option maxRecDepth 100000 in
theorem compilePrngAtomic_phaseLe (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC prngQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fig8AtomicStepBound q qep) := by
  unfold compilePrngAtomic
  refine guardRed_phaseLe _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R (ckaOpC B0) ckaSampC prngQueryC ?_ ?_ ?_ hparts ?_ ?_
    · exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
    · intro s
      cases s <;> simp [prngPureAuxBundle, prngSampMacro, ckaSampC, Comp.cost,
        Expr.cost, ReductionDsl.AtomicUnifBase.cost]
    · intro g
      cases g <;> simp [prngQueryC, Comp.cost, Expr.cost]
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]
      omega
    · have h1 := fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
      simp
      omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]
    omega

set_option maxRecDepth 100000 in
theorem compileFsAtomic_phaseLe (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256)
          Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (q qep : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC fsQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC fsQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC fsQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep) :
    PhaseLe (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fig8AtomicStepBound q qep) := by
  unfold compileFsAtomic
  refine guardRed_phaseLe _ _ _ _ (fun hℓ => ?_) ?_
  · refine compilePureAuxRed_phaseLe _ _ R (ckaOpC B0) ckaSampC fsQueryC ?_ ?_ ?_ hparts ?_ ?_
    · exact ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0
    · intro s
      cases s <;> simp [fsPureAuxBundle, fsSampMacro, ckaSampC, Comp.cost,
        Expr.cost, ReductionDsl.AtomicUnifBase.cost]
    · intro g
      cases g <;> simp [fsQueryC, Comp.cost, Expr.cost] <;> omega
    · have := fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
      simp only [Expr.cost]
      omega
    · have h1 := fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
      have h2 := fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
      simp
      omega
  · have h := const_le_fig8AtomicStepBound (q := q) (qep := qep) (c := 100) (by decide)
    simp only [Expr.cost]
    omega

end Wrappers

/-! ## §3. Per-field phase bounds for `Bundles.fig8RedsInst` (all fields except `redFSAuth`) -/

section Fields

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (C : CryptoGames.LibsignalSession.Crypto)
  (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
  (idOf : CryptoGames.Party → CryptoGames.LibsignalSession.IdentityKey) (lam : Pt) (qep q : ℕ)

theorem fig8RedsInst_challSim_phaseLe :
    PhaseLe (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).challSim
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileSmAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ q qep
    (challSimProg_parts_le q qep)

theorem fig8RedsInst_privRedB_phaseLe (i : ℕ) (hi : i < qep + 2) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).privRedB i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileSmAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ q qep
    (privRedBProg_parts_le q qep i hi)

theorem fig8RedsInst_redCKAAuth_phaseLe (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileCkaAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (redCKAAuthBucketProg_parts_le q qep tL htL)

theorem fig8RedsInst_redPRNGAuth_phaseLe (tL : Option ℕ) (t : ℕ) (ht : t < qep + 2)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGAuth tL t)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compilePrngAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (redPRNGAuthBucketHybridProg_parts_le_qep q qep t tL ht htL)

theorem fig8RedsInst_redCKAPriv_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileCkaAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (Computational.Proofs.ReductionDsl.Fig8WeightedParts.redCKAPrivProg_parts_le q qep i tL hi htL)

theorem fig8RedsInst_redCKAPrivU_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileCkaAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (redCKAPrivUProg_parts_le q qep i tL hi htL)

theorem fig8RedsInst_redPRNGPriv_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compilePrngAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (Computational.Proofs.ReductionDsl.Fig8WeightedParts.redPRNGPrivProg_parts_le q qep i tL hi htL)

theorem fig8RedsInst_redFSPriv_phaseLe (i : ℕ) (hi : i < qep + 2) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileFsAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (redFSPrivUniProg_parts_le q qep i hi)

theorem fig8RedsInst_redFSPrivCoin_phaseLe (i : ℕ) (hi : i < qep + 2) :
    PhaseLe ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i)
      (fig8AtomicStepBound q qep) := by
  dsimp only [fig8RedsInst]
  exact compileFsAtomic_phaseLe ℓ Pt C Dh encPt encT idOf lam _ _ q qep
    (redFSPrivUniCoinProg_parts_le q qep i hi)

end Fields

/-! ## §4. The epoch clamp: a uniform `qep`-free source cap and the `2 ^ 40 * (q + 2)` arithmetic -/

/-- Uniform per-phase source cap for the clamped Fig8 family (`qep' ≤ q + 5` after the clamp). -/
@[expose] def fig8SrcCap (q : ℕ) : ℕ := fig8AtomicStepBound q (q + 5)

theorem fig8AtomicStepBound_mono {q a b : ℕ} (h : a ≤ b) :
    fig8AtomicStepBound q a ≤ fig8AtomicStepBound q b := by
  have hb := Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono h
  unfold fig8AtomicStepBound
  dsimp only
  have := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60)
  omega

/-- **The SAUD-1 `hCost` arithmetic.** `qep` enters `fig8AtomicStepBound` only through
`bits qep`; for `q < 2 ^ 192` (forced by `RAMWidthOK` at `w ≤ 192`), `20 ×` the clamped source
cap fits `fig8PhaseCostCap q = 2 ^ 40 * (q + 2)`. -/
theorem twenty_fig8SrcCap_le {q : ℕ} (hq : q < 2 ^ 192) :
    20 * fig8SrcCap q ≤ fig8PhaseCostCap q := by
  have hb : bits (q + 5) ≤ 2 ^ 20 :=
    (ReductionDsl.bits_le_of_lt (k := 193) (by omega) (by omega)).trans (by norm_num)
  unfold fig8SrcCap fig8AtomicStepBound fig8PhaseCostCap
  dsimp only
  have hm : maxForwardJumps = 25000 := rfl
  rw [hm]
  generalize bits (q + 5) = b at hb ⊢
  have h1 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60)
  norm_num at h1 ⊢
  nlinarith


/-- `q < 2 ^ 192` from the exact `Fig8Slice` width hypotheses (`RAMWordWindow w`,
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`), via `sessionRAMTimeMax_fits_headroom64`. -/
theorem fig8_q_lt_of_slice {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : q < 2 ^ 192 := by
  have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hpow : (2 : ℕ) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have h1 : q + 2 ≤ 2 ^ 50 * (q + 2) := Nat.le_mul_of_pos_left _ (by positivity)
  omega


theorem dummyFig8SmRed_phaseLe {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) {ιT : Type} {T : OracleSpec ιT}
    (I : Iface (atomicSig ℓ Pt) T) (q' qep' : ℕ) :
    PhaseLe (dummyFig8SmRed ℓ C Dh encPt encT lam I) (fig8AtomicStepBound q' qep') := by
  have h := const_le_fig8AtomicStepBound (q := q') (qep := qep') (c := 100) (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dummyFig8SmRed, Comp.cost, Expr.cost] <;> omega

section Clamp

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (qep q : ℕ)

theorem clamped_fig8_cases (P : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB)
      lam → Prop)
    (hlo : qep ≤ q + 4 → P (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB)
        lam (qep + 1) q))
    (hhi : q + 4 < qep → P (clampFig8CostedReds (q + 4 + 1) (fig8RedsInst Dh encPt C
        protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
      (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam))) :
    P (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_fig8]
    exact hlo hq
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
      (Nat.lt_of_not_ge hq)]
    show P (clampFig8CostedReds (q + 4 + 1)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam (q + 4)
        q).fig8 (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam))
    rw [v1SessionRedsHaltedRaw_fig8]
    exact hhi (Nat.lt_of_not_ge hq)

theorem clamped_challSim_phaseLe : PhaseLe (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh
    encPt encT decT lam qep q).fig8.challSim (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe R.challSim (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_challSim_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q).mono
      (fig8AtomicStepBound_mono (by omega))
  · exact fig8RedsInst_challSim_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (q + 4 + 1) q

theorem clamped_privRedB_phaseLe (i : ℕ) (hi : i < qep + 3) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.privRedB i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.privRedB i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_privRedB_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q i hi).mono
      (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_privRedB_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q i (by omega)
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redCKAAuth_phaseLe (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redCKAAuth tL) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redCKAAuth tL) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redCKAAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q tL htL).mono
      (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redCKAAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q tL hc
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redPRNGAuth_phaseLe (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) (t : ℕ) (ht : t < qep + 3) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redPRNGAuth tL t) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redPRNGAuth tL t) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redPRNGAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q tL t ht
      htL).mono (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redPRNGAuth_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q tL t
        (Finset.mem_Ico.mp hc.2).2 hc.1
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redCKAPriv_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redCKAPriv tL i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redCKAPriv tL i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redCKAPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q tL i hi
      htL).mono (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redCKAPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q tL i
        (by omega) htL
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redCKAPrivU_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redCKAPrivU tL i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redCKAPrivU tL i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redCKAPrivU_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q tL i hi
      htL).mono (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redCKAPrivU_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q tL i
        (by omega) htL
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redPRNGPriv_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redPRNGPriv tL i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redPRNGPriv tL i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redPRNGPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q tL i hi
      htL).mono (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redPRNGPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q tL i
        (by omega) htL
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redFSPriv_phaseLe (i : ℕ) (hi : i < qep + 3) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSPriv i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redFSPriv i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redFSPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
      (qep + 1) q i hi).mono
      (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redFSPriv_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam
        (q + 4 + 1) q i (by omega)
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

theorem clamped_redFSPrivCoin_phaseLe (i : ℕ) (hi : i < qep + 3) :
    PhaseLe ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSPrivCoin i) (fig8SrcCap q) := by
  refine clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun R => PhaseLe (R.redFSPrivCoin i) (fig8SrcCap q)) (fun hq => ?_) (fun _ => ?_)
  · exact (fig8RedsInst_redFSPrivCoin_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB)
      lam (qep + 1) q i hi).mono
      (fig8AtomicStepBound_mono (by omega))
  · dsimp only [clampFig8CostedReds]
    split_ifs with hc
    · exact fig8RedsInst_redFSPrivCoin_phaseLe Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB)
        lam (q + 4 + 1) q i
        (by omega)
    · exact dummyFig8SmRed_phaseLe ℓ C Dh encPt encT lam _ q (q + 5)

end Clamp

end Computational.Proofs.WordRAM.Session.Fig8PhaseCost
