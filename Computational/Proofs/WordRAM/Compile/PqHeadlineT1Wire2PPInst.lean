/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PWSzChk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import

/-!
# Per-phase `pqCodecSz` T1 holes: PW lift and the three two-stage instances

**Not trusted.** Proof-side wiring only.

* `PqResid2SzW.toHolesPW`: `PqResid2SzW.toHolesPP` lifted to `CodecHoles2PWNYB` at `Kw = kSP`
  (the handle-pre answer type `.sum C.R ch` is `NoNatTbl`), via `CodecHoles2PPNYB.toPW`.
* `HolesPPPq` / `HolesPWPq`: the holes statement at the concrete PQ components
  (`pqM`, `fsWordA`, `pqE`, `pqEC`, `pqWire2`), from `PqResid2SzW` + `PqSz2` + the six
  `hX*` bounds. `holesPP_pq` / `holesPW_pq` prove them generically from `pq_gen2`, `pq_extOK`,
  `pq_lay2`, `pq_lens2`.
* `holesPP_shcrK/shcrA/cpa`, `holesPW_shcrK/shcrA/cpa`: the three two-stage T1 reductions.

Open (kept as hypotheses, for E8.5 / later): the `PqResid2SzW` residuals, the size residuals
`PqSz2` (`respPre/chPre/chCD/respRes/respPost/outFin`, input sizes), the six `hX*` bounds
(`PqHeadlineT1.pq_xBound` is private), and `stepCostBudget S b < 2 ^ 192`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PPInst

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros TwoStageWireSpec Fits wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction pqAtomicSig
  pqAtomicOps bits atomicBaseSamplers wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW
  EnvFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp CompXB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax WidthOK LayoutOK InOK stStoreCode
  serPreCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (preLoadCode)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (CodecTys2)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (pqDst pqFB pqHB pqQin tyLF_noTbl)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2 (blk_suf outWord_sum_inl
  outWord_sum_inr pqWire2 pqYin)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (CodecHoles2PPNYB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW prePCw CodecHoles2PWNYB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz (CodecHoles2PPNYB.toPW
  pqCodecSz_serOKPW pqCodecSz_hKw)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.PqCodecSz (pqCodecSz CodecSzTys2)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP (PqResid2SzW PqSz2
  PqResid2SzW.toHolesPP)

/-! ## 1. The `codecRC2PW` handle-pre serializer block -/

section Blocks

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
variable (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
  (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
  (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Kw : Nat)

theorem blk2pw_pre_ser (hl : ∀ offs dst o, (compileComp w E EC R.handlePre offs dst o).length =
      compLen E EC R.handlePre) :
    BlockAt (compilePhase w E EC
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre
      R.handlePre) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
      (ccP.ser (.sum Cd.R ch) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)) := by
  have h := blk_suf w E EC
    (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre R.handlePre hl
  simp only [codecRC2PW, prePCw] at h
  have h1 := blockAt_cons_right h (o' := ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15)
    (by simp [ccP.des_length, stStoreCode, preLoadCode])
  exact (blockAt_cons_right h1 (o' := ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
    (by simp [serPreCode])).left.left

end Blocks

/-! ## 2. Per-phase holes lifted to word-bounded holes (`Kw = kSP`) -/

section PW

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-phase `pqCodecSz` holes, word-bounded (`CodecHoles2PWNYB`, `Kw = kSP`).** As
`PqResid2SzW.toHolesPP`, plus `NoNatTbl (.sum C.R ch)`; the `P_out` word hook is
`pqCodecSz_hK` at the `PqSz2.respPre/chPre` size guard. -/
theorem PqResid2SzW.toHolesPW {w : Nat} (hw : 64 ≤ w) (hw' : w ≤ 192) {M : RAMMacros}
    {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kDI kDP kDC kDR kDO kDF kSI kSP kSC kSR kSO kSF : Nat}
    {xI xP xC xR xO xF Δ : Nat} {Reach1 Reach2 : Nat → R.σ.denote → Prop}
    {ReachP : R.π.denote → R.σ.denote → Prop} {x : rIn.denote} {q₁ q₂ Wb Kb : Nat}
    (r : PqResid2SzW w M A (pqQin w Cd) (pqYin w rIn2) E EC R (pqCodecSz w kDI kSI)
      (pqCodecSz w kDP kSP) (pqCodecSz w kDC kSC) (pqCodecSz w kDR kSR) (pqCodecSz w kDO kSO)
      (pqCodecSz w kDF kSF) pqHB xI xP xC xR xO xF Δ Reach1 Reach2 ReachP q₁ q₂ x Wb Kb)
    (z : PqSz2 w A (pqQin w Cd) (pqYin w rIn2) R Reach1 Reach2 ReachP q₁ q₂ x
      kDI kDP kDC kDR kDO kDF kSI kSP kSC kSR kSO kSF)
    (hE : ExtOK w M sEnc 35 E) (hG : RedGenOK 35 w M sEnc A E EC R)
    (hXI : ∃ X', CompXB A E EC R.init X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.init ρ → X' ρ ≤ xI)
    (hXP : ∃ X', CompXB A E EC R.handlePre X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.handlePre ρ → X' ρ ≤ xP)
    (hXC : ∃ X', CompXB A E EC R.chDone X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.chDone ρ → X' ρ ≤ xC)
    (hXR : ∃ X', CompXB A E EC R.resume X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.resume ρ → X' ρ ≤ xR)
    (hXO : ∃ X', CompXB A E EC R.handlePost X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.handlePost ρ → X' ρ ≤ xO)
    (hXF : ∃ X', CompXB A E EC R.finish X' ∧ ∀ ρ, EnvFitsW w sEnc ρ → Env.BaseFits Kb ρ →
      compFitsW w sEnc A R.finish ρ → X' ρ ≤ xF)
    (hlay : LayoutOK pqFB pqHB pqDst (compReq E EC R.init) ∧
      LayoutOK pqFB pqHB pqDst (compReq E EC R.handlePre) ∧
      LayoutOK pqFB pqHB pqDst (compReq E EC R.chDone) ∧
      LayoutOK pqFB pqHB pqDst (compReq E EC R.resume) ∧
      LayoutOK pqFB pqHB pqDst (compReq E EC R.handlePost) ∧
      LayoutOK pqFB pqHB pqDst (compReq E EC R.finish))
    (hty : CodecTys2 R) (hsz : CodecSzTys2 R) (hno : NoNatTbl (Ty.sum Cd.R ch))
    (hAO : ∀ v : aOut.denote, aOut.Fits w v)
    (lI : ∀ offs dst o, (compileComp w E EC R.init offs dst o).length = compLen E EC R.init)
    (lP : ∀ offs dst o, (compileComp w E EC R.handlePre offs dst o).length =
      compLen E EC R.handlePre)
    (lC : ∀ offs dst o, (compileComp w E EC R.chDone offs dst o).length = compLen E EC R.chDone)
    (lR : ∀ offs dst o, (compileComp w E EC R.resume offs dst o).length = compLen E EC R.resume)
    (lO : ∀ offs dst o, (compileComp w E EC R.handlePost offs dst o).length =
      compLen E EC R.handlePost)
    (lF : ∀ offs dst o, (compileComp w E EC R.finish offs dst o).length = compLen E EC R.finish)
    (dIn : rIn.denote) (dCh : ch.denote) (dIn2 : rIn2.denote) (dAIn : aIn.denote)
    (dAOut : aOut.denote) (dOut : out.denote) (dR : Cd.R.denote) :
    CodecHoles2PWNYB 35 w M sEnc A (pqQin w Cd) (pqYin w rIn2) E EC R (pqCodecSz w kDI kSI)
      (pqCodecSz w kDP kSP) (pqCodecSz w kDC kSC) (pqCodecSz w kDR kSR) (pqCodecSz w kDO kSO)
      (pqCodecSz w kDF kSF) pqFB pqHB pqDst xI xP xC xR xO xF Δ kSP
      (pqWire2 w I Cd dIn dCh dIn2 dAIn dAOut dOut dR) Reach1 Reach2 ReachP q₁ q₂ x := by
  have h := r.toHolesPP hw hw' z hE hG hXI hXP hXC hXR hXO hXF hlay hty hsz hAO lI lP lC lR lO lF
    dIn dCh dIn2 dAIn dAOut dOut dR
  obtain ⟨_, _, _, _, _, _, hS2, _, hS4, hS5⟩ := hsz
  have hw0 : 0 < w := by omega
  have noR := tyLF_noTbl _ hS2.lf
  have noC := tyLF_noTbl _ hS4.lf
  have hW := fun n t s (ht : pqQin w Cd t) (hn : n < q₁) (hR : Reach1 (n + 1) s) =>
    pqCodecSz_serOKPW (spec := wireSpec I) (kD := kDP) hw0 hS5 hno M _ _ pqHB
      (Hmax pqHB Δ (q₁ + q₂ + 1)) (fun v => ((Ty.sum Cd.R ch).wordEnc w v).length ≤ kSP)
      (fun _ h => h)
      (blk2pw_pre_ser w E EC R (pqCodecSz w kDI kSI) (pqCodecSz w kDP kSP) (pqCodecSz w kDC kSC)
        (pqCodecSz w kDR kSR) (pqCodecSz w kDO kSO) (pqCodecSz w kDF kSF) pqFB pqHB pqDst
        xI xP xC xR xO xF kSP lP)
  refine Computational.Proofs.WordRAM.Compile.CompileCodec2PWSz.CodecHoles2PPNYB.toPW h
    (pqCodecSz_hKw w kDP kSP) (fun n t s ht hn hR => ?_)
  obtain ⟨hOK, -, hK⟩ := hW n t s ht hn hR
  exact ⟨_, _, z.respPre n t s ht hn hR, z.chPre n t s ht hn hR, hOK,
    fun _ _ _ _ h => by
      obtain ⟨resp, h1, h2⟩ := outWord_sum_inl hw0 noR dR h
      exact ⟨resp, h1, congrArg (Cd.rdec t) h2⟩,
    fun _ _ _ _ _ h => outWord_sum_inr hw0 noC dCh h, hK⟩

end PW

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PPInst
