/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecSz  -- proof-setup: allow-public-import

/-!
# Per-phase `pqCodecSz` two-stage T1 holes at `pqWire2` (`PqHeadlineT1Wire2PP`)

**Not trusted.** The per-phase analogue of `PqHeadlineT1Wire2.PqResid2W.toPqResid2` +
`PqHeadlineT1.PqResid2.toHoles`: from the reduced residuals `PqResid2SzW` (env / blob / width /
`Δ` / fits / reach, one codec per phase) and the size residuals `PqSz2` (`|wordEnc w v| ≤ k` on
each phase's deserialized input and reachable serialized output — the `P_out` hook), produce
`CodecHoles2PPNYB 35` at the six codecs `pqCodecSz w kD_φ kS_φ`, wire spec `pqWire2`, guards
`pqQin` / `pqYin`. The answer charge is therefore the actual encoded size, not `ioCap`.
-/
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (CodecTys2)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (pqDst pqFB pqHB pqQin serOK_of_serOKP
  tyLF_noTbl)
open MainSecurity (BitCodec RAMMacros TwoStageWireSpec wordBits)
open ReductionDsl (Comp GameCodec Iface Ops Sig TwoStageCostedReduction Ty pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2 (blk_pre blk_suf fits_inQ outWord_sum_inl
  outWord_sum_inr pqWire2 pqYin wordCodec_prod)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (codecRC2PP CodecHoles2PPNYB)
open Computational.Proofs.WordRAM.Compile.PqCodecSz (pqCodecSz pqCodecSz_desOK pqCodecSz_serOKP
  CodecSzTys2 DesSzTy SerSzTy)

public section

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Env pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp ValFitsW
  EnvFitsW numRegs)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK LayoutOK InOK stStoreCode pairLoadCode
  finLoadCode serPreCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC
  blockAt_cons_right)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (prePC cdPC resPC fin2PC preLoadCode
  cdLoadCode resGlue finGlue Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY RedGenOK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (decodeOut_of_outWord)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful)

/-! ## 1. Per-phase two-stage residuals at `pqCodecSz` -/

section Resid2SzW

open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)

private theorem blk_suf_ser {p : MainSecurity.RAMProgram numRegs}
    {o o₁ : Nat} {g ser tail : List (MainSecurity.RAMInstr numRegs)}
    (h : BlockAt p o (g ++ (serPreCode ++ (ser ++ tail)))) (ho₁ : o₁ = o + g.length) :
    BlockAt p (o₁ + 2) ser :=
  (blockAt_cons_right (blockAt_cons_right h ho₁) (o' := o₁ + 2) (by simp [serPreCode])).left

section Blocks2PP

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
variable (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
  (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (ccI ccP ccC ccR ccO ccF : CodecCode S)
  (FB HB dst xI xP xC xR xO xF : Nat)

theorem blk2pp_init_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init) 1
      (ccI.des rIn 1) :=
  (blockAt_cons_right (b₁ := [_]) (blk_pre w E EC _ R.init) (o' := 1) rfl).left

theorem blk2pp_pre_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre
      R.handlePre) 0 (ccP.des Cd.Q 0) :=
  (blk_pre w E EC _ R.handlePre : BlockAt _ 0 (ccP.des Cd.Q 0 ++ stStoreCode FB)).left

theorem blk2pp_cd_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (ccC.des aOut 0) :=
  (blk_pre w E EC _ R.chDone : BlockAt _ 0 (ccC.des aOut 0 ++ stStoreCode FB)).left

theorem blk2pp_res_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (ccR.des rIn2 0) :=
  (blk_pre w E EC _ R.resume : BlockAt _ 0 (ccR.des rIn2 0 ++ resGlue FB)).left

theorem blk2pp_post_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post
      R.handlePost) 0 (ccO.des Cd.Q 0) :=
  (blk_pre w E EC _ R.handlePost : BlockAt _ 0 (ccO.des Cd.Q 0 ++ stStoreCode FB)).left

theorem blk2pp_fin_des :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (ccF.des (.prod aOut rIn2) 0) :=
  (blk_pre w E EC _ R.finish : BlockAt _ 0 (ccF.des (.prod aOut rIn2) 0 ++ finGlue FB)).left

theorem blk2pp_init_ser (hl : ∀ offs dst o, (compileComp w E EC R.init offs dst o).length =
      compLen E EC R.init) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2)
      (ccI.ser aIn (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2)) :=
  blk_suf_ser (by simpa [codecRC2PP, initPC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init hl)
    (by simp [ccI.des_length, stStoreCode, pairLoadCode]; omega)

theorem blk2pp_pre_ser (hl : ∀ offs dst o, (compileComp w E EC R.handlePre offs dst o).length =
      compLen E EC R.handlePre) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre
      R.handlePre) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
      (ccP.ser (.sum Cd.R ch) (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)) :=
  (blk_suf_ser (by simpa [codecRC2PP, prePC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre hl)
    (by simp [ccP.des_length, stStoreCode, preLoadCode])).left

theorem blk2pp_cd_ser (hl : ∀ offs dst o, (compileComp w E EC R.chDone offs dst o).length =
      compLen E EC R.chDone) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone)
      (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2)
      (ccC.ser ch (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2)) :=
  blk_suf_ser (by simpa [codecRC2PP, cdPC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone hl)
    (by simp [ccC.des_length, stStoreCode, cdLoadCode, finLoadCode])

theorem blk2pp_res_ser (hl : ∀ offs dst o, (compileComp w E EC R.resume offs dst o).length =
      compLen E EC R.resume) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume)
      (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2)
      (ccR.ser Cd.R (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2)) :=
  blk_suf_ser (by simpa [codecRC2PP, resPC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume hl)
    (by simp [ccR.des_length, resGlue, Computational.Proofs.WordRAM.Compile.CompileCodec2.splitCode,
      Computational.Proofs.WordRAM.Compile.CompileCodec2.store3Code, pairLoadCode])

theorem blk2pp_post_ser (hl : ∀ offs dst o, (compileComp w E EC R.handlePost offs dst o).length =
      compLen E EC R.handlePost) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post
      R.handlePost) (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2)
      (ccO.ser Cd.R (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2)) :=
  blk_suf_ser (by simpa [codecRC2PP, handlePC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost hl)
    (by simp [ccO.des_length, stStoreCode, pairLoadCode])

theorem blk2pp_fin_ser (hl : ∀ offs dst o, (compileComp w E EC R.finish offs dst o).length =
      compLen E EC R.finish) :
    BlockAt (compilePhase w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish)
      (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2)
      (ccF.ser out (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2)) :=
  blk_suf_ser (by simpa [codecRC2PP, fin2PC] using blk_suf w E EC (codecRC2PP w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish hl)
    (by simp [ccF.des_length, finGlue, Computational.Proofs.WordRAM.Compile.CompileCodec2.splitCode,
      Computational.Proofs.WordRAM.Compile.CompileCodec2.store3Code, finLoadCode])

end Blocks2PP

/-- `WidthOK` is antitone in the serializer fuel `tS`. -/
theorem widthOK_mono_tS {w HB Δ qF tS tS' : Nat} (h : tS' ≤ tS) (hW : WidthOK w HB Δ qF tS) :
    WidthOK w HB Δ qF tS' :=
  ⟨hW.1, Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hW.2.1,
    Computational.Proofs.WordRAM.Compile.Phase.fits_mono (Nat.mul_le_mul_right _ h) hW.2.2⟩

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-phase two-stage reduced residuals.** As `PqResid2W`, with one codec per phase
(`ccI … ccF`): six widths and six `Δ` bounds at that phase's codec, and no `FitsL` output facts
(the output sizes are `PqSz2`). -/
structure PqResid2SzW (w : Nat) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (YOK : rIn2.denote → Prop) (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode pqAtomicSig) (HB xI xP xC xR xO xF Δ : Nat)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) (Wb Kb : Nat) : Prop where
  envInit : ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons x .nil)
  envPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil))
  envCD : ∀ n snap s (b : aOut.denote), n ≤ q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ n snap s →
    Reach1 n s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons b .nil))
  envRes : ∀ snap pv s (y : rIn2.denote), YOK y → InvPN w sEnc HB Δ q₁ q₂ R.π R.σ snap pv s →
    ReachP pv s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons pv (.cons y .nil)))
  envPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons (Cd.qenc t) .nil))
  envFin : ∀ n snap s (b : aOut.denote) (y : rIn2.denote), YOK y → n ≤ q₂ →
    Inv2N w sEnc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    ∃ W0, W0 ≤ Wb ∧ ReductionDsl.Env.Fits W0 (.cons s (.cons b (.cons y .nil)))
  blobInit : rIn.BaseFits Kb x
  blobPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t)
  blobCD : ∀ n snap s (b : aOut.denote), n ≤ q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ n snap s →
    Reach1 n s → R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b
  blobRes : ∀ snap pv s (y : rIn2.denote), YOK y → InvPN w sEnc HB Δ q₁ q₂ R.π R.σ snap pv s →
    ReachP pv s → R.σ.BaseFits Kb s ∧ R.π.BaseFits Kb pv ∧ rIn2.BaseFits Kb y
  blobPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → R.σ.BaseFits Kb s ∧ Cd.Q.BaseFits Kb (Cd.qenc t)
  blobFin : ∀ n snap s (b : aOut.denote) (y : rIn2.denote), YOK y → n ≤ q₂ →
    Inv2N w sEnc HB Δ q₁ q₂ R.σ n snap s → Reach2 n s →
    R.σ.BaseFits Kb s ∧ aOut.BaseFits Kb b ∧ rIn2.BaseFits Kb y
  widthI : WidthOK w HB Δ (q₁ + q₂ + 1) ccI.tS
  widthP : WidthOK w HB Δ (q₁ + q₂ + 1) ccP.tS
  widthC : WidthOK w HB Δ (q₁ + q₂ + 1) ccC.tS
  widthR : WidthOK w HB Δ (q₁ + q₂ + 1) ccR.tS
  widthO : WidthOK w HB Δ (q₁ + q₂ + 1) ccO.tS
  widthF : WidthOK w HB Δ (q₁ + q₂ + 1) ccF.tS
  ΔInit : ccI.tD + (35 * R.init.cost + xI) ≤ Δ
  ΔPre : ccP.tD + (35 * R.handlePre.cost + xP) + 2 ≤ Δ
  ΔCD : ccC.tD + (35 * R.chDone.cost + xC) ≤ Δ
  ΔRes : ccR.tD + (35 * R.resume.cost + xR) ≤ Δ
  ΔPost : ccO.tD + (35 * R.handlePost.cost + xO) ≤ Δ
  ΔFin : ccF.tD + (35 * R.finish.cost + xF) ≤ Δ
  fitsInit : compFitsW w sEnc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach1 (n + 1) s → compFitsW w sEnc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1N w sEnc HB Δ q₁ q₂ R.σ n snap s → Reach1 n s →
    compFitsW w sEnc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvPN w sEnc HB Δ q₁ q₂ R.π R.σ snap pv s → ReachP pv s →
    compFitsW w sEnc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2N w sEnc HB Δ q₁ q₂ R.σ (n + 1) snap s →
    Reach2 (n + 1) s → compFitsW w sEnc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2N w sEnc HB Δ q₁ q₂ R.σ n snap s →
    Reach2 n s → compFitsW w sEnc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x
  /-- Input guard on `x`: word-sized numbers (`ValFitsW`) and an `InOK` encoding. -/
  inX : ValFitsW w sEnc rIn x ∧ InOK w HB (@MainSecurity.BitCodec.encode _ (rIn.wordCodec w) x)

/-- **Size residuals (for E8.5).** Word-length bounds `|wordEnc w v| ≤ k` on every deserialized
input (`kD*`) and every reachable serialized output (`kS*`, the `P_out` hook of
`CodecHoles2PPNYB`), per phase. -/
structure PqSz2 (w : Nat) (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (kDI kDP kDC kDR kDO kDF kSI kSP kSC kSR kSO kSF : Nat) : Prop where
  inX : (rIn.wordEnc w x).length ≤ kDI
  inPre : ∀ t, Q_in t → (Cd.Q.wordEnc w (Cd.qenc t)).length ≤ kDP
  inCD : ∀ b : aOut.denote, (aOut.wordEnc w b).length ≤ kDC
  inRes : ∀ y, YOK y → (rIn2.wordEnc w y).length ≤ kDR
  inPost : ∀ t, Q_in t → (Cd.Q.wordEnc w (Cd.qenc t)).length ≤ kDO
  inFin : ∀ (b : aOut.denote) y, YOK y → ((Ty.prod aOut rIn2).wordEnc w (b, y)).length ≤ kDF
  outInit : ∀ v : aIn.denote, (aIn.wordEnc w v).length ≤ kSI
  respPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∀ r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ((Ty.sum Cd.R ch).wordEnc w (.inl r)).length ≤ kSP
  chPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∀ c pv s', Sum.inr (c, pv, s') ∈
      gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      ((Ty.sum Cd.R ch).wordEnc w (.inr c)).length ≤ kSP
  chCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), (ch.wordEnc w v).length ≤ kSC
  respRes : ∀ pv s y, YOK y → ReachP pv s →
    ∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))),
      (Cd.R.wordEnc w v.1).length ≤ kSR
  respPost : ∀ n t s, Q_in t → n < q₂ → Reach2 (n + 1) s →
    ∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
      (Cd.R.wordEnc w v.1).length ≤ kSO
  outFin : ∀ n s b y, YOK y → n ≤ q₂ → Reach2 n s →
    ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))),
      (out.wordEnc w v).length ≤ kSF

/-- **Per-phase `pqCodecSz` holes at `pqWire2`.** -/
theorem PqResid2SzW.toHolesPP {w : Nat} (hw : 64 ≤ w) (hw' : w ≤ 192) {M : RAMMacros}
    {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {kDI kDP kDC kDR kDO kDF kSI kSP kSC kSR kSO kSF : Nat}
    {xI xP xC xR xO xF Δ : Nat} {Reach1 Reach2 : Nat → R.σ.denote → Prop}
    {ReachP : R.π.denote → R.σ.denote → Prop} {x : rIn.denote} {q₁ q₂ Wb Kb : Nat}
    (r : PqResid2SzW w M A (pqQin w Cd) (pqYin w rIn2) E EC R (pqCodecSz w kDI kSI) (pqCodecSz w kDP kSP) (pqCodecSz w kDC kSC) (pqCodecSz w kDR kSR) (pqCodecSz w kDO kSO) (pqCodecSz w kDF kSF) pqHB xI xP xC xR xO xF Δ
      Reach1 Reach2 ReachP q₁ q₂ x Wb Kb)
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
    (hty : CodecTys2 R) (hsz : CodecSzTys2 R)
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
    CodecHoles2PPNYB 35 w M sEnc A (pqQin w Cd) (pqYin w rIn2) E EC R (pqCodecSz w kDI kSI) (pqCodecSz w kDP kSP) (pqCodecSz w kDC kSC) (pqCodecSz w kDR kSR) (pqCodecSz w kDO kSO) (pqCodecSz w kDF kSF)
      pqFB pqHB pqDst xI xP xC xR xO xF Δ (pqWire2 w I Cd dIn dCh dIn2 dAIn dAOut dOut dR)
      Reach1 Reach2 ReachP q₁ q₂ x := by
  obtain ⟨_, hT2, hT3, hT4, hT5, _, _, _, _, _⟩ := hty
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hS1, hS2, hS3, hS4, hS5⟩ := hsz
  have hw0 : 0 < w := by omega
  have iQ := fun (t : κ) (ht : pqQin w Cd t) => fits_inQ hw hw' le_rfl hT2 _ ht
  have iB := fun (v : aOut.denote) => fits_inQ hw hw' le_rfl hT3 v (hAO v)
  have iY := fun (y : rIn2.denote) (hy : pqYin w rIn2 y) => fits_inQ hw hw' le_rfl hT4 y hy
  have iP := fun (v : aOut.denote) (y : rIn2.denote) (hy : pqYin w rIn2 y) =>
    fits_inQ hw hw' le_rfl hT5 (v, y) ⟨hAO v, hy⟩
  have noR := tyLF_noTbl _ hS2.lf
  have noC := tyLF_noTbl _ hS4.lf
  exact
  { r with
    extOK := hE
    gen := fun _ _ => hG
    layInit := hlay.1
    layPre := hlay.2.1
    layCD := hlay.2.2.1
    layRes := hlay.2.2.2.1
    layPost := hlay.2.2.2.2.1
    layFin := hlay.2.2.2.2.2
    hdst := by decide
    xInit := let ⟨X, hX, hb⟩ := hXI; ⟨X, hX, hb _ ⟨r.inX.1, trivial⟩ ⟨r.blobInit, trivial⟩ r.fitsInit⟩
    xPre := let ⟨X, hX, hb⟩ := hXP; ⟨X, hX, fun n t snap s ht hn hI hR =>
      let hBf := r.blobPre n t snap s ht hn hI hR
      hb _ ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
        (iQ t ht).1, trivial⟩ ⟨hBf.1, hBf.2, trivial⟩ (r.fitsPre n t snap s ht hn hI hR)⟩
    xCD := let ⟨X, hX, hb⟩ := hXC; ⟨X, hX, fun n snap s b hn hI hR =>
      let hBf := r.blobCD n snap s b hn hI hR
      hb _ ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
        (iB b).1, trivial⟩ ⟨hBf.1, hBf.2, trivial⟩ (r.fitsCD n snap s b hn hI hR)⟩
    xRes := let ⟨X, hX, hb⟩ := hXR; ⟨X, hX, fun snap pv s y hy hI hR =>
      let hBf := r.blobRes snap pv s y hy hI hR
      let hP := Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2
      hb _ ⟨hP.2, hP.1, (iY y hy).1, trivial⟩ ⟨hBf.1, hBf.2.1, hBf.2.2, trivial⟩
        (r.fitsRes snap pv s y hy hI hR)⟩
    xPost := let ⟨X, hX, hb⟩ := hXO; ⟨X, hX, fun n t snap s ht hn hI hR =>
      let hBf := r.blobPost n t snap s ht hn hI hR
      hb _ ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
        (iQ t ht).1, trivial⟩ ⟨hBf.1, hBf.2, trivial⟩ (r.fitsPost n t snap s ht hn hI hR)⟩
    xFin := let ⟨X, hX, hb⟩ := hXF; ⟨X, hX, fun n snap s b y hy hn hI hR =>
      let hBf := r.blobFin n snap s b y hy hn hI hR
      hb _ ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW _ _ _ _ _ _ _ _ hI.2.2,
        (iB b).1, (iY y hy).1, trivial⟩ ⟨hBf.1, hBf.2.1, hBf.2.2, trivial⟩
        (r.fitsFin n snap s b y hy hn hI hR)⟩
    desInit := ⟨_, pqCodecSz_desOK hw0 hD1 M _ 1 pqHB
      (blockAt_cons_right (b₁ := [_]) (blk_pre w E EC _ R.init) (o' := 1) rfl).left,
      ⟨⟨rfl, r.inX.1, trivial⟩, z.inX⟩, r.inX.2⟩
    desPre := ⟨_, pqCodecSz_desOK hw0 hD2 M _ 0 pqHB (blk_pre w E EC _ R.handlePre).left,
      fun t ht => ⟨⟨⟨rfl, (iQ t ht).1, trivial⟩, z.inPre t ht⟩, (iQ t ht).2.2⟩⟩
    desCD := ⟨_, pqCodecSz_desOK hw0 hD3 M _ 0 pqHB (blk_pre w E EC _ R.chDone).left,
      fun v => ⟨⟨⟨rfl, (iB v).1, trivial⟩, z.inCD v⟩, (iB v).2.2⟩⟩
    desRes := ⟨_, pqCodecSz_desOK hw0 hD4 M _ 0 pqHB (blk_pre w E EC _ R.resume).left,
      fun y hy => ⟨⟨⟨rfl, (iY y hy).1, trivial⟩, z.inRes y hy⟩, (iY y hy).2.2⟩⟩
    desPost := ⟨_, pqCodecSz_desOK hw0 hD2 M _ 0 pqHB (blk_pre w E EC _ R.handlePost).left,
      fun t ht => ⟨⟨⟨rfl, (iQ t ht).1, trivial⟩, z.inPost t ht⟩, (iQ t ht).2.2⟩⟩
    desFin := ⟨_, pqCodecSz_desOK hw0 hD5 M _ 0 pqHB (blk_pre w E EC _ R.finish).left,
      fun v y hy => ⟨⟨⟨(wordCodec_prod w aOut rIn2 v y).symm, (iP v y hy).1, trivial⟩,
        z.inFin v y hy⟩, by rw [← wordCodec_prod]; exact (iP v y hy).2.2⟩⟩
    serInit := ⟨_, serOK_of_serOKP z.outInit (pqCodecSz_serOKP hw0 hS1 M _ _ pqHB _
      (fun v => (aIn.wordEnc w v).length ≤ kSI) (fun _ h => h)
      (blk_suf_ser (blk_suf w E EC _ R.init lI)
        (by simp [codecRC2PP, initPC, CodecCode.des_length, stStoreCode, pairLoadCode]; omega))),
      fun _ _ h => decodeOut_of_outWord hw0 pqLawful (tyLF_noTbl _ hS1.lf) _ rfl h.1 h.2⟩
    serPre := fun n t s ht hn hR =>
      ⟨fun v => ((Ty.sum Cd.R ch).wordEnc w v).length ≤ kSP, _,
        z.respPre n t s ht hn hR, z.chPre n t s ht hn hR,
        pqCodecSz_serOKP hw0 hS5 M _ _ pqHB _ _ (fun _ h => h)
          (blk_suf_ser (blk_suf w E EC _ R.handlePre lP)
            (by simp [codecRC2PP, prePC, CodecCode.des_length, stStoreCode, preLoadCode])).left,
        fun _ _ _ _ h => let ⟨resp, h1, h2⟩ := outWord_sum_inl hw0 noR dR h
          ⟨resp, h1, congrArg (Cd.rdec t) h2⟩,
        fun _ _ _ _ _ h => outWord_sum_inr hw0 noC dCh h⟩
    serCD := fun n s b hn hR =>
      ⟨fun v => (ch.wordEnc w v).length ≤ kSC, _, z.chCD n s b hn hR,
        pqCodecSz_serOKP hw0 hS4 M _ _ pqHB _ _ (fun _ h => h)
          (blk_suf_ser (blk_suf w E EC _ R.chDone lC)
            (by simp [codecRC2PP, cdPC, CodecCode.des_length, stStoreCode, cdLoadCode, finLoadCode])),
        fun _ _ _ h => decodeOut_of_outWord hw0 pqLawful noC _ rfl h.1 h.2⟩
    serRes := fun pv s t y ht hy hR =>
      ⟨fun v => (Cd.R.wordEnc w v).length ≤ kSR, _, z.respRes pv s y hy hR,
        pqCodecSz_serOKP hw0 hS2 M _ _ pqHB _ _ (fun _ h => h)
          (blk_suf_ser (blk_suf w E EC _ R.resume lR)
            (by simp [codecRC2PP, resPC, CodecCode.des_length, resGlue,
              Computational.Proofs.WordRAM.Compile.CompileCodec2.splitCode,
              Computational.Proofs.WordRAM.Compile.CompileCodec2.store3Code, pairLoadCode])),
        fun _ _ _ h => congrArg (Cd.rdec t) (decodeOut_of_outWord hw0 pqLawful noR _ rfl h.1 h.2)⟩
    serPost := fun n t s ht hn hR =>
      ⟨fun v => (Cd.R.wordEnc w v).length ≤ kSO, _, z.respPost n t s ht hn hR,
        pqCodecSz_serOKP hw0 hS2 M _ _ pqHB _ _ (fun _ h => h)
          (blk_suf_ser (blk_suf w E EC _ R.handlePost lO)
            (by simp [codecRC2PP, handlePC, CodecCode.des_length, stStoreCode, pairLoadCode])),
        fun _ _ _ h => congrArg (Cd.rdec t) (decodeOut_of_outWord hw0 pqLawful noR _ rfl h.1 h.2)⟩
    serFin := fun n s b y hy hn hR =>
      ⟨fun v => (out.wordEnc w v).length ≤ kSF, _, z.outFin n s b y hy hn hR,
        pqCodecSz_serOKP hw0 hS3 M _ _ pqHB _ _ (fun _ h => h)
          (blk_suf_ser (blk_suf w E EC _ R.finish lF)
            (by simp [codecRC2PP, fin2PC, CodecCode.des_length, finGlue,
              Computational.Proofs.WordRAM.Compile.CompileCodec2.splitCode,
              Computational.Proofs.WordRAM.Compile.CompileCodec2.store3Code, finLoadCode])),
        fun _ _ _ h => decodeOut_of_outWord hw0 pqLawful (tyLF_noTbl _ hS3.lf) _ rfl h.1 h.2⟩ }

end Resid2SzW

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP
