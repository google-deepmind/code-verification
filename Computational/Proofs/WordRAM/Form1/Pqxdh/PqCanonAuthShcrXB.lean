/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqDynSites  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueryInst
import Computational.Proofs.WordRAM.Compile.PqSingleStage
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Per-tag `RedGenOK`, `GsuppFiniteAll`, `compileComp` lengths, and `CompXB` bounds for `Auth.shcr` (`PqCanonAuthShcrXB`)

Untrusted, proofs only (`Computational/Proofs/`). Provides the **`capG : AuthPTag → ℕ`-parametric**
and **`F : AuthNatFuels`-parametric** compiler / `CompXB` foundation for `Auth.shcr`
(`canonAuShcrR2 S b w hw0`):

1. **Per-tag `pqECNatAuthPrimG` & `RedGenOK 35` (§1):**
   * `pqECNatAuthPrimG w hw0 capG := pqECNatReSampG w hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) capG`.
   * Exact invariance `compLen_pqECNatReSampG_eq` and `compReq_pqECNatReSampG_eq` (so `compLen`,
     `compReq`, and `shcrAH_phases_le`'s `≤ 2000000` `LayoutOK` bounds transfer verbatim to ANY
     per-tag `capG : AuthPTag → ℕ`).
   * Closed `RedGenOK 35` (`RAMMacros.none`) at `nativeAnsAG pqAuthPrimAnsBridge capG` for every
     two-stage canonicalized `pqAuthPrimIface` reduction (`canonAuthPrim_pqAuthEMFG_redGenOK2`),
     specialized to `canonAuShcrR2` (`shcr_genG`).
   * Companion `canonAuShcrNatRC2_G` specializing `PqCanonAuthShcrDs.canonAuShcrNatRC2_ec`.
2. **Per-tag `GsuppFiniteAll`, `CompXB`, and `compileComp.length = compLen` (`hl*` dischargers) (§2):**
   * `gsuppFiniteAll_nativeAnsAG` / `pqAuthPrim_gsuppFiniteAllG` (generic `capG : AuthPTag → ℕ`)
     and uniform `pqAuthPrim_gsuppFiniteAll` (`nativeAnsA cap`), unlocking `CompXBExact.compXB_exactX`
     for every phase without imposing any hardcoded cap.
   * All six `shcr_compileLen_{init,pre,cd,res,post,fin}_G` (plus uniform specializations),
     discharging `hlI / hlP / hlC / hlR / hlO / hlF` in `PqCanonAuthShcrDs`.
3. **`DynSites` run-local size-cost bridge (§3):**
   * `pqAuthNatSiteD w capG` (`SiteD.ofSize 1377 1377 (pqSz w) ...`) using
     `PqAuthMFTable.pqAuthEMF_opTableOKSize_opB` and `PqMFSampR.sitesOK_of_compOps`.
   * `exactX_le_dynXG` and instantiations on all 6 phases of `canonAuShcrR2`.
4. **Closed-form `exactX` bounds & `ShcrNonStepResid` packagers (§4):**
   * `shcr_exactX_cd_eq_zero`: `exactX ... chDone ρ = 0` (`xCD` passes for ANY `F : AuthNatFuels`!).
   * `shcr_exactX_init_le_G`: `exactX ... init (.cons x .nil) ≤ 594888` (at most 4 samplers each
     with `sampX = 6` + `emptyRoBothAvlE`'s 8 zero-length byte literal ops bounded by
     `1377 * 432 = 594864` via `pqAuthEMF_opTableOKSize_opB`, independent of `x`, `S`, `b`, `w`,
     and `capG`; `xInit` passes whenever `594888 ≤ F.shcrXI`).
   * `shcr_exactX_finish_nil_eq_zero` and closed-form `shcr_exactX_finish_le_G` (`findM K_on scRR`
     with `kemDecaps` + 3 length-first `pbytesEq` checks — using `pqSz` so independent of `dec`
     length, linear in `min K_on scRR.length`, `|scTSk|`, max `|rrCt|`, `|y.1|`, `|y.2|`, `|scTPk|`,
     and `capG (.inl .kemDecaps)`).
   * `shcr_xInit_G`, `shcr_xCD_G`, `shcr_xFin_G` (plus uniform `shcr_xInit`, `shcr_xCD`,
     `shcr_xFin` targeting `ShcrNonStepResid` directly), and `dynX`-based packagers
     `shcr_xPre_of_dynXG`, `shcr_xRes_of_dynXG`, `shcr_xPost_of_dynXG` for `xPre` / `xRes` /
     `xPost`.
5. **Reference per-tag cap & Regime A / Regime B satisfiability witnesses (§5):**
   * `shcrRefCapG B_kem B_spqr B_aead : AuthPTag → ℕ` (4096 for all fixed non-KEM handshake/auth
     tags, `B_kem` for KEM tags with reference `2 ^ 18`, `B_spqr` / `B_aead` for SPQR / AEAD).
   * Machine-checked `Fits w (shcrRefCapG ... g)` and `shcrFinishIterBound` fit witnesses at both
     Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB

open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros packBits wordsFor)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface Ops PB Sig SigCodec
  TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH shcrKindChDoneC shcrKindFinishC shcrKindInitC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll fsWordA_ansFinite
  gsupp_finite_of_ansFinite wfin wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB
  pqAuthEMF_opTableOKSize_opB pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps redOps2B
  redOps2_of_redOps2B sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthPrimIface_shape)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqLawful wfit_of_pbTy)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn2 ansBridgeReSamp canonAuthPrimR2 canonAuthPrimR2_queriesIn pqAuthPrimW_ofQ_toQ pqAuthPrimWireSecW queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2 redOps2B_reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn2 clampPhase1
  redOps2B_pqAuthMFOpB_clampIn2 reSampC_clampPhase1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (canonAuShcrNatRC2_ec
  shcr_layoutOK_of_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrFB shcrHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOps2B_canonAuthPrimR2_pqAuthMFOpB
  shcrAH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG nativeQueryCodeG pqECNatReSampG pqECNatReSampG_queryX_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge layNoNat
  pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer)

/-! ## 1. Per-tag `pqECNatAuthPrimG`, `compLen`/`compReq` invariance, and `RedGenOK 35` -/

/-- Native re-sampled macro-free `ExtCodeC` for `pqAuthPrimIface` with **per-tag** answer length
cap `capG : AuthPTag → ℕ`. -/
@[expose] def pqECNatAuthPrimG (w : Nat) (hw : 0 < w) (capG : AuthPTag → Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSampG w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer (w := w) hw) capG

theorem compLen_pqECNatReSampG_eq {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen E (pqECNatReSampG w hw f hI Sr capG) cm =
        compLen E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compLen_pqECNatReSampG_eq E w hw f hI Sr capG cap

theorem compReq_pqECNatReSampG_eq {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}
    (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w)
    (capG : I.Tag → Nat) (cap : Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compReq E (pqECNatReSampG w hw f hI Sr capG) cm =
        compReq E (pqECNatReSamp w hw f hI Sr cap) cm :=
  PqCanonSimHoles.compReq_pqECNatReSampG_eq E w hw f hI Sr capG cap

/-- Specialized `compLen` invariance for `pqECNatAuthPrimG` vs `pqECNatAuthPrim`. -/
theorem compLen_pqECNatAuthPrimG_eq (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w)
    (capG : AuthPTag → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    compLen E (pqECNatAuthPrimG w hw capG) cm =
      compLen E (pqECNatAuthPrim w hw cap) cm := by
  dsimp only [pqECNatAuthPrimG, pqECNatAuthPrim]
  exact compLen_pqECNatReSampG_eq (I := pqAuthPrimIface) E w hw (pqBaseSampFn w hw) rfl
    (pqAuthPrimQuerySer (w := w) hw) capG cap cm

/-- Specialized `compReq` invariance for `pqECNatAuthPrimG` vs `pqECNatAuthPrim`. -/
theorem compReq_pqECNatAuthPrimG_eq (E : ExtCode pqAtomicOps) (w : Nat) (hw : 0 < w)
    (capG : AuthPTag → Nat) (cap : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t) :
    compReq E (pqECNatAuthPrimG w hw capG) cm =
      compReq E (pqECNatAuthPrim w hw cap) cm := by
  dsimp only [pqECNatAuthPrimG, pqECNatAuthPrim]
  exact compReq_pqECNatReSampG_eq (I := pqAuthPrimIface) E w hw (pqBaseSampFn w hw) rfl
    (pqAuthPrimQuerySer (w := w) hw) capG cap cm

section PerTagLayoutAndReq

variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : AuthNatFuels)
  (capG : AuthPTag → Nat)

theorem shcr_layoutOK_fin_G :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) capG)
        (canonAuShcrR2 S b w (by omega)).finish) :=
  shcr_layoutOK_of_le w n _
    ((compReq_pqECNatAuthPrimG_eq _ w (by omega) capG authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (by omega)).2.2.2.2.2.2)

end PerTagLayoutAndReq

/-- Sampler extra-time of `pqECNatAuthPrimG` is identically `6`. -/
theorem pqECNatAuthPrimG_sampX (w : Nat) (hw : 0 < w) (capG : AuthPTag → Nat)
    (s : (reSampI pqAuthPrimIface (pqBaseSampFn w hw)).smp.Samp)
    (x : ((reSampI pqAuthPrimIface (pqBaseSampFn w hw)).smp.sDom s).denote) :
    (pqECNatAuthPrimG w hw capG).sampX s x = 6 := by
  dsimp only [pqECNatAuthPrimG]
  exact pqECNatReSampG_sampX (I := pqAuthPrimIface) w hw (pqBaseSampFn w hw) rfl
    (pqAuthPrimQuerySer (w := w) hw) capG s x

/-! ## 2. Per-tag `GsuppFiniteAll`, `CompXB`, and `compileComp` length dischargers -/

/-- Padding constant bounding `(t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L`
on `layNoNat L = true` layouts. -/
@[expose] def layPad1 {S : Sig} : {t : Ty S} → Lay t → Nat
  | _, .unit => 0
  | _, .bool => 0
  | _, .base _ _ => 1
  | _, .opt L => layPad1 L + 1
  | _, .prod L M => layPad1 L + layPad1 M
  | _, .sum L M => max (layPad1 L) (layPad1 M) + 1
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => 0

private theorem wordEnc_one_le_layEnc {S : Sig} [SigCodec S] :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true → ∀ (v : t.denote),
      (t.wordEnc 1 v).length ≤ 2 * (layEnc sEnc L v).length + layPad1 L
  | _, .unit, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .bool, _, _ => by simp [layEnc, layPad1, Ty.wordEnc]
  | _, .base b _, _, v => by
      have hlen : ((Ty.base b : Ty S).wordEnc 1 v).length =
          wordsFor 1 ((SigCodec.codec b).encode v).length + 1 := by
        simp only [Ty.wordEnc, List.length_cons, packBits_length (by decide : 0 < 1)]
      have hwf : wordsFor 1 ((SigCodec.codec b).encode v).length =
          ((SigCodec.codec b).encode v).length := by
        simp [wordsFor]
      rw [hlen, hwf]
      simp only [layEnc, sEnc, layPad1]
      omega
  | _, .opt _, _, none => by simp [layEnc, layPad1, Ty.wordEnc]; omega
  | _, .opt L, h, some a => by
      have ih := wordEnc_one_le_layEnc L h a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .prod L M, h, v => by
      have ih1 := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 v.1
      have ih2 := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 v.2
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_append]
      omega
  | _, .sum L _, h, .inl a => by
      have ih := wordEnc_one_le_layEnc L (Bool.and_eq_true_iff.1 h).1 a
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .sum _ M, h, .inr b => by
      have ih := wordEnc_one_le_layEnc M (Bool.and_eq_true_iff.1 h).2 b
      simp only [layEnc, layPad1, Ty.wordEnc, List.length_cons]
      omega
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ =>
      Bool.noConfusion h

/-- Any `PqIfaceAnsBridge` with `wfin (I.cod g)` has **finite guarded supports** under the
per-tag answer predicate `nativeAnsAG B capG` (for ANY `capG : I.Tag → ℕ`). -/
theorem gsuppFiniteAll_nativeAnsAG {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (capG : I.Tag → Nat)
    (hfin : ∀ g : I.Tag, wfin (I.cod g)) :
    GsuppFiniteAll I (nativeAnsAG B capG) := by
  refine gsupp_finite_of_ansFinite (nativeAnsAG B capG) fun g x => ?_
  refine (fsWordA_ansFinite pqLawful 1 (2 * capG g + layPad1 (B.codLay g)) I hfin g x).subset ?_
  intro y hy
  change (((I.cod g).wordEnc 1 y).flatMap (_root_.MainSecurity.wordBits 1)).length ≤
    2 * capG g + layPad1 (B.codLay g)
  rw [Computational.Proofs.WordRAM.DslWordCodecProofs.flatMap_wordBits_length, Nat.mul_one]
  have hcap : (layEnc sEnc (B.codLay g) y).length ≤ capG g := hy
  exact (wordEnc_one_le_layEnc (B.codLay g) (B.noNat g) y).trans (by omega)

/-- Re-sampled `pqAuthPrimIface` has finite guarded supports under **any** per-tag `capG`. -/
theorem pqAuthPrim_gsuppFiniteAllG (f : SampFn pqAuthPrimIface) (capG : AuthPTag → Nat) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG) :=
  gsuppFiniteAll_nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (pqAuthPrimIface_shape.cod g)))

/-- Uniform specialization (`capG := fun _ => cap`): matches `pqAuthPrimAnsBridge.nativeAnsA cap`. -/
theorem pqAuthPrim_gsuppFiniteAll (f : SampFn pqAuthPrimIface) (cap : Nat) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f)
      ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA cap) :=
  pqAuthPrim_gsuppFiniteAllG f (fun _ => cap)

/-- Instant `CompXB` witness via `exactX` on `reSampI pqAuthPrimIface f` at ANY per-tag `capG`
and ANY compiler `E`, `EC`. -/
theorem compXB_exactX_pqAuthPrimG (f : SampFn pqAuthPrimIface) (capG : AuthPTag → Nat)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface f))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface f) Γ t) :
    CompXB (I := reSampI pqAuthPrimIface f)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG) E EC cm
      (exactX (I := reSampI pqAuthPrimIface f)
        (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG) E EC cm) :=
  compXB_exactX (I := reSampI pqAuthPrimIface f) _ E EC (pqAuthPrim_gsuppFiniteAllG f capG) cm

/-! ### `compileComp` length dischargers (`hlI / hlP / hlC / hlR / hlO / hlF` for `PqCanonAuthShcrDs`) -/

section CompileLen

end CompileLen

section CompileLenUniform

end CompileLenUniform

/-! ## 3. Run-local `DynSites` size-cost bridge (`pqAuthNatSiteD`) -/

/-- `redOps2B pqAuthMFOpB` holds on `canonAuShcrR2 S b w hw0`. -/
theorem canonAuShcrR2_pqAuthMFOpB (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w) :
    redOps2B pqAuthMFOpB (canonAuShcrR2 S b w hw0) = true := by
  show redOps2B pqAuthMFOpB
    (reSampR2 (pqBaseSampFn w hw0)
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))) = true
  rw [redOps2B_reSampR2, redOps2B_canonAuthPrimR2_pqAuthMFOpB, redOps2B_pqAuthMFOpB_clampIn2]
  exact shcrAH_pqAuthMFOpB S b

section PhaseDynX

end PhaseDynX

/-! ## 4. Closed-form `exactX` bounds & `CompXB` packagers (`init`, `chDone`, `finish`) -/

private theorem csSup_image_le_const {α : Type} {S : Set α} {f : α → Nat} {c : Nat}
    (hf : ∀ x ∈ S, f x ≤ c) : sSup (f '' S) ≤ c := by
  by_cases hne : (f '' S).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx, hfx⟩ => hfx ▸ hf x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le c

private theorem loopX_le_mul_const {α : Type} (K : Nat) (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x ≤ C) : loopX K xs f ≤ min K xs.length * C := by
  unfold loopX
  calc ((xs.take K).map f).sum
      ≤ ((xs.take K).map (fun _ => C)).sum :=
        List.sum_le_sum fun x hx => hf x (List.mem_of_mem_take hx)
    _ = (xs.take K).length * C := by simp [List.map_const']
    _ = min K xs.length * C := by rw [List.length_take, Nat.min_comm]

private theorem exactX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ}
    {m n : Nat} (hc : exactX A E EC c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ n) :
    exactX A E EC (.bind c k) ρ ≤ m + n :=
  Nat.add_le_add hc (csSup_image_le_const hk)

private theorem dynX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ}
    {m n : Nat} (hc : dynX A W c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ n) :
    dynX A W (.bind c k) ρ ≤ m + n :=
  Nat.add_le_add hc (csSup_image_le_const hk)

/-- **`chDone` has ZERO extra time identically** (for ANY `A`, ANY `E`, ANY `EC` — zero ops,
zero queries, zero samplers!). -/
theorem shcr_exactX_cd_eq_zero (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (bb : Bool) :
    exactX A E EC (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons bb .nil)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact exactX_bind_le (m := 0) (n := 0) le_rfl fun _ _ => le_rfl

/-- Exact constant upper bound on `exprExtra (pqAuthEMF w) emptyRoBothAvlE ρ`: the two empty
AVL shadow tables contain 8 empty byte-literal ops (`1 × bytesLit 192 []`, `2 × bytesLit 32 []`,
`5 × pbytesLit 32 []`), total `cost + ioW = 416 + 16 = 432`, so `≤ 1377 * 432 = 594864`. -/
theorem emptyRoBothAvlE_exprExtra_le {w : Nat} (hw : 64 ≤ w)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprExtra (pqAuthEMF w)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoBothAvlE ρ ≤
      594864 := by
  have hop := pqAuthEMF_opTableOKSize_opB w hw
  have h192 : (pqAuthEMF w).opX (.bytesLit 192 []) () ≤ 1377 * 192 + 1377 * 2 :=
    hop (.bytesLit 192 []) (by decide) ()
  have h32b : (pqAuthEMF w).opX (.bytesLit 32 []) () ≤ 1377 * 32 + 1377 * 2 :=
    hop (.bytesLit 32 []) (by decide) ()
  have h32p : (pqAuthEMF w).opX (.pbytesLit 32 []) () ≤ 1377 * 32 + 1377 * 2 :=
    hop (.pbytesLit 32 []) (by decide) ()
  dsimp only [
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoBothAvlE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoAvlE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.emptyRoRootAvlE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPair32E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPbytesPair32E,
    exprExtra, Expr.eval]
  omega

private theorem loopX_eq_zero {α : Type} (K : Nat) (xs : List α) (f : α → Nat)
    (hf : ∀ a, f a = 0) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f = 0 := by
  change ((xs.take K).map f).sum = 0
  induction xs.take K with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, hf a, ih]

private theorem foldrX_eq_zero {α β : Type} (step : α → β → β) (cost : α → β → Nat)
    (xs : List α) (z : β) (hc : ∀ a b, cost a b = 0) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX step cost xs z = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
      simp only [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX, hc, ih]

private theorem exprExtra_eq_zero_of_opsB {S : Sig} {O : Ops S} (E : ExtCode O) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB (fun _ => false) e = true →
      ∀ ρ : Env Γ, exprExtra E e ρ = 0 := by
  intro Γ t e h ρ
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      simp [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB] at h
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      exact ih h ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, iha h.1 ρ, ihb h.2 ρ]
  | letE x b ihx ihb =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihx h.1 ρ, ihb h.2 (.cons (x.eval ρ) ρ)]
  | ite c a b ihc iha ihb =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihc h.1 ρ, iha h.2.1 ρ, ihb h.2.2 ρ, Nat.max_self]
  | caseOpt e n s ihe ihn ihs =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact ihn h.2.1 ρ
      | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e l r ihe ihl ihr =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact ihl h.2.1 (.cons a ρ)
      | inr b => exact ihr h.2.2 (.cons b ρ)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1 ρ, Nat.zero_add]
      exact loopX_eq_zero K _ _ fun x => ihq h.2 (.cons x ρ)
  | foldrB K l z f ihl ihz ihf =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihl h.1 ρ, ihz h.2.1 ρ, Nat.zero_add]
      exact foldrX_eq_zero _ _ _ _ fun x acc => ihf h.2.2 (.cons x (.cons acc ρ))
  | tset m i a ihm ihi iha =>
      simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB,
        Bool.and_eq_true] at h
      simp only [exprExtra, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

private theorem exactX_ret_noOp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    (h : Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB (fun _ => false) e = true) :
    exactX A E EC (.ret e) ρ ≤ 0 :=
  (exprExtra_eq_zero_of_opsB E e h ρ).le

private theorem exactX_sample_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} {ρ : Env Γ} {m : Nat}
    (he : exprExtra E e ρ = 0) (hs : EC.sampX s (e.eval ρ) ≤ m) :
    exactX A E EC (.sample s e) ρ ≤ m := by
  simp only [exactX, he, Nat.zero_add]; exact hs

private theorem shcr_init_body_exactX_le_ren (S : Setup) (b : QueryBudget)
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface f))
    (hsx : ∀ s v, EC.sampX s v ≤ 6)
    {Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, _root_.ReductionDsl.Var
      [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy),
       .prod (PB 1568) (PB 3168)] u → _root_.ReductionDsl.Var
      (.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy) :: Δ) u)
    (ξ0 : ∀ {u}, _root_.ReductionDsl.Var [.prod (PB 1568) (PB 3168)] u →
      _root_.ReductionDsl.Var Δ u)
    (hξ : @ξ = @Computational.Proofs.SignalPqxdh.AtomicLift.liftRen _ _ _ _ @ξ0)
    (ρ : Env Δ) :
    exactX A E EC
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths
          (compRename ξ0
            (mapComp tlAuthPrim
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC S b.q_total)))))
      ρ ≤ 24 := by
  let _ := @ξ; let _ := hξ
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0
  · simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC,
      h0, ↓reduceIte, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, mapComp,
      compRename, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC,
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC]
    refine (exactX_bind_le (m := 6) (n := 0) (exactX_sample_le rfl (hsx _ _))
      fun _ _ => exactX_ret_noOp rfl).trans (by decide)
  · simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC,
      h0, ↓reduceIte, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, mapComp,
      compRename, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC,
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC]
    exact exactX_bind_le (m := 6) (n := 18) (exactX_sample_le rfl (hsx _ _))
      fun _ _ => exactX_bind_le (m := 6) (n := 12) (exactX_sample_le rfl (hsx _ _))
        fun _ _ => exactX_bind_le (m := 6) (n := 6) (exactX_sample_le rfl (hsx _ _))
          fun _ _ => exactX_bind_le (m := 6) (n := 0) (exactX_sample_le rfl (hsx _ _))
            fun _ _ => exactX_ret_noOp rfl

/-- Closed-form `exactX` upper bound for clamped `(canonAuShcrR2 S b w hw).init` at input byte
bounds `(L1, L2)`: `594888` (`≤ 4` samplers + `emptyRoBothAvlE`) plus the two `pbytesTakeK` clamps
(`1568` and `3168`). At `ShcrIn₁Honest x` (`L1 = 1568, L2 = 3168`), this is `≤ 15,000,000` for ALL
`n` (including `n = 2 ^ 130`). -/
@[expose] def shcrInitClampBound (L1 L2 : Nat) : Nat :=
  1377 * (3136 + ((L1 + 31) / 32 + 51)) +
    1377 * (6336 + ((L2 + 31) / 32 + 101)) + 594888

theorem shcr_exactX_init_le_G (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))))
    (capG : AuthPTag → Nat) (x : Bytes × Bytes) {L1 L2 : Nat}
    (hx1 : x.1.length ≤ L1) (hx2 : x.2.length ≤ L2) :
    exactX (I := reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) A (pqAuthEMF w)
      (pqECNatAuthPrimG w (shcr_hw0 hw) capG)
      (canonAuShcrR2 S b w (shcr_hw0 hw)).init (.cons x .nil) ≤
      shcrInitClampBound L1 L2 := by
  have hw0 : 0 < w := shcr_hw0 hw
  have hop := pqAuthEMF_opTableOKSize_opB w hw
  have hClamp : exprExtra (pqAuthEMF w)
      (clampFixedE (.prod (PB 1568) (PB 3168)) (.var .zero))
      (.cons x .nil : Env [.prod (PB 1568) (PB 3168)]) ≤
      1377 * (3136 + ((L1 + 31) / 32 + 51)) +
        1377 * (6336 + ((L2 + 31) / 32 + 101)) := by
    have ht1 := hop (.pbytesTakeK 1568 1568) (by decide) x.1
    have ht2 := hop (.pbytesTakeK 3168 3168) (by decide) x.2
    have htk1 : (x.1.take 1568).length ≤ 1568 := List.length_take_le 1568 x.1
    have htk2 : (x.2.take 3168).length ≤ 3168 := List.length_take_le 3168 x.2
    have hd1 : (x.1.length + 31) / 32 ≤ (L1 + 31) / 32 := Nat.div_le_div_right (by omega)
    have hd2 : (x.2.length + 31) / 32 ≤ (L2 + 31) / 32 := Nat.div_le_div_right (by omega)
    have hd1' : ((x.1.take 1568).length + 31) / 32 ≤ 49 :=
      (Nat.div_le_div_right (Nat.add_le_add_right htk1 31)).trans (by decide)
    have hd2' : ((x.2.take 3168).length + 31) / 32 ≤ 99 :=
      (Nat.div_le_div_right (Nat.add_le_add_right htk2 31)).trans (by decide)
    dsimp only [pqSz, _root_.ReductionDsl.Ops.ioW, Ty.io,
      _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.AtomicSort.io,
      _root_.ReductionDsl.AtomicPureOp.eval] at ht1 ht2
    have hc1568 : ((1568 : ℕ+) : ℕ) = 1568 := rfl
    have hc3168 : ((3168 : ℕ+) : ℕ) = 3168 := rfl
    rw [hc1568] at ht1
    rw [hc3168] at ht2
    change (0 + (pqAuthEMF w).opX (.pbytesTakeK 1568 1568) x.1) +
      (0 + (pqAuthEMF w).opX (.pbytesTakeK 3168 3168) x.2) ≤ _
    omega
  refine exactX_bind_le
    (m := 1377 * (3136 + ((L1 + 31) / 32 + 51)) + 1377 * (6336 + ((L2 + 31) / 32 + 101)))
    (n := 594888) hClamp fun xc _ => ?_
  refine exactX_bind_le (m := 24) (n := 594864)
    (shcr_init_body_exactX_le_ren S b (pqBaseSampFn w hw0) A (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 capG)
      (fun smp v => (pqECNatAuthPrimG_sampX w hw0 capG smp v).le)
      (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen renClamp1) renClamp1 rfl
      (.cons xc (.cons x .nil)))
    fun u _ => ?_
  have hE := emptyRoBothAvlE_exprExtra_le hw
    (.cons u (.cons xc (.cons x .nil : Env [.prod (PB 1568) (PB 3168)])))
  change exprExtra (pqAuthEMF w) (.pair (.fst .v0) (.pair (.snd .v0) _)) _ ≤ 594864
  simp only [exprExtra, Expr.v0, Nat.zero_add]
  exact hE

/-! ### `CompXB` field packagers (per-tag `capG`) -/

/-! ## 5. Reference per-tag cap schedule & Regime A / B satisfiability witnesses -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB
