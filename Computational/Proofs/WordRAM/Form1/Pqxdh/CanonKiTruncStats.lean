/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.KeyIndKindHSize

/-!
# Static Size & Tight `descBits ≤ 2 ^ 27` (`256 * descBits ≤ 2 ^ 35`) Bounds for `canonKiTruncR` (`CanonKiTruncStats`)

Untrusted, proofs only. Instantiates `PqMFTightKeyIndT` (`KiTNormBounds`, `kiT_phase_all`,
`kiT_descBits_keyInd_35`, `kiT_sig_envelope_ok`, `kiT_gdh_envelope_ok`) for the truncating
`KeyInd` sig/gdh normalizer `canonKiTruncC` / `canonKiTruncR` (`CanonKiTrunc`), and bridges the
uniform `pqECNatReSamp` budget to the guarded `pqECNatAuthSigDdhG w hw (2 ^ 15)` backend (`2 ^ 17`
bits on primitive/sig answers, `8` bits on DDH answers) used by `PqCanonSimHoles.keyIndPqMFRedsOf`.

Measured per-query static deltas (`canonKiTrunc_bounds`) vs. COORD-frozen `KeyInd` deltas:
* `compNodes`: measured **`dN = 27 ≤ 108`** (4× headroom; `12` canon + `15` `truncQ`);
* `pqTightCompLen`: measured **`dL = 602 ≤ 1100`** (COORD-approved exception; `203` canon + `399` `truncQ`);
* `compLitW`: measured **`dW = 0 ≤ 64`** (`truncE` introduces no literals);
* `compOpW pqOpW1954`: measured **`dO = 7816 ≤ 31264`** (`= 4 * 1954 ≤ 16 * 1954`, 4× headroom).

Per-query dynamic cost multiplier (via `CanonKiTrunc.cost_canonKiTruncQuery_ki` /
`CanonKiCompInst.K_ki_le_L5`): **`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`**.

Envelope checks (`64 ≤ w ≤ 192`, covering regime A `w = 64` and regime B `w = 192`):
* `compReq ≤ 365000` (measured max `208530` on `handle`), `dstMax ≤ 680000` (`dst + req ≤ 2 ^ 20`);
* total `compLen ≤ 900000` (measured `sig = 718940`, `gdh = 749160`);
* total `opW ≤ 10 ^ 7` (measured `sig = 3175320`, `gdh = 3343480`);
* `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for both `canonKiTSigR` and `canonKiTGdhR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats

open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMInstr RAMWordWindow natFieldBits ramProgramBits
  wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty bits pqAtomicOps
  pqAtomicSig pqSigAndDdhIface reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax
  wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW SmallP genW_let)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW compileExpr_genW_op exprOpW
  genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (pqEMF_extWOp_1954)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK canonKiSigDdh_bounds
  compKSB compKSB_clampPhase1 compKS_bounds_of_ksb compLen_pqECNatReSamp_le
  compLitW_le_two_size_nodes compLitW_reSampC compNodes_reSampC compOpW_reSampC compQueries_reSampC
  compReq_pqECNatReSamp_le_nodes compSamps_reSampC gdhH_finish_ksb gdhH_handle_ksb gdhH_init_ksb
  genW_pqNatQuery_shift pqOpW1954 pqTightCompLen pqTightCompLen_reSampC sigH_finish_ksb
  sigH_handle_ksb sigH_init_ksb wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT (KiTNormBounds add_len_le_20T
  add_req_le_20T close_1stage_35T kiTMapRed kiT_descBits_keyInd_35 kiT_gdh_envelope_ok
  kiT_phase_all kiT_sig_envelope_ok lit3_leT sum3_leT)
open Computational.Proofs.WordRAM.Compile.PqSampR (atomicSampCodeR_L64 pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen layW_bool layW_keyIndQ
  layW_pb layW_pbPair natFinishPC natFinishPC_size_wide natHandlePC natHandlePC_size_wide natInitPC
  natInitPC_size_wide natRC pbPairLay_phaseDesLen pbPairSer_root_len pbPqLay_phaseDesLen pbSer_len
  sp_pbPairSer sp_pbSer sp_unitSer unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay keyIndQLay keyIndQLay_layMaxK
  keyIndQLay_noList keyIndQLay_phaseDesLen_le keyIndRSer keyIndRSer_root_len_le pbPairLay pbPairSer
  pbPqLay pbSer sp_keyIndRSer unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Form1.KeyIndKindHSize (fgKeyInd1KeyGapDhKindAtomicProgH_size_le
  sigKeyInd1KeyKindAtomicProgH_size_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthSigDdhC
  canonAuthSigDdhQuery mapQueryComp querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncC
  canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps genW_codePrim_shift
  natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_20_le pqTightExprLen ramProgramBits_le_44_wide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthSigDdh pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1
  size_clampIn1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels
  bits_stepCostBudget_le_408_of_unboundedSide fits_of_le_two_pow_20)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le
  pqECNatAuthSigDdhG pqECNatReSampG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhQueryToAuth pqSigDdhToAuthC)

/-! ## 1. Static `KiTNormBounds` for `canonKiTruncC` (`27 / 602 / 0 / 7816`) -/

section NormBounds

private theorem exprLitW_truncE_zero :
    ∀ {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t),
      exprLitW e = 0 → exprLitW (truncE t e) = 0
  | _, .base b, e, h => by
      cases b <;> simp only [truncE, exprLitW, h]
  | _, .prod a b, e, h => by
      dsimp only [truncE, exprLitW]
      have ha := exprLitW_truncE_zero a (.fst e) (by simp [exprLitW, h])
      have hb := exprLitW_truncE_zero b (.snd e) (by simp [exprLitW, h])
      omega
  | Γ, .opt a, e, h => by
      dsimp only [truncE, exprLitW]
      have ha := exprLitW_truncE_zero a (.var .zero : Expr pqAtomicOps (a :: Γ) a) rfl
      omega
  | _, .unit, _, h | _, .bool, _, h | _, .nat, _, h | _, .sum _ _, _, h
  | _, .list _, _, h | _, .tbl _, _, h => h

/-- Per-tag static bounds for `truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)` on `KiTruncTag`:
worst case is `drKeyT` (`hkdfDerive96`): `13` AST nodes, `393` `pqTightExprLen`, `0` literal-width
bits, and `3 * 1954 = 5862` wide-op budget. -/
theorem truncE_var_stats {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : KiTruncTag g) :
    let e' : Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) (pqAuthSigAndDdhIface.cod g) :=
      truncE _ (.var .zero)
    exprNodes e' ≤ 13 ∧
      pqTightExprLen e' ≤ 393 ∧
      exprLitW e' = 0 ∧
      exprOpW pqOpW1954 e' ≤ 5862 := by
  intro e'
  have hLit : exprLitW e' = 0 := exprLitW_truncE_zero _ (.var .zero) rfl
  rcases g with (t | t) | (m | u)
  · cases t <;> exact ⟨
      by simp [e', truncE, exprNodes],
      by simp [e', truncE, pqTightExprLen, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op],
      hLit,
      by simp [e', truncE, exprOpW, pqOpW1954]⟩
  · exact False.elim hg
  · refine ⟨
      by simp [e', truncE, exprNodes, _root_.SignalPqxdh.Costed.sigAndDdhOracle],
      by simp [e', truncE, pqTightExprLen, _root_.SignalPqxdh.Costed.sigAndDdhOracle,
        Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.isPqMFTbl0Op],
      hLit,
      by simp [e', truncE, exprOpW, pqOpW1954, _root_.SignalPqxdh.Costed.sigAndDdhOracle]⟩
  · exact False.elim hg

/-- Exact additive static count transfer for `canonKiTruncC W ∘ pqSigDdhToAuthC`:
measured per-query deltas are **`(27, 602, 0, 7816)`** (`12 + 15`, `203 + 399`, `0`, `1954 + 5862`). -/
theorem canonKiTrunc_bounds (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      compNodes (canonKiTruncC W (pqSigDdhToAuthC c)) ≤ compNodes c + 27 * compQueries c ∧
      pqTightCompLen (canonKiTruncC W (pqSigDdhToAuthC c)) ≤
        pqTightCompLen c + 602 * compQueries c ∧
      compSamps (canonKiTruncC W (pqSigDdhToAuthC c)) = compSamps c ∧
      compQueries (canonKiTruncC W (pqSigDdhToAuthC c)) = compQueries c ∧
      compLitW (canonKiTruncC W (pqSigDdhToAuthC c)) = compLitW c ∧
      compOpW pqOpW1954 (canonKiTruncC W (pqSigDdhToAuthC c)) ≤
        compOpW pqOpW1954 c + 7816 * compQueries c := by
  intro Γ t c
  induction c with
  | ret e =>
    simp [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen, compSamps,
      compQueries, compLitW, compOpW]
  | sample s e =>
    simp [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen, compSamps,
      compQueries, compLitW, compOpW]
  | query g e =>
    obtain ⟨bN, bL, bS, bQ, bW, bO⟩ := canonKiSigDdh_bounds W (.query g e)
    have bO' : compOpW pqOpW1954 (canonAuthSigDdhC W (pqSigDdhToAuthC (.query g e))) ≤
        compOpW pqOpW1954 (.query g e) + 1954 * compQueries (.query g e) := bO
    rcases g with t0 | (m | ⟨⟩)
    · obtain ⟨tN, tL, tW, tO⟩ := truncE_var_stats (Γ := _) (.inl (.inl t0)) trivial
      exact ⟨
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left bN 1) (Nat.add_le_add_left tN 1))
          (by dsimp only [compNodes, compQueries]; omega),
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add bL tL) 6)
          (by dsimp only [pqTightCompLen, compQueries]; omega),
        bS,
        bQ,
        (congrArg₂ Nat.add bW tW).trans (Nat.add_zero _),
        Nat.le_trans (Nat.add_le_add bO' tO) (by dsimp only [compOpW, compQueries]; omega)⟩
    · obtain ⟨tN, tL, tW, tO⟩ := truncE_var_stats (Γ := _) (.inr (.inl m)) trivial
      exact ⟨
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left bN 1) (Nat.add_le_add_left tN 1))
          (by dsimp only [compNodes, compQueries]; omega),
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add bL tL) 6)
          (by dsimp only [pqTightCompLen, compQueries]; omega),
        bS,
        bQ,
        (congrArg₂ Nat.add bW tW).trans (Nat.add_zero _),
        Nat.le_trans (Nat.add_le_add bO' tO) (by dsimp only [compOpW, compQueries]; omega)⟩
    · dsimp only [pqSigDdhToAuthC, pqSigDdhQueryToAuth, canonAuthSigDdhC, canonKiTruncC,
        mapQueryComp, canonKiTruncQuery, compNodes, pqTightCompLen, compSamps, compQueries,
        compLitW, compOpW] at bN bL bS bQ bW bO' ⊢
      exact ⟨by omega, by omega, bS, bQ, bW, by omega⟩
  | bind c k ihc ihk =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ihc
    obtain ⟨n2, l2, s2, q2, w2, o2⟩ := ihk
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | ite b c d ihc ihd =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ihc
    obtain ⟨n2, l2, s2, q2, w2, o2⟩ := ihd
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | caseOpt e n s ihn ihs =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ihn
    obtain ⟨n2, l2, s2, q2, w2, o2⟩ := ihs
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | caseSum e l r ihl ihr =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ihl
    obtain ⟨n2, l2, s2, q2, w2, o2⟩ := ihr
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | iter n e b ih | findM n e b ih | anyM n e b ih | mapM n e b ih =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ih
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, s1, q1, by omega, by omega⟩
  | consumeFirstM K l p mk ih =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ih
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, s1, q1, by omega, by omega⟩
  | foldM K l z f ih =>
    obtain ⟨n1, l1, s1, q1, w1, o1⟩ := ih
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, s1, q1, by omega, by omega⟩

/-- **Measured `KiTNormBounds`** for `canonKiTruncC W ∘ pqSigDdhToAuthC`:
`(dN, dL, dW, dO) = (27, 602, 0, 7816)`. -/
theorem kiTNormBounds_canonKiTrunc (W : CanonWidths) :
    KiTNormBounds (fun c => canonKiTruncC W (pqSigDdhToAuthC c)) 27 602 0 7816 := by
  refine ⟨fun c => ?_⟩
  obtain ⟨hN, hL, hS, hQ, hW, hO⟩ := canonKiTrunc_bounds W c
  exact ⟨hN, hL, hS.le, hQ.le, by omega, hO⟩

end NormBounds

/-! ## 2. Per-phase `compLen` / `compReq` bounds & uniform-`pqECNatReSamp` `descBits` -/

section PhaseBounds

/-- Per-phase `compLen` / `compReq` bounds for `canonKiTSigR` over uniform `pqECNatAuthSigDdh`
(tight `dN = 27, dL = 602`: `init ≤ 2800 / 1500`, `handle ≤ 717000 / 208530`, `finish ≤ 500 / 350`,
sum `≤ 720300 ≤ 900000`). -/
theorem canonKiTSig_phase_bounds (S : Setup) (b : QueryBudget) {w cap : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdh w hw0 cap
    let R := canonKiTSigR S b w hw0
    compLen E EC R.init ≤ 2800 ∧ compReq E EC R.init ≤ 1500 ∧
      compLen E EC R.handle ≤ 717000 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 500 ∧ compReq E EC R.finish ≤ 350 := by
  have hw0 : 0 < w := by omega
  have h1 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init (compKSB_clampPhase1 (sigH_init_ksb S b))
  have h2 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (sigKeyInd1KeyKindAtomicProgH S b).handle (sigH_handle_ksb S b)
  have h3 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (sigKeyInd1KeyKindAtomicProgH S b).finish (sigH_finish_ksb S b)
  exact ⟨le_trans h1.1 (by decide), le_trans h1.2.1 (by decide),
    le_trans h2.1 (by decide), le_trans h2.2.1 (by decide), h3.1, h3.2.1⟩

/-- Per-phase `compLen` / `compReq` bounds for `canonKiTGdhR` over uniform `pqECNatAuthSigDdh`
(tight `dN = 27, dL = 602`: `init ≤ 10500 / 14000`, `handle ≤ 715940 / 208530`,
`finish ≤ 23220 / 5040`, sum `≤ 749660 ≤ 900000`). -/
theorem canonKiTGdh_phase_bounds (S : Setup) (b : QueryBudget) {w cap : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdh w hw0 cap
    let R := canonKiTGdhR S b w hw0
    compLen E EC R.init ≤ 10500 ∧ compReq E EC R.init ≤ 14000 ∧
      compLen E EC R.handle ≤ 715940 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 23220 ∧ compReq E EC R.finish ≤ 5040 := by
  have hw0 : 0 < w := by omega
  have h1 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init (compKSB_clampPhase1 (gdhH_init_ksb S b))
  have h2 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle (gdhH_handle_ksb S b)
  have h3 := kiT_phase_all (cap := cap) (kiTNormBounds_canonKiTrunc tightWidths) hw
    (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0)
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish (gdhH_finish_ksb S b)
  exact ⟨le_trans h1.1 (by decide), le_trans h1.2.1 (by decide), h2.1, h2.2.1, h3.1, h3.2.1⟩

/-- Per-phase `compLen` / `compReq` bounds for `canonKiTSigR` over guarded
`pqECNatAuthSigDdhG w hw0 m`. -/
theorem canonKiTSig_phase_boundsG (S : Setup) (b : QueryBudget) {w m : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTSigR S b w hw0
    compLen E EC R.init ≤ 2800 ∧ compReq E EC R.init ≤ 1500 ∧
      compLen E EC R.handle ≤ 717000 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 500 ∧ compReq E EC R.finish ≤ 350 := by
  have hw0 : 0 < w := by omega
  obtain ⟨l1, r1, l2, r2, l3, r3⟩ := canonKiTSig_phase_bounds S b (cap := 0) hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l1
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r1
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l2
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r2
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l3
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r3

/-- Per-phase `compLen` / `compReq` bounds for `canonKiTGdhR` over guarded
`pqECNatAuthSigDdhG w hw0 m`. -/
theorem canonKiTGdh_phase_boundsG (S : Setup) (b : QueryBudget) {w m : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTGdhR S b w hw0
    compLen E EC R.init ≤ 10500 ∧ compReq E EC R.init ≤ 14000 ∧
      compLen E EC R.handle ≤ 715940 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 23220 ∧ compReq E EC R.finish ≤ 5040 := by
  have hw0 : 0 < w := by omega
  obtain ⟨l1, r1, l2, r2, l3, r3⟩ := canonKiTGdh_phase_bounds S b (cap := 0) hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l1
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r1
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l2
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r2
  · simpa [PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw0 m 0] using l3
  · simpa [PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw0 m 0] using r3

end PhaseBounds

/-! ## 3. Guarded `pqECNatReSampG` / `pqECNatAuthSigDdhG` bridge & `descBits ≤ 2 ^ 27` closer -/

section GuardedDescBits

/-- Generic 1-stage `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` closer for `reSampR f (kiTMapRed N R0)`
over a per-tag guarded `pqECNatReSampG` table (`capG g ≤ wordCap w`), matching
`PqMFTightKeyIndT.kiT_descBits_keyInd_35` at the COORD-frozen `KeyInd` envelope. -/
theorem kiTG_descBits_keyInd_35 {ιW κ : Type} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {B : PqIfaceAnsBridge pqAuthSigAndDdhIface Wspec}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {N : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqSigAndDdhIface Γ t → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {dN dL dW dO : Nat} (hN : KiTNormBounds N dN dL dW dO)
    (B_mult : Nat) {w cP WpcI WpcS WpcF dstMax : Nat}
    (capG : pqAuthSigAndDdhIface.Tag → Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcapG : ∀ g, capG g ≤ wordCap w)
    (hcP : cP ≤ 12000) (hWpc : WpcI + WpcS + WpcF ≤ 1000000) (hdst : dstMax ≤ 680000)
    (f : SampFn pqAuthSigAndDdhIface)
    (hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w)
    (R0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hpcI : NatPhaseOK (2 ^ 20) cP WpcI dstMax rc.init)
    (hpcS : NatPhaseOK (2 ^ 20) cP WpcS dstMax rc.step)
    (hpcF : NatPhaseOK (2 ^ 20) cP WpcF dstMax rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R0.init = true)
    (hk2 : compKSB K2 R0.handle = true)
    (hk3 : compKSB K3 R0.finish = true)
    (hSz : R0.size ≤ 18500000)
    (hReq1 : 7 * (K1.nodes + dN * K1.qrys) ≤ 365000)
    (hReq2 : 7 * (K2.nodes + dN * K2.qrys) ≤ 365000)
    (hReq3 : 7 * (K3.nodes + dN * K3.qrys) ≤ 365000)
    (hLenTot : (K1.len + (dL + 420) * K1.qrys) + (K2.len + (dL + 420) * K2.qrys) +
      (K3.len + (dL + 420) * K3.qrys) ≤ 900000)
    (hNodTot : K1.nodes + K2.nodes + K3.nodes ≤ 25000)
    (hLitTot : dW * K1.qrys + dW * K2.qrys + dW * K3.qrys ≤ 64 * 280)
    (hOpTot : (K1.opW + dO * K1.qrys) + (K2.opW + dO * K2.qrys) +
      (K3.opW + dO * K3.qrys) ≤ 10000000)
    (hSmpTot : K1.samps + K2.samps + K3.samps ≤ 85)
    (hQryTot : K1.qrys + K2.qrys + K3.qrys ≤ 280) :
    let EC := pqECNatReSampG w (by omega) f hI Sr capG
    let R := reSampR f (kiTMapRed @N R0)
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  intro EC R
  have hw0 : 0 < w := by omega
  obtain ⟨hN₀, hwN₀, hNN, _, hnfbN⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 0) hw (by decide)).1
  obtain ⟨l1u, r1u, w1, o1, s1, q1⟩ := kiT_phase_all (cap := 0) hN hw f hI Sr R0.init hk1
  obtain ⟨l2u, r2u, w2, o2, s2, q2⟩ := kiT_phase_all (cap := 0) hN hw f hI Sr R0.handle hk2
  obtain ⟨l3u, r3u, w3, o3, s3, q3⟩ := kiT_phase_all (cap := 0) hN hw f hI Sr R0.finish hk3
  have l1 : compLen (pqEMF w) EC R.init ≤ K1.len + (dL + 420) * K1.qrys := by
    rw [PqCanonSimHoles.compLen_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact l1u
  have r1 : compReq (pqEMF w) EC R.init ≤ 7 * (K1.nodes + dN * K1.qrys) := by
    rw [PqCanonSimHoles.compReq_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact r1u
  have l2 : compLen (pqEMF w) EC R.handle ≤ K2.len + (dL + 420) * K2.qrys := by
    rw [PqCanonSimHoles.compLen_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact l2u
  have r2 : compReq (pqEMF w) EC R.handle ≤ 7 * (K2.nodes + dN * K2.qrys) := by
    rw [PqCanonSimHoles.compReq_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact r2u
  have l3 : compLen (pqEMF w) EC R.finish ≤ K3.len + (dL + 420) * K3.qrys := by
    rw [PqCanonSimHoles.compLen_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact l3u
  have r3 : compReq (pqEMF w) EC R.finish ≤ 7 * (K3.nodes + dN * K3.qrys) := by
    rw [PqCanonSimHoles.compReq_pqECNatReSampG_eq (pqEMF w) w hw0 f hI Sr capG 0]; exact r3u
  have hlSum : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
      compLen (pqEMF w) EC R.finish ≤ 900000 := sum3_leT l1 l2 l3 hLenTot
  have h12 : compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle ≤ 900000 :=
    le_trans (Nat.le_add_right _ _) hlSum
  have p1 := PqCanonSimHoles.compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f hI Sr hpcI
    R.init (add_req_le_20T hdst r1 hReq1)
    (add_len_le_20T hcP (le_trans (Nat.le_add_right _ _) h12) (by decide))
  have p2 := PqCanonSimHoles.compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f hI Sr hpcS
    R.handle (add_req_le_20T hdst r2 hReq2)
    (add_len_le_20T hcP (le_trans (Nat.le_add_left _ _) h12) (by decide))
  have p3 := PqCanonSimHoles.compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG f hI Sr hpcF
    R.finish (add_req_le_20T hdst r3 hReq3)
    (add_len_le_20T hcP (le_trans (Nat.le_add_left _ _) hlSum) (by decide))
  have hnfb21 : natFieldBits (2 ^ 20 + cP + 1) ≤ 44 :=
    natFieldBits_le_of_lt_two_pow (k := 21) (by omega)
  have hnfb20 : 44 + natFieldBits (2 ^ 20) ≤ 88 := by have := natFieldBits_two_pow_20_le; omega
  have hm1 := Nat.mul_le_mul_left (cP + compLen (pqEMF w) EC R.init + 1) hnfb20
  have hm2 := Nat.mul_le_mul_left (cP + compLen (pqEMF w) EC R.handle + 1) hnfb20
  have hm3 := Nat.mul_le_mul_left (cP + compLen (pqEMF w) EC R.finish + 1) hnfb20
  have hsM1 := Nat.mul_le_mul_left (compSamps R.init) (Nat.mul_le_mul_left 47 hnfbN)
  have hsM2 := Nat.mul_le_mul_left (compSamps R.handle) (Nat.mul_le_mul_left 47 hnfbN)
  have hsM3 := Nat.mul_le_mul_left (compSamps R.finish) (Nat.mul_le_mul_left 47 hnfbN)
  have hqM1 := Nat.mul_le_mul_left (compQueries R.init) (Nat.mul_le_mul_left 5 hnfbN)
  have hqM2 := Nat.mul_le_mul_left (compQueries R.handle) (Nat.mul_le_mul_left 5 hnfbN)
  have hqM3 := Nat.mul_le_mul_left (compQueries R.finish) (Nat.mul_le_mul_left 5 hnfbN)
  have hMain : (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤
      3 * (12 + 44 + (cP + 1) * 88) + (WpcI + WpcS + WpcF) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
          compLen (pqEMF w) EC R.finish) * 88 +
        (compLitW R.init + compLitW R.handle + compLitW R.finish) +
        (compOpW pqOpW1954 R.init + compOpW pqOpW1954 R.handle + compOpW pqOpW1954 R.finish) +
        (compSamps R.init + compSamps R.handle + compSamps R.finish) * (47 * 386) +
        (compQueries R.init + compQueries R.handle + compQueries R.finish) * (5 * 386) := by
    change ramProgramBits (compilePhase w (pqEMF w) EC rc.init R.init) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.step R.handle) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.fin R.finish) ≤ _
    have p1' : ramProgramBits (compilePhase w (pqEMF w) EC rc.init R.init) ≤
        12 + natFieldBits (2 ^ 20 + cP + 1) +
          (cP + compLen (pqEMF w) EC R.init + 1) * (44 + natFieldBits (2 ^ 20)) +
          WpcI + compLitW R.init + compOpW pqOpW1954 R.init +
          compSamps R.init * (47 * natFieldBits (wordCap w)) +
          compQueries R.init * (5 * natFieldBits (wordCap w)) := p1
    have p2' : ramProgramBits (compilePhase w (pqEMF w) EC rc.step R.handle) ≤
        12 + natFieldBits (2 ^ 20 + cP + 1) +
          (cP + compLen (pqEMF w) EC R.handle + 1) * (44 + natFieldBits (2 ^ 20)) +
          WpcS + compLitW R.handle + compOpW pqOpW1954 R.handle +
          compSamps R.handle * (47 * natFieldBits (wordCap w)) +
          compQueries R.handle * (5 * natFieldBits (wordCap w)) := p2
    have p3' : ramProgramBits (compilePhase w (pqEMF w) EC rc.fin R.finish) ≤
        12 + natFieldBits (2 ^ 20 + cP + 1) +
          (cP + compLen (pqEMF w) EC R.finish + 1) * (44 + natFieldBits (2 ^ 20)) +
          WpcF + compLitW R.finish + compOpW pqOpW1954 R.finish +
          compSamps R.finish * (47 * natFieldBits (wordCap w)) +
          compQueries R.finish * (5 * natFieldBits (wordCap w)) := p3
    have hDistL : (cP + compLen (pqEMF w) EC R.init + 1) * 88 +
        (cP + compLen (pqEMF w) EC R.handle + 1) * 88 +
        (cP + compLen (pqEMF w) EC R.finish + 1) * 88 =
      3 * ((cP + 1) * 88) +
        (compLen (pqEMF w) EC R.init + compLen (pqEMF w) EC R.handle +
          compLen (pqEMF w) EC R.finish) * 88 := by ring
    have hDistS : compSamps R.init * (47 * 386) + compSamps R.handle * (47 * 386) +
        compSamps R.finish * (47 * 386) =
      (compSamps R.init + compSamps R.handle + compSamps R.finish) * (47 * 386) := by ring
    have hDistQ : compQueries R.init * (5 * 386) + compQueries R.handle * (5 * 386) +
        compQueries R.finish * (5 * 386) =
      (compQueries R.init + compQueries R.handle + compQueries R.finish) * (5 * 386) := by ring
    omega
  exact close_1stage_35T hcP hWpc hlSum
    (lit3_leT w1 w2 w3 rfl hSz hNodTot hLitTot)
    (sum3_leT o1 o2 o3 hOpTot) (sum3_leT s1 s2 s3 hSmpTot) (sum3_leT q1 q2 q3 hQryTot) hMain

/-- Ready-to-use `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for `canonKiTSigR` compiled over
guarded `pqECNatAuthSigDdhG w hw0 m` with a `natRC` codec wrapper (`FB, HB ≤ 2 ^ 192`,
`dst ≤ 680000`, `8 ≤ 4 * m ≤ 2 ^ 20`, arbitrary `B_mult`, fuels, and `ks`). -/
theorem canonKiTSigG_descBits_35_of_natRC {S : Setup} {b : QueryBudget} (B_mult : Nat)
    {w m FB HB xI xS xF tDI tSI tDS tSS tDF tSF dst : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (h8 : 8 ≤ 4 * m) (hm : 4 * m ≤ 2 ^ 20)
    (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192) (hdst : dst ≤ 680000)
    (hB : bits (stepCostBudget S b) ≤ 408) (ks : List Nat) :
    let hw0 : 0 < w := by omega
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTSigR S b w hw0
    let rc := natRC hw0 (pqEMF w) EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
      (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
      boolLay (layW_bool w) (pbPairSer w 1569 64 []) dst
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  have hw0 : 0 < w := by omega
  have hw8 : 8 ≤ w := by omega
  obtain ⟨_, _, hNN, _, _⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 4 * m) hw hm).1
  have hcapG : ∀ g, auSigDdhCapG m g ≤ wordCap w := fun g =>
    le_trans (auSigDdhCapG_le h8 g) (le_trans hm hNN)
  obtain ⟨hl1, -, hl2, -, hl3, -⟩ := canonKiTSig_phase_boundsG S b (m := m) hw
  exact kiTG_descBits_keyInd_35 (kiTNormBounds_canonKiTrunc tightWidths) B_mult (auSigDdhCapG m)
    hw hw192 hcapG le_rfl (by decide) hdst (pqBaseSampFn w hw0) rfl
    (pqAuthSigDdhQuerySer (w := w) hw0) (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)) _ ks
    (PqCanonSimHoles.natInitPC_phaseOK20 hw hw192 hFB hHB (le_trans hdst (by decide)) (le_trans hl1 (by decide))
      (pbPqLay 32) (layW_pb hw8 32) rfl (by decide)
      (by rw [pbPqLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (PqCanonSimHoles.natHandlePC_phaseOK20 hw hw192 hFB (le_trans hdst (by decide)) (le_trans hl2 (by decide))
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (PqCanonSimHoles.natFinishPC_phaseOK20 hw hw192 hFB (le_trans hdst (by decide)) (le_trans hl3 (by decide))
      boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 []))
    (compKSB_clampPhase1 (sigH_init_ksb S b)) (sigH_handle_ksb S b) (sigH_finish_ksb S b)
    (PqCanonSimHoles.red_size_le_18500000 hB
      (by have h0 := size_clampIn1_le (sigKeyInd1KeyKindAtomicProgH S b)
          have h1 := sigKeyInd1KeyKindAtomicProgH_size_le S b
          dsimp only [clampExprSize] at h0; omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Ready-to-use `descBits ≤ 2 ^ 27 ∧ 256 * descBits ≤ 2 ^ 35` for `canonKiTGdhR` compiled over
guarded `pqECNatAuthSigDdhG w hw0 m` with a `natRC` codec wrapper (`FB, HB ≤ 2 ^ 192`,
`dst ≤ 680000`, `8 ≤ 4 * m ≤ 2 ^ 20`, arbitrary `B_mult`, fuels, and `ks`). -/
theorem canonKiTGdhG_descBits_35_of_natRC {S : Setup} {b : QueryBudget} (B_mult : Nat)
    {w m FB HB xI xS xF tDI tSI tDS tSS tDF tSF dst : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (h8 : 8 ≤ 4 * m) (hm : 4 * m ≤ 2 ^ 20)
    (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192) (hdst : dst ≤ 680000)
    (hB : bits (stepCostBudget S b) ≤ 408) (ks : List Nat) :
    let hw0 : 0 < w := by omega
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTGdhR S b w hw0
    let rc := natRC hw0 (pqEMF w) EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
      (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
      boolLay (layW_bool w) (pbSer w 32 []) dst
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  have hw0 : 0 < w := by omega
  have hw8 : 8 ≤ w := by omega
  obtain ⟨_, _, hNN, _, _⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 4 * m) hw hm).1
  have hcapG : ∀ g, auSigDdhCapG m g ≤ wordCap w := fun g =>
    le_trans (auSigDdhCapG_le h8 g) (le_trans hm hNN)
  obtain ⟨hl1, -, hl2, -, hl3, -⟩ := canonKiTGdh_phase_boundsG S b (m := m) hw
  exact kiTG_descBits_keyInd_35 (kiTNormBounds_canonKiTrunc tightWidths) B_mult (auSigDdhCapG m)
    hw hw192 hcapG le_rfl (by decide) hdst (pqBaseSampFn w hw0) rfl
    (pqAuthSigDdhQuerySer (w := w) hw0) (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)) _ ks
    (PqCanonSimHoles.natInitPC_phaseOK20 hw hw192 hFB hHB (le_trans hdst (by decide)) (le_trans hl1 (by decide))
      (pbPairLay 32 32) (layW_pbPair hw8 32 32) rfl (by decide)
      (by rw [pbPairLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (PqCanonSimHoles.natHandlePC_phaseOK20 hw hw192 hFB (le_trans hdst (by decide)) (le_trans hl2 (by decide))
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndQLay_noList S)
      (by rw [keyIndQLay_layMaxK]; decide) (keyIndQLay_phaseDesLen_le S)
      (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []))
    (PqCanonSimHoles.natFinishPC_phaseOK20 hw hw192 hFB (le_trans hdst (by decide)) (le_trans hl3 (by decide))
      boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
      (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 []))
    (compKSB_clampPhase1 (gdhH_init_ksb S b)) (gdhH_handle_ksb S b) (gdhH_finish_ksb S b)
    (PqCanonSimHoles.red_size_le_18500000 hB
      (by have h0 := size_clampIn1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b)
          have h1 := fgKeyInd1KeyGapDhKindAtomicProgH_size_le S b
          dsimp only [clampExprSize] at h0; omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Specialization to `pqECNatAuthSigDdhG w _ (2 ^ 15)` under `UnboundedSide S b w n` at standard
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3` (`canonKiTSigR`). -/
theorem canonKiTSig_descBits_35_of_unboundedSide {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (B_mult : Nat) (F : KeyIndNatFuels) :
    let hw : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let FB := wordsFor w (keyIndNIO n) + 2
    let HB := FB + 3 + 2000000
    let EC := pqECNatAuthSigDdhG w hw0 (2 ^ 15)
    let R := canonKiTSigR S b w hw0
    let rc := natRC hw0 (pqEMF w) EC R FB HB
      F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
      (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
      boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) F.sigKs).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) F.sigKs).descBits ≤ 2 ^ 35 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  exact canonKiTSigG_descBits_35_of_natRC B_mult hs.1.1 hs.1.2 (by decide) (by decide) hFB hHB
    (by decide) (bits_stepCostBudget_le_408_of_unboundedSide hs) F.sigKs

/-- Specialization to `pqECNatAuthSigDdhG w _ (2 ^ 15)` under `UnboundedSide S b w n` at standard
`FB := wordsFor w (keyIndNIO n) + 2`, `HB := FB + 3 + 2000000`, `dst := 3` (`canonKiTGdhR`). -/
theorem canonKiTGdh_descBits_35_of_unboundedSide {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (B_mult : Nat) (F : KeyIndNatFuels) :
    let hw : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := by omega
    let FB := wordsFor w (keyIndNIO n) + 2
    let HB := FB + 3 + 2000000
    let EC := pqECNatAuthSigDdhG w hw0 (2 ^ 15)
    let R := canonKiTGdhR S b w hw0
    let rc := natRC hw0 (pqEMF w) EC R FB HB
      F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
      (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
      (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
      boolLay (layW_bool w) (pbSer w 32 []) 3
    (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) F.gdhKs).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB B_mult w (pqEMF w) EC R rc) F.gdhKs).descBits ≤ 2 ^ 35 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  exact canonKiTGdhG_descBits_35_of_natRC B_mult hs.1.1 hs.1.2 (by decide) (by decide) hFB hHB
    (by decide) (bits_stepCostBudget_le_408_of_unboundedSide hs) F.gdhKs

theorem compLen_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compLen (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compLen (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw m cap cm

theorem compReq_pqECNatAuthSigDdhG_eq (w : Nat) (hw : 0 < w) (m cap : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t) :
    compReq (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm =
      compReq (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw m cap cm

end GuardedDescBits

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats
