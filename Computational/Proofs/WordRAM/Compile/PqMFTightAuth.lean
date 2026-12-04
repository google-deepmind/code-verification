/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightBudget  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize

/-!
# Tight `256 * descBits ≤ 2 ^ 38` Bounds for Canonicalized Macro-Free `Auth` Transducers (`PqMFTightAuth`)

Untrusted, proofs only. Proves `(S, b, w)`-parametric tight description-length bounds
(`descBits ≤ 2 ^ 30`, hence `256 * descBits ≤ 2 ^ 38`) for the 7 canonicalized macro-free `Auth`
transducers consumed by `Auth1KeyUnboundedRAMHyps` over `(pqAuthEMF w, pqECNat* w hw cap)` and
arbitrary native `RedCode` / `RedCode2` phase codecs (`cP ≤ 12,000`, threshold `N₀ = 2 ^ 22`):

1. **Tight static code-length counter `pqAuthTightCompLen` (§1):**
   Bounds `compLen (pqAuthEMF w) (pqECNatReSamp …)` with `48` instructions on `pqMFTbl0` ops, `98`
   on other `pqMFTbl` ops, exact per-op caps (`111 / 274 / 1060 / 260 / 539`) on the 5 `Auth`
   inline ops, `47` on `.sample`, and `1145` on `.query`.
2. **Two-threshold `GenW N₀` & arbitrary-`PhaseCode` `descBits` shift (§2):**
   Uses `PqQuerySer`'s `SmallP N₀` on both native query serializer and deserializer so each
   `.query` node pays at most `5 * natFieldBits N` wide bits (`pqLenGuardBlk cap`), while
   `pqAuthEMF_extWOp_1954` bounds all pure-op wide bits by `1954 * compNodes` without `2 * cost`
   blowup on `canon*R`.
3. **Additive `mapQueryComp` / `canon*R` / `reSampR` transfer lemmas (§3):**
   Bounds `pqAuthTightCompLen`, `compNodes`, `Comp.size`, `compSamps`, and `compQueries` additively
   in `compQueries` across `canonAuthSigDdhR`, `canonAuthPrimR`, `canonAuthPrimR2`, `canonPrfMkR`,
   and `canonPrfHmacR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightAuth

open OracleSpec
open _root_.MainSecurity (RAMWordWindow RAMWidthOK natFieldBits RAMInstr RAMProgram
  OracleRAMTransducer TwoStageRAMTransducer ramProgramBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface Var GameCodec CostedReduction
  TwoStageCostedReduction AtomicPureOp PTag pqAtomicSig pqAtomicOps bits reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqAuthPrimIface pqAuthSigAndDdhIface
  pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots compSize)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons exprNodes compNodes exprLitW compLitW compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP GenW offs_cons sp_copyFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp exprOpW compOpW redOpW dslCompSize
  compSize_le_two_dslCompSize genW_mono_L compileExpr_genW_op)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (red2OpW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen exprLen)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regQ regD)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN codeQueryN_length)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode concreteExtCodeC
  concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase
  compilePhase_length compileRed)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE_opLen_none
  withInlineE_opLen_some)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl pqMFTbl0 pqMFTbl0_bnd pqEMF
  pqEMF_extL)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthExtraOpB pqAuthExtraTbl pqAuthMFTbl
  pqAuthEMF pqAuthEMF_extR pqAuthEMF_extWOp_1954 pqAuthExtraTbl_bnd_1000)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  size_reSampR size_reSampR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfMkAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer sp_qSeg3N pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfMkQuerySer pqPrfHmacQuerySer)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2
  withKindFuels_descBits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (pqRedSizeMax dslCompSize_le_size
  natFieldBits_le_of_lt_two_pow ramProgramBits_le_44_wide wideSum_le_of_smallP
  natFieldBits_le_386_of_lt_w192 natFieldBits_two_pow_22_le isPqMFTbl0Op
  pqMFTbl0_covers_of_isPqMFTbl0Op compSamps compQueries genW_codePrim_shift redSamps1 redQueries1
  redSamps2 redQueries2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT CanonWidths castPB widenPBE zero32E
  fit32VarE canonSaltE widenSigDom widenSpqrRecvDom widenDmkDom widenAeadDom canonAuthPTagQuery
  mapQueryComp mapQueryRed mapQueryRed2 canonAuthPrimC canonAuthPrimR canonAuthPrimR2
  canonAuthSigDdhQuery canonAuthSigDdhC canonAuthSigDdhR canonPrfMkQuery canonPrfMkC canonPrfMkR
  canonPrfHmacQuery canonPrfHmacC canonPrfHmacR querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp pqECNatAuthPrim
  pqECNatAuthSigDdh pqECNatPrfMk pqECNatPrfHmac pqECNatReSamp_extRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampExprTightLen
  clampExprTightLen_mono clampFixedE clampIn1 clampIn2 clampPhase1 clampPhase3
  compNodes_clampPhase1_le compNodes_clampPhase3_le compQueries_clampPhase1 compQueries_clampPhase3
  compSamps_clampPhase1 compSamps_clampPhase3 needsClamp renClamp1 renClamp3 size_clampIn1_le
  size_clampIn2_le)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy exprRename compRename mapComp tlAuthPrim
  tlPrfMk tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ
  authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH shcrAuth1KeyKindProgH
   aeadCpa1KeyKindProgH prfCkKindHandleC prfMkKindHandleC prfHmacKindHandleC
   shcrKindInitC shcrKindHandlePreC shcrKindResumeC shcrKindHandlePostC
   cpaRecvArmC cpaKindHandlePreC cpaKindHandlePostC
   liftAuthPrim1 liftPrfMk1 liftPrfHmac1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_init_nb a1s2H_handle_nb
  a1s2H_finish_nb a1g2H_init_nb a1g2H_handle_nb a1g2H_finish_nb ckH_init_nb ckH_handle_nb
  ckH_finish_nb mkH_init_nb mkH_handle_nb mkH_finish_nb hmH_init_nb hmH_handle_nb hmH_finish_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2 (shcrAH_init_nb shcrAH_handlePre_nb
  shcrAH_chDone_nb shcrAH_resume_nb shcrAH_handlePost_nb shcrAH_finish_nb cpaH_init_nb
  cpaH_handlePre_nb cpaH_chDone_nb cpaH_resume_nb cpaH_handlePost_nb cpaH_finish_nb)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1s2KindProgH_size_le)

/-! ## 1. Tight Static Instruction-Count Counter for `(pqAuthEMF w, pqECNatReSamp …)` -/

section TightAuthLen

/-- Tight per-operator instruction overhead for `pqAuthEMF w`: `48` on `pqMFTbl0`, `1060` on the
5 extra `Auth` inline operators (`pqAuthExtraOpB`), and `98` on all remaining operators. -/
@[expose] def pqAuthTightOpLen (o : AtomicPureOp) : Nat :=
  if isPqMFTbl0Op o then 48
  else if pqAuthExtraOpB o then 1060
  else 98

private theorem pqAuthTightOpLen_ge_98 {o : AtomicPureOp} (h : isPqMFTbl0Op o = false) :
    98 ≤ pqAuthTightOpLen o := by
  unfold pqAuthTightOpLen
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> decide

private theorem pqAuthExtraOpB_of_some {w : Nat} {o : AtomicPureOp}
    {io : Computational.Proofs.WordRAM.Compile.InlineOps.InlineOp pqAtomicOps o}
    (h : pqAuthExtraTbl w o = some io) : pqAuthExtraOpB o = true := by
  cases o <;> first
    | rfl
    | simp [pqAuthExtraTbl, InlineTbl.orElse,
        Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl,
        Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl,
        Computational.Proofs.WordRAM.Compile.InlineWrapPreKey.atomicWrapPreKeyTbl,
        Computational.Proofs.WordRAM.Compile.InlineWireInner.atomicWireInnerTbl,
        Computational.Proofs.WordRAM.Compile.InlineParsePreKey.atomicParsePreKeyTbl] at h

theorem pqAuthEMF_opLen_tight {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp) (la : Nat) :
    (pqAuthEMF w).opLen o la ≤ la + pqAuthTightOpLen o := by
  by_cases h0 : isPqMFTbl0Op o = true
  · have hCov := pqMFTbl0_covers_of_isPqMFTbl0Op w h0
    unfold InlineTbl.Covers at hCov
    cases hm0 : pqMFTbl0 w o with
    | none => exact absurd hm0 hCov
    | some io =>
      have hm : pqMFTbl w o = some io := by
        unfold pqMFTbl InlineTbl.orElse; rw [hm0]
      have hAuth : pqAuthMFTbl w o = some io := by
        unfold pqAuthMFTbl InlineTbl.orElse; rw [hm]
      unfold pqAuthEMF inlineE pqAuthTightOpLen
      simp only [h0, ↓reduceIte]
      rw [withInlineE_opLen_some (loopBase pqAtomicOps) (pqAuthMFTbl w) hAuth]
      exact (pqMFTbl0_bnd w hw (N := w) (by omega) le_rfl).len_le o io hm0 la
  · have h0f : isPqMFTbl0Op o = false := Bool.eq_false_iff.mpr h0
    cases hm : pqMFTbl w o with
    | some io =>
      have hAuth : pqAuthMFTbl w o = some io := by
        unfold pqAuthMFTbl InlineTbl.orElse; rw [hm]
      have hEq : (pqAuthEMF w).opLen o la = (pqEMF w).opLen o la := by
        unfold pqAuthEMF pqEMF inlineE
        rw [withInlineE_opLen_some (loopBase pqAtomicOps) (pqAuthMFTbl w) hAuth,
          withInlineE_opLen_some (loopBase pqAtomicOps) (pqMFTbl w) hm]
      have hBase := (pqEMF_extL w hw (C := 98) le_rfl).op o la
      have h98 := pqAuthTightOpLen_ge_98 h0f
      omega
    | none =>
      have hAuthEq : pqAuthMFTbl w o = pqAuthExtraTbl w o := by
        unfold pqAuthMFTbl InlineTbl.orElse; rw [hm]
      cases hx : pqAuthExtraTbl w o with
      | some io =>
        have hex : pqAuthExtraOpB o = true := pqAuthExtraOpB_of_some hx
        rw [hx] at hAuthEq
        unfold pqAuthEMF inlineE pqAuthTightOpLen
        simp only [h0f, hex, Bool.false_eq_true, ↓reduceIte]
        rw [withInlineE_opLen_some (loopBase pqAtomicOps) (pqAuthMFTbl w) hAuthEq]
        exact (pqAuthExtraTbl_bnd_1000 w hw (N := w) (by omega) le_rfl).len_le o io hx la
      | none =>
        rw [hx] at hAuthEq
        unfold pqAuthEMF inlineE
        rw [withInlineE_opLen_none (loopBase pqAtomicOps) (pqAuthMFTbl w) hAuthEq]
        have h98 := pqAuthTightOpLen_ge_98 h0f
        change la ≤ la + pqAuthTightOpLen o
        omega

/-- Static `w`-independent upper bound on `exprLen (pqAuthEMF w) e`. -/
@[expose] def pqAuthTightExprLen : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      pqAuthTightExprLen a + pqAuthTightExprLen b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => pqAuthTightExprLen a + 8
  | _, _, .lt a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 11
  | _, _, .eqN a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 15
  | _, _, .ite c a b => pqAuthTightExprLen c + pqAuthTightExprLen a + pqAuthTightExprLen b + 6
  | _, _, .pair a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 18
  | _, _, .fst a | _, _, .snd a => pqAuthTightExprLen a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => pqAuthTightExprLen a + 16
  | _, _, .caseOpt e n s => pqAuthTightExprLen e + pqAuthTightExprLen n + pqAuthTightExprLen s + 21
  | _, _, .caseSum e l r => pqAuthTightExprLen e + pqAuthTightExprLen l + pqAuthTightExprLen r + 39
  | _, _, .letE x b => pqAuthTightExprLen x + pqAuthTightExprLen b + 6
  | _, _, .op o a => pqAuthTightExprLen a + pqAuthTightOpLen o
  | _, _, .nil => 11
  | _, _, .cons x l => pqAuthTightExprLen x + pqAuthTightExprLen l + 28
  | _, _, .len l => pqAuthTightExprLen l + 5
  | _, _, .take n l => pqAuthTightExprLen n + pqAuthTightExprLen l + 19
  | _, _, .appendL _ a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 37
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q =>
      pqAuthTightExprLen l + pqAuthTightExprLen q + 98
  | _, _, .foldrB _ l z f =>
      pqAuthTightExprLen l + pqAuthTightExprLen z + pqAuthTightExprLen f + 98
  | _, _, .tconst a => pqAuthTightExprLen a + 13
  | _, _, .tget m i => pqAuthTightExprLen m + pqAuthTightExprLen i + 26
  | _, _, .tset m i a => pqAuthTightExprLen m + pqAuthTightExprLen i + pqAuthTightExprLen a + 52

theorem exprLen_pqAuthEMF_le {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprLen (pqAuthEMF w) e ≤ pqAuthTightExprLen e := by
  have hL := Computational.Proofs.WordRAM.Compile.LoopBaseW.loopBase_extL pqAtomicOps
    (C := 98) (by decide)
  intro Γ t e
  induction e with
  | op o a ih =>
    have hop := pqAuthEMF_opLen_tight hw o (exprLen (pqAuthEMF w) a)
    simp only [exprLen, pqAuthTightExprLen]; omega
  | findB K a b iha ihb =>
    have := hL.findB K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b)
    change (pqAuthEMF w).findBLen K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b) ≤ _
    change (loopBase pqAtomicOps).findBLen K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b) ≤
      pqAuthTightExprLen a + pqAuthTightExprLen b + 98
    omega
  | anyB K a b iha ihb =>
    have := hL.anyB K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b)
    change (loopBase pqAtomicOps).anyBLen K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b) ≤
      pqAuthTightExprLen a + pqAuthTightExprLen b + 98
    omega
  | mapB K a b iha ihb =>
    have := hL.mapB K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b)
    change (loopBase pqAtomicOps).mapBLen K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b) ≤
      pqAuthTightExprLen a + pqAuthTightExprLen b + 98
    omega
  | foldrB K a b c iha ihb ihc =>
    have := hL.foldrB K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b)
      (exprLen (pqAuthEMF w) c)
    change (loopBase pqAtomicOps).foldrBLen K (exprLen (pqAuthEMF w) a) (exprLen (pqAuthEMF w) b)
      (exprLen (pqAuthEMF w) c) ≤
      pqAuthTightExprLen a + pqAuthTightExprLen b + pqAuthTightExprLen c + 98
    omega
  | _ => simp only [exprLen, pqAuthTightExprLen] at *; omega

/-- Static `w`-independent upper bound on `compLen (pqAuthEMF w) (pqECNatReSamp …) cm`. -/
@[expose] def pqAuthTightCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Nat
  | _, _, .ret e => pqAuthTightExprLen e
  | _, _, .bind c k => pqAuthTightCompLen c + pqAuthTightCompLen k + 6
  | _, _, .ite b c d => pqAuthTightExprLen b + pqAuthTightCompLen c + pqAuthTightCompLen d + 6
  | _, _, .caseOpt e n s => pqAuthTightExprLen e + pqAuthTightCompLen n + pqAuthTightCompLen s + 21
  | _, _, .caseSum e l r => pqAuthTightExprLen e + pqAuthTightCompLen l + pqAuthTightCompLen r + 39
  | _, _, .sample _ e => pqAuthTightExprLen e + 47
  | _, _, .query _ e => pqAuthTightExprLen e + 1145
  | _, _, .iter _ e b => pqAuthTightExprLen e + pqAuthTightCompLen b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b => pqAuthTightExprLen e + pqAuthTightCompLen b + 52
  | _, _, .mapM _ e b => pqAuthTightExprLen e + pqAuthTightCompLen b + 52
  | _, _, .consumeFirstM _ l p mk =>
      pqAuthTightExprLen l + pqAuthTightCompLen p + pqAuthTightExprLen mk + 104
  | _, _, .foldM _ l z f => pqAuthTightExprLen l + pqAuthTightExprLen z + pqAuthTightCompLen f + 47

/-- Total `pqAuthTightCompLen` across all 3 phases of a 1-stage reduction. -/
@[expose] def pqAuthTightRed1Len {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) : Nat :=
  pqAuthTightCompLen R.init + pqAuthTightCompLen R.handle + pqAuthTightCompLen R.finish

/-- Total `pqAuthTightCompLen` across all 6 phases of a 2-stage reduction. -/
@[expose] def pqAuthTightRed2Len {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  pqAuthTightCompLen R.init + pqAuthTightCompLen R.handlePre + pqAuthTightCompLen R.chDone +
    pqAuthTightCompLen R.resume + pqAuthTightCompLen R.handlePost + pqAuthTightCompLen R.finish

private theorem pqAuthTightCompLen_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    pqAuthTightCompLen cm = AutoCompileMiscPqTight.tightCompLenOf pqAuthTightExprLen 47 1145 cm := by
  induction cm <;> simp [pqAuthTightCompLen, AutoCompileMiscPqTight.tightCompLenOf, *]

theorem compLen_pqECNatReSamp_le {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap : Nat} (hw : 64 ≤ w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm ≤
        pqAuthTightCompLen cm := by
  intro Γ t cm
  have hSmp := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  have hQry := (querySerReSamp Sr f).queryL (by omega) cap
  have h := AutoCompileMiscPqTight.compLen_asmExtCodeC_gen (pqAuthEMF w)
    (atomicSampCodeR w (by omega) hI)
    ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    pqAuthTightExprLen 47 1145 0
    (fun e => exprLen_pqAuthEMF_le hw e)
    (fun s => hSmp.1 s)
    (fun g => by have := hQry.len_le g; omega) cm
  rw [← pqAuthTightCompLen_eq] at h
  dsimp only [pqECNatReSamp]; omega

end TightAuthLen

/-! ## 2. Two-Threshold `GenW N₀` Shift & Arbitrary-`PhaseCode` `descBits` Dischargers -/

section TightAuthGenWAndPhase

/-- Two-threshold `nativeQueryCode` `GenW N₀` lemma: both `Sr'.serCode` and `B'.desCode` are
`SmallP N₀` (`wideSum N₀ = 0`), so only the 5-instruction `pqLenGuardBlk cap` (`cap ≤ N`) can
exceed `N₀`, adding at most `5 * natFieldBits N` wide bits per `.query` node. -/
theorem genW_pqECNatQuery_shift {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cap : Nat}
    (hw : 0 < w) (hN₀ : 15 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hcap : cap ≤ N)
    (Sr : PqIfaceQuerySer B w) (g : I.Tag)
    {gE : Gen} {lE rE La : Nat} (hE : GenW N₀ gE lE rE La) :
    let qc := Sr.nativeQueryCode hw cap
    GenW N₀ (codePrim gE lE (qc.gQ g))
      (lE + qc.lQ g + 6) (max 3 (max (rE + 1) (qc.rQ g + 2)))
      (La + 5 * natFieldBits N) :=
  AutoCompileMiscPqTight.genW_pqNatQuery_shift_core hw hN₀ hwN₀ hNN hcap Sr g hE

private theorem pqAuthTightOpLen_ge_48 (o : AtomicPureOp) : 48 ≤ pqAuthTightOpLen o := by
  unfold pqAuthTightOpLen
  split_ifs <;> decide

private theorem exprOpW_le_41_tightLen {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    exprOpW wOp e ≤ 41 * pqAuthTightExprLen e := by
  induction e with
  | op o a ih =>
    have ho := hw o; have h48 := pqAuthTightOpLen_ge_48 o
    simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add]; omega
  | _ => simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add] at *; omega

theorem compOpW_le_41_tightLen {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compOpW wOp cm ≤ 41 * pqAuthTightCompLen cm := by
  induction cm with
  | ret e | sample _ e | query _ e =>
    have := exprOpW_le_41_tightLen hw e; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | bind _ _ ihc ihk => simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprOpW_le_41_tightLen hw b; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := exprOpW_le_41_tightLen hw e; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | consumeFirstM _ l _ mk ih | foldM _ l mk _ ih =>
    have := exprOpW_le_41_tightLen hw l; have := exprOpW_le_41_tightLen hw mk
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega

theorem compOpW_1954_le_tightLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    compOpW (fun _ => 1954) cm ≤ 41 * pqAuthTightCompLen cm :=
  compOpW_le_41_tightLen (fun _ => le_rfl) cm

/-- **Shifted `GenW N₀` for `compileComp w (pqAuthEMF w) (pqECNatReSamp …) cm` (`64 ≤ w ≤ 192`):**
charges `1954` wide bits per `.op` node, `47 * natFieldBits N` per `.sample`, and
`5 * natFieldBits N` per `.query`. -/
theorem compileComp_pqECNatReSamp_genW_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cap : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm)
        (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm)
        (compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm)
        (compLitW cm + compOpW (fun _ => 1954) cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) :=
  AutoCompileMiscPqTight.compileComp_asmExtCodeC_atomicSmp_genW (pqAuthEMF w) (fun _ => 1954) hw
    (by omega) hN₀ hwN₀ hNN hwc (pqAuthEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) f hI
    ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    (fun g _ _ _ _ hE => genW_pqECNatQuery_shift (by omega) (by omega) hwN₀ hNN hcap
      (querySerReSamp Sr f) g hE)

/-- Per-phase `PhaseCode` layout and wide-sum hypotheses at small threshold `N₀`. -/
structure PhaseShiftOK (N₀ cP Wpc lB rB : Nat) (pc : PhaseCode) : Prop where
  len_le : pc.pre.length + pc.suf.length ≤ cP
  wide_le : wideSum N₀ pc.pre + wideSum N₀ pc.suf ≤ Wpc
  offs_le : ∀ k ∈ pc.offs, k ≤ N₀
  req_le : pc.dst + rB ≤ N₀
  pre_body_le : pc.pre.length + lB ≤ N₀

/-- 1-stage `RedCode` bundle of `PhaseShiftOK` across `(init, step, fin)`. -/
structure RedCodeShiftOK {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (N₀ cP Wpc : Nat) (rc : RedCode) : Prop where
  init : PhaseShiftOK N₀ cP Wpc (compLen E EC R.init) (compReq E EC R.init) rc.init
  step : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handle) (compReq E EC R.handle) rc.step
  fin : PhaseShiftOK N₀ cP Wpc (compLen E EC R.finish) (compReq E EC R.finish) rc.fin

/-- 2-stage `RedCode2` bundle of `PhaseShiftOK` across all 6 phases. -/
structure RedCode2ShiftOK {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (N₀ cP Wpc : Nat) (rc : RedCode2) : Prop where
  init : PhaseShiftOK N₀ cP Wpc (compLen E EC R.init) (compReq E EC R.init) rc.init
  pre : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handlePre) (compReq E EC R.handlePre) rc.pre
  cd : PhaseShiftOK N₀ cP Wpc (compLen E EC R.chDone) (compReq E EC R.chDone) rc.cd
  res : PhaseShiftOK N₀ cP Wpc (compLen E EC R.resume) (compReq E EC R.resume) rc.res
  post : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handlePost) (compReq E EC R.handlePost) rc.post
  fin : PhaseShiftOK N₀ cP Wpc (compLen E EC R.finish) (compReq E EC R.finish) rc.fin

theorem compilePhase_pqAuth_bits_shift {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cap cP Wpc : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (pc : PhaseCode) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hpc : PhaseShiftOK N₀ cP Wpc
      (compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm)
      (compReq (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm) pc) :
    ramProgramBits (compilePhase w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm + 1) *
          (44 + natFieldBits N₀) +
        Wpc + 4 * cm.size + 41 * pqAuthTightCompLen cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
  have h := AutoCompileMiscPqTight.compilePhase_bits_of_genW (pqAuthEMF w)
    (pqECNatReSamp w (by omega) f hI Sr cap) pc cm (by omega) hpc.len_le hpc.wide_le hpc.offs_le
    hpc.req_le hpc.pre_body_le
    (compileComp_pqECNatReSamp_genW_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr cm)
  have hlit := AutoCompileMiscPqTight.compLitW_le_4_size cm
  have hop := compOpW_1954_le_tightLen cm
  omega

/-- **Generic 1-stage `descBits` upper bound on `(pqAuthEMF w, pqECNatReSamp …)` for arbitrary
`rc : RedCode` at threshold `N₀`.** -/
theorem res1_descBits_le_pqAuthECNat_tight {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {N₀ N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hrc : RedCodeShiftOK (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R N₀ cP Wpc rc) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R rc)
        ks).descBits ≤
      3 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed1Len R * (85 + natFieldBits N₀) +
        4 * R.size +
        redSamps1 R * (47 * 386) + redQueries1 R * (5 * 386) := by
  have hnfbN : natFieldBits N ≤ 386 := natFieldBits_le_386_of_lt_w192 hNw hw192
  exact AutoCompileMiscPqTight.red1_descBits_of_phases (cOp := 41)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.init R.init hrc.init)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.step R.handle hrc.step)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.fin R.finish hrc.fin)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.init)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.handle)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.finish)
    (Nat.mul_le_mul_left 47 hnfbN) (Nat.mul_le_mul_left 5 hnfbN)

/-- **Generic 2-stage `descBits` upper bound on `(pqAuthEMF w, pqECNatReSamp …)` for arbitrary
`rc : RedCode2` at threshold `N₀`.** -/
theorem res2_descBits_le_pqAuthECNat_tight {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} {N₀ N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hrc : RedCode2ShiftOK (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R N₀ cP Wpc rc) :
    (withKindFuels2
        (compileRed2B Bm w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R rc)
        ksPre ksPost).descBits ≤
      6 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed2Len R * (85 + natFieldBits N₀) +
        4 * R.size +
        redSamps2 R * (47 * 386) + redQueries2 R * (5 * 386) := by
  have hnfbN : natFieldBits N ≤ 386 := natFieldBits_le_386_of_lt_w192 hNw hw192
  exact AutoCompileMiscPqTight.red2_descBits_of_phases (cOp := 41)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.init R.init hrc.init)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.pre R.handlePre hrc.pre)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.cd R.chDone hrc.cd)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.res R.resume hrc.res)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.post R.handlePost hrc.post)
    (compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr rc.fin R.finish hrc.fin)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.init)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.handlePre)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.chDone)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.resume)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.handlePost)
    (compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr R.finish)
    (Nat.mul_le_mul_left 47 hnfbN) (Nat.mul_le_mul_left 5 hnfbN)

theorem two_pow_22_le_of_wordCap {w N : Nat} (hw : 64 ≤ w) (hwc : wordCap w ≤ N) :
    2 ^ 22 ≤ N := by
  unfold wordCap at hwc
  have hp : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h22 : (2 : Nat) ^ 22 ≤ 2 ^ 64 - 1 := by norm_num
  omega

/-- **Concrete `Auth` 1-stage `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38` discharger at
`N₀ = 2 ^ 22`, `cP ≤ 12,000`, `Wpc ≤ 20 * 386`:**
closes from `pqAuthTightRed1Len R ≤ 7,000,000`, `redSamps1 R ≤ 1,500`, `redQueries1 R ≤ 2,500`,
and `R.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 200,000`. -/
theorem res1_desc_pqAuthECNat_30 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat) (hcP : cP ≤ 12000) (hWpc : Wpc ≤ 20 * 386)
    (hrc : RedCodeShiftOK (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap)
      R (2 ^ 22) cP Wpc rc)
    (hLen : pqAuthTightRed1Len R ≤ 7000000)
    (hSmp : redSamps1 R ≤ 1500) (hQry : redQueries1 R ≤ 2500)
    (hSz : R.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 200000) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R rc)
        ks).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R rc)
        ks).descBits ≤ 2 ^ 38 := by
  have hNN := two_pow_22_le_of_wordCap hw hwc
  have hD := res1_descBits_le_pqAuthECNat_tight (N₀ := 2 ^ 22) Bm hw hw192 (by decide) (by omega)
    hNN hNw hwc hcap f hI Sr R rc ks hrc
  have hnfb0 : 44 + natFieldBits (2 ^ 22) ≤ 92 := by
    have := natFieldBits_two_pow_22_le; omega
  have hnfb85 : 85 + natFieldBits (2 ^ 22) ≤ 133 := by
    have := natFieldBits_two_pow_22_le; omega
  have hnfb : natFieldBits (2 ^ 22 + cP + 1) ≤ 48 :=
    natFieldBits_le_of_lt_two_pow (k := 23) (by omega)
  have hcPM : (cP + 1) * (44 + natFieldBits (2 ^ 22)) ≤ 12001 * 92 :=
    Nat.mul_le_mul (by omega) hnfb0
  have hLM : pqAuthTightRed1Len R * (85 + natFieldBits (2 ^ 22)) ≤ 7000000 * 133 :=
    Nat.mul_le_mul hLen hnfb85
  have hSM : redSamps1 R * (47 * 386) ≤ 1500 * (47 * 386) := Nat.mul_le_mul_right _ hSmp
  have hQM : redQueries1 R * (5 * 386) ≤ 2500 * (5 * 386) := Nat.mul_le_mul_right _ hQry
  have h30 : (withKindFuels
      (compileRedB Bm w (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) R rc)
      ks).descBits ≤ 2 ^ 30 := by
    have hnum : 3 * (12 + 48 + 12001 * 92 + 20 * 386) + 7000000 * 133 +
        4 * (2 ^ 24 + 2 ^ 12 * 408 + 200000) +
        1500 * (47 * 386) + 2500 * (5 * 386) ≤ 2 ^ 30 := by decide
    omega
  have h38 : 256 * (2 ^ 30 : Nat) = 2 ^ 38 := by decide
  exact ⟨h30, by omega⟩

end TightAuthGenWAndPhase

/-! ## 3. Additive `reSampC` & `canon*C` Transfer Lemmas -/

section ReSampAndCanonTransfer

@[simp] theorem pqAuthTightCompLen_reSampC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    pqAuthTightCompLen (reSampC f c) = pqAuthTightCompLen c := by
  induction c <;> simp_all [reSampC, pqAuthTightCompLen] <;> rfl

@[simp] theorem compSamps_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSamps (reSampC f c) = compSamps c := by
  induction c <;> simp_all [reSampC, compSamps]

@[simp] theorem compQueries_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compQueries (reSampC f c) = compQueries c := by
  induction c <;> simp_all [reSampC, compQueries]

@[simp] theorem compNodes_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by
  induction c <;> simp_all [reSampC, compNodes] <;> rfl

theorem compSamps_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compSamps (fQ g e) = 0) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSamps (mapQueryComp @fQ c) = compSamps c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => hfQ g e
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [mapQueryComp, compSamps, compSamps_mapQueryComp fQ hfQ c,
        compSamps_mapQueryComp fQ hfQ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [mapQueryComp, compSamps, compSamps_mapQueryComp fQ hfQ b]

theorem compQueries_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compQueries (fQ g e) = 1) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compQueries (mapQueryComp @fQ c) = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => hfQ g e
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [mapQueryComp, compQueries, compQueries_mapQueryComp fQ hfQ c,
        compQueries_mapQueryComp fQ hfQ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [mapQueryComp, compQueries, compQueries_mapQueryComp fQ hfQ b]

theorem size_mapQueryComp_add {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).size ≤ e.size + 1 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      (mapQueryComp @fQ c).size ≤ c.size + K * compQueries c
  | _, _, .ret _ | _, _, .sample _ _ => by simp [mapQueryComp, compQueries]
  | _, _, .query g e => by
      have h := hfQ g e
      simp only [mapQueryComp, Comp.size, compQueries, Nat.mul_one]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := size_mapQueryComp_add fQ hfQ c
      have hk := size_mapQueryComp_add fQ hfQ k
      simp only [mapQueryComp, Comp.size, compQueries, Nat.mul_add]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have hb := size_mapQueryComp_add fQ hfQ b
      simp only [mapQueryComp, Comp.size, compQueries]; omega

theorem compNodes_mapQueryComp_add {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compNodes (fQ g e) ≤ exprNodes e + 1 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compNodes (mapQueryComp @fQ c) ≤ compNodes c + K * compQueries c
  | _, _, .ret _ | _, _, .sample _ _ => by simp [mapQueryComp, compQueries]
  | _, _, .query g e => by
      have h := hfQ g e
      simp only [mapQueryComp, compNodes, compQueries, Nat.mul_one]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := compNodes_mapQueryComp_add fQ hfQ c
      have hk := compNodes_mapQueryComp_add fQ hfQ k
      simp only [mapQueryComp, compNodes, compQueries, Nat.mul_add]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have hb := compNodes_mapQueryComp_add fQ hfQ b
      simp only [mapQueryComp, compNodes, compQueries]; omega

theorem pqAuthTightCompLen_mapQueryComp_add {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      pqAuthTightCompLen (fQ g e) ≤ pqAuthTightExprLen e + 1145 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      pqAuthTightCompLen (mapQueryComp @fQ c) ≤ pqAuthTightCompLen c + K * compQueries c
  | _, _, .ret _ | _, _, .sample _ _ => by simp [mapQueryComp, compQueries]
  | _, _, .query g e => by
      have h := hfQ g e
      simp only [mapQueryComp, pqAuthTightCompLen, compQueries, Nat.mul_one]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := pqAuthTightCompLen_mapQueryComp_add fQ hfQ c
      have hk := pqAuthTightCompLen_mapQueryComp_add fQ hfQ k
      simp only [mapQueryComp, pqAuthTightCompLen, compQueries, Nat.mul_add]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have hb := pqAuthTightCompLen_mapQueryComp_add fQ hfQ b
      simp only [mapQueryComp, pqAuthTightCompLen, compQueries]; omega

/-! ### Per-query bounds on `widenPBE`, `widen*Dom`, `canonSaltE`, `canonAuthPTagQuery` -/

@[simp] private theorem exprNodes_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : exprNodes (castPB h e) = exprNodes e := by
  cases h; rfl

@[simp] private theorem pqAuthTightExprLen_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+}
    (h : a = b) (e : Expr pqAtomicOps Γ (PBT a)) :
    pqAuthTightExprLen (castPB h e) = pqAuthTightExprLen e := by
  cases h; rfl

private theorem size_widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : (widenPBE k M e).size ≤ e.size + 1 := by
  unfold widenPBE
  split_ifs <;> simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.castPB_size,
    Expr.size, pqAtomicOps, ReductionDsl.atomicPureOps, AtomicPureOp.opSize] <;> omega

private theorem exprNodes_widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : exprNodes (widenPBE k M e) ≤ exprNodes e + 1 := by
  unfold widenPBE
  split_ifs <;> simp only [exprNodes_castPB, exprNodes] <;> omega

private theorem pqAuthTightExprLen_widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    pqAuthTightExprLen (widenPBE k M e) ≤ pqAuthTightExprLen e + 98 := by
  unfold widenPBE
  split_ifs <;> simp [pqAuthTightExprLen_castPB, pqAuthTightExprLen, pqAuthTightOpLen,
    isPqMFTbl0Op, pqAuthExtraOpB]

@[simp] private theorem widenSigDom_self (m : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    widenSigDom m m e = e := by simp [widenSigDom]

@[simp] private theorem widenSpqrRecvDom_self (c : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    widenSpqrRecvDom c c e = e := by simp [widenSpqrRecvDom]

@[simp] private theorem widenDmkDom_self (s : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    widenDmkDom s s e = e := by simp [widenDmkDom]

@[simp] private theorem widenAeadDom_self (a b : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    widenAeadDom a b a b e = e := by simp [widenAeadDom]

private theorem size_widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    (widenSigDom m M e).size ≤ e.size + 12 := by
  by_cases h : m = M
  · subst h; rw [widenSigDom_self]; omega
  · have hw := size_widenPBE m M (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
    simp only [widenSigDom, h, ↓reduceDIte, Expr.size] at hw ⊢; omega

private theorem exprNodes_widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprNodes (widenSigDom m M e) ≤ exprNodes e + 12 := by
  by_cases h : m = M
  · subst h; rw [widenSigDom_self]; omega
  · have hw := exprNodes_widenPBE m M (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
    simp only [widenSigDom, h, ↓reduceDIte, exprNodes] at hw ⊢; omega

private theorem pqAuthTightExprLen_widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    pqAuthTightExprLen (widenSigDom m M e) ≤ pqAuthTightExprLen e + 220 := by
  by_cases h : m = M
  · subst h; rw [widenSigDom_self]; omega
  · have hw := pqAuthTightExprLen_widenPBE m M (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
    simp only [widenSigDom, h, ↓reduceDIte, pqAuthTightExprLen] at hw ⊢; omega

private theorem size_widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    (widenSpqrRecvDom c M e).size ≤ e.size + 7 := by
  by_cases h : c = M
  · subst h; rw [widenSpqrRecvDom_self]; omega
  · have hw := size_widenPBE c M (.snd (.var .zero) :
      Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
    simp only [widenSpqrRecvDom, h, ↓reduceDIte, Expr.size] at hw ⊢; omega

private theorem exprNodes_widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    exprNodes (widenSpqrRecvDom c M e) ≤ exprNodes e + 7 := by
  by_cases h : c = M
  · subst h; rw [widenSpqrRecvDom_self]; omega
  · have hw := exprNodes_widenPBE c M (.snd (.var .zero) :
      Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
    simp only [widenSpqrRecvDom, h, ↓reduceDIte, exprNodes] at hw ⊢; omega

private theorem pqAuthTightExprLen_widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    pqAuthTightExprLen (widenSpqrRecvDom c M e) ≤ pqAuthTightExprLen e + 170 := by
  by_cases h : c = M
  · subst h; rw [widenSpqrRecvDom_self]; omega
  · have hw := pqAuthTightExprLen_widenPBE c M (.snd (.var .zero) :
      Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
    simp only [widenSpqrRecvDom, h, ↓reduceDIte, pqAuthTightExprLen] at hw ⊢; omega

private theorem size_widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    (widenDmkDom s M e).size ≤ e.size + 11 := by
  by_cases h : s = M
  · subst h; rw [widenDmkDom_self]; omega
  · have hw := size_widenPBE s M (.var .zero :
      Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
    simp only [widenDmkDom, h, ↓reduceDIte, Expr.size] at hw ⊢; omega

private theorem exprNodes_widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    exprNodes (widenDmkDom s M e) ≤ exprNodes e + 11 := by
  by_cases h : s = M
  · subst h; rw [widenDmkDom_self]; omega
  · have hw := exprNodes_widenPBE s M (.var .zero :
      Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
    simp only [widenDmkDom, h, ↓reduceDIte, exprNodes] at hw ⊢; omega

private theorem pqAuthTightExprLen_widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    pqAuthTightExprLen (widenDmkDom s M e) ≤ pqAuthTightExprLen e + 220 := by
  by_cases h : s = M
  · subst h; rw [widenDmkDom_self]; omega
  · have hw := pqAuthTightExprLen_widenPBE s M (.var .zero :
      Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
    simp only [widenDmkDom, h, ↓reduceDIte, pqAuthTightExprLen] at hw ⊢; omega

private theorem size_widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    (widenAeadDom a b A B e).size ≤ e.size + 13 := by
  by_cases h : a = A ∧ b = B
  · obtain ⟨rfl, rfl⟩ := h; rw [widenAeadDom_self]; omega
  · have h1 := size_widenPBE a A (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT a))
    have h2 := size_widenPBE b B (.snd (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT b))
    simp only [widenAeadDom, h, ↓reduceDIte, Expr.size] at h1 h2 ⊢; omega

private theorem exprNodes_widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    exprNodes (widenAeadDom a b A B e) ≤ exprNodes e + 13 := by
  by_cases h : a = A ∧ b = B
  · obtain ⟨rfl, rfl⟩ := h; rw [widenAeadDom_self]; omega
  · have h1 := exprNodes_widenPBE a A (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT a))
    have h2 := exprNodes_widenPBE b B (.snd (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT b))
    simp only [widenAeadDom, h, ↓reduceDIte, exprNodes] at h1 h2 ⊢; omega

private theorem pqAuthTightExprLen_widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    pqAuthTightExprLen (widenAeadDom a b A B e) ≤ pqAuthTightExprLen e + 320 := by
  by_cases h : a = A ∧ b = B
  · obtain ⟨rfl, rfl⟩ := h; rw [widenAeadDom_self]; omega
  · have h1 := pqAuthTightExprLen_widenPBE a A (.fst (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT a))
    have h2 := pqAuthTightExprLen_widenPBE b B (.snd (.snd (.var .zero)) :
      Expr pqAtomicOps
        ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))) :: Γ) (PBT b))
    simp only [widenAeadDom, h, ↓reduceDIte, pqAuthTightExprLen] at h1 h2 ⊢; omega

private theorem size_canonSaltE (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    (canonSaltE s M e).size ≤ e.size + 77 := by
  unfold canonSaltE
  have h1 := size_widenPBE 32 M (zero32E (Γ := Γ))
  have h2 := size_widenPBE 32 M (fit32VarE s (Γ := Γ))
  simp only [zero32E, fit32VarE, Expr.size, pqAtomicOps, ReductionDsl.atomicPureOps,
    AtomicPureOp.opSize, List.length_replicate] at h1 h2 ⊢
  omega

private theorem exprNodes_canonSaltE (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    exprNodes (canonSaltE s M e) ≤ exprNodes e + 13 := by
  unfold canonSaltE
  have h1 := exprNodes_widenPBE 32 M (zero32E (Γ := Γ))
  have h2 := exprNodes_widenPBE 32 M (fit32VarE s (Γ := Γ))
  simp only [zero32E, fit32VarE, exprNodes] at h1 h2 ⊢; omega

private theorem pqAuthTightExprLen_canonSaltE (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    pqAuthTightExprLen (canonSaltE s M e) ≤ pqAuthTightExprLen e + 675 := by
  unfold canonSaltE
  have h1 := pqAuthTightExprLen_widenPBE 32 M (zero32E (Γ := Γ))
  have h2 := pqAuthTightExprLen_widenPBE 32 M (fit32VarE s (Γ := Γ))
  simp only [zero32E, fit32VarE, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op,
    pqAuthExtraOpB, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  omega

private theorem canonAuthPTagQuery_stats {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hS : ∀ t e, compSamps (inj t e) = 0)
    (hQ : ∀ t e, compQueries (inj t e) = 1)
    (hSz : ∀ t e, (inj t e).size = e.size + 1)
    (hN : ∀ t e, compNodes (inj t e) = exprNodes e + 1)
    (hL : ∀ t e, pqAuthTightCompLen (inj t e) = pqAuthTightExprLen e + 1145)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    compSamps (canonAuthPTagQuery W inj t e) = 0 ∧
      compQueries (canonAuthPTagQuery W inj t e) = 1 ∧
      (canonAuthPTagQuery W inj t e).size ≤ e.size + 1 + 30 ∧
      compNodes (canonAuthPTagQuery W inj t e) ≤ exprNodes e + 1 + 25 ∧
      pqAuthTightCompLen (canonAuthPTagQuery W inj t e) ≤ pqAuthTightExprLen e + 1145 + 500 := by
  rcases t with t | t
  · cases t with
    | sigSign m | sigVerify m =>
      dsimp only [AuthPTag.dom, PTag.dom] at e
      have hs := size_widenSigDom m W.sig e
      have hn := exprNodes_widenSigDom m W.sig e
      have hl := pqAuthTightExprLen_widenSigDom m W.sig e
      refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthPTagQuery, hSz, hN, hL]; omega)
    | hkdfDerive96 m =>
      dsimp only [AuthPTag.dom, PTag.dom] at e
      have hs := size_widenPBE m W.hkdf e
      have hn := exprNodes_widenPBE m W.hkdf e
      have hl := pqAuthTightExprLen_widenPBE m W.hkdf e
      refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthPTagQuery, hSz, hN, hL]; omega)
    | _ =>
      refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthPTagQuery, hSz, hN, hL]; omega)
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
      refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthPTagQuery, hSz, hN, hL]; omega)
    | deriveMsgKeys s =>
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hs := size_widenDmkDom s W.dmk e
      have hn := exprNodes_widenDmkDom s W.dmk e
      have hl := pqAuthTightExprLen_widenDmkDom s W.dmk e
      refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthPTagQuery, hSz, hN, hL]; omega)
    | spqrInitSend p c =>
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      by_cases h : p = W.spqrP ∧ c = W.spqrC
      · obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, and_self, ↓reduceDIte, hSz, hN, hL]; omega)
      · have hs1 := size_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrP))
        have hs2 := size_widenPBE W.spqrC c (.snd (.snd (.var .zero)) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrC))
        have hn1 := exprNodes_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrP))
        have hn2 := exprNodes_widenPBE W.spqrC c (.snd (.snd (.var .zero)) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrC))
        have hl1 := pqAuthTightExprLen_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrP))
        have hl2 := pqAuthTightExprLen_widenPBE W.spqrC c (.snd (.snd (.var .zero)) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) ::
             (.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) :: Γ)
            (PBT W.spqrC))
        refine ⟨by simp [canonAuthPTagQuery, h, compSamps, hS],
          by simp [canonAuthPTagQuery, h, compQueries, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, h, ↓reduceDIte, Comp.size, Expr.size, compNodes,
            exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hSz, hN, hL] at hs1 hs2 hn1 hn2 hl1 hl2 ⊢
           omega)
    | spqrInitRecv p c =>
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hds := size_widenSpqrRecvDom c W.spqrRecvC e
      have hdn := exprNodes_widenSpqrRecvDom c W.spqrRecvC e
      have hdl := pqAuthTightExprLen_widenSpqrRecvDom c W.spqrRecvC e
      by_cases hp : p = W.spqrP
      · subst hp
        refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, ↓reduceDIte, hSz, hN, hL]; omega)
      · have hs1 := size_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.opt (PBT 32))) ::
             (.opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) :: Γ)
            (PBT W.spqrP))
        have hn1 := exprNodes_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.opt (PBT 32))) ::
             (.opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) :: Γ)
            (PBT W.spqrP))
        have hl1 := pqAuthTightExprLen_widenPBE W.spqrP p (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT W.spqrP) (.opt (PBT 32))) ::
             (.opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) :: Γ)
            (PBT W.spqrP))
        refine ⟨by simp [canonAuthPTagQuery, hp, compSamps, hS],
          by simp [canonAuthPTagQuery, hp, compQueries, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, hp, ↓reduceDIte, Comp.size, Expr.size, compNodes,
            exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hSz, hN, hL] at hs1 hn1 hl1 ⊢
           omega)
    | aeadEnc a m c =>
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hds := size_widenAeadDom a m W.encA W.encM e
      have hdn := exprNodes_widenAeadDom a m W.encA W.encM e
      have hdl := pqAuthTightExprLen_widenAeadDom a m W.encA W.encM e
      by_cases hc : c = W.encC
      · subst hc
        refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, ↓reduceDIte, hSz, hN, hL]; omega)
      · have hs1 := size_widenPBE W.encC c (.var .zero :
          Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC))
        have hn1 := exprNodes_widenPBE W.encC c (.var .zero :
          Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC))
        have hl1 := pqAuthTightExprLen_widenPBE W.encC c (.var .zero :
          Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC))
        refine ⟨by simp [canonAuthPTagQuery, hc, compSamps, hS],
          by simp [canonAuthPTagQuery, hc, compQueries, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, hc, ↓reduceDIte, Comp.size, Expr.size, compNodes,
            exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hSz, hN, hL] at hs1 hn1 hl1 ⊢
           omega)
    | aeadDec a c m =>
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hds := size_widenAeadDom a c W.decA W.decC e
      have hdn := exprNodes_widenAeadDom a c W.decA W.decC e
      have hdl := pqAuthTightExprLen_widenAeadDom a c W.decA W.decC e
      by_cases hm : m = W.decM
      · subst hm
        refine ⟨by simp [canonAuthPTagQuery, hS], by simp [canonAuthPTagQuery, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, ↓reduceDIte, hSz, hN, hL]; omega)
      · have hs1 := size_widenPBE W.decM m (.var .zero :
          Expr pqAtomicOps (PBT W.decM :: (.opt (PBT W.decM)) :: Γ) (PBT W.decM))
        have hn1 := exprNodes_widenPBE W.decM m (.var .zero :
          Expr pqAtomicOps (PBT W.decM :: (.opt (PBT W.decM)) :: Γ) (PBT W.decM))
        have hl1 := pqAuthTightExprLen_widenPBE W.decM m (.var .zero :
          Expr pqAtomicOps (PBT W.decM :: (.opt (PBT W.decM)) :: Γ) (PBT W.decM))
        refine ⟨by simp [canonAuthPTagQuery, hm, compSamps, hS],
          by simp [canonAuthPTagQuery, hm, compQueries, hQ], ?_, ?_, ?_⟩ <;>
          (simp only [canonAuthPTagQuery, hm, ↓reduceDIte, Comp.size, Expr.size, compNodes,
            exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hSz, hN, hL] at hs1 hn1 hl1 ⊢
           omega)

/-- Unified additive bounds across `canonAuthPrimC W c`. -/
theorem canonAuthPrimC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compSamps (canonAuthPrimC W c) = compSamps c ∧
      compQueries (canonAuthPrimC W c) = compQueries c ∧
      (canonAuthPrimC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonAuthPrimC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonAuthPrimC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c := by
  have hQ : ∀ {Δ} g (e : Expr pqAtomicOps Δ _), _ := fun g e =>
    canonAuthPTagQuery_stats W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ e' => by simp only [compNodes]; omega) (fun _ _ => rfl) g e
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

/-- Unified additive bounds across `canonAuthSigDdhC W c`. -/
theorem canonAuthSigDdhC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compSamps (canonAuthSigDdhC W c) = compSamps c ∧
      compQueries (canonAuthSigDdhC W c) = compQueries c ∧
      (canonAuthSigDdhC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonAuthSigDdhC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonAuthSigDdhC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c := by
  have hQ : ∀ {Δ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonAuthSigDdhQuery W g e) = 0 ∧
      compQueries (canonAuthSigDdhQuery W g e) = 1 ∧
      (canonAuthSigDdhQuery W g e).size ≤ e.size + 1 + 30 ∧
      compNodes (canonAuthSigDdhQuery W g e) ≤ exprNodes e + 1 + 25 ∧
      pqAuthTightCompLen (canonAuthSigDdhQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 500 := by
    intro Δ g e
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_stats W
        (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ e' => by simp only [compNodes]; omega) (fun _ _ => rfl) t0 e
    · dsimp only [canonAuthSigDdhQuery, pqAuthSigAndDdhIface, SignalPqxdh.Costed.sigAndDdhOracle] at e ⊢
      have hs := size_widenPBE m W.sig e
      have hn := exprNodes_widenPBE m W.sig e
      have hl := pqAuthTightExprLen_widenPBE m W.sig e
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
        (simp only [Comp.size, compNodes, pqAuthTightCompLen]; omega)
    · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
        (simp only [canonAuthSigDdhQuery, Comp.size, compNodes, pqAuthTightCompLen]; omega)
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

/-- Unified additive bounds across `canonPrfMkC W c`. -/
theorem canonPrfMkC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    compSamps (canonPrfMkC W c) = compSamps c ∧
      compQueries (canonPrfMkC W c) = compQueries c ∧
      (canonPrfMkC W c).size ≤ c.size + 77 * compQueries c ∧
      compNodes (canonPrfMkC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonPrfMkC W c) ≤ pqAuthTightCompLen c + 675 * compQueries c := by
  have hQ : ∀ {Δ} (g : pqPrfMkIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonPrfMkQuery W g e) = 0 ∧
      compQueries (canonPrfMkQuery W g e) = 1 ∧
      (canonPrfMkQuery W g e).size ≤ e.size + 1 + 77 ∧
      compNodes (canonPrfMkQuery W g e) ≤ exprNodes e + 1 + 25 ∧
      pqAuthTightCompLen (canonPrfMkQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 675 := by
    intro Δ g e
    rcases g with t0 | s
    · dsimp only [canonPrfMkQuery]
      obtain ⟨h1, h2, h3, h4, h5⟩ := canonAuthPTagQuery_stats W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ e' => by simp only [compNodes]; omega) (fun _ _ => rfl) t0 e
      exact ⟨h1, h2, by omega, h4, by omega⟩
    · dsimp only [canonPrfMkQuery, pqPrfMkIface, SignalPqxdh.Costed.msgKeyPrfOracle] at e ⊢
      have hs := size_canonSaltE s W.prfMk e
      have hn := exprNodes_canonSaltE s W.prfMk e
      have hl := pqAuthTightExprLen_canonSaltE s W.prfMk e
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
        (simp only [Comp.size, compNodes, pqAuthTightCompLen]; omega)
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

/-- Unified additive bounds across `canonPrfHmacC W c`. -/
theorem canonPrfHmacC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compSamps (canonPrfHmacC W c) = compSamps c ∧
      compQueries (canonPrfHmacC W c) = compQueries c ∧
      (canonPrfHmacC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonPrfHmacC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonPrfHmacC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c := by
  have hQ : ∀ {Δ} (g : pqPrfHmacIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonPrfHmacQuery W g e) = 0 ∧
      compQueries (canonPrfHmacQuery W g e) = 1 ∧
      (canonPrfHmacQuery W g e).size ≤ e.size + 1 + 30 ∧
      compNodes (canonPrfHmacQuery W g e) ≤ exprNodes e + 1 + 25 ∧
      pqAuthTightCompLen (canonPrfHmacQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 500 := by
    intro Δ g e
    rcases g with t0 | m
    · exact canonAuthPTagQuery_stats W
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ e' => by simp only [compNodes]; omega) (fun _ _ => rfl) t0 e
    · dsimp only [canonPrfHmacQuery, pqPrfHmacIface, SignalPqxdh.Costed.hmacPrfOracle] at e ⊢
      have hs := size_widenPBE m W.hmac e
      have hn := exprNodes_widenPBE m W.hmac e
      have hl := pqAuthTightExprLen_widenPBE m W.hmac e
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
        (simp only [Comp.size, compNodes, pqAuthTightCompLen]; omega)
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

end ReSampAndCanonTransfer

/-! ## 4. Boolean `(pqAuthTightCompLen, compSamps, compQueries)` Checker & Per-Phase Bounds -/

section AuthPhaseChecker

/-- Boolean tight expression instruction-length bound `pqAuthTightExprLen e ≤ L`. -/
@[expose] def exprLenB (L : Nat) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool :=
  Nat.ble (pqAuthTightExprLen e) L

/-- Boolean combined bound on `(pqAuthTightCompLen c, compSamps c, compQueries c)`. -/
@[expose] def authPhaseB (L S Q : Nat) {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : Bool :=
  Nat.ble (pqAuthTightCompLen c) L && Nat.ble (compSamps c) S && Nat.ble (compQueries c) Q

theorem of_exprLenB {L : Nat} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} (h : exprLenB L e = true) : pqAuthTightExprLen e ≤ L :=
  Nat.le_of_ble_eq_true h

theorem of_authPhaseB {L S Q : Nat} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (h : authPhaseB L S Q c = true) :
    pqAuthTightCompLen c ≤ L ∧ compSamps c ≤ S ∧ compQueries c ≤ Q := by
  simp only [authPhaseB, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩

private theorem mk_authPhaseB {L S Q : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t}
    (hL : pqAuthTightCompLen c ≤ L) (hS : compSamps c ≤ S) (hQ : compQueries c ≤ Q) :
    authPhaseB L S Q c = true := by
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le hL, Nat.ble_eq_true_of_le hS⟩, Nat.ble_eq_true_of_le hQ⟩

theorem authPhaseB_mono {L L' S S' Q Q' : Nat} (hL : L ≤ L') (hS : S ≤ S') (hQ : Q ≤ Q')
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (hc : authPhaseB L S Q c = true) : authPhaseB L' S' Q' c = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  exact mk_authPhaseB (cL.trans hL) (cS.trans hS) (cQ.trans hQ)

theorem pqAuthTightExprLen_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      pqAuthTightExprLen (exprRename ξ e) = pqAuthTightExprLen e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, pqAuthTightExprLen, *]

theorem pqAuthTightCompLen_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      pqAuthTightCompLen (compRename ξ c) = pqAuthTightCompLen c := by
  induction c <;> intro Δ ξ <;> simp [compRename, pqAuthTightCompLen, pqAuthTightExprLen_rename, *]

theorem compSamps_rename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compSamps (compRename ξ c) = compSamps c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compSamps, *]

theorem compQueries_rename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQueries (compRename ξ c) = compQueries c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compQueries, *]

theorem authPhaseB_rename (L S Q : Nat) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    authPhaseB L S Q (compRename ξ c) = authPhaseB L S Q c := by
  simp [authPhaseB, pqAuthTightCompLen_rename]

theorem pqAuthTightExprLen_clampFixedE_le {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) :
    pqAuthTightExprLen (clampFixedE t e) ≤ clampExprTightLen (pqAuthTightExprLen e) t := by
  induction t with
  | base s =>
    cases s with
    | pbytes k =>
      change pqAuthTightExprLen e + 98 ≤ pqAuthTightExprLen e + 98
      exact le_rfl
    | _ => exact le_rfl
  | prod a b iha ihb =>
    have ha := le_trans (iha (.fst e)) (clampExprTightLen_mono (L₂ := pqAuthTightExprLen e + 13)
      (by dsimp only [pqAuthTightExprLen]; omega) a)
    have hb := le_trans (ihb (.snd e)) (clampExprTightLen_mono (L₂ := pqAuthTightExprLen e + 13)
      (by dsimp only [pqAuthTightExprLen]; omega) b)
    dsimp only [clampFixedE, clampExprTightLen, pqAuthTightExprLen] at ha hb ⊢
    omega
  | _ => exact le_rfl

theorem authPhaseB_clampPhase1 {L S Q : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {rIn out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [rIn] out}
    (hc : authPhaseB L S Q c = true) :
    authPhaseB (L + clampExprTightLen 6 rIn + 6) S Q (clampPhase1 c) = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  have hS := compSamps_clampPhase1 c
  have hQ := compQueries_clampPhase1 c
  have hL : pqAuthTightCompLen (clampPhase1 c) ≤
      pqAuthTightCompLen c + clampExprTightLen 6 rIn + 6 := by
    unfold clampPhase1
    split_ifs
    · have hv := pqAuthTightExprLen_clampFixedE_le (Γ := [rIn]) rIn (.var .zero)
      have hren := pqAuthTightCompLen_rename c renClamp1
      dsimp only [pqAuthTightCompLen, pqAuthTightExprLen] at hv ⊢
      omega
    · omega
  exact mk_authPhaseB (by omega) (by omega) (by omega)

theorem authPhaseB_clampPhase3 {L S Q : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I [t₀, t₁, rIn2] out} (hc : authPhaseB L S Q c = true) :
    authPhaseB (L + clampExprTightLen 6 rIn2 + 6) S Q (clampPhase3 c) = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  have hS := compSamps_clampPhase3 c
  have hQ := compQueries_clampPhase3 c
  have hL : pqAuthTightCompLen (clampPhase3 c) ≤
      pqAuthTightCompLen c + clampExprTightLen 6 rIn2 + 6 := by
    unfold clampPhase3
    split_ifs
    · have hv := pqAuthTightExprLen_clampFixedE_le (Γ := [t₀, t₁, rIn2]) rIn2
        (.var (.succ (.succ .zero)))
      have hren := pqAuthTightCompLen_rename c renClamp3
      dsimp only [pqAuthTightCompLen, pqAuthTightExprLen] at hv ⊢
      omega
    · omega
  exact mk_authPhaseB (by omega) (by omega) (by omega)

theorem compNB_clampPhase1 {N : Nat} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [rIn] out}
    (hc : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N c = true) :
    Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB
      (N + clampExprSize 1 rIn + 2) (clampPhase1 c) = true := by
  have hN := compNodes_le_of_nb hc
  have hC := compNodes_clampPhase1_le c
  exact Nat.ble_eq_true_of_le (by omega)

theorem compNB_clampPhase3 {N : Nat} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [t₀, t₁, rIn2] out}
    (hc : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N c = true) :
    Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB
      (N + clampExprSize 1 rIn2 + 2) (clampPhase3 c) = true := by
  have hN := compNodes_le_of_nb hc
  have hC := compNodes_clampPhase3_le c
  exact Nat.ble_eq_true_of_le (by omega)

theorem authPhaseB_bind {L1 S1 Q1 L2 S2 Q2 : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) t}
    (hc : authPhaseB L1 S1 Q1 c = true) (hk : authPhaseB L2 S2 Q2 k = true) :
    authPhaseB (L1 + L2 + 6) (S1 + S2) (Q1 + Q2) (.bind c k) = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  obtain ⟨kL, kS, kQ⟩ := of_authPhaseB hk
  exact mk_authPhaseB (by simp only [pqAuthTightCompLen]; omega)
    (by simp only [compSamps]; omega) (by simp only [compQueries]; omega)

theorem authPhaseB_caseOpt {L0 L1 S1 Q1 L2 S2 Q2 : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ t}
    {s : Comp pqAtomicOps I (a :: Γ) t}
    (he : exprLenB L0 e = true) (hn : authPhaseB L1 S1 Q1 n = true)
    (hs : authPhaseB L2 S2 Q2 s = true) :
    authPhaseB (L0 + L1 + L2 + 21) (S1 + S2) (Q1 + Q2) (.caseOpt e n s) = true := by
  have eL := of_exprLenB he
  obtain ⟨nL, nS, nQ⟩ := of_authPhaseB hn
  obtain ⟨sL, sS, sQ⟩ := of_authPhaseB hs
  exact mk_authPhaseB (by simp only [pqAuthTightCompLen]; omega)
    (by simp only [compSamps]; omega) (by simp only [compQueries]; omega)

theorem authPhaseB_shadowArmC {L S Q : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    (h : authPhaseB L S Q arm = true) :
    authPhaseB (L + 120) S Q (shadowArmC (sh := sh) arm) = true := by
  obtain ⟨hL, hS, hQ⟩ := of_authPhaseB h
  exact mk_authPhaseB
    (by simp only [shadowArmC, pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [shadowArmC, compSamps, compSamps_rename]; omega)
    (by simp only [shadowArmC, compQueries, compQueries_rename]; omega)

theorem authPhaseB_shadowFstC {L S Q : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I (σR :: Γ) r} (h : authPhaseB L S Q c = true) :
    authPhaseB (L + 25) S Q (shadowFstC (sh := sh) c) = true := by
  obtain ⟨hL, hS, hQ⟩ := of_authPhaseB h
  exact mk_authPhaseB
    (by simp only [shadowFstC, pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [shadowFstC, compSamps, compSamps_rename]; omega)
    (by simp only [shadowFstC, compQueries, compQueries_rename]; omega)

theorem authPhaseB_shadowInitC {L S Q L0 : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I Γ (.prod u σR)} {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh}
    (h : authPhaseB L S Q c = true) (h0 : exprLenB L0 sh0 = true) :
    authPhaseB (L + L0 + 80) S Q (shadowInitC c sh0) = true := by
  obtain ⟨hL, hS, hQ⟩ := of_authPhaseB h
  have eL := of_exprLenB h0
  exact mk_authPhaseB
    (by simp only [shadowInitC, pqAuthTightCompLen, pqAuthTightExprLen]; omega)
    (by simp only [shadowInitC, compSamps]; omega)
    (by simp only [shadowInitC, compQueries]; omega)

theorem authPhaseB_shadowBindC {L1 S1 Q1 L2 S2 Q2 : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : authPhaseB L1 S1 Q1 pre = true) (h2 : authPhaseB L2 S2 Q2 post = true) :
    authPhaseB (L1 + L2 + 160) (S1 + S2) (Q1 + Q2) (shadowBindC pre post) = true := by
  obtain ⟨pL, pS, pQ⟩ := of_authPhaseB h1
  obtain ⟨qL, qS, qQ⟩ := of_authPhaseB h2
  exact mk_authPhaseB
    (by simp only [shadowBindC, pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [shadowBindC, compSamps, compSamps_rename]; omega)
    (by simp only [shadowBindC, compQueries, compQueries_rename]; omega)

theorem authPhaseB_shadowBind2C {L1 S1 Q1 L2 S2 Q2 L3 S3 Q3 : Nat} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (h1 : authPhaseB L1 S1 Q1 pre = true) (h2 : authPhaseB L2 S2 Q2 post1 = true)
    (h3 : authPhaseB L3 S3 Q3 post2 = true) :
    authPhaseB (L1 + L2 + L3 + 170) (S1 + S2 + S3) (Q1 + Q2 + Q3)
      (shadowBind2C pre post1 post2) = true := by
  obtain ⟨pL, pS, pQ⟩ := of_authPhaseB h1
  obtain ⟨qL, qS, qQ⟩ := of_authPhaseB h2
  obtain ⟨rL, rS, rQ⟩ := of_authPhaseB h3
  exact mk_authPhaseB
    (by simp only [shadowBind2C, pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [shadowBind2C, compSamps, compSamps_rename]; omega)
    (by simp only [shadowBind2C, compQueries, compQueries_rename]; omega)

theorem authPhaseB_liftAuthPrim1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlAuthPrim c) = true) :
    authPhaseB (L + Le + 10) S Q (liftAuthPrim1 c e) = true := by
  have eL := of_exprLenB he
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  exact mk_authPhaseB
    (by simp only [liftAuthPrim1, pqAuthTightCompLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [liftAuthPrim1, compSamps, compSamps_rename]; omega)
    (by simp only [liftAuthPrim1, compQueries, compQueries_rename]; omega)

theorem authPhaseB_liftPrfMk1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlPrfMk c) = true) :
    authPhaseB (L + Le + 10) S Q (liftPrfMk1 c e) = true := by
  have eL := of_exprLenB he
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  unfold liftPrfMk1
  exact authPhaseB_mono (L := Le + L + 6) (S := 0 + S) (Q := 0 + Q) (by omega) (by omega) (by omega)
    (authPhaseB_bind (mk_authPhaseB eL le_rfl le_rfl)
      (Eq.trans (authPhaseB_rename L S Q (mapComp tlPrfMk c) _) hc))

theorem authPhaseB_liftPrfHmac1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlPrfHmac c) = true) :
    authPhaseB (L + Le + 10) S Q (liftPrfHmac1 c e) = true := by
  have eL := of_exprLenB he
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  unfold liftPrfHmac1
  exact authPhaseB_mono (L := Le + L + 6) (S := 0 + S) (Q := 0 + Q) (by omega) (by omega) (by omega)
    (authPhaseB_bind (mk_authPhaseB eL le_rfl le_rfl)
      (Eq.trans (authPhaseB_rename L S Q (mapComp tlPrfHmac c) _) hc))

theorem authPhaseB_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Ls Ss Qs Lsd Ssd Qsd Lrv Srv Qrv : Nat)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I _ out} {a2 : Comp pqAtomicOps I _ out}
    {a3 : Comp pqAtomicOps I _ out} {a4 : Comp pqAtomicOps I _ out}
    {a5 : Comp pqAtomicOps I _ out} {a6 : Comp pqAtomicOps I _ out}
    {a7 : Comp pqAtomicOps I _ out} {a8 : Comp pqAtomicOps I _ out}
    {a9 : Comp pqAtomicOps I _ out} {a10 : Comp pqAtomicOps I _ out}
    {a11 : Comp pqAtomicOps I _ out} {a12 : Comp pqAtomicOps I _ out}
    (hq : exprLenB 30 qE = true)
    (h1 : authPhaseB Ls Ss Qs a1 = true) (h2 : authPhaseB Ls Ss Qs a2 = true)
    (h3 : authPhaseB Ls Ss Qs a3 = true) (h4 : authPhaseB Ls Ss Qs a4 = true)
    (h5 : authPhaseB Lsd Ssd Qsd a5 = true) (h6 : authPhaseB Lsd Ssd Qsd a6 = true)
    (h7 : authPhaseB Lrv Srv Qrv a7 = true) (h8 : authPhaseB Lrv Srv Qrv a8 = true)
    (h9 : authPhaseB Ls Ss Qs a9 = true) (h10 : authPhaseB Ls Ss Qs a10 = true)
    (h11 : authPhaseB Ls Ss Qs a11 = true) (h12 : authPhaseB Ls Ss Qs a12 = true) :
    authPhaseB (8 * Ls + 2 * Lsd + 2 * Lrv + 550)
      (8 * Ss + 2 * Ssd + 2 * Srv)
      (8 * Qs + 2 * Qsd + 2 * Qrv)
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  have lq := of_exprLenB hq
  obtain ⟨l1, s1, q1⟩ := of_authPhaseB h1; obtain ⟨l2, s2, q2⟩ := of_authPhaseB h2
  obtain ⟨l3, s3, q3⟩ := of_authPhaseB h3; obtain ⟨l4, s4, q4⟩ := of_authPhaseB h4
  obtain ⟨l5, s5, q5⟩ := of_authPhaseB h5; obtain ⟨l6, s6, q6⟩ := of_authPhaseB h6
  obtain ⟨l7, s7, q7⟩ := of_authPhaseB h7; obtain ⟨l8, s8, q8⟩ := of_authPhaseB h8
  obtain ⟨l9, s9, q9⟩ := of_authPhaseB h9; obtain ⟨l10, s10, q10⟩ := of_authPhaseB h10
  obtain ⟨l11, s11, q11⟩ := of_authPhaseB h11; obtain ⟨l12, s12, q12⟩ := of_authPhaseB h12
  exact mk_authPhaseB
    (by simp only [dispatchAuthQ, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0,
          pqAuthTightCompLen_rename]; omega)
    (by simp only [dispatchAuthQ, compSamps, compSamps_rename]; omega)
    (by simp only [dispatchAuthQ, compQueries, compQueries_rename]; omega)

/-! ### 4a. `prfMsgKeys1KeyKindProgH` (`mkH`, largest phase — `< 2 ^ 22`) -/

theorem mkH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (15000 + 200 + 80) 15 15 (prfMsgKeys1KeyKindProgH S b).init = true := by
  simp only [prfMsgKeys1KeyKindProgH]
  refine authPhaseB_shadowInitC ?_ rfl
  as_aux_lemma => kernel_rfl

theorem mkH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (15000 + 25) 5 5 (prfMsgKeys1KeyKindProgH S b).finish = true := by
  simp only [prfMsgKeys1KeyKindProgH]
  refine authPhaseB_shadowFstC ?_
  as_aux_lemma => kernel_rfl

theorem mkH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 30000 + 2 * 290000 + 2 * 1090000 + 550)
      (8 * 10 + 2 * 40 + 2 * 70)
      (8 * 5 + 2 * 120 + 2 * 565)
      (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  refine authPhaseB_dispatchAuthQ 30000 10 5 290000 40 120 1090000 70 565 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 259840) (S1 := 35) (Q1 := 115)
      (L2 := 30000) (S2 := 5) (Q2 := 5) ?_ ?_
    · refine authPhaseB_liftPrfMk1 (L := 259630) (S := 35) (Q := 115) (Le := 200) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 259840) (S1 := 35) (Q1 := 115)
      (L2 := 30000) (S2 := 5) (Q2 := 5) ?_ ?_
    · refine authPhaseB_liftPrfMk1 (L := 259630) (S := 35) (Q := 115) (Le := 200) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 1059840) (S1 := 65) (Q1 := 560)
      (L2 := 30000) (S2 := 5) (Q2 := 5) ?_ ?_
    · refine authPhaseB_liftPrfMk1 (L := 1059630) (S := 65) (Q := 560) (Le := 200) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 1059840) (S1 := 65) (Q1 := 560)
      (L2 := 30000) (S2 := 5) (Q2 := 5) ?_ ?_
    · refine authPhaseB_liftPrfMk1 (L := 1059630) (S := 65) (Q := 560) (Le := 200) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 29880) (S := 10) (Q := 5) ?_; as_aux_lemma => kernel_rfl

/-! ### 4b. `a1s2KindProgH` & `a1g2KindProgH` -/

theorem a1s2H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1s2KindProgH S b).init = true := by
  as_aux_lemma => kernel_rfl

theorem a1s2H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 350000 + 2 * 350000 + 550)
      (8 * 15 + 2 * 40 + 2 * 40)
      (8 * 15 + 2 * 120 + 2 * 120)
      (a1s2KindProgH S b).handle = true := by
  show authPhaseB _ _ _ (a1s2KindHandleH S b) = true
  refine authPhaseB_dispatchAuthQ 50000 15 15 350000 40 120 350000 40 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1s2H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 10 10 (a1s2KindProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

theorem a1g2H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1g2KindProgH S b).init = true := by
  simp only [a1g2KindProgH, a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 350000 + 2 * 350000 + 550)
      (8 * 15 + 2 * 40 + 2 * 40)
      (8 * 15 + 2 * 120 + 2 * 120)
      (a1g2KindProgH S b).handle = true := by
  show authPhaseB _ _ _ (a1g2KindHandleH S b) = true
  refine authPhaseB_dispatchAuthQ 50000 15 15 350000 40 120 350000 40 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 250000 60 150 (a1g2KindProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

/-! ### 4c. `prfCk1KeyKindProgH` & `prfHmac1KeyKindProgH` -/

theorem ckH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCk1KeyKindProgH S b).init = true := by
  simp only [prfCk1KeyKindProgH]
  refine authPhaseB_shadowInitC ?_ rfl
  as_aux_lemma => kernel_rfl

theorem ckH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfCk1KeyKindProgH S b).finish = true := by
  simp only [prfCk1KeyKindProgH]
  refine authPhaseB_shadowFstC ?_
  as_aux_lemma => kernel_rfl

theorem ckH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 510000 + 2 * 760000 + 550)
      (8 * 15 + 2 * 50 + 2 * 95)
      (8 * 10 + 2 * 200 + 2 * 320)
      (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 510000 50 200 760000 95 320 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBind2C (L1 := 450310) (S1 := 40) (Q1 := 180)
      (L2 := 40000) (S2 := 5) (Q2 := 15) (L3 := 19520) (S3 := 5) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 450000) (S := 40) (Q := 180) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBind2C (L1 := 450310) (S1 := 40) (Q1 := 180)
      (L2 := 40000) (S2 := 5) (Q2 := 15) (L3 := 19520) (S3 := 5) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 450000) (S := 40) (Q := 180) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBind2C (L1 := 700310) (S1 := 85) (Q1 := 300)
      (L2 := 40000) (S2 := 5) (Q2 := 15) (L3 := 19520) (S3 := 5) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 700000) (S := 85) (Q := 300) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBind2C (L1 := 700310) (S1 := 85) (Q1 := 300)
      (L2 := 40000) (S2 := 5) (Q2 := 15) (L3 := 19520) (S3 := 5) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 700000) (S := 85) (Q := 300) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl

theorem hmH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfHmac1KeyKindProgH S b).init = true := by
  simp only [prfHmac1KeyKindProgH]
  refine authPhaseB_shadowInitC ?_ rfl
  as_aux_lemma => kernel_rfl

theorem hmH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfHmac1KeyKindProgH S b).finish = true := by
  simp only [prfHmac1KeyKindProgH]
  refine authPhaseB_shadowFstC ?_
  as_aux_lemma => kernel_rfl

theorem hmH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 490000 + 2 * 490000 + 550)
      (8 * 15 + 2 * 55 + 2 * 55)
      (8 * 10 + 2 * 115 + 2 * 115)
      (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 490000 55 115 490000 55 115 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100)
      (L2 := 39530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftPrfHmac1 (L := 450000) (S := 45) (Q := 100) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100)
      (L2 := 39530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftPrfHmac1 (L := 450000) (S := 45) (Q := 100) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100)
      (L2 := 39530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftPrfHmac1 (L := 450000) (S := 45) (Q := 100) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100)
      (L2 := 39530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftPrfHmac1 (L := 450000) (S := 45) (Q := 100) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl

/-! ### 4d. Two-stage `shcrAuth1KeyKindProgH` & `aeadCpa1KeyKindProgH` -/

theorem shcrAH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (25000 + 5000 + 6) (25 + 5) (20 + 5) (shcrAuth1KeyKindProgH S b).init = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindInitC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
  refine authPhaseB_bind (L1 := 25000) (S1 := 25) (Q1 := 20)
    (L2 := 5000) (S2 := 5) (Q2 := 5) ?_ ?_
  · split <;> as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem shcrAH_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 10000 5 5 (shcrAuth1KeyKindProgH S b).chDone = true := by
  as_aux_lemma => kernel_rfl

theorem shcrAH_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (250310 + 40000 + 6) (30 + 10) (80 + 15)
      (shcrAuth1KeyKindProgH S b).resume = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
  refine authPhaseB_bind (L1 := 250310) (S1 := 30) (Q1 := 80)
    (L2 := 40000) (S2 := 10) (Q2 := 15) ?_ ?_
  · refine authPhaseB_liftAuthPrim1 (L := 250000) (S := 30) (Q := 80) (Le := 300) ?_ ?_ <;>
      as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem shcrAH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 10000 5 5 (shcrAuth1KeyKindProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

private theorem authPhaseB_dispatchAuthQ_spk {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Ls Ss Qs L3 S3 Q3 Lsd Ssd Qsd Lrv Srv Qrv : Nat)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I _ out} {a2 : Comp pqAtomicOps I _ out}
    {a3 : Comp pqAtomicOps I _ out} {a4 : Comp pqAtomicOps I _ out}
    {a5 : Comp pqAtomicOps I _ out} {a6 : Comp pqAtomicOps I _ out}
    {a7 : Comp pqAtomicOps I _ out} {a8 : Comp pqAtomicOps I _ out}
    {a9 : Comp pqAtomicOps I _ out} {a10 : Comp pqAtomicOps I _ out}
    {a11 : Comp pqAtomicOps I _ out} {a12 : Comp pqAtomicOps I _ out}
    (hq : exprLenB 30 qE = true)
    (h1 : authPhaseB Ls Ss Qs a1 = true) (h2 : authPhaseB Ls Ss Qs a2 = true)
    (h3 : authPhaseB L3 S3 Q3 a3 = true) (h4 : authPhaseB Ls Ss Qs a4 = true)
    (h5 : authPhaseB Lsd Ssd Qsd a5 = true) (h6 : authPhaseB Lsd Ssd Qsd a6 = true)
    (h7 : authPhaseB Lrv Srv Qrv a7 = true) (h8 : authPhaseB Lrv Srv Qrv a8 = true)
    (h9 : authPhaseB Ls Ss Qs a9 = true) (h10 : authPhaseB Ls Ss Qs a10 = true)
    (h11 : authPhaseB Ls Ss Qs a11 = true) (h12 : authPhaseB Ls Ss Qs a12 = true) :
    authPhaseB (7 * Ls + L3 + 2 * Lsd + 2 * Lrv + 550)
      (7 * Ss + S3 + 2 * Ssd + 2 * Srv)
      (7 * Qs + Q3 + 2 * Qsd + 2 * Qrv)
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  have lq := of_exprLenB hq
  obtain ⟨l1, s1, q1⟩ := of_authPhaseB h1; obtain ⟨l2, s2, q2⟩ := of_authPhaseB h2
  obtain ⟨l3, s3, q3⟩ := of_authPhaseB h3; obtain ⟨l4, s4, q4⟩ := of_authPhaseB h4
  obtain ⟨l5, s5, q5⟩ := of_authPhaseB h5; obtain ⟨l6, s6, q6⟩ := of_authPhaseB h6
  obtain ⟨l7, s7, q7⟩ := of_authPhaseB h7; obtain ⟨l8, s8, q8⟩ := of_authPhaseB h8
  obtain ⟨l9, s9, q9⟩ := of_authPhaseB h9; obtain ⟨l10, s10, q10⟩ := of_authPhaseB h10
  obtain ⟨l11, s11, q11⟩ := of_authPhaseB h11; obtain ⟨l12, s12, q12⟩ := of_authPhaseB h12
  exact mk_authPhaseB
    (by simp only [dispatchAuthQ, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0,
          pqAuthTightCompLen_rename]; omega)
    (by simp only [dispatchAuthQ, compSamps, compSamps_rename]; omega)
    (by simp only [dispatchAuthQ, compQueries, compQueries_rename]; omega)

theorem shcrAH_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (7 * 50000 + 250000 + 2 * 480000 + 2 * 480000 + 550)
      (7 * 15 + 70 + 2 * 60 + 2 * 60)
      (7 * 10 + 140 + 2 * 180 + 2 * 180)
      (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  refine authPhaseB_dispatchAuthQ_spk 50000 15 10 250000 70 140 480000 60 180 480000 60 180 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 210310) (S1 := 30) (Q1 := 80)
      (L2 := 269684) (S2 := 30) (Q2 := 100) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 210000) (S := 30) (Q := 80) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · refine authPhaseB_caseOpt (L0 := 30) (L1 := 264633) (S1 := 28) (Q1 := 98)
        (L2 := 5000) (S2 := 2) (Q2 := 2) rfl ?_ ?_
      · refine authPhaseB_bind (L1 := 263627) (S1 := 27) (Q1 := 97)
          (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
        · refine authPhaseB_bind (L1 := 220310) (S1 := 20) (Q1 := 85)
            (L2 := 43311) (S2 := 7) (Q2 := 12) ?_ ?_
          · refine authPhaseB_liftAuthPrim1 (L := 220000) (S := 20) (Q := 85) (Le := 300) ?_ ?_ <;>
              as_aux_lemma => kernel_rfl
          · as_aux_lemma => kernel_rfl
        · as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 210310) (S1 := 30) (Q1 := 80)
      (L2 := 269684) (S2 := 30) (Q2 := 100) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 210000) (S := 30) (Q := 80) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · refine authPhaseB_caseOpt (L0 := 30) (L1 := 264633) (S1 := 28) (Q1 := 98)
        (L2 := 5000) (S2 := 2) (Q2 := 2) rfl ?_ ?_
      · refine authPhaseB_bind (L1 := 263627) (S1 := 27) (Q1 := 97)
          (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
        · refine authPhaseB_bind (L1 := 220310) (S1 := 20) (Q1 := 85)
            (L2 := 43311) (S2 := 7) (Q2 := 12) ?_ ?_
          · refine authPhaseB_liftAuthPrim1 (L := 220000) (S := 20) (Q := 85) (Le := 300) ?_ ?_ <;>
              as_aux_lemma => kernel_rfl
          · as_aux_lemma => kernel_rfl
        · as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 179)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
        (L2 := 48678) (S2 := 9) (Q2 := 14) ?_ ?_
      · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
          as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 179)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
        (L2 := 48678) (S2 := 9) (Q2 := 14) ?_ ?_
      · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
          as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem shcrAH_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (7 * 50000 + 250000 + 2 * 480000 + 2 * 480000 + 550)
      (7 * 15 + 70 + 2 * 60 + 2 * 60)
      (7 * 10 + 140 + 2 * 180 + 2 * 180)
      (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  refine authPhaseB_dispatchAuthQ_spk 50000 15 10 250000 70 140 480000 60 180 480000 60 180 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
      (L2 := 49684) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
      (L2 := 49684) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
      (L2 := 49684) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 430310) (S1 := 50) (Q1 := 165)
      (L2 := 49684) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 165) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem cpaH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (aeadCpa1KeyKindProgH S b).init = true := by
  simp only [aeadCpa1KeyKindProgH]
  refine authPhaseB_shadowInitC ?_ rfl
  as_aux_lemma => kernel_rfl

theorem cpaH_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (10000 + 25) 5 5 (aeadCpa1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpa1KeyKindProgH]
  refine authPhaseB_shadowFstC ?_
  as_aux_lemma => kernel_rfl

theorem cpaH_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 60000 30 30 (aeadCpa1KeyKindProgH S b).resume = true := by
  as_aux_lemma => kernel_rfl

theorem cpaH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 5 5 (aeadCpa1KeyKindProgH S b).finish = true := by
  simp only [aeadCpa1KeyKindProgH]
  refine authPhaseB_shadowFstC ?_
  as_aux_lemma => kernel_rfl

theorem cpaH_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpa1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePreC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 1000) (S1 := 1) (Q1 := 1)
      (L2 := 478994) (S2 := 59) (Q2 := 119) ?_ ?_
    · as_aux_lemma => kernel_rfl
    · refine authPhaseB_bind (L1 := 1000) (S1 := 1) (Q1 := 1)
        (L2 := 477988) (S2 := 58) (Q2 := 118) ?_ ?_
      · as_aux_lemma => kernel_rfl
      · refine authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105)
          (L2 := 57672) (S2 := 10) (Q2 := 13) ?_ ?_
        · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
            as_aux_lemma => kernel_rfl
        · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 1000) (S1 := 1) (Q1 := 1)
      (L2 := 478994) (S2 := 59) (Q2 := 119) ?_ ?_
    · as_aux_lemma => kernel_rfl
    · refine authPhaseB_bind (L1 := 1000) (S1 := 1) (Q1 := 1)
        (L2 := 477988) (S2 := 58) (Q2 := 118) ?_ ?_
      · as_aux_lemma => kernel_rfl
      · refine authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105)
          (L2 := 57672) (S2 := 10) (Q2 := 13) ?_ ?_
        · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
            as_aux_lemma => kernel_rfl
        · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 119)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · unfold cpaRecvArmC
      refine authPhaseB_shadowBind2C (L1 := 420310) (S1 := 48) (Q1 := 105)
        (L2 := 40000) (S2 := 8) (Q2 := 10) (L3 := 18514) (S3 := 3) (Q3 := 4) ?_ ?_ ?_
      · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
          as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 119)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · unfold cpaRecvArmC
      refine authPhaseB_shadowBind2C (L1 := 420310) (S1 := 48) (Q1 := 105)
        (L2 := 40000) (S2 := 8) (Q2 := 10) (L3 := 18514) (S3 := 3) (Q3 := 4) ?_ ?_ ?_
      · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
          as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
      · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9)
      (L2 := 1000) (S2 := 1) (Q2 := 1) ?_ ?_
    · refine authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) ?_; as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl

theorem cpaH_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpa1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePostC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 430310) (S1 := 50) (Q1 := 105)
      (L2 := 49530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 105) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowBindC (L1 := 430310) (S1 := 50) (Q1 := 105)
      (L2 := 49530) (S2 := 10) (Q2 := 15) ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 430000) (S := 50) (Q := 105) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · unfold cpaRecvArmC
    refine authPhaseB_shadowBind2C (L1 := 420310) (S1 := 48) (Q1 := 105)
      (L2 := 40000) (S2 := 8) (Q2 := 10) (L3 := 19520) (S3 := 4) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · unfold cpaRecvArmC
    refine authPhaseB_shadowBind2C (L1 := 420310) (S1 := 48) (Q1 := 105)
      (L2 := 40000) (S2 := 8) (Q2 := 10) (L3 := 19520) (S3 := 4) (Q3 := 5) ?_ ?_ ?_
    · refine authPhaseB_liftAuthPrim1 (L := 420000) (S := 48) (Q := 105) (Le := 300) ?_ ?_ <;>
        as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl
  · refine authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) ?_; as_aux_lemma => kernel_rfl

end AuthPhaseChecker

/-! ## 5. Reduction-Independent `PhaseCodeSmall22`, Per-Phase `< 2 ^ 22` Bounds, & the 7 Closers -/

section TightAuthClosers

/-- Reduction-independent `PhaseCode` smallness at threshold `N₀ = 2 ^ 22`: once `compLen ≤ 4,150,000`
and `compReq ≤ 2,000,000` (proved below for every phase of all 7 canonicalized `Auth` reductions),
`cP ≤ 12,000` and `pc.dst ≤ 2 ^ 21` discharge `PhaseShiftOK (2 ^ 22)` automatically. -/
structure PhaseCodeSmall22 (cP Wpc : Nat) (pc : PhaseCode) : Prop where
  len_le : pc.pre.length + pc.suf.length ≤ cP
  wide_le : wideSum (2 ^ 22) pc.pre + wideSum (2 ^ 22) pc.suf ≤ Wpc
  offs_le : ∀ k ∈ pc.offs, k ≤ 2 ^ 22
  dst_le : pc.dst ≤ 2 ^ 21

/-- 1-stage `RedCode` bundle of `PhaseCodeSmall22`. -/
structure RedCodeSmall22 (cP Wpc : Nat) (rc : RedCode) : Prop where
  init : PhaseCodeSmall22 cP Wpc rc.init
  step : PhaseCodeSmall22 cP Wpc rc.step
  fin : PhaseCodeSmall22 cP Wpc rc.fin

/-- 2-stage `RedCode2` bundle of `PhaseCodeSmall22`. -/
structure RedCode2Small22 (cP Wpc : Nat) (rc : RedCode2) : Prop where
  init : PhaseCodeSmall22 cP Wpc rc.init
  pre : PhaseCodeSmall22 cP Wpc rc.pre
  cd : PhaseCodeSmall22 cP Wpc rc.cd
  res : PhaseCodeSmall22 cP Wpc rc.res
  post : PhaseCodeSmall22 cP Wpc rc.post
  fin : PhaseCodeSmall22 cP Wpc rc.fin

theorem PhaseCodeSmall22.toShiftOK {cP Wpc lB rB : Nat} {pc : PhaseCode}
    (h : PhaseCodeSmall22 cP Wpc pc) (hcP : cP ≤ 12000)
    (hl : lB ≤ 4150000) (hr : rB ≤ 2000000) :
    PhaseShiftOK (2 ^ 22) cP Wpc lB rB pc where
  len_le := h.len_le
  wide_le := h.wide_le
  offs_le := h.offs_le
  req_le := by have := h.dst_le; omega
  pre_body_le := by have := h.len_le; omega

private theorem redSize_le_pqRedSizeMax {S : Setup} {b : QueryBudget} {sz : Nat}
    (hB : bits (stepCostBudget S b) ≤ 408)
    (hsz : sz ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100) :
    sz ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 := by
  unfold reductionSizeBudget at hsz
  omega

private theorem compReq_pqECNatReSamp_le_7_nodes {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap : Nat} (hw : 64 ≤ w) (hw0 : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0) (Sr : PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t) :
    compReq (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) cm ≤ 7 * compNodes cm :=
  compReq_le_nodes (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (by decide)
    (pqAuthEMF_extR w hw) (pqECNatReSamp_extRC w hw0 f hI Sr cap) cm

/-! ### Generic `P0`-opaque 1-stage & 2-stage canonicalized phase + `descBits` helpers -/

private theorem generic_phase_le {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap Klen L0 S0 Q0 N0 Lcap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (Sr : PqIfaceQuerySer B w)
    {Γ₀ Γ₁ : List (Ty pqAtomicSig)} {t₀ t₁ : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps I Γ₀ t₀) (c1 : Comp pqAtomicOps I Γ₁ t₁)
    (hN : compNodes c1 ≤ compNodes c0 + 25 * compQueries c0)
    (hT : pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0)
    (hPB : authPhaseB L0 S0 Q0 c0 = true)
    (hNB : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N0 c0 = true)
    (hLcap : L0 + Klen * Q0 ≤ Lcap) (hRcap : 7 * (N0 + 25 * Q0) ≤ 2000000) :
    compLen (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (reSampC f c1) ≤ Lcap ∧
      compReq (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (reSampC f c1) ≤ 2000000 := by
  obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
  have mN := compNodes_le_of_nb hNB
  have cL := compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr (reSampC f c1)
  have cR := compReq_pqECNatReSamp_le_7_nodes (cap := cap) hw hw0 f hI Sr (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL
  simp only [compNodes_reSampC] at cR
  have h1 : pqAuthTightCompLen c1 ≤ L0 + Klen * Q0 :=
    le_trans hT (Nat.add_le_add pL (Nat.mul_le_mul_left _ pQ))
  have h2 : compNodes c1 ≤ N0 + 25 * Q0 :=
    le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
  exact ⟨by omega, by omega⟩

private def CanonCompStats {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ₀ Γ₁ : List (Ty pqAtomicSig)} {t₀ t₁ : Ty pqAtomicSig}
    (Ksz Klen : Nat) (c0 : Comp pqAtomicOps I Γ₀ t₀) (c1 : Comp pqAtomicOps I Γ₁ t₁) : Prop :=
  compSamps c1 = compSamps c0 ∧
    compQueries c1 = compQueries c0 ∧
    c1.size ≤ c0.size + Ksz * compQueries c0 ∧
    compNodes c1 ≤ compNodes c0 + 25 * compQueries c0 ∧
    pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0

private theorem hI_sigDdh (w : Nat) (hw0 : 0 < w) :
    (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)).smp = pqSampR w hw0 := rfl
private theorem hEC_sigDdh (w cap : Nat) (hw0 : 0 < w) :
    pqECNatAuthSigDdh w hw0 cap =
      pqECNatReSamp w hw0 (pqBaseSampFn w hw0) (hI_sigDdh w hw0) (pqAuthSigDdhQuerySer hw0) cap := rfl

private theorem generic_res1_desc_30 {ιT ιW κ : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} (hB : bits (stepCostBudget S b) ≤ 408)
    {N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0) (Sr : PqIfaceQuerySer B w)
    (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (hEC : EC = pqECNatReSamp w hw0 f hI Sr cap)
    (P0 P1 : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {Ksz Klen : Nat}
    (st1 : CanonCompStats Ksz Klen P0.init P1.init)
    (st2 : CanonCompStats Ksz Klen P0.handle P1.handle)
    (st3 : CanonCompStats Ksz Klen P0.finish P1.finish)
    (rc : RedCode) (ks : List Nat) (hcP : cP ≤ 12000) (hWpc : Wpc ≤ 20 * 386)
    (hrc : RedCodeSmall22 cP Wpc rc)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true)
    (pb2 : authPhaseB L2 S2 Q2 P0.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.finish = true)
    (nb1 : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N1 P0.init = true)
    (nb2 : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N2 P0.handle = true)
    (nb3 : Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB N3 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hc1 : L1 + Klen * Q1 ≤ 4150000) (hr1 : 7 * (N1 + 25 * Q1) ≤ 2000000)
    (hc2 : L2 + Klen * Q2 ≤ 4150000) (hr2 : 7 * (N2 + 25 * Q2) ≤ 2000000)
    (hc3 : L3 + Klen * Q3 ≤ 4150000) (hr3 : 7 * (N3 + 25 * Q3) ≤ 2000000)
    (hTotL : (L1 + L2 + L3) + Klen * (Q1 + Q2 + Q3) ≤ 7000000)
    (hTotS : S1 + S2 + S3 ≤ 1500) (hTotQ : Q1 + Q2 + Q3 ≤ 2500)
    (hTotSz : Ksz * (Q1 + Q2 + Q3) + 100 ≤ 200000) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) EC (reSampR (I := I) f P1) rc)
        ks).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels
        (compileRedB Bm w (pqAuthEMF w) EC (reSampR (I := I) f P1) rc)
        ks).descBits ≤ 2 ^ 38 := by
  subst hEC
  obtain ⟨s1, q1, sz1, n1, t1⟩ := st1
  obtain ⟨s2, q2, sz2, n2, t2⟩ := st2
  obtain ⟨s3, q3, sz3, n3, t3⟩ := st3
  obtain ⟨pl1, pr1⟩ := generic_phase_le (cap := cap) hw hw0 f hI Sr P0.init P1.init n1 t1 pb1 nb1 hc1 hr1
  obtain ⟨pl2, pr2⟩ := generic_phase_le (cap := cap) hw hw0 f hI Sr P0.handle P1.handle n2 t2 pb2 nb2 hc2 hr2
  obtain ⟨pl3, pr3⟩ := generic_phase_le (cap := cap) hw hw0 f hI Sr P0.finish P1.finish n3 t3 pb3 nb3 hc3 hr3
  have hShift : RedCodeShiftOK (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap)
      (reSampR (I := I) f P1) (2 ^ 22) cP Wpc rc :=
    ⟨hrc.init.toShiftOK hcP pl1 pr1, hrc.step.toShiftOK hcP pl2 pr2, hrc.fin.toShiftOK hcP pl3 pr3⟩
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1
  obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2
  obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3
  have hSzMax := redSize_le_pqRedSizeMax hB hSz0
  have mL1 : Klen * compQueries P0.init ≤ Klen * Q1 := Nat.mul_le_mul_left _ p1Q
  have mL2 : Klen * compQueries P0.handle ≤ Klen * Q2 := Nat.mul_le_mul_left _ p2Q
  have mL3 : Klen * compQueries P0.finish ≤ Klen * Q3 := Nat.mul_le_mul_left _ p3Q
  have mZ1 : Ksz * compQueries P0.init ≤ Ksz * Q1 := Nat.mul_le_mul_left _ p1Q
  have mZ2 : Ksz * compQueries P0.handle ≤ Ksz * Q2 := Nat.mul_le_mul_left _ p2Q
  have mZ3 : Ksz * compQueries P0.finish ≤ Ksz * Q3 := Nat.mul_le_mul_left _ p3Q
  exact res1_desc_pqAuthECNat_30 Bm hw hw192 hNw hwc hcap f hI Sr
    (reSampR (I := I) f P1) rc ks hcP hWpc hShift
    (by dsimp only [pqAuthTightRed1Len, reSampR]
        simp only [pqAuthTightCompLen_reSampC]
        have : Klen * Q1 + Klen * Q2 + Klen * Q3 = Klen * (Q1 + Q2 + Q3) := by ring
        omega)
    (by dsimp only [redSamps1, reSampR]
        simp only [compSamps_reSampC]; omega)
    (by dsimp only [redQueries1, reSampR]
        simp only [compQueries_reSampC]; omega)
    (by rw [size_reSampR]; unfold CostedReduction.size at hSzMax ⊢
        have : Ksz * Q1 + Ksz * Q2 + Ksz * Q3 = Ksz * (Q1 + Q2 + Q3) := by ring
        omega)

/-! ### Per-phase `(compLen ≤ 4,150,000, compReq ≤ 2,000,000)` (`< 2 ^ 22`) -/

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized `a1g2H`. -/
theorem a1g2H_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonAuthSigDdhR W (clampIn1 (a1g2KindProgH S b)))
    let EC := pqECNatAuthSigDdh w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 2200000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 350000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨generic_phase_le hw hw0 _ rfl (pqAuthSigDdhQuerySer hw0) _ _
      (canonAuthSigDdhC_stats W _).2.2.2.1 (canonAuthSigDdhC_stats W _).2.2.2.2
      (authPhaseB_clampPhase1 (a1g2H_init_pb S b)) (compNB_clampPhase1 (a1g2H_init_nb S b))
      (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthSigDdhQuerySer hw0) _ _
      (canonAuthSigDdhC_stats W _).2.2.2.1 (canonAuthSigDdhC_stats W _).2.2.2.2
      (a1g2H_handle_pb S b) (a1g2H_handle_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthSigDdhQuerySer hw0) _ _
      (canonAuthSigDdhC_stats W _).2.2.2.1 (canonAuthSigDdhC_stats W _).2.2.2.2
      (a1g2H_finish_pb S b) (a1g2H_finish_nb S b) (by decide) (by decide)⟩

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized `ckH`. -/
theorem ckH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonAuthPrimR W (clampIn1 (prfCk1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 3600000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (authPhaseB_clampPhase1 (ckH_init_pb S b)) (compNB_clampPhase1 (ckH_init_nb S b))
      (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (ckH_handle_pb S b) (ckH_handle_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (ckH_finish_pb S b) (ckH_finish_nb S b) (by decide) (by decide)⟩

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized `mkH`
(`handle` `compLen ≤ 4,150,000 < 2 ^ 22 - 12,000`, `compReq ≤ 2,000,000`). -/
theorem mkH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw6 : 6 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonPrfMkR W (prfMsgKeys1KeyKindProgH S b))
    let EC := pqECNatPrfMk w hw6 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 4150000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨generic_phase_le hw hw0 _ rfl (pqPrfMkQuerySer hw6) _ _
      (canonPrfMkC_stats W _).2.2.2.1 (canonPrfMkC_stats W _).2.2.2.2
      (mkH_init_pb S b) (mkH_init_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqPrfMkQuerySer hw6) _ _
      (canonPrfMkC_stats W _).2.2.2.1 (canonPrfMkC_stats W _).2.2.2.2
      (mkH_handle_pb S b) (mkH_handle_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqPrfMkQuerySer hw6) _ _
      (canonPrfMkC_stats W _).2.2.2.1 (canonPrfMkC_stats W _).2.2.2.2
      (mkH_finish_pb S b) (mkH_finish_nb S b) (by decide) (by decide)⟩

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized `hmH`. -/
theorem hmH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonPrfHmacR W (prfHmac1KeyKindProgH S b))
    let EC := pqECNatPrfHmac w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 2700000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨generic_phase_le hw hw0 _ rfl (pqPrfHmacQuerySer hw0) _ _
      (canonPrfHmacC_stats W _).2.2.2.1 (canonPrfHmacC_stats W _).2.2.2.2
      (hmH_init_pb S b) (hmH_init_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqPrfHmacQuerySer hw0) _ _
      (canonPrfHmacC_stats W _).2.2.2.1 (canonPrfHmacC_stats W _).2.2.2.2
      (hmH_handle_pb S b) (hmH_handle_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqPrfHmacQuerySer hw0) _ _
      (canonPrfHmacC_stats W _).2.2.2.1 (canonPrfHmacC_stats W _).2.2.2.2
      (hmH_finish_pb S b) (hmH_finish_nb S b) (by decide) (by decide)⟩

private theorem shcrAH_phases_pre_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 3000000 ∧
       compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) := by
  intro R EC
  let H := shcrAuth1KeyKindProgH S b
  let P0 := clampIn2 H
  let P1 := canonAuthPrimR2 W P0
  let st1 := canonAuthPrimC_stats W P0.init
  let st2 := canonAuthPrimC_stats W P0.handlePre
  let st3 := canonAuthPrimC_stats W P0.chDone
  have pb1 := authPhaseB_clampPhase1 (shcrAH_init_pb S b)
  have nb1 := compNB_clampPhase1 (shcrAH_init_nb S b)
  exact
    ⟨generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.init P1.init
        st1.2.2.2.1 st1.2.2.2.2 pb1 nb1 (by decide) (by decide),
     generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
        P0.handlePre P1.handlePre
        st2.2.2.2.1 st2.2.2.2.2 (shcrAH_handlePre_pb S b) (shcrAH_handlePre_nb S b)
        (by decide) (by decide),
     generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.chDone P1.chDone
        st3.2.2.2.1 st3.2.2.2.2 (shcrAH_chDone_pb S b) (shcrAH_chDone_nb S b)
        (by decide) (by decide)⟩

private theorem shcrAH_phases_post_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.resume ≤ 350000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 3000000 ∧
       compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  intro R EC
  let H := shcrAuth1KeyKindProgH S b
  let P0 := clampIn2 H
  let P1 := canonAuthPrimR2 W P0
  let st4 := canonAuthPrimC_stats W P0.resume
  let st5 := canonAuthPrimC_stats W P0.handlePost
  let st6 := canonAuthPrimC_stats W P0.finish
  have pb4 := authPhaseB_clampPhase3 (shcrAH_resume_pb S b)
  have pb6 := authPhaseB_clampPhase3 (shcrAH_finish_pb S b)
  have nb4 := compNB_clampPhase3 (shcrAH_resume_nb S b)
  have nb6 := compNB_clampPhase3 (shcrAH_finish_nb S b)
  exact
    ⟨generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.resume P1.resume
        st4.2.2.2.1 st4.2.2.2.2 pb4 nb4 (by decide) (by decide),
     generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
        P0.handlePost P1.handlePost
        st5.2.2.2.1 st5.2.2.2.2 (shcrAH_handlePost_pb S b) (shcrAH_handlePost_nb S b)
        (by decide) (by decide),
     generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.finish P1.finish
        st6.2.2.2.1 st6.2.2.2.2 pb6 nb6 (by decide) (by decide)⟩

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized 2-stage
`shcrAH`. -/
theorem shcrAH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 3000000 ∧
       compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.resume ≤ 350000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 3000000 ∧
       compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  let hPre := shcrAH_phases_pre_le (cap := cap) S b W hw hw0
  let hPost := shcrAH_phases_post_le (cap := cap) S b W hw hw0
  ⟨hPre.1, hPre.2.1, hPre.2.2, hPost.1, hPost.2.1, hPost.2.2⟩

/-- Per-phase compiled `(compLen, compReq)` upper bounds (`< 2 ^ 22`) for canonicalized 2-stage
`cpaH`. -/
theorem cpaH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (aeadCpa1KeyKindProgH S b))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 2650000 ∧
       compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.resume ≤ 80000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 2650000 ∧
       compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 30000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_init_pb S b) (cpaH_init_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_handlePre_pb S b) (cpaH_handlePre_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_chDone_pb S b) (cpaH_chDone_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_resume_pb S b) (cpaH_resume_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_handlePost_pb S b) (cpaH_handlePost_nb S b) (by decide) (by decide),
   generic_phase_le hw hw0 _ rfl (pqAuthPrimQuerySer hw0) _ _
      (canonAuthPrimC_stats W _).2.2.2.1 (canonAuthPrimC_stats W _).2.2.2.2
      (cpaH_finish_pb S b) (cpaH_finish_nb S b) (by decide) (by decide)⟩

/-! ### The 7 Tight `Auth` `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38` Closers -/

/-- **1. `a1s2H_descBits_le_tight` (`Auth` `sig`):**
`descBits ≤ 2 ^ 30` and `256 * descBits ≤ 2 ^ 38` for `a1s2KindProgH` canonicalized with `W`
(e.g. `tightWidths`) and compiled with `(pqAuthEMF w, pqECNatAuthSigDdh w hw0 cap)`. -/
theorem a1s2H_descBits_le_tight (S : Setup) (b : QueryBudget) (hB : bits (stepCostBudget S b) ≤ 408)
    {N w cap cP Wpc : Nat} (Bm : Nat) (W : CanonWidths)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (rc : RedCode) (ks : List Nat) (hcP : cP ≤ 12000) (hWpc : Wpc ≤ 20 * 386)
    (hrc : RedCodeSmall22 cP Wpc rc) :
    let R := reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
      (canonAuthSigDdhR W (clampIn1 (a1s2KindProgH S b)))
    let T := withKindFuels (compileRedB Bm w (pqAuthEMF w) (pqECNatAuthSigDdh w hw0 cap) R rc) ks
    T.descBits ≤ 2 ^ 30 ∧ 256 * T.descBits ≤ 2 ^ 38 := by
  intro R T
  exact generic_res1_desc_30 (I := pqAuthSigAndDdhIface)
    hB Bm hw hw192 hw0 hNw hwc hcap (pqBaseSampFn w hw0) (hI_sigDdh w hw0)
    (pqAuthSigDdhQuerySer hw0) (pqECNatAuthSigDdh w hw0 cap) (hEC_sigDdh w cap hw0)
    (clampIn1 (a1s2KindProgH S b)) (canonAuthSigDdhR W (clampIn1 (a1s2KindProgH S b)))
    (canonAuthSigDdhC_stats W _) (canonAuthSigDdhC_stats W _) (canonAuthSigDdhC_stats W _)
    rc ks hcP hWpc hrc
    (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (a1s2H_handle_pb S b) (a1s2H_finish_pb S b)
    (compNB_clampPhase1 (a1s2H_init_nb S b)) (a1s2H_handle_nb S b) (a1s2H_finish_nb S b)
    (by have h0 := size_clampIn1_le (a1s2KindProgH S b)
        have h1 := a1s2KindProgH_size_le S b
        dsimp only [clampExprSize] at h0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end TightAuthClosers

end Computational.Proofs.WordRAM.Compile.PqMFTightAuth
