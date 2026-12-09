/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap / Red2StaticCap appear in exported theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compileRedB appears in exported static-cap theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import compileRed2B appears in exported static-cap theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExtWOp / exprOpW / compOpW appear in exported theorems
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode / asmExtCodeC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0 / fsEMF / ExtCode.sumInl appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps / inlOpsE / inlOpsC / dropSamplePtC / reSampEC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessPureExtCode / reSampQC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode appears in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import hop2ExtCode / unqueryPtEqC / oPtEq appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import elimDynExpr / elimDynComp / PureOpLift appear in exported theorems
public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase  -- proof-setup: allow-public-import PureMacroBundle / compilePureExpr / compilePureComp appear in exported theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle / compilePureAuxExpr / compilePureAuxComp appear in exported theorems
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import liftE / liftC / OpQTbl / SampQTbl / qFree appear in exported theorems
public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import RestQ / Iface.addRest / Comp.inlR appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import LiftCompileSessPt.dropSamplePtC / inlOpsE / inlOpsC appear in exported theorems
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch

/-!
# Sharp Per-Constructor Code-Size Infrastructure for Tight Session Advice (`TightAdviceCore`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Replaces the coarse `C * compNodes` (`C = 4225`) and `28 * 193 * L + 5 * 155922 * compNodes`
bounds used for the legacy `2 ^ 60` Session advice budget with sharp, per-constructor,
per-operator, and per-tag bounds:

1. **§1 Sharp `ramProgramBits16` → `Red1StaticCap` / `Red2StaticCap`**:
   At any `15 ≤ N ≤ 2 ^ 193`, `ramProgramBits p ≤ 402 + 434 * p.length + wideSum N p`, yielding
   `compileRedB_tight_cap` (1-stage) and `compileRed2B_tight_cap` (2-stage).
2. **§2 Exact Per-Op Lengths (`ExtOpLen`) & Tight Wide-Bit Charges (`pureOpWTight ℓ`)**:
   Per-op `ExtOpLen` (`48` on `compMFTbl0`, `94` on standard inline ops, exact lengths on the 9
   multi-hundred-instruction ops) and per-op `ExtWOp N (pureOpWTight ℓ)` for `compEMF`, `fsEMF0`,
   `fsEMF`, `sessPureExtCode`, `sessSpqrExtCode`, and `hop2ExtCode` (`oPtEq` at `len = 48, W = 0`).
3. **§3 Per-Tag `QueryLBy`, `ExtCodeCLBy`, `tightExprLen`, `tightCompLen`**:
   Exact constructor-level upper bounds `exprLen_le_tightExprLen` and `compLen_le_tightCompLen`
   preserving per-op and per-tag instruction counts without worst-case node inflation.
4. **§4 Zero-Duplication Compositional Transfers**:
   Transfers for `tightExprLen`, `tightCompLen`, `exprLitW`, `compLitW`, `exprOpW`, `compOpW`
   across `renameM`, `reSampC`, `dropSamplePtC`, `inlOpsE`/`inlOpsC`, `Comp.inlR`, `unqueryPtEqC`,
   `elimDynExpr`/`elimDynComp`, `compilePureExpr`/`compilePureComp`,
   `compilePureAuxExpr`/`compilePureAuxComp`, and `liftE`/`liftC` (preserving `qFree` with zero
   overhead on tabled-op-free subexpressions).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  natFieldBits ramProgramBits)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  bits liftRen)

namespace Computational.Proofs.WordRAM.Session.TightAdviceCore

open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW fmax wideBits wideSum
  wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW compileComp_genW_op
  exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compLitK compMFTbl compMFTbl0
  compMFTbl0_bnd compMFTblX compPreKeyTbl compSz compSz_append_ge compSz_bytes_ge compSz_plain_ge
  compSz_spqrJoin_ge compSz_varint_ge compSz_wrapPreKey_ge compSz_wrapWhisper_ge compLitAllTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampL asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl atomicBeConvTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl atomicBv512LitTbl_bnd1540)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl
  atomicBytesAppendTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl atomicBytesLtTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl atomicBytesTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl atomicDeconvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl atomicFinValTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (atomicGhostStateFullTbl
  atomicGhostStateFullTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl
  atomicKeyDeserTbl_bnd84)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl atomicKeySerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineLitBnd (atomicLitTbl_tblBnd_K litWK)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litL)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE
  withInlineE_opLen_none withInlineE_opLen_some)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl
  atomicParsePreKeyTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl
  atomicPartneredInnerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (atomicPlainTbl atomicPlainTbl_bnd77)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl
  atomicSplitWhisperTbl_bnd22)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (atomicSpqrAssembleTbl
  atomicSpqrAssembleTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  atomicSpqrPreambleTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (atomicSpqrStateJoinTbl
  atomicSpqrStateJoinTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd orElse_some)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl atomicVarintTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (atomicWireInnerTbl
  atomicWireInnerTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl
  atomicWordConvExtraTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl
  atomicWrapPreKeyTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl
  atomicWrapWhisperTbl_bnd)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (genW_blobEq)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift botVar dynExtOps
  elimDynComp elimDynExpr)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC
  inlOpsE isSamplePt noSamp reSampEC withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8PureExtCode reSampQC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl fsEMF fsEMF0 sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (PtEqTagWit hop2ExtCode mkPtEqRet oPtEq
  unqueryPtEqC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (isPtEqOp)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap red1Bits
  red1Len red2Bits red2Len)

/-! ## §1. Sharp `ramProgramBits16` and Transducer Static Caps -/

section SharpCaps

/-- At any small-field cap `15 ≤ N ≤ 2 ^ 193`, `natFieldBits N ≤ 390`, so every `RAMProgram 16`
with `p.length ≤ N` uses at most `402 + 434 * p.length + wideSum N p` description bits. -/
theorem ramProgramBits16_le_of_N {N : ℕ} (hN15 : 15 ≤ N) (hN193 : N ≤ 2 ^ 193)
    {p : RAMProgram numRegs} (hlen : p.length ≤ N) :
    ramProgramBits p ≤ 402 + 434 * p.length + wideSum N p := by
  have h1 := ramProgramBits16_le hN15 hlen
  have h2 : natFieldBits N ≤ 390 := by
    have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
    exact (natFieldBits_mono hN193).trans (le_of_eq h193)
  have hm : p.length * (44 + natFieldBits N) ≤ p.length * 434 :=
    Nat.mul_le_mul_left p.length (by omega)
  omega

/-- Exact-length and wide-bit cap of one compiled phase (no coarse `C * compNodes` factor). -/
theorem compilePhase_tight_caps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w : ℕ} {opW : O.Op → ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length = pc.pre.length + compLen E EC cm + pc.suf.length + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho hd hl
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length, h1], ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
  omega

/-- **Tight 1-stage `Red1StaticCap` for `compileRedB`** directly from exact `compLen`, `compLitW`,
and `compOpW` sums across the 3 phases (`434` bits/instruction + `1×` wide bits). -/
theorem compileRedB_tight_cap {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {B w N cP Lbody Wtot capB capL : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hN15 : 15 ≤ N) (hN193 : N ≤ 2 ^ 193) (hwN : w ≤ N)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hpc : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hReq : rc.init.dst + compReq E EC R.init ≤ N ∧
      rc.step.dst + compReq E EC R.handle ≤ N ∧
      rc.fin.dst + compReq E EC R.finish ≤ N)
    (hLen : compLen E EC R.init + compLen E EC R.handle + compLen E EC R.finish ≤ Lbody)
    (hWide : (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW opW R.init + compOpW opW R.handle + compOpW opW R.finish) ≤ Wtot)
    (hFitsN : cP + Lbody + 1 ≤ N)
    (hCapL : 3 * (cP + 1) + Lbody ≤ capL)
    (hCapB : 3 * 402 + 434 * (3 * (cP + 1) + Lbody) + Wtot ≤ capB) :
    Red1StaticCap capB capL (compileRedB B w E EC R rc) := by
  obtain ⟨hi1, hi2, hi3⟩ := hpc rc.init (by simp)
  obtain ⟨hs1, hs2, hs3⟩ := hpc rc.step (by simp)
  obtain ⟨hf1, hf2, hf3⟩ := hpc rc.fin (by simp)
  obtain ⟨ci1, ci2⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.init R.init hi3 hReq.1
    (by omega)
  obtain ⟨cs1, cs2⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.step R.handle hs3 hReq.2.1
    (by omega)
  obtain ⟨cf1, cf2⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.fin R.finish hf3 hReq.2.2
    (by omega)
  have hbI := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.init R.init)
    (by omega)
  have hbS := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.step R.handle)
    (by omega)
  have hbF := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.fin R.finish)
    (by omega)
  refine ⟨?_, ?_⟩
  · dsimp only [red1Bits, compileRedB, mkTransducer]
    omega
  · dsimp only [red1Len, compileRedB, mkTransducer]
    omega

/-- **Tight 2-stage `Red2StaticCap` for `compileRed2B`** directly from exact `compLen`, `compLitW`,
and `compOpW` sums across all 6 phases. -/
theorem compileRed2B_tight_cap {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    {B w N cP Lbody Wtot capB capL : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (hN15 : 15 ≤ N) (hN193 : N ≤ 2 ^ 193) (hwN : w ≤ N)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hpc : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hReq : rc.init.dst + compReq E EC R.init ≤ N ∧
      rc.pre.dst + compReq E EC R.handlePre ≤ N ∧
      rc.cd.dst + compReq E EC R.chDone ≤ N ∧
      rc.res.dst + compReq E EC R.resume ≤ N ∧
      rc.post.dst + compReq E EC R.handlePost ≤ N ∧
      rc.fin.dst + compReq E EC R.finish ≤ N)
    (hLen : compLen E EC R.init + compLen E EC R.handlePre + compLen E EC R.resume +
      compLen E EC R.handlePost + compLen E EC R.chDone + compLen E EC R.finish ≤ Lbody)
    (hWide : (compLitW R.init + compLitW R.handlePre + compLitW R.resume +
        compLitW R.handlePost + compLitW R.chDone + compLitW R.finish) +
      (compOpW opW R.init + compOpW opW R.handlePre + compOpW opW R.resume +
        compOpW opW R.handlePost + compOpW opW R.chDone + compOpW opW R.finish) ≤ Wtot)
    (hFitsN : cP + Lbody + 1 ≤ N)
    (hCapL : 6 * (cP + 1) + Lbody ≤ capL)
    (hCapB : 6 * 402 + 434 * (6 * (cP + 1) + Lbody) + Wtot ≤ capB) :
    Red2StaticCap capB capL (compileRed2B B w E EC R rc) := by
  obtain ⟨h1a, h1b, h1c⟩ := hpc rc.init (by simp)
  obtain ⟨h2a, h2b, h2c⟩ := hpc rc.pre (by simp)
  obtain ⟨h3a, h3b, h3c⟩ := hpc rc.cd (by simp)
  obtain ⟨h4a, h4b, h4c⟩ := hpc rc.res (by simp)
  obtain ⟨h5a, h5b, h5c⟩ := hpc rc.post (by simp)
  obtain ⟨h6a, h6b, h6c⟩ := hpc rc.fin (by simp)
  obtain ⟨c1l, c1w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.init R.init h1c hReq.1
    (by omega)
  obtain ⟨c2l, c2w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.pre R.handlePre h2c
    hReq.2.1 (by omega)
  obtain ⟨c3l, c3w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.cd R.chDone h3c
    hReq.2.2.1 (by omega)
  obtain ⟨c4l, c4w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.res R.resume h4c
    hReq.2.2.2.1 (by omega)
  obtain ⟨c5l, c5w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.post R.handlePost h5c
    hReq.2.2.2.2.1 (by omega)
  obtain ⟨c6l, c6w⟩ := compilePhase_tight_caps E EC hN15 hwN hEW hECW rc.fin R.finish h6c
    hReq.2.2.2.2.2 (by omega)
  have hb1 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.init R.init)
    (by omega)
  have hb2 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.pre R.handlePre)
    (by omega)
  have hb3 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.cd R.chDone)
    (by omega)
  have hb4 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.res R.resume)
    (by omega)
  have hb5 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.post R.handlePost)
    (by omega)
  have hb6 := ramProgramBits16_le_of_N hN15 hN193 (p := compilePhase w E EC rc.fin R.finish)
    (by omega)
  refine ⟨?_, ?_⟩
  · dsimp only [red2Bits, compileRed2B, mkTwoStage]
    omega
  · dsimp only [red2Len, compileRed2B, mkTwoStage]
    omega

end SharpCaps

/-! ## §2. Exact Per-Op Lengths (`ExtOpLen`) and Tight Per-Op Wide-Bit Charges (`pureOpWTight`) -/

section PerOpBounds

/-- Per-operator code-length specification for an `ExtCode`: exact loop-template overheads plus
`E.opLen o la ≤ la + opL o`. -/
structure ExtOpLen {S : Sig} {O : Ops S} (opL : O.Op → ℕ) (E : ExtCode O) : Prop where
  findB : ∀ K la lb, E.findBLen K la lb ≤ la + lb + 49
  anyB : ∀ K la lb, E.anyBLen K la lb ≤ la + lb + 52
  mapB : ∀ K la lb, E.mapBLen K la lb ≤ la + lb + 52
  foldrB : ∀ K la lb lc, E.foldrBLen K la lb lc ≤ la + lb + lc + 38
  op : ∀ o la, E.opLen o la ≤ la + opL o

theorem loopBase_extOpLen {S : Sig} (O : Ops S) (opL : O.Op → ℕ) :
    ExtOpLen opL (loopBase O) where
  findB _ _ _ := le_rfl
  anyB _ _ _ := le_rfl
  mapB _ _ _ := le_rfl
  foldrB _ _ _ _ := le_rfl
  op _ _ := Nat.le_add_right _ _

/-- Per-operator length bound for an `InlineTbl`. -/
@[expose] def TblLenBnd {S : Sig} {O : Ops S} (t : InlineTbl O) (opL : O.Op → ℕ) : Prop :=
  ∀ o (io : InlineOp O o), t o = some io → ∀ la, io.len la ≤ la + opL o

/-- Per-operator wide-bit bound for an `InlineTbl`. -/
@[expose] def TblWBnd {S : Sig} {O : Ops S} (t : InlineTbl O) (N : ℕ) (opW : O.Op → ℕ) : Prop :=
  ∀ o (io : InlineOp O o), t o = some io → ∀ (ga : Gen) (la ra La : ℕ),
    GenW N ga la ra La → GenW N (io.code ga la) (io.len la) (io.req ra) (opW o + La)

theorem TblLenBnd.orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O} {opL : O.Op → ℕ}
    (h₁ : TblLenBnd t₁ opL) (h₂ : TblLenBnd t₂ opL) : TblLenBnd (t₁.orElse t₂) opL := by
  intro o io hio la
  rcases orElse_some hio with h | h
  · exact h₁ o io h la
  · exact h₂ o io h la

theorem TblWBnd.orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O} {N : ℕ} {opW : O.Op → ℕ}
    (h₁ : TblWBnd t₁ N opW) (h₂ : TblWBnd t₂ N opW) : TblWBnd (t₁.orElse t₂) N opW := by
  intro o io hio ga la ra La hA
  rcases orElse_some hio with h | h
  · exact h₁ o io h ga la ra La hA
  · exact h₂ o io h ga la ra La hA

theorem TblLenBnd.of_tblBnd_some {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X : (o : O.Op) → (O.dom o).denote → ℕ} {R L N : ℕ} {W : O.Op → ℕ} {opL : O.Op → ℕ}
    (ht : TblBnd t X R L N W) (hL : ∀ o io, t o = some io → L ≤ opL o) :
    TblLenBnd t opL :=
  fun o io hio la => (ht.len_le o io hio la).trans (Nat.add_le_add_left (hL o io hio) la)

theorem TblWBnd.of_tblBnd_some {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X : (o : O.Op) → (O.dom o).denote → ℕ} {R L N : ℕ} {W opW : O.Op → ℕ}
    (ht : TblBnd t X R L N W) (hW : ∀ o io, t o = some io → W o ≤ opW o) :
    TblWBnd t N opW :=
  fun o io hio ga la ra La hA =>
    genW_mono_L (ht.genW o io hio ga la ra La hA) (Nat.add_le_add_right (hW o io hio) La)

theorem withInlineE_extOpLen {S : Sig} {O : Ops S} (E : ExtCode O) (t : InlineTbl O)
    {opL : O.Op → ℕ} (hE : ExtOpLen opL E) (ht : TblLenBnd t opL) :
    ExtOpLen opL (withInlineE E t) where
  findB := hE.findB
  anyB := hE.anyB
  mapB := hE.mapB
  foldrB := hE.foldrB
  op o la := by
    cases h : t o with
    | some io =>
      rw [withInlineE_opLen_some E t h]
      exact ht o io h la
    | none =>
      rw [withInlineE_opLen_none E t h]
      exact hE.op o la

theorem withInlineE_extWOp_tbl {S : Sig} {O : Ops S} (E : ExtCode O) (t : InlineTbl O)
    {N : ℕ} {opW : O.Op → ℕ} (hE : ExtWOp N opW E) (ht : TblWBnd t N opW) :
    ExtWOp N opW (withInlineE E t) where
  findB := hE.findB
  anyB := hE.anyB
  mapB := hE.mapB
  foldrB := hE.foldrB
  op o ga la ra La hA := by
    show GenW N (match t o with | some io => io.code ga la | none => E.op o ga la)
      (match t o with | some io => io.len la | none => E.opLen o la)
      (match t o with | some io => io.req ra | none => E.opReq o ra) (opW o + La)
    cases h : t o with
    | some io => exact ht o io h ga la ra La hA
    | none => exact hE.op o ga la ra La hA

theorem sumInl_extOpLen {S : Sig} {O₁ O₂ : Ops S} {opL₁ : O₁.Op → ℕ} {opL₂ : O₂.Op → ℕ}
    {E₁ : ExtCode O₁} (hE₁ : ExtOpLen opL₁ E₁) :
    ExtOpLen (Sum.elim opL₁ opL₂) (ExtCode.sumInl O₂ E₁) where
  findB := hE₁.findB
  anyB := hE₁.anyB
  mapB := hE₁.mapB
  foldrB := hE₁.foldrB
  op o la := by
    cases o with
    | inl o₁ => exact hE₁.op o₁ la
    | inr _ => exact Nat.zero_le _

/-- Pure-operator membership in `compMFTbl0` (every entry has `len ≤ la + 48`). -/
@[expose] def isCompMFTbl0Op : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .checkShortCiphertext | .bv128Xor => true
  | _ => false

/-- Sharp per-operator instruction length for every `AtomicPureOp` (`48` on `compMFTbl0`, exact
length on the 9 large macros, `94` on all remaining inline ops). Independent of `ℓ`, `Pt`, `w`. -/
@[expose] def pureOpLenTight : AtomicPureOp → ℕ
  | .spqrAssembleMsg => 111
  | .wireInnerBytes => 260
  | .spqrParsePreamble => 274
  | .partneredInnerBytes => 505
  | .parsePreKeyWire => 539
  | .signalMsgParse | .isValidSignalWire => 922
  | .wrapPreKeyWire => 1060
  | .ghostStateJoin | .ghostStateSplit => 2214
  | .spqrStateJoin | .spqrStateSplit => 4221
  | o => if isCompMFTbl0Op o then 48 else 94

/-- Sharp per-operator wide-bit charge for every `AtomicPureOp` (matching each `Inline*` table's
exact `TblBnd` wide-bit budget). -/
@[expose] def pureOpWTight (ℓ : ℕ) : AtomicPureOp → ℕ
  | .pbytesLit _ _ | .bytesLit _ _ => 6922
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 1540
  | .wireInnerBytes => 800
  | .parsePreKeyWire | .partneredInnerBytes => 1000
  | .plainDefault => 88 + 2 * AtomicPureOp.cost ℓ .plainDefault
  | .plainToBytes => 88 + 2 * AtomicPureOp.cost ℓ .plainToBytes
  | .fitPlain => 88 + 2 * AtomicPureOp.cost ℓ .fitPlain
  | .bytesToPlain => 88 + 2 * AtomicPureOp.cost ℓ .bytesToPlain
  | .wrapWhisperWire => 88 + AtomicPureOp.cost ℓ .wrapWhisperWire
  | .wrapPreKeyWire => 88 + AtomicPureOp.cost ℓ .wrapPreKeyWire
  | .pbytesCons n m => 24 + 2 * AtomicPureOp.cost ℓ (.pbytesCons n m)
  | .bytesCons n m => 24 + 2 * AtomicPureOp.cost ℓ (.bytesCons n m)
  | .pbytesTakeK n k => 24 + 2 * AtomicPureOp.cost ℓ (.pbytesTakeK n k)
  | .bytesTakeK n k => 24 + 2 * AtomicPureOp.cost ℓ (.bytesTakeK n k)
  | .pbytesTake n => 24 + 2 * AtomicPureOp.cost ℓ (.pbytesTake n)
  | .bytesTake n => 24 + 2 * AtomicPureOp.cost ℓ (.bytesTake n)
  | .pbytesDrop n => 24 + 2 * AtomicPureOp.cost ℓ (.pbytesDrop n)
  | .bytesDrop n => 24 + 2 * AtomicPureOp.cost ℓ (.bytesDrop n)
  | .pbytesCat n m => 24 + 2 * AtomicPureOp.cost ℓ (.pbytesCat n m)
  | .bytesCat n m => 24 + 2 * AtomicPureOp.cost ℓ (.bytesCat n m)
  | _ => 88

theorem pureOpLenTight_ge_48 (o : AtomicPureOp) : 48 ≤ pureOpLenTight o := by
  cases o <;>
    (dsimp only [pureOpLenTight, isCompMFTbl0Op]
     try simp only [Bool.false_eq_true, ↓reduceIte]
     omega)

theorem pureOpWTight_ge_16 (ℓ : ℕ) (o : AtomicPureOp) : 16 ≤ pureOpWTight ℓ o := by
  cases o <;> dsimp only [pureOpWTight] <;> omega

private theorem tblBoth_orElse {ℓ N : ℕ} {Pt : Type} {t₁ t₂ : InlineTbl (atomicPureOps ℓ Pt)}
    (h₁ : TblLenBnd t₁ pureOpLenTight ∧ TblWBnd t₁ N (pureOpWTight ℓ))
    (h₂ : TblLenBnd t₂ pureOpLenTight ∧ TblWBnd t₂ N (pureOpWTight ℓ)) :
    TblLenBnd (t₁.orElse t₂) pureOpLenTight ∧ TblWBnd (t₁.orElse t₂) N (pureOpWTight ℓ) :=
  ⟨h₁.1.orElse h₂.1, h₁.2.orElse h₂.2⟩

private theorem tblBoth_of {ℓ N R L : ℕ} {Pt : Type} {t : InlineTbl (atomicPureOps ℓ Pt)}
    {X : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ} {W : AtomicPureOp → ℕ}
    (ht : TblBnd t X R L N W)
    (hL : ∀ o io, t o = some io → L ≤ pureOpLenTight o)
    (hW : ∀ o io, t o = some io → W o ≤ pureOpWTight ℓ o) :
    TblLenBnd t pureOpLenTight ∧ TblWBnd t N (pureOpWTight ℓ) :=
  ⟨.of_tblBnd_some ht hL, .of_tblBnd_some ht hW⟩

private theorem tblBoth_compMFTbl {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblLenBnd (compMFTbl ℓ Pt w) pureOpLenTight ∧ TblWBnd (compMFTbl ℓ Pt w) N (pureOpWTight ℓ) := by
  have h0 := tblBoth_of (compMFTbl0_bnd ℓ Pt w hw64 hN hwN)
    (fun o _ _ => pureOpLenTight_ge_48 o) (fun o _ _ => pureOpWTight_ge_16 ℓ o)
  have hLit := tblBoth_orElse
    (tblBoth_of (atomicLitTbl_tblBnd_K ℓ Pt w compLitK hw64 hN (compSz ℓ Pt w))
      (fun o _ h => by cases o <;> first | (simp [atomicLitTbl] at h; done) | (dsimp only [litL, compLitK, pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
      (fun o _ h => by cases o <;> first | (simp [atomicLitTbl] at h; done) | (dsimp only [litWK, compLitK, pureOpWTight]; omega)))
    (tblBoth_orElse
      (tblBoth_of (atomicFixedLitTbl_bnd ℓ Pt w hw64 hN (compSz ℓ Pt w))
        (fun o _ _ => (by omega : 30 ≤ 48).trans (pureOpLenTight_ge_48 o))
        (fun o _ h => by cases o <;> first | (simp [atomicFixedLitTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
      (tblBoth_of (atomicBv512LitTbl_bnd1540 ℓ Pt w hw64 hN (compSz ℓ Pt w))
        (fun o _ _ => (by omega : 42 ≤ 48).trans (pureOpLenTight_ge_48 o))
        (fun o _ h => by cases o <;> first | (simp [atomicBv512LitTbl] at h; done) | (dsimp only [pureOpWTight]; omega))))
  have hPK := tblBoth_orElse
    (tblBoth_of (atomicWireInnerTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl))
      (fun o _ h => by cases o <;> first | (simp [atomicWireInnerTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
      (fun o _ h => by cases o <;> first | (simp [atomicWireInnerTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
    (tblBoth_orElse
      (tblBoth_of (atomicParsePreKeyTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl))
        (fun o _ h => by cases o <;> first | (simp [atomicParsePreKeyTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
        (fun o _ h => by cases o <;> first | (simp [atomicParsePreKeyTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
      (tblBoth_orElse
        (tblBoth_of (atomicPartneredInnerTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl))
          (fun o _ h => by cases o <;> first | (simp [atomicPartneredInnerTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
          (fun o _ h => by cases o <;> first | (simp [atomicPartneredInnerTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
        (tblBoth_orElse
          (tblBoth_of (atomicSpqrStateJoinTbl_bnd ℓ Pt w hw64 hN hwN (compSz ℓ Pt w) (compSz_spqrJoin_ge ℓ Pt w))
            (fun o _ h => by cases o <;> first | (simp [atomicSpqrStateJoinTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
            (fun o _ h => by cases o <;> first | (simp [atomicSpqrStateJoinTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
          (tblBoth_of (atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 hwN (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl))
            (fun o _ h => by cases o <;> first | (simp [atomicSignalMsgParseTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
            (fun _ _ _ => Nat.zero_le _)))))
  have hXL := tblBoth_orElse
    (tblBoth_of (atomicFinValTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ _ => le_rfl))
      (fun o _ h => by cases o <;> first | (simp [atomicFinValTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
      (fun _ _ _ => Nat.zero_le _))
    (tblBoth_orElse
      (tblBoth_of (atomicConvTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w))
        (fun o _ h => by cases o <;> first | (simp [atomicConvTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
        (fun o _ h => by cases o <;> first | (simp [atomicConvTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
      (tblBoth_orElse
        (tblBoth_of (atomicBeConvTbl_bnd16 ℓ Pt w hN (compSz ℓ Pt w))
          (fun o _ h => by cases o <;> first | (simp [atomicBeConvTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
          (fun o _ _ => pureOpWTight_ge_16 ℓ o))
        (tblBoth_orElse
          (tblBoth_of (atomicKeySerTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w))
            (fun o _ h => by cases o <;> first | (simp [atomicKeySerTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
            (fun o _ h => by cases o <;> first | (simp [atomicKeySerTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
          (tblBoth_orElse
            (tblBoth_of (atomicKeyDeserTbl_bnd84 ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w))
              (fun o _ h => by cases o <;> first | (simp [atomicKeyDeserTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
              (fun o _ h => by cases o <;> first | (simp [atomicKeyDeserTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
            (tblBoth_orElse
              (tblBoth_of (atomicSplitWhisperTbl_bnd22 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl))
                (fun o _ h => by cases o <;> first | (simp [atomicSplitWhisperTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
                (fun o _ h => by cases o <;> first | (simp [atomicSplitWhisperTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
              (tblBoth_orElse
                (tblBoth_of (atomicPlainTbl_bnd77 ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w) (compSz_plain_ge ℓ Pt w))
                  (fun o _ h => by cases o <;> first | (simp [atomicPlainTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
                  (fun o _ h => by cases o <;> first | (simp [atomicPlainTbl] at h; done) | exact le_rfl))
                (tblBoth_orElse
                  (tblBoth_of (atomicWrapWhisperTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_wrapWhisper_ge ℓ Pt w))
                    (fun o _ h => by cases o <;> first | (simp [atomicWrapWhisperTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
                    (fun o _ h => by cases o <;> first | (simp [atomicWrapWhisperTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
                  (tblBoth_orElse
                    (tblBoth_of (atomicSpqrAssembleTbl_bnd ℓ Pt w hw64 hN hwN (compSz ℓ Pt w))
                      (fun o _ h => by cases o <;> first | (simp [atomicSpqrAssembleTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
                      (fun o _ h => by cases o <;> first | (simp [atomicSpqrAssembleTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
                    (tblBoth_orElse
                      (tblBoth_of (atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl))
                        (fun o _ h => by cases o <;> first | (simp [atomicSpqrPreambleTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
                        (fun _ _ _ => Nat.zero_le _))
                      (tblBoth_orElse
                        (tblBoth_of (atomicWrapPreKeyTbl_bnd ℓ Pt w hw64 hN hwN (compSz ℓ Pt w) (compSz_wrapPreKey_ge ℓ Pt w))
                          (fun o _ h => by cases o <;> first | (simp [atomicWrapPreKeyTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
                          (fun o _ h => by cases o <;> first | (simp [atomicWrapPreKeyTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
                        (tblBoth_orElse
                          (tblBoth_of (atomicGhostStateFullTbl_bnd0 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl))
                            (fun o _ h => by cases o <;> first | (simp [atomicGhostStateFullTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))
                            (fun _ _ _ => Nat.zero_le _))
                          hPK)))))))))))
  have hXR := tblBoth_orElse
    (tblBoth_of (atomicBytesTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_bytes_ge ℓ Pt w))
      (fun o _ h => by cases o <;> first | (simp [atomicBytesTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
      (fun o _ h => by cases o <;> first | (simp [atomicBytesTbl] at h; done) | exact le_rfl))
    (tblBoth_orElse
      (tblBoth_of (atomicBytesLtTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ _ _ => le_rfl))
        (fun o _ h => by cases o <;> first | (simp [atomicBytesLtTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
        (fun o _ h => by cases o <;> first | (simp [atomicBytesLtTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
      (tblBoth_orElse
        (tblBoth_of (atomicDeconvTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w))
          (fun o _ h => by cases o <;> first | (simp [atomicDeconvTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
          (fun o _ h => by cases o <;> first | (simp [atomicDeconvTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
        (tblBoth_orElse
          (tblBoth_of (atomicVarintTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_varint_ge ℓ Pt w))
            (fun o _ h => by cases o <;> first | (simp [atomicVarintTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
            (fun o _ h => by cases o <;> first | (simp [atomicVarintTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
          (tblBoth_orElse
            (tblBoth_of (atomicWordConvExtraTbl_bnd ℓ Pt w hw64 hN hwN (compSz ℓ Pt w))
              (fun o _ h => by cases o <;> first | (simp [atomicWordConvExtraTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
              (fun o _ h => by cases o <;> first | (simp [atomicWordConvExtraTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))
            (tblBoth_of (atomicBytesAppendTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_append_ge ℓ Pt w))
              (fun o _ h => by cases o <;> first | (simp [atomicBytesAppendTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega))
              (fun o _ h => by cases o <;> first | (simp [atomicBytesAppendTbl] at h; done) | (dsimp only [pureOpWTight]; omega)))))))
  exact tblBoth_orElse (tblBoth_orElse h0 hLit) (tblBoth_orElse hXL hXR)

private theorem tblLenBnd_compMFTbl {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblLenBnd (compMFTbl ℓ Pt w) pureOpLenTight :=
  (tblBoth_compMFTbl hw64 hN hwN).1

private theorem tblWBnd_compMFTbl {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblWBnd (compMFTbl ℓ Pt w) N (pureOpWTight ℓ) :=
  (tblBoth_compMFTbl hw64 hN hwN).2

/-- `ExtOpLen pureOpLenTight` for `compEMF`. -/
theorem compEMF_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) :
    ExtOpLen pureOpLenTight (compEMF ℓ Pt w) :=
  withInlineE_extOpLen _ _ (loopBase_extOpLen _ _)
    (tblLenBnd_compMFTbl (N := w) hw64 (by omega) le_rfl)

/-- Tight `ExtWOp N (pureOpWTight ℓ)` for `compEMF`. -/
theorem compEMF_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (pureOpWTight ℓ) (compEMF ℓ Pt w) :=
  withInlineE_extWOp_tbl _ _ (loopBase_extWOp _ hN _) (tblWBnd_compMFTbl hw64 hN hwN)

/-- `pureOpLenTight` lifted to `atomicFsOps` (`0` on tabled `.inr` ops). -/
@[expose] def fsOpLenTight {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ :=
  Sum.elim pureOpLenTight (fun _ => 0)

/-- `pureOpWTight ℓ` lifted to `atomicFsOps` (`0` on tabled `.inr` ops). -/
@[expose] def fsOpWTight (ℓ : ℕ) {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ :=
  Sum.elim (pureOpWTight ℓ) (fun _ => 0)

/-- `pureOpLenTight` lifted to `atomicSessionOps` (`0` on non-pure ops). -/
@[expose] def sessOpLenTight {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim pureOpLenTight (fun _ => 0)) (fun _ => 0)) (fun _ => 0))
    (fun _ => 0)

/-- `pureOpWTight ℓ` lifted to `atomicSessionOps` (`0` on non-pure ops, including `oPtEq`). -/
@[expose] def sessOpWTight (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (pureOpWTight ℓ) (fun _ => 0)) (fun _ => 0)) (fun _ => 0))
    (fun _ => 0)

/-- Per-op length for `hop2ExtCode` (`48` on `oPtEq`, `pureOpLenTight` on pure ops). -/
@[expose] def hop2OpLenTight {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) : ℕ :=
  if isPtEqOp o then 48 else sessOpLenTight o

theorem fsEMF0_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtOpLen fsOpLenTight (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extOpLen (compEMF_extOpLen hw64)

theorem fsEMF0_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fsOpWTight ℓ) (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extWOp (compEMF_extWOp_tight hw64 hN hwN)

theorem fsEMF_sigParse_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtOpLen fsOpLenTight (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extOpLen
    (withInlineE_extOpLen _ _ (loopBase_extOpLen _ _)
      (TblLenBnd.orElse (tblLenBnd_compMFTbl (N := w) hw64 (by omega) le_rfl)
        (.of_tblBnd_some (atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 le_rfl (compSz ℓ Pt w)
          (fun _ => le_rfl) (fun _ => le_rfl))
          (fun o _ h => by cases o <;> first | (simp [atomicSignalMsgParseTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega)))))

theorem fsEMF_sigParse_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fsOpWTight ℓ) (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extWOp
    (withInlineE_extWOp_tbl _ _ (loopBase_extWOp _ hN _)
      (TblWBnd.orElse (tblWBnd_compMFTbl hw64 hN hwN)
        (.of_tblBnd_some (atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 hwN (compSz ℓ Pt w)
          (fun _ => le_rfl) (fun _ => le_rfl))
          (fun _ _ _ => Nat.zero_le _))))

theorem sessPureExtCode_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw64 : 64 ≤ w) :
    ExtOpLen sessOpLenTight (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extOpLen (sumInl_extOpLen (sumInl_extOpLen (sumInl_extOpLen (compEMF_extOpLen hw64))))

theorem sessPureExtCode_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessOpWTight ℓ) (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp
    (compEMF_extWOp_tight hw64 hN hwN))))

theorem sessSpqrSplit_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw64 : 64 ≤ w) :
    ExtOpLen sessOpLenTight
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sumInl_extOpLen (sumInl_extOpLen (sumInl_extOpLen (sumInl_extOpLen
    (withInlineE_extOpLen _ _ (loopBase_extOpLen _ _)
      (TblLenBnd.orElse (tblLenBnd_compMFTbl (N := w) hw64 (by omega) le_rfl)
        (.of_tblBnd_some (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 le_rfl (compSz ℓ Pt w)
          (fun _ => le_rfl))
          (fun o _ h => by cases o <;> first | (simp [atomicSpqrStateSplitTbl] at h; done) | (dsimp only [pureOpLenTight, isCompMFTbl0Op]; omega))))))))

theorem sessSpqrSplit_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessOpWTight ℓ)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp
    (withInlineE_extWOp_tbl _ _ (loopBase_extWOp _ hN _)
      (TblWBnd.orElse (tblWBnd_compMFTbl hw64 hN hwN)
        (.of_tblBnd_some (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 hwN (compSz ℓ Pt w)
          (fun _ => le_rfl))
          (fun _ _ _ => Nat.zero_le _)))))))

theorem hop2ExtCode_extOpLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw64 : 64 ≤ w) :
    ExtOpLen hop2OpLenTight (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := sessSpqrSplit_extOpLen (ℓ := ℓ) C K Dh encPt encT decT lam hw64
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o la => ?_⟩
  dsimp only [hop2ExtCode, hop2OpLenTight]
  split_ifs
  · exact le_rfl
  · exact h0.op o la

theorem hop2ExtCode_extWOp_tight {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessOpWTight ℓ) (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := sessSpqrSplit_extWOp_tight (ℓ := ℓ) C K Dh encPt encT decT lam hw64 hN hwN
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o ga la ra La hA => ?_⟩
  dsimp only [hop2ExtCode]
  by_cases hpt : isPtEqOp o = true
  · simp only [hpt, ↓reduceIte]
    have hW0 : sessOpWTight ℓ o = 0 := by
      rcases o with ((((p | _) | o') | _) | _)
      · exact Bool.noConfusion hpt
      · exact Bool.noConfusion hpt
      · rfl
      · exact Bool.noConfusion hpt
      · exact Bool.noConfusion hpt
    rw [hW0, Nat.zero_add]
    exact genW_blobEq hN hwN ga la ra La hA
  · simp only [hpt, Bool.false_eq_true, ↓reduceIte]
    exact h0.op o ga la ra La hA

end PerOpBounds

/-! ## §3. Per-Tag `QueryLBy`, `ExtCodeCLBy`, `tightExprLen`, and `tightCompLen` -/

section TightLengths

/-- Per-tag query-code length bound (`qc.lQ g + 6 ≤ qL g`). -/
structure QueryLBy {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qL : I.Tag → ℕ) (qc : QueryCode I) : Prop where
  len_le : ∀ g, qc.lQ g + 6 ≤ qL g

theorem QueryLBy.mono {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {qL qL' : I.Tag → ℕ} {qc : QueryCode I} (h : QueryLBy qL qc) (hle : ∀ g, qL g ≤ qL' g) :
    QueryLBy qL' qc :=
  ⟨fun g => (h.len_le g).trans (hle g)⟩

theorem QueryLBy.reSampQC {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) {qL : I.Tag → ℕ} {qc : QueryCode I} (h : QueryLBy qL qc) :
    QueryLBy (I := reSampI I f) qL (reSampQC f qc) :=
  ⟨h.len_le⟩

theorem QueryLBy.clampQueryCode {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) {qL : I.Tag → ℕ} {qc : QueryCode I}
    (h : ∀ g, U g = true → qc.lQ g + 6 ≤ qL g) (h6 : ∀ g, 6 ≤ qL g) :
    QueryLBy qL (clampQueryCode U qc) where
  len_le g := by
    change (if U g then qc.lQ g else 0) + 6 ≤ qL g
    split_ifs with hu
    · exact h g hu
    · exact h6 g

/-- Per-tag computation-hole code-length specification for `ExtCodeC`. -/
structure ExtCodeCLBy {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sL : ℕ) (qL : I.Tag → ℕ) (EC : ExtCodeC O I) : Prop where
  ite : ∀ la lb lc, EC.iteLen la lb lc ≤ la + lb + lc + 6
  caseOpt : ∀ la lb lc, EC.caseOptLen la lb lc ≤ la + lb + lc + 21
  caseSum : ∀ la lb lc, EC.caseSumLen la lb lc ≤ la + lb + lc + 39
  sample : ∀ s la, EC.sampleLen s la ≤ la + sL
  query : ∀ g la, EC.queryLen g la ≤ la + qL g
  iter : ∀ K la lb, EC.iterLen K la lb ≤ la + lb + 28
  findM : ∀ K la lb, EC.findMLen K la lb ≤ la + lb + 47
  anyM : ∀ K la lb, EC.anyMLen K la lb ≤ la + lb + 47
  mapM : ∀ K la lb, EC.mapMLen K la lb ≤ la + lb + 52
  consumeFirstM : ∀ K la lb lc, EC.consumeFirstMLen K la lb lc ≤ la + lb + lc + 104
  foldM : ∀ K la lb lc, EC.foldMLen K la lb lc ≤ la + lb + lc + 47

theorem asmExtCodeC_extCodeCLBy {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {sL : ℕ} {qL : I.Tag → ℕ} (sc : SampCode I) (qc : QueryCode I)
    (hsc : SampL sL sc) (hqc : QueryLBy qL qc) :
    ExtCodeCLBy sL qL (asmExtCodeC (O := O) sc qc concreteCompMapCfmCode) where
  ite _ _ _ := by dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]; omega
  caseOpt _ _ _ := by dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]; omega
  caseSum _ _ _ := by dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]; omega
  sample s la := by
    have := hsc.len_le s
    dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]
    omega
  query g la := by
    have := hqc.len_le g
    dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]
    omega
  iter _ _ _ := by dsimp only [asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]; omega
  findM _ _ _ := le_rfl
  anyM _ _ _ := le_rfl
  mapM _ _ _ := le_rfl
  consumeFirstM _ _ _ _ := le_rfl
  foldM _ _ _ _ := le_rfl

theorem reSampEC_extCodeCLBy {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {sL : ℕ} {qL : I.Tag → ℕ} {EC : ExtCodeC O I}
    (h : ExtCodeCLBy sL qL EC) :
    ExtCodeCLBy (I := reSampI I f) sL qL (reSampEC f EC) where
  ite := h.ite
  caseOpt := h.caseOpt
  caseSum := h.caseSum
  sample s la := h.sample s la
  query g la := h.query g la
  iter := h.iter
  findM := h.findM
  anyM := h.anyM
  mapM := h.mapM
  consumeFirstM := h.consumeFirstM
  foldM := h.foldM

/-- Exact per-constructor expression code length under per-operator costs `opL`. -/
@[expose] def tightExprLen {S : Sig} {O : Ops S} (opL : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => tightExprLen opL a + tightExprLen opL b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => tightExprLen opL a + 8
  | _, _, .lt a b => tightExprLen opL a + tightExprLen opL b + 11
  | _, _, .eqN a b => tightExprLen opL a + tightExprLen opL b + 15
  | _, _, .ite c a b => tightExprLen opL c + tightExprLen opL a + tightExprLen opL b + 6
  | _, _, .pair a b => tightExprLen opL a + tightExprLen opL b + 18
  | _, _, .fst a | _, _, .snd a => tightExprLen opL a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => tightExprLen opL a + 16
  | _, _, .caseOpt e n s => tightExprLen opL e + tightExprLen opL n + tightExprLen opL s + 21
  | _, _, .caseSum e l r => tightExprLen opL e + tightExprLen opL l + tightExprLen opL r + 39
  | _, _, .letE x b => tightExprLen opL x + tightExprLen opL b + 6
  | _, _, .op o a => tightExprLen opL a + opL o
  | _, _, .nil => 11
  | _, _, .cons x l => tightExprLen opL x + tightExprLen opL l + 28
  | _, _, .len l => tightExprLen opL l + 5
  | _, _, .take n l => tightExprLen opL n + tightExprLen opL l + 19
  | _, _, .appendL _ a b => tightExprLen opL a + tightExprLen opL b + 37
  | _, _, .findB _ l q => tightExprLen opL l + tightExprLen opL q + 49
  | _, _, .anyB _ l q => tightExprLen opL l + tightExprLen opL q + 52
  | _, _, .mapB _ l f => tightExprLen opL l + tightExprLen opL f + 52
  | _, _, .foldrB _ l z f => tightExprLen opL l + tightExprLen opL z + tightExprLen opL f + 38
  | _, _, .tconst a => tightExprLen opL a + 13
  | _, _, .tget m i => tightExprLen opL m + tightExprLen opL i + 26
  | _, _, .tset m i a => tightExprLen opL m + tightExprLen opL i + tightExprLen opL a + 52

/-- Exact per-constructor computation code length under `opL`, `sL`, and per-tag `qL`. -/
@[expose] def tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightExprLen opL e
  | _, _, .bind c k => tightCompLen opL sL qL c + tightCompLen opL sL qL k + 6
  | _, _, .ite b c d => tightExprLen opL b + tightCompLen opL sL qL c + tightCompLen opL sL qL d + 6
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + tightCompLen opL sL qL n + tightCompLen opL sL qL s + 21
  | _, _, .caseSum e l r =>
      tightExprLen opL e + tightCompLen opL sL qL l + tightCompLen opL sL qL r + 39
  | _, _, .sample _ e => tightExprLen opL e + sL
  | _, _, .query g e => tightExprLen opL e + qL g
  | _, _, .iter _ e body => tightExprLen opL e + tightCompLen opL sL qL body + 28
  | _, _, .findM _ l p => tightExprLen opL l + tightCompLen opL sL qL p + 47
  | _, _, .anyM _ l p => tightExprLen opL l + tightCompLen opL sL qL p + 47
  | _, _, .mapM _ l f => tightExprLen opL l + tightCompLen opL sL qL f + 52
  | _, _, .consumeFirstM _ l p mk =>
      tightExprLen opL l + tightCompLen opL sL qL p + tightExprLen opL mk + 104
  | _, _, .foldM _ l z f =>
      tightExprLen opL l + tightExprLen opL z + tightCompLen opL sL qL f + 47

theorem exprLen_le_tightExprLen {S : Sig} {O : Ops S} {opL : O.Op → ℕ} {E : ExtCode O}
    (hE : ExtOpLen opL E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprLen E e ≤ tightExprLen opL e := by
  intro _ _ e
  induction e with
  | op o a iha => exact (hE.op o _).trans (Nat.add_le_add_right iha _)
  | findB K _ _ ihl ihq => exact (hE.findB K _ _).trans (by dsimp only [tightExprLen]; omega)
  | anyB K _ _ ihl ihq => exact (hE.anyB K _ _).trans (by dsimp only [tightExprLen]; omega)
  | mapB K _ _ ihl ihf => exact (hE.mapB K _ _).trans (by dsimp only [tightExprLen]; omega)
  | foldrB K _ _ _ ihl ihz ihf => exact (hE.foldrB K _ _ _).trans (by dsimp only [tightExprLen]; omega)
  | _ => dsimp only [exprLen, tightExprLen]; omega

theorem compLen_le_tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ}
    {E : ExtCode O} {EC : ExtCodeC O I} (hE : ExtOpLen opL E) (hEC : ExtCodeCLBy sL qL EC) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLen E EC c ≤ tightCompLen opL sL qL c := by
  intro _ _ c
  induction c with
  | ret e => exact exprLen_le_tightExprLen hE e
  | bind => dsimp only [compLen, Computational.Proofs.WordRAM.Compile.CompCompile.compileComp.compLen, tightCompLen] at *; omega
  | ite b => have := exprLen_le_tightExprLen hE b; exact (hEC.ite _ _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | caseOpt e => have := exprLen_le_tightExprLen hE e; exact (hEC.caseOpt _ _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | caseSum e => have := exprLen_le_tightExprLen hE e; exact (hEC.caseSum _ _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | sample s e => have := exprLen_le_tightExprLen hE e; exact (hEC.sample s _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | query g e => have := exprLen_le_tightExprLen hE e; exact (hEC.query g _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | iter n e => have := exprLen_le_tightExprLen hE e; exact (hEC.iter n _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | findM K l => have := exprLen_le_tightExprLen hE l; exact (hEC.findM K _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | anyM K l => have := exprLen_le_tightExprLen hE l; exact (hEC.anyM K _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | mapM K l => have := exprLen_le_tightExprLen hE l; exact (hEC.mapM K _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | consumeFirstM K l _ mk =>
      have := exprLen_le_tightExprLen hE l; have := exprLen_le_tightExprLen hE mk
      exact (hEC.consumeFirstM K _ _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)
  | foldM K l z =>
      have := exprLen_le_tightExprLen hE l; have := exprLen_le_tightExprLen hE z
      exact (hEC.foldM K _ _ _).trans (by dsimp only [compLen, tightCompLen] at *; omega)

theorem tightExprLen_mono {S : Sig} {O : Ops S} {opL₁ opL₂ : O.Op → ℕ}
    (h : ∀ o, opL₁ o ≤ opL₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      tightExprLen opL₁ e ≤ tightExprLen opL₂ e := by
  intro _ _ e; induction e <;> (simp only [tightExprLen]; (try have := h ‹_›); omega)

theorem tightCompLen_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opL₁ opL₂ : O.Op → ℕ} {sL₁ sL₂ : ℕ} {qL₁ qL₂ : I.Tag → ℕ}
    (ho : ∀ o, opL₁ o ≤ opL₂ o) (hs : sL₁ ≤ sL₂) (hq : ∀ g, qL₁ g ≤ qL₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen opL₁ sL₁ qL₁ c ≤ tightCompLen opL₂ sL₂ qL₂ c := by
  intro _ _ c
  induction c with
  | query g e => exact Nat.add_le_add (tightExprLen_mono ho e) (hq g)
  | consumeFirstM _ l _ mk =>
    have := tightExprLen_mono ho l; have := tightExprLen_mono ho mk; dsimp only [tightCompLen]; omega
  | foldM _ l z =>
    have := tightExprLen_mono ho l; have := tightExprLen_mono ho z; dsimp only [tightCompLen]; omega
  | _ => simp only [tightCompLen]; (try have := tightExprLen_mono ho ‹Expr _ _ _›); omega

theorem exprOpW_mono {S : Sig} {O : Ops S} {w₁ w₂ : O.Op → ℕ} (h : ∀ o, w₁ o ≤ w₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprOpW w₁ e ≤ exprOpW w₂ e := by
  intro _ _ e; induction e <;> (simp only [exprOpW]; (try have := h ‹_›); omega)

theorem compOpW_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w₁ w₂ : O.Op → ℕ} (h : ∀ o, w₁ o ≤ w₂ o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpW w₁ c ≤ compOpW w₂ c := by
  intro _ _ c
  induction c with
  | consumeFirstM _ l _ mk =>
    have := exprOpW_mono h l; have := exprOpW_mono h mk; dsimp only [compOpW]; omega
  | foldM _ l z =>
    have := exprOpW_mono h l; have := exprOpW_mono h z; dsimp only [compOpW]; omega
  | _ => simp only [compOpW]; (try have := exprOpW_mono h ‹Expr _ _ _›); omega

end TightLengths

/-! ## §4. Compositional Transfers across Renaming, Re-Sampling, Embeddings, Macro Compilation, and `liftE`/`liftC` -/

section Transfers

/-! ### §4.1 `renameM`, `reSampC`, `dropSamplePtC`, `inlOpsE`/`inlOpsC`, `Comp.inlR`, `unqueryPtEqC` -/

@[simp] theorem tightExprLen_renameM {S : Sig} {O : Ops S} (opL : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      tightExprLen opL (e.renameM ξ) = tightExprLen opL e := by
  intro _ Δ _ ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, tightExprLen, *]

@[simp] theorem tightCompLen_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      tightCompLen opL sL qL (c.renameM ξ) = tightCompLen opL sL qL c := by
  intro _ Δ _ ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, tightCompLen, tightExprLen_renameM, *]

@[simp] theorem exprLitW_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprLitW (e.renameM ξ) = exprLitW e := by
  intro _ Δ _ ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, exprLitW, *]

@[simp] theorem compLitW_renameM' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compLitW (c.renameM ξ) = compLitW c := by
  intro _ Δ _ ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, compLitW, exprLitW_renameM, *]

@[simp] theorem exprOpW_renameM {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprOpW opW (e.renameM ξ) = exprOpW opW e := by
  intro _ Δ _ ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, exprOpW, *]

@[simp] theorem compOpW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compOpW opW (c.renameM ξ) = compOpW opW c := by
  intro _ Δ _ ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, compOpW, exprOpW_renameM, *]

@[simp] theorem tightCompLen_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen (I := reSampI I f) opL sL qL (reSampC f c) = tightCompLen opL sL qL c := by
  intro _ _ c; induction c <;> simp only [reSampC, tightCompLen, *] <;> rfl

@[simp] theorem compLitW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLitW (reSampC f c) = compLitW c := by
  intro _ _ c; induction c <;> simp only [reSampC, compLitW, *] <;> rfl

@[simp] theorem compOpW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpW opW (reSampC f c) = compOpW opW c := by
  intro _ _ c; induction c <;> simp only [reSampC, compOpW, *] <;> rfl

@[simp] theorem tightCompLen_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      tightCompLen (I := withBaseSmp J) opL sL qL (dropSamplePtC c h) =
        tightCompLen (I := withAtomicSmp J) opL sL qL c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [dropSamplePtC, tightCompLen]; rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, tightCompLen]; rw [ih h]

@[simp] theorem compLitW_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compLitW (dropSamplePtC c h) = compLitW c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [dropSamplePtC, compLitW]; rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, compLitW]; rw [ih h]

@[simp] theorem compOpW_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compOpW opW (dropSamplePtC c h) = compOpW opW c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [dropSamplePtC, compOpW]; rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, compOpW]; rw [ih h]

@[simp] theorem tightCompLen_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      tightCompLen (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withBaseSmp J)
        opL sL qL
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC c h) =
      tightCompLen (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J)
        opL sL qL c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, tightCompLen]
    rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, tightCompLen]
    rw [ih h]

@[simp] theorem compLitW_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      compLitW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC c h) =
        compLitW c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, compLitW]
    rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, compLitW]
    rw [ih h]

@[simp] theorem compOpW_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      compOpW opW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC c h) =
        compOpW opW c := by
  intro _ _ c h
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, compOpW]
    rw [ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.dropSamplePtC, compOpW]
    rw [ih h]

@[simp] theorem tightExprLen_inlOpsE {S : Sig} {O₁ O₂ : Ops S} (opL : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      tightExprLen opL (inlOpsE (O₂ := O₂) e) = tightExprLen (fun o => opL (.inl o)) e := by
  intro _ _ e
  induction e with
  | op _ _ ih => dsimp only [inlOpsE, tightExprLen]; exact congrArg (· + _) ih
  | _ => simp_all only [inlOpsE, tightExprLen]

@[simp] theorem tightCompLen_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opL : (Ops.sum O₁ O₂).Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      tightCompLen opL sL qL (inlOpsC (O₂ := O₂) c) =
        tightCompLen (fun o => opL (.inl o)) sL qL c := by
  intro _ _ c; induction c <;> simp_all only [inlOpsC, tightCompLen, tightExprLen_inlOpsE]

@[simp] theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  intro _ _ e
  induction e with
  | op _ _ ih => exact ih
  | _ => simp_all only [inlOpsE, exprLitW]

@[simp] theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t), compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  intro _ _ c; induction c <;> simp_all only [inlOpsC, compLitW, exprLitW_inlOpsE]

@[simp] theorem exprOpW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      exprOpW opW (inlOpsE (O₂ := O₂) e) = exprOpW (fun o => opW (.inl o)) e := by
  intro _ _ e
  induction e with
  | op _ _ ih => dsimp only [inlOpsE, exprOpW]; exact congrArg (_ + ·) ih
  | _ => simp_all only [inlOpsE, exprOpW]

@[simp] theorem compOpW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compOpW opW (inlOpsC (O₂ := O₂) c) = compOpW (fun o => opW (.inl o)) c := by
  intro _ _ c; induction c <;> simp_all only [inlOpsC, compOpW, exprOpW_inlOpsE]

@[simp] theorem tightExprLen_inlOpsE_pt {S : Sig} {O₁ O₂ : Ops S} (opL : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      tightExprLen opL (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE (O₂ := O₂) e) =
        tightExprLen (fun o => opL (.inl o)) e := by
  intro _ _ e
  induction e with
  | op _ _ ih =>
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE, tightExprLen]
    exact congrArg (· + _) ih
  | _ => simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE, tightExprLen]

@[simp] theorem tightCompLen_inlOpsC_pt {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opL : (Ops.sum O₁ O₂).Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      tightCompLen opL sL qL (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC (O₂ := O₂) c) =
        tightCompLen (fun o => opL (.inl o)) sL qL c := by
  intro _ _ c; induction c <;> simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC, tightCompLen, tightExprLen_inlOpsE_pt]

@[simp] theorem exprLitW_inlOpsE_pt {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      exprLitW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE (O₂ := O₂) e) =
        exprLitW e := by
  intro _ _ e
  induction e with
  | op _ _ ih => exact ih
  | _ => simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE, exprLitW]

@[simp] theorem compLitW_inlOpsC_pt {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compLitW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC (O₂ := O₂) c) =
        compLitW c := by
  intro _ _ c; induction c <;> simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC, compLitW, exprLitW_inlOpsE_pt]

@[simp] theorem exprOpW_inlOpsE_pt {S : Sig} {O₁ O₂ : Ops S} (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      exprOpW opW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE (O₂ := O₂) e) =
        exprOpW (fun o => opW (.inl o)) e := by
  intro _ _ e
  induction e with
  | op _ _ ih =>
    dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE, exprOpW]
    exact congrArg (_ + ·) ih
  | _ => simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsE, exprOpW]

@[simp] theorem compOpW_inlOpsC_pt {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compOpW opW (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC (O₂ := O₂) c) =
        compOpW (fun o => opW (.inl o)) c := by
  intro _ _ c; induction c <;> simp_all only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.inlOpsC, compOpW, exprOpW_inlOpsE_pt]

@[simp] theorem tightCompLen_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (opL : O.Op → ℕ) (sL : ℕ)
    (qL : (Iface.addRest I Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen opL sL qL (Comp.inlR I Rt c) =
        tightCompLen opL sL (fun g => qL (.inl g)) c := by
  intro _ _ c; induction c <;> simp only [Comp.inlR, tightCompLen, *] <;> rfl

@[simp] theorem compLitW_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLitW (Comp.inlR I Rt c) = compLitW c := by
  intro _ _ c; induction c <;> simp only [Comp.inlR, compLitW, *] <;> rfl

@[simp] theorem compOpW_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (Comp.inlR I Rt c) = compOpW opW c := by
  intro _ _ c; induction c <;> simp only [Comp.inlR, compOpW, *] <;> rfl

private theorem tightCompLen_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {sL : ℕ} {qL : J.Tag → ℕ} {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    tightCompLen hop2OpLenTight sL qL (mkPtEqRet (J := J) hp e) =
      tightExprLen hop2OpLenTight e + 48 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

private theorem compOpW_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compOpW (sessOpWTight ℓ) (mkPtEqRet (J := J) hp e) = exprOpW (sessOpWTight ℓ) e := by
  rcases hp with ⟨rfl, rfl⟩; exact Nat.zero_add _

private theorem compLitW_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compLitW (mkPtEqRet (J := J) hp e) = exprLitW e := by
  rcases hp with ⟨rfl, rfl⟩; rfl

theorem tightCompLen_unqueryPtEqC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {sL : ℕ} {qL : J.Tag → ℕ}
    (hq : ∀ g, (ptEqTag? g).isSome = true → 48 ≤ qL g) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      tightCompLen hop2OpLenTight sL qL (unqueryPtEqC ptEqTag? c) ≤
        tightCompLen hop2OpLenTight sL qL c := by
  intro _ _ c
  induction c with
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => exact le_rfl
    | some hp =>
      have := hq g (by simp [h]); rw [tightCompLen_mkPtEqRet hp e]; dsimp only [tightCompLen]; omega
  | _ => simp only [unqueryPtEqC, tightCompLen]; omega

theorem compOpW_unqueryPtEqC_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      compOpW (sessOpWTight ℓ) (unqueryPtEqC ptEqTag? c) = compOpW (sessOpWTight ℓ) c := by
  intro _ _ c
  induction c with
  | query g e => dsimp only [unqueryPtEqC]; cases ptEqTag? g with | none => rfl | some hp => exact compOpW_mkPtEqRet hp e
  | _ => simp only [unqueryPtEqC, compOpW, *]

theorem compLitW_unqueryPtEqC_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      compLitW (unqueryPtEqC ptEqTag? c) = compLitW c := by
  intro _ _ c
  induction c with
  | query g e => dsimp only [unqueryPtEqC]; cases ptEqTag? g with | none => rfl | some hp => exact compLitW_mkPtEqRet hp e
  | _ => simp only [unqueryPtEqC, compLitW, *]

/-! ### §4.2 `elimDynExpr` / `elimDynComp` -/

/-- Extended operator length on `dynExtOps O`: charges exact replacement lengths for `DynIdOp`. -/
@[expose] def dynOpLen {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opL : O.Op → ℕ) : (dynExtOps O).Op → ℕ
  | .inl o => opL o
  | .inr (.idKey _) => 21
  | .inr (.lIds66 _) => 336

/-- Extended operator wide-bit charge on `dynExtOps O` (`0` on `idKey`, `332` on `lIds66`). -/
@[expose] def dynOpW {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opW : O.Op → ℕ) : (dynExtOps O).Op → ℕ
  | .inl o => opW o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

theorem tightExprLen_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (opL : O.Op → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure .idKeySerialize e) ≤ tightExprLen opL e + 94)
    (hCat : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure (.bytesCat 33 33) e) ≤ tightExprLen opL e + 94) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      tightExprLen opL (elimDynExpr L e) ≤ tightExprLen (dynOpLen opL) e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    rcases o with o | ⟨isB⟩ | ⟨odd⟩
    · exact Nat.add_le_add_right iha _
    · cases isB <;> (dsimp only [elimDynExpr, tightExprLen, dynOpLen]; simp only [Bool.false_eq_true, ↓reduceIte, tightExprLen]; omega)
    · let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
      let s1 := if odd then Expr.fst vIds else Expr.snd vIds
      let s2 := if odd then Expr.snd vIds else Expr.fst vIds
      have hs1 := hSer s1; have hs2 := hSer s2
      have hc := hCat (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))
      change tightExprLen opL (elimDynExpr L a) + tightExprLen opL (L.mkPure (.bytesCat 33 33)
        (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) + 6 ≤ tightExprLen (dynOpLen opL) a + 336
      cases odd <;> (dsimp only [s1, s2, vIds, tightExprLen] at hs1 hs2 hc ⊢; simp only [Bool.false_eq_true, ↓reduceIte, tightExprLen] at hs1 hs2 hc ⊢; omega)
  | _ => dsimp only [elimDynExpr, tightExprLen]; omega

theorem tightCompLen_elimDynComp_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure .idKeySerialize e) ≤ tightExprLen opL e + 94)
    (hCat : ∀ {Δ} (e : Expr O Δ _), tightExprLen opL (L.mkPure (.bytesCat 33 33) e) ≤ tightExprLen opL e + 94) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      tightCompLen opL sL qL (elimDynComp L c) ≤ tightCompLen (dynOpLen opL) sL qL c := by
  intro _ _ c
  induction c with
  | consumeFirstM _ l _ mk =>
    have := tightExprLen_elimDynExpr_le L opL hSer hCat l
    have := tightExprLen_elimDynExpr_le L opL hSer hCat mk; dsimp only [elimDynComp, tightCompLen]; omega
  | foldM _ l z =>
    have := tightExprLen_elimDynExpr_le L opL hSer hCat l
    have := tightExprLen_elimDynExpr_le L opL hSer hCat z; dsimp only [elimDynComp, tightCompLen]; omega
  | _ =>
    simp only [elimDynComp, tightCompLen]
    (try have := tightExprLen_elimDynExpr_le L opL hSer hCat ‹Expr _ _ _›); omega

theorem exprOpW_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (opW : O.Op → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure .idKeySerialize e) ≤ exprOpW opW e + 88)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure (.bytesCat 33 33) e) ≤ exprOpW opW e + 156) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      exprOpW opW (elimDynExpr L e) ≤ exprOpW (dynOpW opW) e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    rcases o with o | ⟨isB⟩ | ⟨odd⟩
    · exact Nat.add_le_add_left iha _
    · cases isB <;> (dsimp only [elimDynExpr, exprOpW, dynOpW]; simp only [Bool.false_eq_true, ↓reduceIte, exprOpW]; omega)
    · let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
      let s1 := if odd then Expr.fst vIds else Expr.snd vIds
      let s2 := if odd then Expr.snd vIds else Expr.fst vIds
      have hs1 := hSer s1; have hs2 := hSer s2
      have hc := hCat (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))
      change exprOpW opW (elimDynExpr L a) + exprOpW opW (L.mkPure (.bytesCat 33 33)
        (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) ≤ 332 + exprOpW (dynOpW opW) a
      cases odd <;> (dsimp only [s1, s2, vIds, exprOpW] at hs1 hs2 hc ⊢; simp only [Bool.false_eq_true, ↓reduceIte, exprOpW] at hs1 hs2 hc ⊢; omega)
  | _ => dsimp only [elimDynExpr, exprOpW]; omega

theorem compOpW_elimDynComp_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : O.Op → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure .idKeySerialize e) ≤ exprOpW opW e + 88)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure (.bytesCat 33 33) e) ≤ exprOpW opW e + 156) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compOpW opW (elimDynComp L c) ≤ compOpW (dynOpW opW) c := by
  intro _ _ c
  induction c with
  | consumeFirstM _ l _ mk =>
    have := exprOpW_elimDynExpr_le L opW hSer hCat l
    have := exprOpW_elimDynExpr_le L opW hSer hCat mk; dsimp only [elimDynComp, compOpW]; omega
  | foldM _ l z =>
    have := exprOpW_elimDynExpr_le L opW hSer hCat l
    have := exprOpW_elimDynExpr_le L opW hSer hCat z; dsimp only [elimDynComp, compOpW]; omega
  | _ =>
    simp only [elimDynComp, compOpW]
    (try have := exprOpW_elimDynExpr_le L opW hSer hCat ‹Expr _ _ _›); omega

theorem exprLitW_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprLitW (L.mkPure .idKeySerialize e) = exprLitW e)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprLitW (L.mkPure (.bytesCat 33 33) e) = exprLitW e) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      exprLitW (elimDynExpr L e) = exprLitW e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    rcases o with o | ⟨isB⟩ | ⟨odd⟩
    · exact iha
    · cases isB <;> (dsimp only [elimDynExpr, exprLitW]; simp only [Bool.false_eq_true, ↓reduceIte, exprLitW]; omega)
    · let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
      let s1 := if odd then Expr.fst vIds else Expr.snd vIds
      let s2 := if odd then Expr.snd vIds else Expr.fst vIds
      have hs1 := hSer s1; have hs2 := hSer s2
      have hc := hCat (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))
      change exprLitW (elimDynExpr L a) + exprLitW (L.mkPure (.bytesCat 33 33)
        (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2))) = exprLitW a
      cases odd <;> (dsimp only [s1, s2, vIds, exprLitW] at hs1 hs2 hc ⊢; simp only [Bool.false_eq_true, ↓reduceIte, exprLitW] at hs1 hs2 hc ⊢; omega)
  | _ => simp only [elimDynExpr, exprLitW, *]

theorem compLitW_elimDynComp_eq' {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprLitW (L.mkPure .idKeySerialize e) = exprLitW e)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprLitW (L.mkPure (.bytesCat 33 33) e) = exprLitW e) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compLitW (elimDynComp L c) = compLitW c := by
  intro _ _ c; induction c <;> simp only [elimDynComp, compLitW, exprLitW_elimDynExpr_le L hSer hCat, *]

/-! ### §4.3 `compilePureExpr`/`compilePureComp` and `compilePureAuxExpr`/`compilePureAuxComp` -/

theorem tightExprLen_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opL₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightExprLen opL₂ (compilePureExpr M e) =
        tightExprLen (fun o => tightExprLen opL₂ (M.opMacro o) + 6) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureExpr, tightExprLen, Expr.wkTop1, tightExprLen_renameM, *]; try omega)

theorem tightCompLen_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opL₂ : O₂.Op → ℕ) (sL₂ : ℕ) (qL₂ : I₂.Tag → ℕ)
    {sL₁ : ℕ} (hS : ∀ s, tightCompLen opL₂ sL₂ qL₂ (M.sampMacro s) + 6 ≤ sL₁) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      tightCompLen opL₂ sL₂ qL₂ (compilePureComp M c) ≤
        tightCompLen (fun o => tightExprLen opL₂ (M.opMacro o) + 6) sL₁
          (fun g => tightCompLen opL₂ sL₂ qL₂ (M.queryMacro g) + 6) c := by
  intro _ _ c
  induction c <;> (
    simp only [compilePureComp, tightCompLen, compWkTop1, tightCompLen_renameM,
      tightExprLen_compilePureExpr]
    (try have := hS ‹_›); omega)

theorem tightExprLen_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightExprLen opL₂ (compilePureAuxExpr M e) =
        tightExprLen (fun o => tightExprLen opL₂ (M.opMacro o) + 6) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureAuxExpr, tightExprLen, callPureMacroAux, tightExprLen_renameM, *]; try omega)

theorem tightCompLen_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL₂ : O₂.Op → ℕ) (sL₂ : ℕ) (qL₂ : I₂.Tag → ℕ)
    {sL₁ : ℕ} (hS : ∀ s, tightCompLen opL₂ sL₂ qL₂ (M.sampMacro s) + 6 ≤ sL₁) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      tightCompLen opL₂ sL₂ qL₂ (compilePureAuxComp M c) ≤
        tightCompLen (fun o => tightExprLen opL₂ (M.opMacro o) + 6) sL₁
          (fun g => tightCompLen opL₂ sL₂ qL₂ (M.queryMacro g) + 6) c := by
  intro _ _ c
  induction c <;> (
    simp only [compilePureAuxComp, tightCompLen, callMacroAux, tightCompLen_renameM,
      tightExprLen_compilePureAuxExpr]
    (try have := hS ‹_›); omega)

theorem exprOpW_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprOpW opW₂ (compilePureExpr M e) =
        exprOpW (fun o => exprOpW opW₂ (M.opMacro o)) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureExpr, exprOpW, Expr.wkTop1, exprOpW_renameM, *]; try omega)

theorem exprLitW_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprLitW (compilePureExpr M e) =
        exprLitW e + exprOpW (fun o => exprLitW (M.opMacro o)) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureExpr, exprLitW, exprOpW, Expr.wkTop1, exprLitW_renameM, *]; try omega)

theorem compOpW_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) =
        compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureComp, compOpW, compWkTop1, compOpW_renameM,
    exprOpW_compilePureExpr, *]; try omega)

theorem compLitW_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hS : ∀ s, compLitW (M.sampMacro s) = 0)
    (hQ : ∀ g, compLitW (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLitW (compilePureComp M c) =
        compLitW c + compOpW (fun o => exprLitW (M.opMacro o)) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureComp, compLitW, compOpW, compWkTop1, compLitW_renameM',
    exprLitW_compilePureExpr, *]; try omega)

theorem exprOpW_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprOpW opW₂ (compilePureAuxExpr M e) =
        exprOpW (fun o => exprOpW opW₂ (M.opMacro o)) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureAuxExpr, exprOpW, callPureMacroAux, exprOpW_renameM, *]; try omega)

theorem exprLitW_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprLitW (compilePureAuxExpr M e) =
        exprLitW e + exprOpW (fun o => exprLitW (M.opMacro o)) e := by
  intro _ _ e
  induction e <;> (simp only [compilePureAuxExpr, exprLitW, exprOpW, callPureMacroAux, exprLitW_renameM, *]; try omega)

theorem compOpW_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureAuxComp M c) =
        compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureAuxComp, compOpW, callMacroAux, compOpW_renameM,
    exprOpW_compilePureAuxExpr, *]; try omega)

theorem compLitW_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hS : ∀ s, compLitW (M.sampMacro s) = 0)
    (hQ : ∀ g, compLitW (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLitW (compilePureAuxComp M c) =
        compLitW c + compOpW (fun o => exprLitW (M.opMacro o)) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureAuxComp, compLitW, compOpW, callMacroAux, compLitW_renameM',
    exprLitW_compilePureAuxExpr, *]; try omega)

/-! ### §4.4 `liftE` / `liftC` Transfers (Zero Overhead on `qFree` Subexpressions!) -/

/-- Exact post-lift length upper bound computed directly on a pre-lift `Expr` (adds `0` on every
`qFree tbl` subexpression, and the exact ANF overhead on non-`qFree` nodes). -/
@[expose] def liftExprLen {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, e =>
    if qFree tbl e then tightExprLen opL e
    else match e with
      | .var _ => 6
      | .unit | .bool _ | .nat _ | .none => 4
      | .nil => 11
      | .add a b | .sub a b | .and a b => liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 34
      | .mulK _ a | .divK _ a | .modK _ a | .not a => liftExprLen tbl opL qL_op a + 20
      | .lt a b => liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 35
      | .eqN a b => liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 39
      | .ite c a b =>
          liftExprLen tbl opL qL_op c + liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 18
      | .pair a b => liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42
      | .fst a | .snd a => liftExprLen tbl opL qL_op a + 21
      | .inl a | .inr a | .some a => liftExprLen tbl opL qL_op a + 28
      | .caseOpt e n s =>
          liftExprLen tbl opL qL_op e + liftExprLen tbl opL qL_op n + liftExprLen tbl opL qL_op s + 33
      | .caseSum e l r =>
          liftExprLen tbl opL qL_op e + liftExprLen tbl opL qL_op l + liftExprLen tbl opL qL_op r + 51
      | .letE x b => liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op b + 6
      | .op o a =>
          if h : (tbl o).isSome then liftExprLen tbl opL qL_op a + qL_op ⟨o, h⟩ + 24
          else liftExprLen tbl opL qL_op a + opL o + 12
      | .cons x l => liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op l + 52
      | .len l => liftExprLen tbl opL qL_op l + 17
      | .take n l => liftExprLen tbl opL qL_op n + liftExprLen tbl opL qL_op l + 43
      | .appendL _ a b => liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 61
      | .findB _ l q => liftExprLen tbl opL qL_op l + liftExprLen tbl opL qL_op q + 59
      | .anyB _ l q => liftExprLen tbl opL qL_op l + liftExprLen tbl opL qL_op q + 59
      | .mapB _ l f => liftExprLen tbl opL qL_op l + liftExprLen tbl opL qL_op f + 64
      | .foldrB _ l z f =>
          liftExprLen tbl opL qL_op l + liftExprLen tbl opL qL_op z + liftExprLen tbl opL qL_op f + 181
      | .tconst a => liftExprLen tbl opL qL_op a + 25
      | .tget m i => liftExprLen tbl opL qL_op m + liftExprLen tbl opL qL_op i + 50
      | .tset m i a =>
          liftExprLen tbl opL qL_op m + liftExprLen tbl opL qL_op i + liftExprLen tbl opL qL_op a + 88

/-- Every tabled entry in `tbl` has identity post-expression `tightExprLen opL io.post ≤ 6`
(holds by `rfl` for `fsTbl`, `fig8Tbl`, `sessTbl`, `sessTblL`, `sessTblC`). -/
@[expose] def TblPostLen6 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) : Prop :=
  ∀ o (h : (tbl o).isSome = true), tightExprLen opL ((tbl o).get h).post ≤ 6

/-- Every tabled entry in `tbl` has zero-op post-expression (`exprOpW opW io.post = 0`). -/
@[expose] def TblPostOpW0 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opW : O.Op → ℕ) : Prop :=
  ∀ o (h : (tbl o).isSome = true), exprOpW opW ((tbl o).get h).post = 0

/-- Every tabled entry in `tbl` has zero-literal post-expression (`exprLitW io.post = 0`). -/
@[expose] def TblPostLitW0 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') : Prop :=
  ∀ o (h : (tbl o).isSome = true), exprLitW ((tbl o).get h).post = 0

@[simp] theorem liftExprLen_of_qFree {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftExprLen tbl opL qL_op e = tightExprLen opL e := by
  unfold liftExprLen; simp [hq]

private theorem tightExprLen_postE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (opL : O.Op → ℕ) (io : OpQ O T' o) {Γ : List (Ty S)} :
    tightExprLen opL (io.postE Γ) = tightExprLen opL io.post :=
  tightExprLen_renameM opL _ io.post

private theorem exprOpW_postE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (opW : O.Op → ℕ) (io : OpQ O T' o) {Γ : List (Ty S)} :
    exprOpW opW (io.postE Γ) = exprOpW opW io.post :=
  exprOpW_renameM opW _ io.post

private theorem exprLitW_postE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ : List (Ty S)} :
    exprLitW (io.postE Γ) = exprLitW io.post :=
  exprLitW_renameM _ io.post

theorem tightCompLen_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (hPost : TblPostLen6 tbl opL) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      tightCompLen opL sL qL (liftE I E tbl stbl e) ≤
        liftExprLen tbl opL (fun g => qL (.inl g)) e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    by_cases his : (tbl o).isSome = true
    · have hp := hPost o his
      have hpe := tightExprLen_postE opL ((tbl o).get his) (Γ := Γ)
      have hqf : qFree tbl (.op o a) = false := by simp [qFree, his]
      dsimp only [liftE, liftExprLen]
      simp only [his, hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tightCompLen, tightExprLen]
      change tightCompLen opL sL qL (liftE I E tbl stbl a) +
          (6 + qL (.inl ⟨o, his⟩) + tightExprLen opL (((tbl o).get his).postE Γ) + 6) + 6 ≤
        liftExprLen tbl opL (fun g => qL (.inl g)) a + qL (.inl ⟨o, his⟩) + 24
      omega
    · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
      have hqf : qFree tbl (.op o a) = qFree tbl a := by dsimp only [qFree]; cases ho : tbl o <;> simp_all
      cases ha : qFree tbl a <;>
        (dsimp only [liftE, guardQ, liftExprLen]
         simp only [hnot, hqf, ha, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tightCompLen, tightExprLen] at *; omega)
  | _ =>
    dsimp only [liftE, guardQ, liftExprLen]
    (try split_ifs) <;>
      (try simp only [qFree, tightCompLen, tightExprLen, Comp.wk1, Comp.wk2, tightCompLen_renameM] at *) <;> omega

/-- Exact post-lift computation length upper bound computed directly on a pre-lift `Comp` (adds `0`
on every `qFree tbl` argument expression). -/
@[expose] def liftCompLen {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => liftExprLen tbl opL (fun g => qL (.inl g)) e
  | _, _, .bind c k =>
      liftCompLen I E tbl stbl opL sL qL c + liftCompLen I E tbl stbl opL sL qL k + 6
  | _, _, .ite b c d =>
      liftExprLen tbl opL (fun g => qL (.inl g)) b + liftCompLen I E tbl stbl opL sL qL c +
        liftCompLen I E tbl stbl opL sL qL d + (if qFree tbl b then 6 else 18)
  | _, _, .caseOpt e n s =>
      liftExprLen tbl opL (fun g => qL (.inl g)) e + liftCompLen I E tbl stbl opL sL qL n +
        liftCompLen I E tbl stbl opL sL qL s + (if qFree tbl e then 21 else 33)
  | _, _, .caseSum e l r =>
      liftExprLen tbl opL (fun g => qL (.inl g)) e + liftCompLen I E tbl stbl opL sL qL l +
        liftCompLen I E tbl stbl opL sL qL r + (if qFree tbl e then 39 else 51)
  | _, _, .sample s e =>
      let w := if h : (stbl s).isSome then qL (.inr (.inl ⟨s, h⟩)) else sL
      liftExprLen tbl opL (fun g => qL (.inl g)) e + w + (if qFree tbl e then 0 else 12)
  | _, _, .query g e =>
      liftExprLen tbl opL (fun g => qL (.inl g)) e + qL (.inr (.inr g)) +
        (if qFree tbl e then 0 else 12)
  | _, _, .iter _ e b =>
      liftExprLen tbl opL (fun g => qL (.inl g)) e + liftCompLen I E tbl stbl opL sL qL b +
        (if qFree tbl e then 28 else 40)
  | _, _, .findM _ l p =>
      liftExprLen tbl opL (fun g => qL (.inl g)) l + liftCompLen I E tbl stbl opL sL qL p +
        (if qFree tbl l then 47 else 59)
  | _, _, .anyM _ l p =>
      liftExprLen tbl opL (fun g => qL (.inl g)) l + liftCompLen I E tbl stbl opL sL qL p +
        (if qFree tbl l then 47 else 59)
  | _, _, .mapM _ l f =>
      liftExprLen tbl opL (fun g => qL (.inl g)) l + liftCompLen I E tbl stbl opL sL qL f +
        (if qFree tbl l then 52 else 64)
  | _, _, .consumeFirstM _ l p mk =>
      liftExprLen tbl opL (fun g => qL (.inl g)) l + liftCompLen I E tbl stbl opL sL qL p +
        liftExprLen tbl opL (fun g => qL (.inl g)) mk +
        (if qFree tbl l && qFree tbl mk then 104 else 406)
  | _, _, .foldM _ l z f =>
      liftExprLen tbl opL (fun g => qL (.inl g)) l + liftExprLen tbl opL (fun g => qL (.inl g)) z +
        liftCompLen I E tbl stbl opL sL qL f + (if qFree tbl l && qFree tbl z then 47 else 71)

theorem tightCompLen_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (hPost : TblPostLen6 tbl opL) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen opL sL qL (liftC I E tbl stbl c) ≤ liftCompLen I E tbl stbl opL sL qL c := by
  intro _ _ c
  induction c with
  | ret e => exact tightCompLen_liftE_le I E tbl stbl opL sL qL hPost e
  | bind => dsimp only [liftC, liftCompLen, tightCompLen]; omega
  | consumeFirstM _ l _ mk =>
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost l
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost mk
    dsimp only [liftC, liftCompLen]; split_ifs with hq
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hq
      rw [liftExprLen_of_qFree _ _ _ _ h1, liftExprLen_of_qFree _ _ _ _ h2]; dsimp only [tightCompLen]; omega
    · simp only [tightCompLen, tightExprLen, tightCompLen_renameM] at *; omega
  | foldM _ l z =>
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost l
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost z
    dsimp only [liftC, liftCompLen]; split_ifs with hq
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hq
      rw [liftExprLen_of_qFree _ _ _ _ h1, liftExprLen_of_qFree _ _ _ _ h2]; dsimp only [tightCompLen]; omega
    · simp only [tightCompLen, tightExprLen, Comp.wk1, tightCompLen_renameM] at *; omega
  | sample s e =>
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost e
    dsimp only [liftC, liftCompLen]
    by_cases hs : (stbl s).isSome = true <;> cases hq : qFree tbl e
    · simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tightCompLen, tightExprLen] at *; omega
    · rw [liftExprLen_of_qFree tbl opL (fun g => qL (.inl g)) e hq]
      simp only [hs, ↓reduceDIte, ↓reduceIte, tightCompLen]; exact le_rfl
    · simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tightCompLen, tightExprLen] at *; omega
    · rw [liftExprLen_of_qFree tbl opL (fun g => qL (.inl g)) e hq]
      simp only [hs, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tightCompLen]; exact le_rfl
  | query g e =>
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost e
    dsimp only [liftC, liftCompLen]
    cases hq : qFree tbl e
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, tightCompLen, tightExprLen] at *; omega
    · rw [liftExprLen_of_qFree tbl opL (fun g => qL (.inl g)) e hq]
      simp only [↓reduceIte, tightCompLen]; exact le_rfl
  | _ =>
    have := tightCompLen_liftE_le I E tbl stbl opL sL qL hPost ‹Expr _ _ _›
    dsimp only [liftC, liftCompLen]
    cases hq : qFree tbl ‹Expr _ _ _› with
    | true =>
      have := liftExprLen_of_qFree tbl opL (fun g => qL (.inl g)) ‹Expr _ _ _› hq
      simp only [hq, ↓reduceIte, tightCompLen] at *; omega
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, tightCompLen, tightExprLen, Comp.wk1, tightCompLen_renameM] at *; omega

theorem compOpW_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opW : O.Op → ℕ) (hPost : TblPostOpW0 tbl opW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compOpW opW (liftE I E tbl stbl e) ≤ exprOpW opW e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    by_cases his : (tbl o).isSome = true
    · have hp := hPost o his
      have hpe := exprOpW_postE opW ((tbl o).get his) (Γ := Γ)
      dsimp only [liftE]; simp only [his, ↓reduceDIte, compOpW, exprOpW]
      change compOpW opW (liftE I E tbl stbl a) + (0 + exprOpW opW (((tbl o).get his).postE Γ)) ≤ opW o + exprOpW opW a
      omega
    · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
      dsimp only [liftE]; simp only [hnot, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [compOpW, exprOpW] at * <;> omega
  | _ =>
    dsimp only [liftE, guardQ]
    (try split_ifs) <;> (try simp only [compOpW, exprOpW, Comp.wk1, Comp.wk2, compOpW_renameM] at *) <;> omega

theorem compOpW_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opW : O.Op → ℕ) (hPost : TblPostOpW0 tbl opW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (liftC I E tbl stbl c) ≤ compOpW opW c := by
  intro _ _ c
  induction c with
  | ret e => exact compOpW_liftE_le I E tbl stbl opW hPost e
  | bind => dsimp only [liftC, compOpW]; omega
  | consumeFirstM _ l _ mk =>
    have := compOpW_liftE_le I E tbl stbl opW hPost l
    have := compOpW_liftE_le I E tbl stbl opW hPost mk
    dsimp only [liftC]; split_ifs <;> simp only [compOpW, exprOpW, compOpW_renameM] at * <;> omega
  | foldM _ l z =>
    have := compOpW_liftE_le I E tbl stbl opW hPost l
    have := compOpW_liftE_le I E tbl stbl opW hPost z
    dsimp only [liftC]; split_ifs <;> simp only [compOpW, exprOpW, Comp.wk1, compOpW_renameM] at * <;> omega
  | sample s e =>
    have := compOpW_liftE_le I E tbl stbl opW hPost e
    dsimp only [liftC]
    by_cases hs : (stbl s).isSome = true <;> cases hq : qFree tbl e <;>
      (simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, compOpW] at *; first | exact le_rfl | (dsimp only [exprOpW]; omega))
  | query g e =>
    have := compOpW_liftE_le I E tbl stbl opW hPost e
    dsimp only [liftC]
    cases hq : qFree tbl e <;>
      (simp only [hq, Bool.false_eq_true, ↓reduceIte, compOpW] at *; first | exact le_rfl | (dsimp only [exprOpW]; omega))
  | _ =>
    have := compOpW_liftE_le I E tbl stbl opW hPost ‹Expr _ _ _›
    dsimp only [liftC]; split_ifs <;> simp only [compOpW, exprOpW, Comp.wk1, compOpW_renameM] at * <;> omega

theorem compLitW_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (hPost : TblPostLitW0 tbl) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compLitW (liftE I E tbl stbl e) ≤ 2 * exprLitW e := by
  intro _ _ e
  induction e with
  | @op Γ o a iha =>
    by_cases his : (tbl o).isSome = true
    · have hp := hPost o his
      have hpe := exprLitW_postE ((tbl o).get his) (Γ := Γ)
      dsimp only [liftE]; simp only [his, ↓reduceDIte, compLitW, exprLitW]
      change compLitW (liftE I E tbl stbl a) + (0 + exprLitW (((tbl o).get his).postE Γ)) ≤ 2 * exprLitW a
      omega
    · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
      dsimp only [liftE]; simp only [hnot, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [compLitW, exprLitW] at * <;> omega
  | _ =>
    dsimp only [liftE, guardQ]
    (try split_ifs) <;> (try simp only [compLitW, exprLitW, Comp.wk1, Comp.wk2, compLitW_renameM'] at *) <;> omega

theorem compLitW_liftC_le' {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (hPost : TblPostLitW0 tbl) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLitW (liftC I E tbl stbl c) ≤ 3 * compLitW c := by
  intro _ _ c
  induction c with
  | ret e => exact (compLitW_liftE_le I E tbl stbl hPost e).trans (by dsimp only [compLitW]; omega)
  | bind => dsimp only [liftC, compLitW]; omega
  | consumeFirstM _ l _ mk =>
    have := compLitW_liftE_le I E tbl stbl hPost l
    have := compLitW_liftE_le I E tbl stbl hPost mk
    dsimp only [liftC]; split_ifs <;> simp only [compLitW, exprLitW, compLitW_renameM'] at * <;> omega
  | foldM _ l z =>
    have := compLitW_liftE_le I E tbl stbl hPost l
    have := compLitW_liftE_le I E tbl stbl hPost z
    dsimp only [liftC]; split_ifs <;> simp only [compLitW, exprLitW, Comp.wk1, compLitW_renameM'] at * <;> omega
  | sample s e =>
    have := compLitW_liftE_le I E tbl stbl hPost e
    dsimp only [liftC]
    by_cases hs : (stbl s).isSome = true <;> cases hq : qFree tbl e <;>
      (simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, compLitW] at *; first | (change exprLitW e ≤ 3 * exprLitW e; omega) | (dsimp only [exprLitW]; omega))
  | query g e =>
    have := compLitW_liftE_le I E tbl stbl hPost e
    dsimp only [liftC]
    cases hq : qFree tbl e <;>
      (simp only [hq, Bool.false_eq_true, ↓reduceIte, compLitW] at *; first | (change exprLitW e ≤ 3 * exprLitW e; omega) | (dsimp only [exprLitW]; omega))
  | _ =>
    have := compLitW_liftE_le I E tbl stbl hPost ‹Expr _ _ _›
    dsimp only [liftC]; split_ifs <;> simp only [compLitW, exprLitW, Comp.wk1, compLitW_renameM'] at * <;> omega

end Transfers

end Computational.Proofs.WordRAM.Session.TightAdviceCore
