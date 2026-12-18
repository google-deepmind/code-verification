/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBvXor
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Special-Instruction Count Bounds for Compiled Composition Phases (`CompPlainProg`)

Untrusted, proofs only. Proves syntactic upper bounds on `progQueryCount`, `progHaltCount`, and
`progMacroCount` for `compilePhase` across `compFullEMFInst`, `concreteExtCodeC`, `atomicSampCodeR`,
phase codec wrappers (`compNatRC`, `compNatRC2SaveQ`), and native query codecs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg

open OracleSpec
open _root_.MainSecurity (BitCodec RAMInstr RAMProgram RAMWordWindow)
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty atomicSig)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen codeBin codeCaseOpt codeCaseSum
  codeIte codeLet codeTern codeUn compileExpr)
open Computational.Proofs.WordRAM.Compile.CompCompile (compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (orElse_some)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl0 compPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  progHaltCount progHaltCount_append progHaltCount_le_length progMacroCount progMacroCount_append
  progMacroCount_le_length progQueryCount progQueryCount_append progQueryCount_le_length
  plainProg_append plainProg_cons plainProg_counts_zero plainProg_nil)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesCode bhRespPairSer
  compCdPC compFin2PC compFinishPC compHandlePC compInitPC compPreSaveQPC compPreSumSer
  compResPairPC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS codeQueryNS e2eOpSer
  keyIndChalSer nwSerCodeS optBaseTailDesCode prefixLiftQueryCode qSeg1S rrGuardBlk
  wordBaseDesCode zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullTbl)

/-! ## §0. `PlainProg` Combinators -/

@[expose] def PlainGen (g : Gen) : Prop := ∀ offs dst o, PlainProg (g offs dst o)

structure PlainExt {S : Sig} {O : Ops S} (E : ExtCode O) : Prop where
  findB : ∀ K ga la gb lb, PlainGen ga → PlainGen gb → PlainGen (E.findB K ga la gb lb)
  anyB : ∀ K ga la gb lb, PlainGen ga → PlainGen gb → PlainGen (E.anyB K ga la gb lb)
  mapB : ∀ K ga la gb lb, PlainGen ga → PlainGen gb → PlainGen (E.mapB K ga la gb lb)
  foldrB : ∀ K ga la gb lb gc lc, PlainGen ga → PlainGen gb → PlainGen gc → PlainGen (E.foldrB K ga la gb lb gc lc)
  op : ∀ o ga la, PlainGen ga → PlainGen (E.op o ga la)

@[expose] def PlainTbl {S : Sig} {O : Ops S} (t : InlineTbl O) : Prop :=
  ∀ o io, t o = some io → ∀ ga la, PlainGen ga → PlainGen (io.code ga la)

theorem PlainTbl.orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O}
    (h₁ : PlainTbl t₁) (h₂ : PlainTbl t₂) : PlainTbl (t₁.orElse t₂) := fun o io h ga la hga =>
  (orElse_some h).elim (fun h' => h₁ o io h' ga la hga) (fun h' => h₂ o io h' ga la hga)

theorem plainExt_withInlineE {S : Sig} {O : Ops S} {E : ExtCode O} {t : InlineTbl O}
    (hE : PlainExt E) (ht : PlainTbl t) : PlainExt (withInlineE E t) where
  findB := hE.findB; anyB := hE.anyB; mapB := hE.mapB; foldrB := hE.foldrB
  op o ga la hga := by
    dsimp only [withInlineE]
    cases h : t o with | none => exact hE.op o ga la hga | some io => exact ht o io h ga la hga

private theorem plainProg_ite {r : ℕ} {c : Prop} [Decidable c] {p q : RAMProgram r}
    (hp : PlainProg p) (hq : PlainProg q) : PlainProg (if c then p else q) := by split_ifs <;> assumption

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons' {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) := plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_iteC {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)} (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (Compile.MacroWord.Ser.iteC cnd o el th) :=
  plainProg_cons' rfl (plainProg_app (hel _) (plainProg_cons' rfl (hth _)))

private theorem plainProg_loopC {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {body : ℕ → List (RAMInstr numRegs)} (hb : ∀ o', PlainProg (body o')) :
    PlainProg (Native.Code.loopC cnd o body) :=
  plainProg_cons' rfl (plainProg_app (hb _) rfl)

private theorem plainProg_cpFrame (fr : Native.Layout.Frame) (o : ℕ) :
    PlainProg (Native.Code.cpFrame fr o) := by
  induction fr generalizing o with
  | fixed _ | listFixed _ => rfl
  | seq _ _ ihf ihg => exact plainProg_app (ihf o) (ihg _)

private theorem plainProg_navCode (π : List Bool) : PlainProg (Compile.MacroWord.Nav.navCode π) := by
  unfold Compile.MacroWord.Nav.navCode Compile.MacroWord.Nav.navSteps
  refine plainProg_cons' rfl ?_
  simp only [PlainProg, List.all_flatMap, List.all_eq_true]; intro b _; cases b <;> decide

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (Native.SerI.wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b _ ih => exact plainProg_app (by cases b <;> rfl) (ih _)

private theorem plainProg_storeWords (ws : List ℕ) (i : ℕ) :
    PlainProg (Compile.InlineLitOps.storeWords ws i) := by
  induction ws generalizing i with
  | nil => rfl
  | cons _ _ ih => exact plainProg_app (plainProg_app rfl rfl) (ih _)

private theorem plainProg_wordsBlk (caps : List ℕ) :
    PlainProg (Compile.UnifSampRand.wordsBlk caps) := by
  induction caps with | nil => rfl | cons _ _ ih => exact plainProg_app rfl ih

private theorem plainProg_of_krfl {r : ℕ} {p : RAMProgram r} (h : p.all isPlainInstr = true) :
    PlainProg p := h

local macro "plain_krfl" : tactic => `(tactic| (exact plainProg_of_krfl (by kernel_rfl)))

private theorem plainProg_iteCode {cnd : _root_.MainSecurity.RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o : ℕ} (he : PlainProg e) (ht : PlainProg t) :
    PlainProg (Compile.AutoCodec.Micro.iteCode cnd e t o) :=
  plainProg_cons' rfl (plainProg_app he (plainProg_cons' rfl ht))

private theorem plainProg_loopCode {cnd : _root_.MainSecurity.RAMCond numRegs}
    {body : List (RAMInstr numRegs)} {o : ℕ} (hb : PlainProg body) :
    PlainProg (Compile.Templates.SpqrStateParse.loopCode cnd body o) :=
  plainProg_cons' rfl (plainProg_app hb rfl)

private theorem plainProg_whenNeZero {r z : Fin numRegs}
    {body : List (RAMInstr numRegs)} {o : ℕ} (hb : PlainProg body) :
    PlainProg (Compile.Templates.SpqrStateJoin.whenNeZero r z body o) :=
  plainProg_iteCode hb rfl

local macro "plain_split" : tactic =>
  `(tactic| (
    repeat' with_reducible
      (first
        | apply plainProg_app
        | apply plainProg_cons' rfl
        | apply plainProg_iteCode
        | apply plainProg_loopCode
        | apply plainProg_whenNeZero)
    all_goals plain_krfl))

private theorem plainProg_pkParse (w o : ℕ) : PlainProg (Compile.Templates.PreKeyParse.pkParse w o) := by
  plain_krfl

private theorem plainProg_smParseBlock (w dst o : ℕ) :
    PlainProg (Compile.Templates.SignalMsgParse.smParseBlock w dst o) := by
  unfold Compile.Templates.SignalMsgParse.smParseBlock
  plain_split

private theorem plainProg_spqrJoinFin (w dst o : ℕ) :
    PlainProg (Compile.Templates.SpqrStateJoin.spqrJoinFin w dst o) := by
  have hDir : ∀ tag o', PlainProg (Compile.Templates.SpqrStateJoin.emitOptDir tag o') := fun _ _ => by
    unfold Compile.Templates.SpqrStateJoin.emitOptDir
    plain_split
  unfold Compile.Templates.SpqrStateJoin.spqrJoinFin Compile.Templates.SpqrStateJoin.segVn
    Compile.Templates.SpqrStateJoin.segCh Compile.Templates.SpqrStateJoin.segV1
    Compile.Templates.SpqrStateJoin.chRawLen Compile.Templates.SpqrStateJoin.vnRawLen
    Compile.Templates.SpqrStateJoin.emitLinksLoop Compile.Templates.SpqrStateJoin.emitLinksWhile
    Compile.Templates.SpqrStateJoin.emitLinksBody Compile.Templates.SpqrStateJoin.linkRawLen
  repeat' with_reducible
    (first
      | apply plainProg_app
      | apply plainProg_cons' rfl
      | apply plainProg_whenNeZero
      | exact hDir _ _)
  all_goals plain_krfl

private theorem plainProg_ghostStateJoinFin (w dst o : ℕ) :
    PlainProg (Compile.InlineGhostState.ghostStateJoinFin w dst o) := by
  unfold Compile.InlineGhostState.ghostStateJoinFin Compile.InlineGhostState.emitRecvChainsCode
  plain_split

private theorem plainProg_ghostStateSplitFin (w dst o : ℕ) :
    PlainProg (Compile.InlineGhostStateSplit.ghostStateSplitFin w dst o) := by
  have hLink : PlainProg Compile.InlineGhostStateSplit.wireLinkStepCode := by plain_krfl
  unfold Compile.InlineGhostStateSplit.ghostStateSplitFin Compile.InlineGhostStateSplit.readRcsStageCode
    Compile.InlineGhostStateSplit.splitFinCode
  repeat' with_reducible
    (first
      | apply plainProg_app
      | apply plainProg_cons' rfl
      | exact hLink)
  all_goals plain_krfl

private theorem plainProg_spqrStateSplitFin (w dst o : ℕ) :
    PlainProg (Compile.InlineSpqrStateSplit.spqrStateSplitFin w dst o) := by
  unfold Compile.InlineSpqrStateSplit.spqrStateSplitFin
    Compile.Templates.SpqrStateParse.spqrParseBlock Compile.Templates.SpqrStateParse.spqrPrologue
    Compile.Templates.SpqrStateParse.proSetup
    Compile.Templates.SpqrStateParse.spqrLoop Compile.Templates.SpqrStateParse.spqrBody
    Compile.Templates.SpqrStateParse.spqrByteIte Compile.Templates.SpqrStateParse.spqrTermArm
    Compile.Templates.SpqrStateParse.termValIte
    Compile.Templates.SpqrStateParse.spqrPostCheck
    Compile.Templates.SpqrStateSplitOut.spqrSplitOut Compile.Templates.SpqrStateSplitOut.spqrOutSome
    Compile.Templates.AutoTemplatesSpqrOutV1.buildOptV1Code
    Compile.Templates.AutoTemplatesSpqrOutV1.v1NonZeroArm
    Compile.Templates.AutoTemplatesSpqrOutV1.emitV1UcCode
    Compile.Templates.AutoTemplatesSpqrOutV1.emitV1EncDecCode
    Compile.Templates.AutoTemplatesSpqrOutV1.emitEncDecPhaseLoop
    Compile.Templates.SpqrStateSplitOut.buildOptVnCode
    Compile.Templates.SpqrStateSplitOut.buildOptChCode
  plain_split

private theorem plainProg_encodeSessionRecordFin (w dst o : ℕ) :
    PlainProg (Compile.InlineEncodeSessionRecord.encodeSessionRecordFin w dst o) := by
  unfold Compile.InlineEncodeSessionRecord.encodeSessionRecordFin
    Compile.Templates.EncodeSessionRecordStageA.stage0ACode
    Compile.Templates.EncodeSessionRecordStageA.stageACode
    Compile.Templates.EncodeSessionRecordStageBC.stageBCCode
    Compile.Templates.EncodeSessionRecordStageBC.stageBCode
    Compile.Templates.EncodeSessionRecordStageBC.segB1Code
    Compile.Templates.EncodeSessionRecordStageBC.b1KeyStepLoop
    Compile.Templates.EncodeSessionRecordStageBC.b1KeyStepBody
    Compile.Templates.EncodeSessionRecordStageBC.segB23Code
    Compile.Templates.EncodeSessionRecordStageBC.chainLoop
    Compile.Templates.EncodeSessionRecordStageBC.chainLoopBody
    Compile.Templates.EncodeSessionRecordStageBC.skCkLoop
    Compile.Templates.EncodeSessionRecordStageBC.mkEmitLoop
    Compile.Templates.EncodeSessionRecordStageBC.segB4Code
    Compile.Templates.EncodeSessionRecordStageBC.b4EkLoop
    Compile.Templates.EncodeSessionRecordStageBC.b4EkLoopBody
    Compile.Templates.EncodeSessionRecordStageBC.stageCCode
    Compile.Templates.EncodeSessionRecordStageBC.stageCLoop
  plain_split

/-! ## §1. `compileExpr`, `loopBase`, & All 34 Inline Tables of `compFullEMFInst` -/

private theorem plainGen_codeUn {ga fin : Gen} {la : ℕ} (ha : PlainGen ga) (hf : PlainGen fin) :
    PlainGen (codeUn ga la fin) := fun offs dst o => plainProg_app (ha offs (dst + 1) o) (hf offs dst (o + la))

private theorem plainGen_codeBin {ga gb fin : Gen} {la lb : ℕ} (ha : PlainGen ga) (hb : PlainGen gb) (hf : PlainGen fin) :
    PlainGen (codeBin ga gb la lb fin) := fun offs dst o =>
  plainProg_app (plainProg_app (ha offs (dst + 1) o) (hb offs (dst + 2) (o + la))) (hf offs dst (o + la + lb))

private theorem plainGen_codeTern {ga gb gc fin : Gen} {la lb lc : ℕ}
    (ha : PlainGen ga) (hb : PlainGen gb) (hc : PlainGen gc) (hf : PlainGen fin) :
    PlainGen (codeTern ga gb gc la lb lc fin) := fun offs dst o =>
  plainProg_app (plainProg_app (plainProg_app (ha offs (dst + 1) o) (hb offs (dst + 2) (o + la)))
    (hc offs (dst + 3) (o + la + lb))) (hf offs dst (o + la + lb + lc))

private theorem plainGen_codeBranch {g₁ g₂ g₃ : Gen} (h₁ : PlainGen g₁) (h₂ : PlainGen g₂) (h₃ : PlainGen g₃) :
    ∀ {l₁ l₂ l₃}, PlainGen (codeIte g₁ g₂ g₃ l₁ l₂ l₃) ∧ PlainGen (codeCaseOpt g₁ g₂ g₃ l₁ l₂ l₃) ∧ PlainGen (codeCaseSum g₁ g₂ g₃ l₁ l₂ l₃) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  all_goals simp only [codeIte, codeCaseOpt, codeCaseSum, plainProg_append, plainProg_cons, plainProg_nil, isPlainInstr, and_true]
  all_goals (repeat' apply And.intro); all_goals first | exact h₁ _ _ _ | exact h₂ _ _ _ | exact h₃ _ _ _ | rfl

theorem plainExt_loopBase {S : Sig} (O : Ops S) : PlainExt (loopBase O) where
  findB K ga la gb lb ha hb := fun _ _ _ => by
    simp only [loopBase, Compile.Templates.ListSearch.codeFindB, plainProg_append, plainProg_cons, plainProg_nil, isPlainInstr, and_true]
    (repeat' apply And.intro); all_goals first | exact ha _ _ _ | exact hb _ _ _ | rfl
  anyB K ga la gb lb ha hb := fun _ _ _ => by
    simp only [loopBase, Compile.Templates.ListSearch.codeAnyB, Compile.Templates.ListSearch.codeFindB, plainProg_append, plainProg_cons, plainProg_nil, isPlainInstr, and_true]
    (repeat' apply And.intro); all_goals first | exact ha _ _ _ | exact hb _ _ _ | rfl
  mapB K ga la gb lb ha hb := fun _ _ _ => by
    simp only [loopBase, Compile.Templates.ListMap.codeMapB, plainProg_append, plainProg_cons, plainProg_nil, isPlainInstr, and_true]
    (repeat' apply And.intro); all_goals first | exact ha _ _ _ | exact hb _ _ _ | rfl
  foldrB K ga la gb lb gc lc ha hb hc := fun _ _ _ => by
    simp only [loopBase, Compile.Templates.ListMap.codeFoldrB, plainProg_append, plainProg_cons, plainProg_nil, isPlainInstr, and_true]
    (repeat' apply And.intro); all_goals first | exact ha _ _ _ | exact hb _ _ _ | exact hc _ _ _ | rfl
  op _ _ _ ha := ha

theorem plainGen_compileExpr {S : Sig} {O : Ops S} (w : ℕ) (E : ExtCode O) (hE : PlainExt E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), PlainGen (compileExpr w E e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => fun _ _ _ => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .tconst a =>
      plainGen_codeUn (plainGen_compileExpr w E hE a) (fun _ _ _ => rfl)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .appendL _ a b | _, _, .tget a b =>
      plainGen_codeBin (plainGen_compileExpr w E hE a) (plainGen_compileExpr w E hE b) (fun _ _ _ => rfl)
  | _, _, .ite c a b => (plainGen_codeBranch (plainGen_compileExpr w E hE c) (plainGen_compileExpr w E hE a) (plainGen_compileExpr w E hE b)).1
  | _, _, .caseOpt e n s => (plainGen_codeBranch (plainGen_compileExpr w E hE e) (plainGen_compileExpr w E hE n) (plainGen_compileExpr w E hE s)).2.1
  | _, _, .caseSum e l r => (plainGen_codeBranch (plainGen_compileExpr w E hE e) (plainGen_compileExpr w E hE l) (plainGen_compileExpr w E hE r)).2.2
  | _, _, .letE e b => fun offs dst o => plainProg_app (plainProg_app (plainGen_compileExpr w E hE e offs (dst + 1) o) (plainGen_compileExpr w E hE b ((dst + 1) :: offs) (dst + 2) _)) rfl
  | _, _, .op o a => hE.op o _ _ (plainGen_compileExpr w E hE a)
  | _, _, .len l => fun offs dst o => plainProg_app (plainGen_compileExpr w E hE l offs dst o) rfl
  | _, _, .take n l => fun offs dst o => plainProg_app (plainProg_app (plainGen_compileExpr w E hE n offs dst o) (plainGen_compileExpr w E hE l offs (dst + 1) _)) rfl
  | _, _, .findB K l p => hE.findB K _ _ _ _ (plainGen_compileExpr w E hE l) (plainGen_compileExpr w E hE p)
  | _, _, .anyB K l p => hE.anyB K _ _ _ _ (plainGen_compileExpr w E hE l) (plainGen_compileExpr w E hE p)
  | _, _, .mapB K l f => hE.mapB K _ _ _ _ (plainGen_compileExpr w E hE l) (plainGen_compileExpr w E hE f)
  | _, _, .foldrB K l z f => hE.foldrB K _ _ _ _ _ _ (plainGen_compileExpr w E hE l) (plainGen_compileExpr w E hE z) (plainGen_compileExpr w E hE f)
  | _, _, .tset t i v => plainGen_codeTern (plainGen_compileExpr w E hE t) (plainGen_compileExpr w E hE i) (plainGen_compileExpr w E hE v) (fun _ _ _ => rfl)

/-! ### `PlainTbl` for All 34 Inline Tables of `compFullEMFInst` -/

section InlinePlain

private theorem plainGen_litCode (ws : List ℕ) (ga : Gen) (la : ℕ) (hga : PlainGen ga) :
    PlainGen (Compile.InlineLitOps.litCode ws ga la) :=
  plainGen_codeUn hga fun _ _ _ => plainProg_app (plainProg_app rfl (plainProg_storeWords ws 0)) rfl

local macro "plain_tbl_rfl " t:ident : tactic =>
  `(tactic| (intro o io h ga la hga; unfold $t at h; split at h <;> cases h <;> (intro offs dst o'; exact plainProg_app (hga _ _ _) (by plain_krfl))))

local macro "plain_tbl_lit " t:ident : tactic =>
  `(tactic| (intro o io h ga la hga; unfold $t at h; split at h; all_goals first | (cases h; done) | (split_ifs at h; cases h; exact plainGen_litCode _ ga la hga)))

private theorem plainTbl_blobEqTbl {S : Sig} {O : Ops S} (w : ℕ)
    {enc : (b : S.Base) → S.den b → List Bool} (spec? : (o : O.Op) → Option (Compile.Templates.BlobEqW.BlobEqSpec enc o)) :
    PlainTbl (Compile.InlineBlobEq.blobEqTbl w spec?) := fun o io h ga la hga => by
  unfold Compile.InlineBlobEq.blobEqTbl at h; cases hs : spec? o <;> rw [hs] at h
  · cases h
  · cases h; exact plainGen_codeUn hga fun _ _ _ => rfl

private theorem plainTbl_compMFTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) : PlainTbl (compMFTbl ℓ Pt w) := by
  unfold compMFTbl Compile.CompMFTable.compLitAllTbl compMFTbl0 Compile.InlineWordOps2.atomicL1bTbl Compile.CompMFTable.compMFTblX compPreKeyTbl
  repeat' apply PlainTbl.orElse
  · exact plainTbl_blobEqTbl w _
  · plain_tbl_rfl Compile.InlineWordOps.atomicWordTbl
  · plain_tbl_rfl Compile.InlineWordOps2.atomicScalarTbl
  · exact plainTbl_blobEqTbl w _
  · plain_tbl_rfl Compile.InlineScalarOps.atomicScalarWordTbl
  · plain_tbl_rfl Compile.InlineCheckShortCt.atomicCheckShortCtTbl
  · intro o io h ga la hga
    unfold Compile.InlineBvXor.atomicBvXorTbl at h; split at h <;> cases h
    intro offs dst o'; exact plainProg_app (hga _ _ _) (by unfold Compile.InlineBvXor.bvXorFin; exact plainProg_ite rfl rfl)
  · plain_tbl_lit Compile.InlineLitOps.atomicLitTbl
  · plain_tbl_lit Compile.InlineFixedLitOps.atomicFixedLitTbl
  · plain_tbl_lit Compile.InlineBv512Lit.atomicBv512LitTbl
  · plain_tbl_rfl Compile.InlineFinVal.atomicFinValTbl
  · plain_tbl_rfl Compile.InlineConvOps.atomicConvTbl
  · plain_tbl_rfl Compile.InlineBeConvOps.atomicBeConvTbl
  · plain_tbl_rfl Compile.InlineKeySerOps.atomicKeySerTbl
  · plain_tbl_rfl Compile.InlineKeyDeserOps.atomicKeyDeserTbl
  · plain_tbl_rfl Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl
  · intro o io h ga la hga
    unfold Compile.InlinePlainOps.atomicPlainTbl at h; split at h <;> cases h <;>
      (intro offs dst o'; refine plainProg_app (hga _ _ _) ?_; first | rfl | exact plainProg_ite rfl rfl)
  · plain_tbl_rfl Compile.InlineWrapWhisper.atomicWrapWhisperTbl
  · plain_tbl_rfl Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl
  · intro o io h ga la hga
    unfold Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl at h; split at h <;> cases h
    intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
    unfold Compile.InlineSpqrPreamble.spqrPreambleFin; plain_split
  · plain_tbl_rfl Compile.InlineWrapPreKey.atomicWrapPreKeyTbl
  · intro o io h ga la hga
    unfold Compile.InlineGhostStateSplit.atomicGhostStateFullTbl at h; split at h <;> cases h
    · intro offs dst o'; exact plainProg_app (hga _ _ _) (plainProg_ghostStateJoinFin w dst (o' + la))
    · intro offs dst o'; exact plainProg_app (hga _ _ _) (plainProg_ghostStateSplitFin w dst (o' + la))
  · intro o io h ga la hga
    unfold Compile.InlineWireInner.atomicWireInnerTbl at h; split at h <;> cases h
    intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
    unfold Compile.InlineWireInner.wireInnerFin
    exact plainProg_app (plainProg_app (plainProg_app (by plain_krfl) (plainProg_pkParse w _)) (by plain_krfl)) (by plain_krfl)
  · intro o io h ga la hga
    unfold Compile.InlineParsePreKey.atomicParsePreKeyTbl at h; split at h <;> cases h
    intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
    unfold Compile.InlineParsePreKey.parsePreKeyFin
    exact plainProg_app (plainProg_app (by plain_krfl) (plainProg_pkParse w _)) (by plain_krfl)
  · intro o io h ga la hga
    unfold Compile.InlinePartneredInner.atomicPartneredInnerTbl at h; split at h <;> cases h
    intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
    unfold Compile.InlinePartneredInner.partneredInnerFin
    exact plainProg_app (plainProg_app (plainProg_app (by plain_krfl) (plainProg_pkParse w _)) (by plain_krfl)) (by plain_krfl)
  · intro o io h ga la hga
    unfold Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl at h; split at h <;> cases h
    intro offs dst o'; exact plainProg_app (hga _ _ _) (plainProg_spqrJoinFin w dst (o' + la))
  · intro o io h ga la hga
    unfold Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl at h; split at h <;> cases h
    · intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
      unfold Compile.InlineSignalMsgParse.signalMsgParseFin Compile.Templates.SignalMsgOut.smOut
        Compile.Templates.SignalMsgOut.smOutSome
      refine plainProg_app (plainProg_smParseBlock w dst _) ?_; plain_split
    · intro offs dst o'; refine plainProg_app (hga _ _ _) ?_
      unfold Compile.InlineSignalMsgParse.isValidSignalWireFin
      exact plainProg_app (plainProg_smParseBlock w dst _) (by plain_krfl)
  · plain_tbl_rfl Compile.InlineBytesOps.atomicBytesTbl
  · plain_tbl_rfl Compile.InlineBytesLt.atomicBytesLtTbl
  · plain_tbl_rfl Compile.InlineDeconvOps.atomicDeconvTbl
  · plain_tbl_rfl Compile.InlineVarintOps.atomicVarintTbl
  · intro o io h ga la hga
    unfold Compile.InlineWordConvExtra.atomicWordConvExtraTbl at h; split at h
    · cases h; intro offs dst o'; exact plainProg_app (hga _ _ _) rfl
    · cases h; intro offs dst o'; exact plainProg_app (hga _ _ _) rfl
    · split_ifs at h; cases h; exact plainGen_litCode _ ga la hga
    · cases h
  · plain_tbl_rfl Compile.InlineBytesAppend.atomicBytesAppendTbl

theorem plainExt_compFullEMFInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (compFullEMFInst ℓ Pt w hWin) := by
  unfold compFullEMFInst compFullEMF inlineE compFullTbl PureifyOps.compBaseMFTbl
  rw [HaltedCompPureKit.compExtraTblInst_eq_orElse]
  refine plainExt_withInlineE (plainExt_loopBase _) (PlainTbl.orElse (PlainTbl.orElse (plainTbl_compMFTbl ℓ Pt w) ?_) (PlainTbl.orElse ?_ ?_))
  · plain_tbl_lit Compile.InlineLitOps.atomicLitTbl
  · intro o io h ga la hga
    unfold Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl at h; split at h <;> cases h
    intro offs dst o'; exact plainProg_app (hga _ _ _) (plainProg_spqrStateSplitFin w dst (o' + la))
  · intro o io h ga la hga
    unfold Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl at h; split at h <;> cases h
    intro offs dst o'; exact plainProg_app (hga _ _ _) (plainProg_encodeSessionRecordFin w dst (o' + la))

end InlinePlain

/-! ## §2. `concreteExtCodeC`, `atomicSampCodeR`, & `compileComp` Count Bounds -/

structure QueryCountsOK {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qc : QueryCode I) (qQ qH qM : I.Tag → ℕ) : Prop where
  q_le : ∀ g offs dst o, progQueryCount (qc.gQ g offs dst o) ≤ qQ g
  h_le : ∀ g offs dst o, progHaltCount (qc.gQ g offs dst o) ≤ qH g
  m_le : ∀ g offs dst o, progMacroCount (qc.gQ g offs dst o) ≤ qM g

theorem plainGen_atomicSampCodeR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (hw : 0 < w)
    (hI : I.smp = Compile.UnifSampRand.unifSamplersR
      _root_.ReductionDsl.AtomicBaseUnif.cost
      (Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw))
    (s : I.smp.Samp) : PlainGen ((atomicSampCodeR (ℓ := ℓ) (Pt := Pt) (I := I) w hw hI).gS s) := by
  cases I with
  | mk _ _ _ _ smp _ _ _ =>
    dsimp only at hI; subst hI; intro offs dst o
    cases s with
    | bool => rfl
    | index k => cases k <;> rfl
    | base _ => exact plainProg_app (plainProg_app rfl (plainProg_wordsBlk _)) rfl

private abbrev CountsLe {r : ℕ} (p : RAMProgram r) (q h m : ℕ) : Prop :=
  progQueryCount p ≤ q ∧ progHaltCount p ≤ h ∧ progMacroCount p ≤ m

private theorem counts_branch (c : _root_.MainSecurity.RAMCond numRegs) (t : ℕ) :
    progQueryCount [RAMInstr.branch c t] = 0 ∧ progHaltCount [RAMInstr.branch c t] = 0 ∧ progMacroCount [RAMInstr.branch c t] = 0 := ⟨rfl, rfl, rfl⟩

private theorem counts_jump (t : ℕ) :
    progQueryCount [RAMInstr.jump (r := numRegs) t] = 0 ∧ progHaltCount [RAMInstr.jump (r := numRegs) t] = 0 ∧ progMacroCount [RAMInstr.jump (r := numRegs) t] = 0 := ⟨rfl, rfl, rfl⟩

private theorem counts_query (a b c d : Fin numRegs) :
    progQueryCount [RAMInstr.query a b c d] = 1 ∧ progHaltCount [RAMInstr.query a b c d] = 0 ∧ progMacroCount [RAMInstr.query a b c d] = 0 := ⟨rfl, rfl, rfl⟩

theorem compileComp_concreteExtCodeC_counts {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (hE : PlainExt E)
    (sc : SampCode I) (hS : ∀ s, PlainGen (sc.gS s))
    (qc : QueryCode I) (qQ qH qM : I.Tag → ℕ) (hQ : QueryCountsOK qc qQ qH qM) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (offs : Slots) (dst o : ℕ),
      progQueryCount (compileComp w E (concreteExtCodeC sc qc) cm offs dst o) ≤ compQW qQ cm ∧
      progHaltCount (compileComp w E (concreteExtCodeC sc qc) cm offs dst o) ≤ compQW qH cm ∧
      progMacroCount (compileComp w E (concreteExtCodeC sc qc) cm offs dst o) ≤ compQW qM cm := by
  have hP0 := fun {p : RAMProgram numRegs} (hp : PlainProg p) => plainProg_counts_zero hp
  have hApp : ∀ {p q : RAMProgram numRegs} {q1 h1 m1 q2 h2 m2},
      CountsLe p q1 h1 m1 → CountsLe q q2 h2 m2 → CountsLe (p ++ q) (q1 + q2) (h1 + h2) (m1 + m2) :=
    fun h1 h2 => by simp only [CountsLe, progQueryCount_append, progHaltCount_append, progMacroCount_append]; omega
  have hZero : ∀ {p : RAMProgram numRegs}, PlainProg p → CountsLe p 0 0 0 :=
    fun hp => by have := hP0 hp; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
  intro Γ t cm; induction cm with
  | ret e => intro offs dst o; exact hZero (plainGen_compileExpr w E hE e offs dst o)
  | bind c k ihc ihk =>
      intro offs dst o
      have h1 := hApp (hApp (ihc offs (dst + 1) o)
        (ihk ((dst + 1) :: offs) (dst + 2) (o + compileComp.compLen E (concreteExtCodeC sc qc) c)))
        (hZero (p := Compile.Templates.Scalar.copyFin (dst + 2) dst) rfl)
      simpa only [compileComp, codeLet, compQW, Nat.add_zero] using h1
  | ite b c d ihc ihd =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE b offs (dst + 1) o)
      have h1 := hP0 (p := Compile.Templates.Branch.iteHead dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, codeIte, compQW, progQueryCount_append,
        progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, Nat.zero_add, Nat.add_zero]
      exact ⟨(Nat.add_le_add (ihd _ _ _).1 (ihc _ _ _).1).trans_eq (Nat.add_comm _ _),
        (Nat.add_le_add (ihd _ _ _).2.1 (ihc _ _ _).2.1).trans_eq (Nat.add_comm _ _),
        (Nat.add_le_add (ihd _ _ _).2.2 (ihc _ _ _).2.2).trans_eq (Nat.add_comm _ _)⟩
  | caseOpt e n s ihn ihs =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE e offs (dst + 1) o)
      have h1 := hP0 (p := Compile.Templates.Branch.iteHead dst) rfl
      have h2 := hP0 (p := Compile.Templates.Branch.payloadCopy dst 0 2) rfl
      have h3 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 3) dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, codeCaseOpt, compQW, progQueryCount_append,
        progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, Nat.zero_add, Nat.add_zero]
      exact ⟨Nat.add_le_add (ihn _ _ _).1 (ihs _ _ _).1, Nat.add_le_add (ihn _ _ _).2.1 (ihs _ _ _).2.1, Nat.add_le_add (ihn _ _ _).2.2 (ihs _ _ _).2.2⟩
  | caseSum e l r ihl ihr =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE e offs (dst + 1) o)
      have h1 := hP0 (p := Compile.Templates.Branch.sumHead dst) rfl
      have h2 := hP0 (p := Compile.Templates.Branch.payloadCopy dst 1 2) rfl
      have h3 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 3) dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, codeCaseSum, compQW, progQueryCount_append,
        progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, Nat.zero_add, Nat.add_zero]
      exact ⟨Nat.add_le_add (ihl _ _ _).1 (ihr _ _ _).1, Nat.add_le_add (ihl _ _ _).2.1 (ihr _ _ _).2.1, Nat.add_le_add (ihl _ _ _).2.2 (ihr _ _ _).2.2⟩
  | sample s e =>
      intro offs dst o
      exact hZero (plainProg_app (plainProg_app (plainGen_compileExpr w E hE e offs (dst + 1) o) (hS s _ _ _)) rfl)
  | query g e =>
      intro offs dst o
      have h1 := hApp (hApp (hZero (plainGen_compileExpr w E hE e offs (dst + 1) o))
        ⟨hQ.q_le g ((dst + 1) :: offs) (dst + 2) (o + Compile.ExprCompile.exprLen E e),
         hQ.h_le g ((dst + 1) :: offs) (dst + 2) (o + Compile.ExprCompile.exprLen E e),
         hQ.m_le g ((dst + 1) :: offs) (dst + 2) (o + Compile.ExprCompile.exprLen E e)⟩)
        (hZero (p := Compile.Templates.Scalar.copyFin (dst + 2) dst) rfl)
      simpa only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.CompGen.codePrim, compQW, Nat.zero_add, Nat.add_zero] using h1
  | iter n e b ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE e offs (dst + 1) o)
      have h1 := hP0 (p := Compile.CompIter.iterInit n dst) rfl
      have h2 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 3) (dst + 1)) rfl
      have h3 := hP0 (p := Compile.CompIter.iterDec dst) rfl
      have h4 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 1) dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.CompIter.codeIter, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _
  | findM K l p ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE l offs (dst + 1) o)
      have h1 := hP0 (p := Compile.CompLoops.loopPre K dst) rfl
      have h2 := hP0 (p := Compile.CompLoops.loopPost true dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.ExtAssembleC.mkCompListHoles,
        Compile.CompLoops.codeFindM, Compile.CompLoops.codeLoopM, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _
  | anyM K l p ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE l offs (dst + 1) o)
      have h1 := hP0 (p := Compile.CompLoops.loopPre K dst) rfl
      have h2 := hP0 (p := Compile.CompLoops.loopPost false dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.ExtAssembleC.mkCompListHoles,
        Compile.CompLoops.codeAnyM, Compile.CompLoops.codeLoopM, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _
  | mapM K l f ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE l offs dst o)
      have h1 := hP0 (p := Compile.CompMapM.mapMInitPre K dst) rfl
      have h2 := hP0 (p := Compile.CompMapM.mapMPushTail) rfl
      have h3 := hP0 (p := Compile.CompMapM.mapMPre) rfl
      have h4 := hP0 (p := Compile.CompMapM.mapMPostA dst) rfl
      have h5q := fun o' => (hP0 (p := Compile.CompMapM.mapMExitCode o') rfl).1
      have h5h := fun o' => (hP0 (p := Compile.CompMapM.mapMExitCode o') rfl).2.1
      have h5m := fun o' => (hP0 (p := Compile.CompMapM.mapMExitCode o') rfl).2.2
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.ExtAssembleC.mkCompListHoles,
        Compile.ExtAssembleC.concreteCompMapCfmCode, Compile.CompMapM.codeMapM, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5q, h5h, h5m, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _
  | consumeFirstM K l p mk ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE l offs (dst + 1) o)
      have h1q := fun o' => (hP0 (plainGen_compileExpr w E hE mk ((dst + 5) :: offs) (dst + 6) o')).1
      have h1h := fun o' => (hP0 (plainGen_compileExpr w E hE mk ((dst + 5) :: offs) (dst + 6) o')).2.1
      have h1m := fun o' => (hP0 (plainGen_compileExpr w E hE mk ((dst + 5) :: offs) (dst + 6) o')).2.2
      have h2 := hP0 (p := Compile.CompListLoop.listLoopInit K (dst + 1) (dst + 2)) rfl
      have h3 := hP0 (p := Compile.CompConsumeFirst.cfmCopyInit) rfl
      have h4 := hP0 (p := Compile.CompListLoop.stepCursor (dst + 3) (dst + 5)) rfl
      have h5 := hP0 (p := Compile.Templates.Branch.iteHead (dst + 5)) rfl
      have h6 := hP0 (p := Compile.CompListLoop.cntDec (dst + 4)) rfl
      have h7 := hP0 (p := Compile.CompConsumeFirst.nfCore dst) rfl
      have h8q := fun o' => (hP0 (p := Compile.CompConsumeFirst.foundTail dst o') rfl).1
      have h8h := fun o' => (hP0 (p := Compile.CompConsumeFirst.foundTail dst o') rfl).2.1
      have h8m := fun o' => (hP0 (p := Compile.CompConsumeFirst.foundTail dst o') rfl).2.2
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.ExtAssembleC.mkCompListHoles,
        Compile.ExtAssembleC.concreteCompMapCfmCode, Compile.CompConsumeFirst.codeConsumeFirstM, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1q, h1h, h1m, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2,
        h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2, h7.1, h7.2.1, h7.2.2, h8q, h8h, h8m, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _
  | foldM K l z f ih =>
      intro offs dst o
      have h0 := hP0 (plainGen_compileExpr w E hE l offs (dst + 1) o)
      have h1 := hP0 (plainGen_compileExpr w E hE z offs (dst + 2) (o + Compile.ExprCompile.exprLen E l))
      have h2 := hP0 (p := Compile.CompListLoop.listLoopInit K (dst + 1) (dst + 3)) rfl
      have h3 := hP0 (p := Compile.CompListLoop.stepCursor (dst + 1) (dst + 4)) rfl
      have h4 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 5) (dst + 2)) rfl
      have h5 := hP0 (p := Compile.CompListLoop.cntDec (dst + 3)) rfl
      have h6 := hP0 (p := Compile.Templates.Scalar.copyFin (dst + 2) dst) rfl
      simp only [compileComp, concreteExtCodeC, Compile.ExtAssembleC.asmExtCodeC,
        Compile.CodeSizeCompHoles.mkExtCodeC, Compile.ExtAssembleC.mkCompListHoles,
        Compile.ExtAssembleC.concreteCompMapCfmCode, Compile.CompFoldM.codeFoldM, compQW,
        progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_branch, counts_jump,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2,
        h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2, Nat.zero_add, Nat.add_zero]
      exact ih _ _ _

/-! ## §3. `PlainProg` for Native Codecs (`ndes`, `NSerI`, `NSerS`, `compNatRC`, `compNatRC2SaveQ`) -/

section NativePlain

mutual
private theorem plainProg_ndes {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Native.Layout.Lay t) (hL : Native.Des.LayW w L) (o : ℕ), PlainProg ((Native.Des.ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, _ => plainProg_app (plainProg_cons' rfl (plainProg_app (plainProg_cpFrame fr _) rfl)) rfl
  | _, .opt L, hL, _ => plainProg_app rfl (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _) rfl)) (fun _ => rfl))
  | _, .sum L M, hLM, _ => plainProg_app rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl))
      (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _) rfl)))
  | _, .prod L M, hLM, _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _) (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl)))
  | _, .list L, hL, _ => plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _) (plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl rfl)))))))
  | _, .tag T, hT, _ => plainProg_app rfl (plainProg_app rfl (plainProg_ntag w enc hw T hT.2 _))

private theorem plainProg_ntag {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : Native.Layout.TagLay t) (hT : Native.Des.TagW w T) (o : ℕ), PlainProg ((Native.Des.ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes w enc hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [Native.Des.ntag, Native.DesTag.ntagCons, Native.DesTag.ntagConsCode]
      exact plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ntag w enc hw T hLT.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLT.1 _) rfl))
end

private theorem plainProg_nwCode {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Native.Layout.Lay t} (D : Native.DesI.NDesI w enc L) (inp off dstR : Fin numRegs) (o : ℕ) (hD : ∀ o', PlainProg (D.code o')) :
    PlainProg (Native.DesFOKN.nwCode D inp off dstR o) := plainProg_app rfl (plainProg_app (hD _) rfl)

private theorem plainProg_ndesPhaseCode {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Native.Layout.Lay t) (hL : Native.Des.LayW w L) (o : ℕ) : PlainProg (Native.DesSlope.ndesPhaseCode w enc hw L hL o) :=
  plainProg_app rfl (plainProg_nwCode _ _ _ _ _ (plainProg_ndes w enc hw L hL))

private theorem plainProg_bhQueryDesCode (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    PlainProg (bhQueryDesCode S ℓ w Pt hw4 o) := by
  have hInl : ∀ {t u : Ty (atomicSig ℓ Pt)} (A : CompGameDesSer.DesNode w t),
      (∀ o, PlainProg (A.code o)) → ∀ o, PlainProg ((CompGameDesSer.wrapInlCap u A).code o) :=
    fun _ hA _ => plainProg_app rfl (plainProg_app (hA _) rfl)
  have hInr : ∀ {t u : Ty (atomicSig ℓ Pt)} (B : CompGameDesSer.DesNode w u),
      (∀ o, PlainProg (B.code o)) → ∀ o, PlainProg ((CompGameDesSer.wrapInrCap t B).code o) :=
    fun _ hB _ => plainProg_app rfl (plainProg_app (hB _) rfl)
  have hBr : ∀ {t : Ty (atomicSig ℓ Pt)} (onF onT : CompGameDesSer.DesNode w t),
      (∀ o, PlainProg (onF.code o)) → (∀ o, PlainProg (onT.code o)) → ∀ o, PlainProg ((CompGameDesSer.branchBitCap onF onT).code o) :=
    fun _ _ hF hT _ => plainProg_app rfl (plainProg_iteC hT hF)
  have hShift : ∀ o', PlainProg ((CompGameDesSer.ndesNatShift (S₀ := atomicSig ℓ Pt) w (w - 2)).code o') := fun _ => by
    unfold CompGameDesSer.ndesNatShift Native.Code.rdNat Native.Code.rdNatBody
    exact plainProg_app (plainProg_app (plainProg_app (plainProg_app (plainProg_app rfl rfl) rfl)
      (plainProg_app (plainProg_loopC fun _ => plainProg_app rfl
        (plainProg_app (plainProg_iteC (fun _ => plainProg_iteC (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)) (plainProg_cons' rfl rfl))) rfl)) rfl) rfl
  have hN := fun {t : Ty (atomicSig ℓ Pt)} (L : Native.Layout.Lay t) (hL : Native.Des.LayW w L) (o : ℕ) =>
    show PlainProg ((CompGameDesSer.DesNode.ofNDesI (Native.Des.ndes w (Native.PqLay.aEnc ℓ Pt) (by omega) L hL)).code o) from
      plainProg_ndes w (Native.PqLay.aEnc ℓ Pt) (by omega) L hL o
  have hSm : ∀ o', PlainProg ((CompGameDesSer.smQDes ℓ w Pt (by omega)).code o') := fun o' => by
    dsimp only [CompGameDesSer.smQDes]
    exact hBr _ _ (hBr _ _ (hBr _ _ (hBr _ _ (hInl _ (hN _ _)) (hInr _ (hInl _ (hN _ _))))
      (hInr _ (hInr _ (hInl _ (hN _ _))))) (hInr _ (hInr _ (hInr _ (hInl _ (hN _ _))))))
      (hInr _ (hInr _ (hInr _ (hInr _ (hN _ _))))) o'
  have hProd : ∀ {t u : Ty (atomicSig ℓ Pt)} (A : CompGameDesSer.DesNode w t) (B : CompGameDesSer.DesNode w u),
      (∀ o, PlainProg (A.code o)) → (∀ o, PlainProg (B.code o)) → ∀ o, PlainProg ((CompGameDesSer.desProdNode A B).code o) :=
    fun _ _ hA hB _ => plainProg_app rfl (plainProg_app (hA _) (plainProg_app rfl (plainProg_app (hB _) rfl)))
  dsimp only [bhQueryDesCode, CompGameDesSer.bhQueryNode]
  exact plainProg_app rfl (plainProg_app rfl (plainProg_app (hBr _ _
    (hInl _ (hN (CompGameDesSer.kiOrCtlLayA S) (CompGameDesSer.kiOrCtlLayA_layW S hw4)))
    (hInr _ (hProd _ _ hShift hSm)) _) rfl))

private theorem plainProg_nserPrefixed {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : Native.SerI.NSerI w enc lenR t π) (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Native.SerI.nserPrefixed h13 pre A).code o) := plainProg_app (plainProg_wrConstSeq lenR pre o) (hA _)

private theorem plainProg_nserBranch {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : Native.SerI.NSerI w enc lenR t (π ++ [true])) (B : Native.SerI.NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((Native.PqPhaseLaySer.nserBranch h13 A B).code o) := plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC hB hA))

private theorem plainProg_pqFlatSer {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat t) (π : List Bool) (o : ℕ),
      PlainProg ((Native.PqQuerySer.flatSer (w := w) h13 t ht π).code o)
  | .unit, _, _, _ => rfl
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_pqFlatSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o => plainProg_app (plainProg_pqFlatSer h13 t ht.1 (π ++ [false]) o) (plainProg_pqFlatSer h13 u ht.2 (π ++ [true]) _)
  | .sum t u, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_pqFlatSer h13 u ht.2 (π ++ [true]) _))
      (fun _ => plainProg_app rfl (plainProg_pqFlatSer h13 t ht.1 (π ++ [true]) _))))
  | .list _, ht, _, _ | .tbl _, ht, _, _ => ht.elim

private theorem plainProg_sessFlatSer {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Native.SessQuerySer.tyFlat t = true) (π : List Bool) (o : ℕ),
      PlainProg ((Native.SessQuerySer.flatSer (w := w) h13 t ht π).code o)
  | .unit, _, _, _ => rfl
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o => plainProg_app (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o) (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | .sum t u, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
      (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

private theorem plainProg_noTblSer {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : t.NoTbl) (π : List Bool) (o : ℕ), PlainProg ((CompQuerySer.noTblSer (w := w) h13 t ht π).code o)
  | .unit, _, _, _ => rfl
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_noTblSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o => plainProg_app (plainProg_noTblSer h13 t ht.1 (π ++ [false]) o) (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _)
  | .sum t u, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_noTblSer h13 u ht.2 (π ++ [true]) _))
      (fun _ => plainProg_app rfl (plainProg_noTblSer h13 t ht.1 (π ++ [true]) _))))
  | .list t, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_app rfl (plainProg_app
      (plainProg_loopC fun _ => plainProg_app rfl (plainProg_app rfl (plainProg_app (plainProg_noTblSer h13 t ht [] _) rfl))) (plainProg_app rfl rfl)))
  | .tbl _, ht, _, _ => ht.elim

private theorem plainProg_ofNSerI {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) : PlainProg ((NSerS.ofNSerI A).code o) := hA o

private theorem plainProg_nwSerCodeS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs) (o : ℕ)
    (hS : ∀ o', PlainProg (S0.code o')) : PlainProg (nwSerCodeS S0 src o) := plainProg_app rfl (plainProg_app (hS _) rfl)

private theorem plainProg_natSerSuf {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (S0 : Native.SerI.NSerI w enc Compile.Phase.regLen t []) (o : ℕ) (hS : ∀ o', PlainProg (S0.code o')) :
    PlainProg (Native.PqPhaseCodec.natSerSuf S0 o) := plainProg_app rfl (plainProg_app rfl (plainProg_app (hS _) rfl))

private theorem plainProg_natSerSufS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {stk : ℕ} {t : Ty S}
    (extra : ℕ) (S0 : NSerS w enc Compile.Phase.regLen stk t []) (o : ℕ) (hS : ∀ o', PlainProg (S0.code o')) :
    PlainProg (CompGameDesSer.natSerSufS extra S0 o) := plainProg_app rfl (plainProg_nwSerCodeS S0 _ _ hS)

private theorem plainProg_nsersPrefixed {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : NSerS w enc lenR stk t π) (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((CompQuerySer.nsersPrefixed h13 pre A).code o) := plainProg_app (plainProg_wrConstSeq lenR pre o) (hA _)

private theorem plainProg_nsersBranch {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((CompGameDesSer.nsersBranch h13 A B).code o) := plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC hB hA))

private theorem plainProg_nsersCaseSub {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop} (h13 : 13 ≤ lenR.val)
    (F : CompGameDesSer.SubNav w enc T π P (.sum A B))
    (onInl : CompGameDesSer.NSerSP w enc lenR stk T π (fun v => CompGameDesSer.DepAnd (P v) (fun hv => CompGameDesSer.IsInl (F.proj v hv))))
    (onInr : CompGameDesSer.NSerSP w enc lenR stk T π (fun v => CompGameDesSer.DepAnd (P v) (fun hv => CompGameDesSer.IsInr (F.proj v hv))))
    (hL : ∀ o, PlainProg (onInl.code o)) (hR : ∀ o, PlainProg (onInr.code o)) (o : ℕ) :
    PlainProg ((CompGameDesSer.nsersCaseSub h13 F onInl onInr).code o) :=
  plainProg_app (plainProg_navCode F.πs) (plainProg_cons' rfl (plainProg_iteC hR hL))

private theorem plainProg_bhRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool) (o : ℕ) :
    PlainProg ((bhRespPairSer S ℓ w Pt π).code o) := by
  let h13 := Native.PqPhaseLaySer.regLen_ge13
  have hKi : ∀ π' o', PlainProg ((CompGameDesSer.keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π').code o') := fun π' o' => by
    unfold CompGameDesSer.keyIndRSerFull
    repeat (
      refine plainProg_nsersBranch h13 _ _ (fun _ => ?_) (fun _ => ?_) _
      · first
        | exact plainProg_nserPrefixed h13 _ _ (plainProg_pqFlatSer h13 _ _ _) _
        | exact plainProg_nsersPrefixed h13 _ _ (plainProg_noTblSer h13 _ _ _) _)
    exact plainProg_nserPrefixed h13 _ _ (plainProg_pqFlatSer h13 _ _ _) _
  have hC : ∀ {T A : Ty (atomicSig ℓ Pt)} {π' : List Bool} {P : T.denote → Prop}
      (F : CompGameDesSer.SubNav w (Native.PqLay.aEnc ℓ Pt) T π' P A) (stk : ℕ) (bs : List Bool) (o' : ℕ),
      PlainProg ((CompGameDesSer.nsersSub F (CompGameDesSer.nsersConst (w := w) (enc := Native.PqLay.aEnc ℓ Pt) stk h13 A bs F.πs)).code o') :=
    fun _ _ bs o' => plainProg_wrConstSeq _ bs o'
  have hNT : ∀ {T A : Ty (atomicSig ℓ Pt)} {π' : List Bool} {P : T.denote → Prop}
      (F : CompGameDesSer.SubNav w (Native.PqLay.aEnc ℓ Pt) T π' P A) (hA : A.NoTbl) {stk : ℕ}
      (hLe : CompQuerySer.noTblStk A ≤ stk) (o' : ℕ),
      PlainProg ((CompGameDesSer.nsersSub F (CompGameDesSer.nsersRaiseStk hLe (CompQuerySer.noTblSer (w := w) h13 A hA F.πs))).code o') :=
    fun _ hA _ _ o' => plainProg_noTblSer h13 _ hA _ o'
  unfold bhRespPairSer
  refine plainProg_nsersCaseSub h13 _ _ _ (fun _ => ?_) (fun _ => ?_) o
  · refine plainProg_nsersCaseSub h13 _ _ _ (fun _ => ?_) (fun _ => ?_) _
    · exact plainProg_nsersCaseSub h13 _ _ _ (fun _ => plainProg_nsersCaseSub h13 _ _ _ (fun _ => hKi _ _) (fun _ => hC _ _ _ _) _) (fun _ => hC _ _ _ _) _
    · exact plainProg_nsersCaseSub h13 _ _ _ (fun _ => plainProg_nsersCaseSub h13 _ _ _ (fun _ => hC _ _ _ _) (fun _ => hNT _ _ _ _) _) (fun _ => hC _ _ _ _) _
  · refine plainProg_nsersCaseSub h13 _ _ _ (fun _ => hC _ _ _ _) (fun _ => ?_) _
    repeat refine plainProg_nsersCaseSub h13 _ _ _ (fun _ => hNT _ _ _ _) (fun _ => ?_) _
    exact hNT _ _ _ _

theorem plainProg_compInitPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) (FB HB room xMax lB tD tS dst : ℕ) :
    PlainProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst).pre ∧
    PlainProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app rfl (plainProg_app (plainProg_ndesPhaseCode w _ hw _ _ _) rfl),
   plainProg_app rfl (plainProg_natSerSuf _ _ (fun o => plainProg_pqFlatSer _ _ _ _ o))⟩

theorem plainProg_compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre ∧
    PlainProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app (plainProg_bhQueryDesCode S ℓ w Pt hw4 0) rfl,
   plainProg_app rfl (plainProg_natSerSufS 2 _ _ (plainProg_bhRespPairSer S ℓ w Pt []))⟩

theorem plainProg_compFinishPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).pre ∧
    PlainProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app (plainProg_ndesPhaseCode w _ hw _ _ _) rfl,
   plainProg_app rfl (plainProg_natSerSuf _ _ (fun o => plainProg_pqFlatSer _ _ _ _ o))⟩

theorem plainProg_compPreSaveQPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre ∧
    PlainProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst).suf := by
  refine ⟨plainProg_app (plainProg_bhQueryDesCode S ℓ w Pt hw4 0) rfl, plainProg_app rfl (plainProg_natSerSufS 4 _ _ fun o => ?_)⟩
  have h1 := plainProg_bhRespPairSer S ℓ w Pt [true]
  have h2 : ∀ o', PlainProg ((CompGameDesSer.sndPrefixCtxSer S ℓ w Pt [true]).code o') := fun o' => by
    dsimp only [CompGameDesSer.sndPrefixCtxSer, CompGameDesSer.prefixCtxSerA, CompGameDesSer.NSerSP.toNSerS,
      CompGameDesSer.nsersSub, CompGameDesSer.nsersRaiseStk, NSerS.ofNSerI]
    exact plainProg_pqFlatSer (S := atomicSig ℓ Pt) Native.PqPhaseLaySer.regLen_ge13 _ _ _ o'
  dsimp only [compPreSumSer]; revert h1 h2
  generalize bhRespPairSer S ℓ w Pt [true] = A; generalize CompGameDesSer.sndPrefixCtxSer S ℓ w Pt [true] = B
  intro hA hB
  exact plainProg_nsersBranch Native.PqPhaseLaySer.regLen_ge13 _ _
    (plainProg_nsersPrefixed Native.PqPhaseLaySer.regLen_ge13 [false] A hA)
    (plainProg_nsersPrefixed Native.PqPhaseLaySer.regLen_ge13 [true] B hB) o

theorem plainProg_compCdPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst).pre ∧
    PlainProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app (plainProg_ndesPhaseCode w _ hw _ _ _) rfl,
   plainProg_app rfl (plainProg_natSerSuf _ _ (fun o => plainProg_pqFlatSer _ _ _ _ o))⟩

theorem plainProg_compResPairPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst).pre ∧
    PlainProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app (plainProg_ndesPhaseCode w _ hw _ _ _) rfl,
   plainProg_app rfl (plainProg_natSerSufS 2 _ _ (plainProg_bhRespPairSer S ℓ w Pt []))⟩

theorem plainProg_compFin2PC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) (FB room xMax lB tD tS dst : ℕ) :
    PlainProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst).pre ∧
    PlainProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst).suf :=
  ⟨plainProg_app (plainProg_ndesPhaseCode w _ hw _ _ _) rfl,
   plainProg_app rfl (plainProg_natSerSuf _ _ (fun o => plainProg_pqFlatSer _ _ _ _ o))⟩

/-! ## §4. `QueryCountsOK` for `compKindQueryCode17` and `prefixLiftQueryCode` -/

private theorem plainProg_e2eOpSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt W MP o).isSome = true)
    (hnh : Inst2.isNonHmacE2EOp o = true) (off : ℕ) : PlainProg ((e2eOpSer MP J w o ho hnh).2.code off) := by
  let h13 := Native.SessQuerySer.regQ_ge13
  rcases o with (o | o) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · cases o <;> exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off
  · exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off
  · exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off
  · exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off
  · cases osp with
    | spqrChainAddEpoch => exact plainProg_nsersPrefixed h13 _ _ (plainProg_noTblSer h13 _ _ _) off
    | _ => exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off
  · exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) off

private theorem counts_codeQueryNS_gen {stk lS lG gQ gH gM : ℕ}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o))
    (hG : ∀ o, CountsLe (guardC o) gQ gH gM) {offs : Slots} {dst o : ℕ} :
    CountsLe (codeQueryNS stk serC guardC desC lS lG offs dst o) (1 + gQ) gH gM := by
  have := plainProg_counts_zero (hS (o + 6))
  have := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
  have := hG (o + 6 + lS + 1)
  have := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
  have := plainProg_counts_zero (p := Compile.QueryGN.qSeg3N) rfl
  have := plainProg_counts_zero (p := Compile.Prims.storeSlot Compile.Phase.regX Compile.QueryG.regD dst) rfl
  simp only [CountsLe, codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append, counts_query]; omega

private theorem counts_codeQueryNS_zero_le {stk lS lG cap : ℕ} {serC desC : ℕ → List (RAMInstr numRegs)}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o)) {offs : Slots} {dst o : ℕ} :
    CountsLe (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) 1 1 0 :=
  counts_codeQueryNS_gen hS hD (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)

private theorem plainProg_sLayKDesCode (ℓ ptW w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)) (hnt : t.NoTbl) (o : ℕ) :
    PlainProg (Native.DesFOKN.nwCode (Native.Des.ndes w (Native.PqLay.aEnc ℓ Pt) hw
      (CompQuerySer.sLayK ℓ ptW Pt t hnt) (CompQuerySer.sLayK_layW ℓ ptW w Pt t hnt))
      Compile.Phase.regC Compile.QueryG.regQ Compile.Phase.regX o) :=
  plainProg_nwCode _ _ _ _ o (plainProg_ndes w (Native.PqLay.aEnc ℓ Pt) hw _ _)

@[expose] def kindQTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) : (Inst1.compKindIface S ℓ Pt MP w hw).Tag → ℕ := fun _ => 1

@[expose] def kindMTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) : (Inst1.compKindIface S ℓ Pt MP w hw).Tag → ℕ := fun _ => 0

theorem queryCountsOK_compKindQueryCode17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryCountsOK (compKindQueryCode17 S ℓ Pt MP w hw hw4)
      (kindQTag S ℓ Pt MP w hw) (kindQTag S ℓ Pt MP w hw) (kindMTag S ℓ Pt MP w hw) := by
  have hAll : ∀ g offs dst o, CountsLe ((compKindQueryCode17 S ℓ Pt MP w hw hw4).gQ g offs dst o) 1 1 0 := fun g offs dst o => by
    rcases g with (⟨op, hop⟩ | (s | g)) | g
    · dsimp only [compKindQueryCode17, CompQuerySer.compKindQueryCode]
      split_ifs with hnh hpow
      · exact counts_codeQueryNS_zero_le (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_e2eOpSer MP _ w op hop hnh))
          (fun _ => by unfold wordBaseDesCode; exact plainProg_app rfl (plainProg_app (plainProg_iteC (fun _ => rfl) (fun _ => rfl)) rfl))
      · exact counts_codeQueryNS_zero_le (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_e2eOpSer MP _ w op hop hnh)) (plainProg_sLayKDesCode ℓ _ w Pt hw _ _)
      · have := plainProg_counts_zero (p := Compile.Prims.storeSlot Compile.Phase.regX Compile.QueryG.regD dst) rfl
        simp only [CountsLe]; omega
    · exact nomatch s
    · cases g; dsimp only [compKindQueryCode17, CompQuerySer.compKindQueryCode]
      refine counts_codeQueryNS_zero_le (fun o' => plainProg_nwSerCodeS _ _ o' fun o'' => ?_)
        (fun _ => plainProg_nwCode _ _ _ _ _ (plainProg_ndes w _ hw _ _))
      unfold keyIndChalSer CompQuerySer.sidChalSer
      repeat' first
        | refine plainProg_nserBranch Native.SessQuerySer.regQ_ge13 _ _ (fun _ => ?_) (fun _ => ?_) _
        | exact plainProg_nserPrefixed Native.SessQuerySer.regQ_ge13 _ _ (plainProg_sessFlatSer Native.SessQuerySer.regQ_ge13 _ _ _) _
    · dsimp only [compKindQueryCode17, CompQuerySer.compKindQueryCode]
      have := plainProg_counts_zero (p := Compile.Prims.storeSlot Compile.Phase.regX Compile.QueryG.regD dst) rfl
      simp only [CountsLe]; omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1, fun g offs dst o => (hAll g offs dst o).2.1, fun g offs dst o => (hAll g offs dst o).2.2⟩

@[expose] def prefQTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    (Inst2.prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ
  | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) => 155
  | _ => 1

@[expose] def prefHTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    (Inst2.prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ
  | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) => 154
  | _ => 1

@[expose] def prefMTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    (Inst2.prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ
  | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) => 154
  | _ => 0

theorem queryCountsOK_prefixLiftQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capM capS : ℕ) :
    QueryCountsOK (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS)
      (prefQTag ℓ Pt MP w hw0) (prefHTag ℓ Pt MP w hw0) (prefMTag ℓ Pt MP w hw0) := by
  have hAll : ∀ g offs dst o, CountsLe ((prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).gQ g offs dst o)
      (prefQTag ℓ Pt MP w hw0 g) (prefHTag ℓ Pt MP w hw0 g) (prefMTag ℓ Pt MP w hw0 g) := fun g offs dst o => by
    rcases g with (⟨op, hop⟩ | (s | g)) | g
    · dsimp only [prefixLiftQueryCode, prefQTag, prefHTag, prefMTag]
      split_ifs with hnh hpow
      · exact counts_codeQueryNS_zero_le (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_e2eOpSer MP _ w op hop hnh))
          (fun _ => by unfold wordBaseDesCode; exact plainProg_app rfl (plainProg_app (plainProg_iteC (fun _ => rfl) (fun _ => rfl)) rfl))
      · exact counts_codeQueryNS_zero_le (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_e2eOpSer MP _ w op hop hnh)) (plainProg_sLayKDesCode ℓ _ w Pt hw0 _ _)
      · have := plainProg_counts_zero (p := Compile.Prims.storeSlot Compile.Phase.regX Compile.QueryG.regD dst) rfl
        simp only [CountsLe]; omega
    · exact nomatch s
    · cases g with
      | tr | ch =>
        dsimp only [prefixLiftQueryCode, prefQTag, prefHTag, prefMTag]
        exact counts_codeQueryNS_zero_le
          (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _ (plainProg_nserPrefixed Native.SessQuerySer.regQ_ge13 _ _ (plainProg_sessFlatSer (S := atomicSig ℓ Pt) Native.SessQuerySer.regQ_ge13 _ _ _))))
          (plainProg_sLayKDesCode ℓ _ w Pt hw0 _ _)
      | dl | ij =>
        dsimp only [prefixLiftQueryCode, prefQTag, prefHTag, prefMTag]
        exact counts_codeQueryNS_gen
          (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _ (plainProg_nserPrefixed Native.SessQuerySer.regQ_ge13 _ _ (plainProg_sessFlatSer (S := atomicSig ℓ Pt) Native.SessQuerySer.regQ_ge13 _ _ _))))
          (plainProg_sLayKDesCode ℓ _ w Pt hw0 _ _)
          (fun o' => by
            have hl := CompQuerySer.rrGuardBlk_length w capS o'
            exact ⟨(progQueryCount_le_length _).trans_eq hl, (progHaltCount_le_length _).trans_eq hl, (progMacroCount_le_length _).trans_eq hl⟩)
      | cr =>
        dsimp only [prefixLiftQueryCode, prefQTag, prefHTag, prefMTag]
        exact counts_codeQueryNS_zero_le
          (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _ (plainProg_nserPrefixed Native.SessQuerySer.regQ_ge13 _ _ (plainProg_sessFlatSer (S := atomicSig ℓ Pt) Native.SessQuerySer.regQ_ge13 _ _ _))))
          (fun _ => by unfold optBaseTailDesCode; exact plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl)))
    · dsimp only [prefixLiftQueryCode, prefQTag, prefHTag, prefMTag]
      have := plainProg_counts_zero (p := Compile.Prims.storeSlot Compile.Phase.regX Compile.QueryG.regD dst) rfl
      simp only [CountsLe]; omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1, fun g offs dst o => (hAll g offs dst o).2.1, fun g offs dst o => (hAll g offs dst o).2.2⟩

end NativePlain

/-! ## §5. Master `compilePhase` Special-Instruction Count Theorem -/

theorem compilePhase_counts_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (hE : PlainExt E)
    (sc : SampCode I) (hS : ∀ s, PlainGen (sc.gS s))
    (qc : QueryCode I) (qQ qH qM : I.Tag → ℕ) (hQ : QueryCountsOK qc qQ qH qM)
    (pc : PhaseCode) (hPre : PlainProg pc.pre) (hSuf : PlainProg pc.suf)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    progQueryCount (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤ compQW qQ cm ∧
    progHaltCount (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤ compQW qH cm + 1 ∧
    progMacroCount (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤ compQW qM cm := by
  have := plainProg_counts_zero hPre; have := plainProg_counts_zero hSuf
  have := compileComp_concreteExtCodeC_counts w E hE sc hS qc qQ qH qM hQ cm pc.offs pc.dst pc.pre.length
  simp only [compilePhase, phaseProg, progQueryCount_append, progHaltCount_append, progMacroCount_append]
  have : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
  have : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
  have : progMacroCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
  omega

end Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
