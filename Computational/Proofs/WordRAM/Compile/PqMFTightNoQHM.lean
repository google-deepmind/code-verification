/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.FinVal

/-!
# Exact `.query` / `.halt` / `.macro` Instruction Counts for Macro-Free PQXDH Programs (`PqMFTightNoQHM`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`).
Proves `NoQHM` for all macro-free PQXDH expression/codec code generators and exact
`(countQuery = compQueries, countHalt = compQueries + 1, countMacro = 0)` for `compilePhase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM

open OracleSpec
open _root_.MainSecurity (BitCodec RAMCond RAMInstr RAMProgram)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface SigCodec AtomicPureOp pqAtomicSig pqAtomicOps PB)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Slots)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countQuery countHalt countMacro isQHM
  NoQHM countQuery_append countHalt_append countMacro_append noQHM_nil noQHM_cons noQHM_append)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen compileExpr codeTern codeBin
  codeUn codeIte codeLet codeCaseOpt codeCaseSum)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqOp blobEqTbl inlineE)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl0 pqLitAllTbl pqMFTblX pqMFTbl pqEMF)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthExtraTbl pqAuthMFTbl pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (copyOp headOp atomicWordTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (wordBlobOp atomicScalarTbl atomicL1bTbl)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (copyCode headCode wordBlobCode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (wrapPreKeyFin nonEmptyPreKey
  segEk segIk segKemCt)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (pkParse pkLoop pkBody
  pkBodyCore pkInBounds)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (swOp atomicScalarWordTbl)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl bvXorFin)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (storeWords litFin litOp atomicLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (finValOp atomicFinValTbl)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (codeConv convOp atomicConvTbl)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (codeBeConv u32BeBytesOp atomicBeConvTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (btpFin atomicPlainTbl)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (atomicSpqrAssembleTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (spqrPreambleFin
  spqrParseNonEmpty spqrInnerIte spqrValidTail atomicSpqrPreambleTbl)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (wireInnerFin atomicWireInnerTbl)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (parsePreKeyFin parsePreKeyOut
  parsePreKeySome atomicParsePreKeyTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (codeBlobEq)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (codeFinVal)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (codeFindB codeAnyB)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (codeMapB codeFoldrB)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter)
open Computational.Proofs.WordRAM.Compile.CompLoops (codeLoopM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (codeFoldM)
open Computational.Proofs.WordRAM.Compile.CompMapM (codeMapM)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (codeConsumeFirstM)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (wordsBlk randBaseBlk unifSampCodeR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navSteps navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.Native.Layout (Lay Frame TagLay)
open Computational.Proofs.WordRAM.Native.Code (loopC cpFrame rdBase wrConst)
open Computational.Proofs.WordRAM.Native.DesI (NDesI)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOptCode ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesList (ndesListCode)
open Computational.Proofs.WordRAM.Native.DesTag (ntagConsCode ndesTagCode)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesPhaseCode)
open Computational.Proofs.WordRAM.Native.SerI (NSerI wrConstSeq nserUnit nserBool nserNat nserBase
  nserProd nserOpt nserSum nserPrefixed nwSerCode)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer flatSer cpOutK wrZeroK
  effSaltInit effSaltBody effSaltCode effSalt32Ser regQ_ge_13 pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfMkQuerySer pqPrfHmacQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserConst nserBranch regLen_ge13 idxFlatArm
  unitSer boolSer pbSer pbPairSer pbTripleSer keyIndRSer authRSer preSumSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natSerSuf natInitPC natHandlePC natFinishPC
  natCdPC natResPC natFin2PC natPrePC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (querySerReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeQueryCodeG pqECNatReSampG)

/-! ## §1. Boolean `NoQHM` Decision Helper & Basic Combinators -/

/-- Decidable check that a program contains no `.query`, `.halt`, or `.macro` instruction. -/
theorem noQHM_of_all {r : ℕ} :
    ∀ {p : RAMProgram r}, p.all (fun i => !isQHM i) = true → NoQHM p
  | [], _ => noQHM_nil
  | hd :: tl, h => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact noQHM_cons h.1 (noQHM_of_all h.2)

/-- `NoQHM` for any `Gen` (all `(offs, dst, o)`). -/
@[expose] def GenNoQHM (g : Gen) : Prop := ∀ offs dst o, NoQHM (g offs dst o)

/-- `NoQHM` preservation for an `InlineOp`. -/
@[expose] def InlineOpNoQHM {S : Sig} {O : Ops S} {o : O.Op} (io : InlineOp O o) : Prop :=
  ∀ ga la, GenNoQHM ga → GenNoQHM (io.code ga la)

/-- `NoQHM` preservation for every entry of an `InlineTbl`. -/
@[expose] def InlineTblNoQHM {S : Sig} {O : Ops S} (t : InlineTbl O) : Prop :=
  ∀ o io, t o = some io → InlineOpNoQHM io

theorem InlineTblNoQHM.orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O}
    (h₁ : InlineTblNoQHM t₁) (h₂ : InlineTblNoQHM t₂) :
    InlineTblNoQHM (t₁.orElse t₂) := by
  intro o io h; unfold InlineTbl.orElse at h
  cases h1 : t₁ o with
  | some io' => rw [h1] at h; cases h; exact h₁ o io h1
  | none => rw [h1] at h; exact h₂ o io h

private theorem noQHM_iteCode (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)} (o : Nat)
    (he : NoQHM e) (ht : NoQHM t) : NoQHM (iteCode cnd e t o) :=
  noQHM_cons rfl (noQHM_append he (noQHM_cons rfl ht))

private theorem noQHM_codeUn {ga : Gen} {la : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)}
    (ha : GenNoQHM ga) (hf : ∀ offs dst o, NoQHM (fin offs dst o)) :
    GenNoQHM (codeUn ga la fin) := fun offs dst o =>
  noQHM_append (ha offs (dst + 1) o) (hf offs dst (o + la))

local macro "noqhm_split" : tactic => `(tactic|
  repeat' (first | apply noQHM_append | apply noQHM_cons rfl | apply noQHM_iteCode | exact noQHM_nil))

local macro "noqhm_go" : tactic => `(tactic| (
  noqhm_split
  all_goals first | exact noQHM_of_all rfl | skip))

local macro "noqhm_tbl" t:ident : tactic => `(tactic| (
  intro o io h
  unfold $t at h
  cases o <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha
  all_goals try dsimp only [swOp]
  all_goals try dsimp only [finValOp, codeFinVal]
  all_goals try dsimp only [convOp, codeConv]
  all_goals try dsimp only [u32BeBytesOp, codeBeConv]
  all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)))

/-! ## §2. `InlineTblNoQHM` for `pqMFTbl` and `pqAuthMFTbl` → `compileExpr` `NoQHM` -/

private theorem noQHM_storeWords : ∀ (ws : List Nat) (i : Nat), NoQHM (storeWords ws i)
  | [], _ => noQHM_nil
  | _ :: xs, i => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
      (noQHM_storeWords xs (i + 1))

private theorem noQHM_litOp {S : Sig} {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) :
    InlineOpNoQHM (litOp (O := O) w bs o) := fun _ la ha => by
  dsimp only [litOp]
  exact noQHM_codeUn (la := la) ha (fun _ dst _ => by
    unfold litFin; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_storeWords _ 0)) (noQHM_of_all rfl))

private theorem noQHM_blobEqTbl {S : Sig} {O : Ops S} (w : Nat)
    {enc : (b : S.Base) → S.den b → List Bool} (spec? : (o : O.Op) → Option (Templates.BlobEqW.BlobEqSpec enc o)) :
    InlineTblNoQHM (blobEqTbl w spec?) := by
  intro o io h; unfold blobEqTbl at h
  cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some sp =>
      rw [hs] at h; cases h; intro ga la ha; dsimp only [blobEqOp, codeBlobEq]
      exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

theorem noQHM_pqMFTbl (w : Nat) : InlineTblNoQHM (pqMFTbl w) := by
  have hWord : InlineTblNoQHM (atomicWordTbl 0 Empty w) := by
    intro o io h; cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro ga la ha offs dst o; dsimp only [copyOp, headOp, copyCode, headCode]
    all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)
  have hScal : InlineTblNoQHM (atomicScalarTbl 0 Empty) := by
    intro o io h; cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro ga la ha offs dst o; dsimp only [wordBlobOp, copyOp, wordBlobCode, copyCode]
    all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)
  have hSW : InlineTblNoQHM (atomicScalarWordTbl 0 Empty w) := by noqhm_tbl atomicScalarWordTbl
  have hCSC : InlineTblNoQHM (atomicCheckShortCtTbl 0 Empty) := by noqhm_tbl atomicCheckShortCtTbl
  have hXor : InlineTblNoQHM (atomicBvXorTbl 0 Empty w) := by
    intro o io h; cases o <;> simp only [atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h; subst h
    intro ga la ha; dsimp only [swOp]
    exact noQHM_codeUn (la := la) ha (fun _ dst _ => by unfold bvXorFin; split_ifs <;> exact noQHM_of_all rfl)
  have hLit : InlineTblNoQHM (pqLitAllTbl w) := by
    refine .orElse ?_ (.orElse ?_ ?_)
    · intro o io h; cases o <;> simp only [atomicLitTbl, reduceCtorEq] at h
      all_goals split_ifs at h; cases h; exact noQHM_litOp w _ _
    · intro o io h; cases o <;> simp only [atomicFixedLitTbl, reduceCtorEq] at h
      all_goals split_ifs at h; cases h; exact noQHM_litOp w _ _
    · intro o io h; cases o <;> simp only [atomicBv512LitTbl, reduceCtorEq] at h
      split_ifs at h; cases h; exact noQHM_litOp w _ _
  have hPlain : InlineTblNoQHM (atomicPlainTbl 0 Empty w) := by
    intro o io h; cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro ga la ha
    all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => by
      try (unfold btpFin; split_ifs)
      all_goals exact noQHM_of_all rfl)
  have hWCE : InlineTblNoQHM (atomicWordConvExtraTbl 0 Empty w) := by
    intro o io h; cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq] at h
    · cases h; intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · cases h; intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · split_ifs at h; cases h; exact noQHM_litOp w _ _
  have hT0 : InlineTblNoQHM (pqMFTbl0 w) :=
    ((noQHM_blobEqTbl w _).orElse (hWord.orElse (hScal.orElse (noQHM_blobEqTbl w _)))).orElse
      (hSW.orElse (hCSC.orElse hXor))
  have hTX : InlineTblNoQHM (pqMFTblX w) :=
    ((by noqhm_tbl atomicFinValTbl : InlineTblNoQHM (atomicFinValTbl 0 Empty w)).orElse
      ((by noqhm_tbl atomicConvTbl : InlineTblNoQHM (atomicConvTbl 0 Empty w)).orElse
        ((by noqhm_tbl atomicBeConvTbl : InlineTblNoQHM (atomicBeConvTbl 0 Empty w)).orElse
          ((by noqhm_tbl atomicKeySerTbl : InlineTblNoQHM (atomicKeySerTbl 0 Empty w)).orElse
            ((by noqhm_tbl atomicKeyDeserTbl : InlineTblNoQHM (atomicKeyDeserTbl 0 Empty w)).orElse
              ((by noqhm_tbl atomicSplitWhisperTbl : InlineTblNoQHM (atomicSplitWhisperTbl 0 Empty w)).orElse
                (hPlain.orElse (by noqhm_tbl atomicWrapWhisperTbl : InlineTblNoQHM (atomicWrapWhisperTbl 0 Empty w))))))))).orElse
      ((by noqhm_tbl atomicBytesTbl : InlineTblNoQHM (atomicBytesTbl 0 Empty w)).orElse
        ((by noqhm_tbl atomicBytesLtTbl : InlineTblNoQHM (atomicBytesLtTbl 0 Empty w)).orElse
          ((by noqhm_tbl atomicDeconvTbl : InlineTblNoQHM (atomicDeconvTbl 0 Empty w)).orElse
            ((by noqhm_tbl atomicVarintTbl : InlineTblNoQHM (atomicVarintTbl 0 Empty w)).orElse
              (hWCE.orElse (by noqhm_tbl atomicBytesAppendTbl : InlineTblNoQHM (atomicBytesAppendTbl 0 Empty w)))))))
  exact (hT0.orElse hLit).orElse hTX

private theorem noQHM_pkParse (w o : Nat) : NoQHM (pkParse w o) := by
  unfold pkParse pkLoop pkBody pkBodyCore pkInBounds; noqhm_go

private theorem noQHM_wrapPreKeyFin (w C dst o : Nat) : NoQHM (wrapPreKeyFin w C dst o) := by
  unfold wrapPreKeyFin nonEmptyPreKey
  refine noQHM_append (noQHM_of_all rfl) (noQHM_iteCode _ _ ?_ (noQHM_of_all rfl))
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append
      (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl))
      (by unfold segEk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (by unfold segIk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
      (by unfold segKemCt; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (noQHM_of_all rfl)

private theorem noQHM_parsePreKeyFin (w dst o : Nat) : NoQHM (parsePreKeyFin w dst o) := by
  unfold parsePreKeyFin parsePreKeyOut parsePreKeySome
  refine noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
    (noQHM_append (noQHM_of_all rfl) (noQHM_iteCode _ _ (noQHM_of_all rfl) (by noqhm_go)))

theorem noQHM_pqAuthMFTbl (w : Nat) : InlineTblNoQHM (pqAuthMFTbl w) := by
  refine (noQHM_pqMFTbl w).orElse <|
    (by noqhm_tbl atomicSpqrAssembleTbl : InlineTblNoQHM (atomicSpqrAssembleTbl 0 Empty w)).orElse
      (InlineTblNoQHM.orElse ?_ (InlineTblNoQHM.orElse ?_ (InlineTblNoQHM.orElse ?_ ?_)))
  · intro o io h; cases o <;> simp only [atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h; subst h
    intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => by
      unfold spqrPreambleFin spqrParseNonEmpty spqrInnerIte spqrValidTail; noqhm_go)
  · intro o io h; cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h; subst h
    intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_wrapPreKeyFin w _ _ _)
  · intro o io h; cases o <;> simp only [atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h; subst h
    intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => by
      unfold wireInnerFin; exact noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
  · intro o io h; cases o <;> simp only [atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h; subst h
    intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_parsePreKeyFin w _ _)

/-- Every expression compiled with `inlineE t` (for any `InlineTblNoQHM t`) is `NoQHM`. -/
theorem compileExpr_inlineE_noQHM {S : Sig} {O : Ops S} (w : Nat) (t : InlineTbl O)
    (ht : InlineTblNoQHM t) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u),
      GenNoQHM (compileExpr w (inlineE t) e) := by
  intro Γ u e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro offs dst o; exact noQHM_of_all rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro offs dst o; dsimp only [compileExpr, codeUn]; exact noQHM_append (ih _ _ _) (noQHM_of_all rfl)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      intro offs dst o; dsimp only [compileExpr, codeBin]
      exact noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (noQHM_of_all rfl)
  | tset _ _ _ iha ihb ihc =>
      intro offs dst o; dsimp only [compileExpr, codeTern]
      exact noQHM_append (noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (ihc _ _ _)) (noQHM_of_all rfl)
  | ite _ _ _ ihc iha ihb =>
      intro offs dst o; dsimp only [compileExpr, codeIte]; noqhm_go
      · exact ihc _ _ _
      · exact ihb _ _ _
      · exact iha _ _ _
  | letE _ _ ihx ihb =>
      intro offs dst o; dsimp only [compileExpr, codeLet]; noqhm_go
      · exact ihx _ _ _
      · exact ihb _ _ _
  | caseOpt _ _ _ ihe ihn ihs =>
      intro offs dst o; dsimp only [compileExpr, codeCaseOpt]; noqhm_go
      · exact ihe _ _ _
      · exact ihn _ _ _
      · exact ihs _ _ _
  | caseSum _ _ _ ihe ihl ihr =>
      intro offs dst o; dsimp only [compileExpr, codeCaseSum]; noqhm_go
      · exact ihe _ _ _
      · exact ihl _ _ _
      · exact ihr _ _ _
  | findB _ _ _ ihl ihq =>
      intro offs dst o; dsimp only [compileExpr, codeFindB]; noqhm_go
      · exact ihl _ _ _
      · exact ihq _ _ _
  | anyB _ _ _ ihl ihq =>
      intro offs dst o; dsimp only [compileExpr, codeAnyB, codeFindB]; noqhm_go
      · exact ihl _ _ _
      · exact ihq _ _ _
  | mapB _ _ _ ihl ihf =>
      intro offs dst o; dsimp only [compileExpr, codeMapB]; noqhm_go
      · exact ihl _ _ _
      · exact ihf _ _ _
  | foldrB _ _ _ _ ihl ihz ihf =>
      intro offs dst o; dsimp only [compileExpr, codeFoldrB]; noqhm_go
      · exact ihz _ _ _
      · exact ihl _ _ _
      · exact ihf _ _ _
  | op o a iha =>
      change GenNoQHM ((inlineE t).op o (compileExpr w (inlineE t) a) _)
      unfold inlineE withInlineE; dsimp only
      cases hto : t o with
      | some io => exact ht o io hto _ _ iha
      | none => exact iha

theorem compileExpr_pqEMF_noQHM (w : Nat) {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ u) : GenNoQHM (compileExpr w (pqEMF w) e) :=
  compileExpr_inlineE_noQHM w (pqMFTbl w) (noQHM_pqMFTbl w) e

theorem compileExpr_pqAuthEMF_noQHM (w : Nat) {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ u) : GenNoQHM (compileExpr w (pqAuthEMF w) e) :=
  compileExpr_inlineE_noQHM w (pqAuthMFTbl w) (noQHM_pqAuthMFTbl w) e

/-! ## §3. `NoQHM` for Native Deserializers, Serializers, Query Codecs, & `PqPhaseCodec` -/

private theorem noQHM_navCode (π : List Bool) : NoQHM (navCode π) := by
  have hS : ∀ π', NoQHM (navSteps π') := by
    intro π'; induction π' with
    | nil => exact noQHM_nil
    | cons b bs ih =>
        simp only [navSteps, List.flatMap_cons]
        exact noQHM_append (by cases b <;> exact noQHM_of_all rfl) ih
  exact noQHM_cons rfl (hS π)

private theorem noQHM_iteC (cnd : RAMCond numRegs) (o : Nat)
    {E T : Nat → List (RAMInstr numRegs)} (hE : ∀ o', NoQHM (E o')) (hT : ∀ o', NoQHM (T o')) :
    NoQHM (iteC cnd o E T) := by
  unfold iteC; exact noQHM_cons rfl (noQHM_append (hE _) (noQHM_cons rfl (hT _)))

private theorem noQHM_loopC (cnd : RAMCond numRegs) (o : Nat)
    {B : Nat → List (RAMInstr numRegs)} (hB : ∀ o', NoQHM (B o')) :
    NoQHM (loopC cnd o B) := by
  unfold loopC; exact noQHM_cons rfl (noQHM_append (hB _) (noQHM_of_all rfl))

private theorem noQHM_cpFrame : ∀ (fr : Frame) (o : Nat), NoQHM (cpFrame fr o)
  | .fixed _, _ => noQHM_cons rfl (noQHM_of_all rfl)
  | .listFixed _, o => by
      unfold cpFrame
      exact noQHM_append (noQHM_of_all rfl) (noQHM_loopC _ _ (fun _ => by noqhm_go))
  | .seq f g, o => by unfold cpFrame; exact noQHM_append (noQHM_cpFrame f o) (noQHM_cpFrame g _)

mutual

theorem noQHM_ndes {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat), NoQHM ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => noQHM_of_all rfl
  | _, .base _ fr, _, o => noQHM_append (noQHM_cons rfl (noQHM_append (noQHM_cpFrame fr _) (noQHM_of_all rfl))) (noQHM_of_all rfl)
  | _, .opt L, h, o => by
      change NoQHM (ndesOptCode (ndes w enc hw L h) o); unfold ndesOptCode
      exact noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h _) (fun _ => noQHM_of_all rfl))
  | _, .sum L M, h, o => by
      change NoQHM (ndesSumCode (ndes w enc hw L h.1) (ndes w enc hw M h.2) o); unfold ndesSumCode
      exact noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ndes w enc hw M h.2 _)
          (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h.1 _))
  | _, .prod L M, h, o => by
      change NoQHM ((ndesProd (ndes w enc hw L h.1) (ndes w enc hw M h.2)).code o)
      dsimp only [ndesProd]; noqhm_go
      · exact noQHM_ndes w enc hw L h.1 _
      · exact noQHM_ndes w enc hw M h.2 _
  | _, .list L, h, o => by
      change NoQHM (ndesListCode (ndes w enc hw L h) o); unfold ndesListCode
      noqhm_go; exact noQHM_ndes w enc hw L h _
  | _, .tag T, h, o => by
      change NoQHM (ndesTagCode (ntag w enc hw T h.2) o); unfold ndesTagCode
      noqhm_go; exact noQHM_ntag w enc hw T h.2 _

theorem noQHM_ntag {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : Nat), NoQHM ((ntag w enc hw T hT).code o)
  | _, .one L, h, o => noQHM_ndes w enc hw L h o
  | _, .cons L T, h, o => by
      change NoQHM (ntagConsCode (ndes w enc hw L h.1) (ntag w enc hw T h.2) o); unfold ntagConsCode
      exact noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ntag w enc hw T h.2 _)
        (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h.1 _)

end

theorem noQHM_nwCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) (hD : ∀ o, NoQHM (D.code o))
    (inp off dstR : Fin numRegs) (o : Nat) : NoQHM (nwCode D inp off dstR o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hD _) (noQHM_of_all rfl))

theorem noQHM_ndesPhaseCode {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) :
    NoQHM (ndesPhaseCode w enc hw L hL o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_nwCode _ (noQHM_ndes w enc hw L hL) _ _ _ _)

private theorem noQHM_wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) : NoQHM (wrConst lenR b o) := by
  unfold wrConst; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeq (lenR : Fin numRegs) : ∀ (bs : List Bool) (o : Nat), NoQHM (wrConstSeq lenR bs o)
  | [], _ => noQHM_nil
  | b :: bs, o => noQHM_append (noQHM_wrConst lenR b o) (noQHM_wrConstSeq lenR bs (o + 12))

/-- `NoQHM` predicate on an `NSerI`. -/
@[expose] def NSerNoQHM {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : NSerI w enc lenR t π) : Prop :=
  ∀ o, NoQHM (S0.code o)

theorem noQHM_nserUnit {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (π : List Bool) :
    NSerNoQHM (nserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) := fun _ => noQHM_nil

theorem noQHM_nserBool {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerNoQHM (nserBool (S := S) (w := w) (enc := enc) h13 π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserNat {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerNoQHM (nserNat (S := S) (w := w) (enc := enc) h13 π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserBase {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    NSerNoQHM (nserBase (S := S) (w := w) (enc := enc) h13 b π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserProd {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserProd h13 A B) :=
  fun o => noQHM_append (hA o) (hB _)

theorem noQHM_nserOpt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} (hA : NSerNoQHM A) : NSerNoQHM (nserOpt h13 A) :=
  fun _ => noQHM_append (noQHM_navCode π)
    (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hA _))
      (fun _ => noQHM_wrConst lenR false _))

theorem noQHM_nserSum {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserSum h13 A B) :=
  fun _ => noQHM_append (noQHM_navCode π)
    (noQHM_cons rfl (noQHM_iteC _ _
      (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hB _))
      (fun _ => noQHM_append (noQHM_wrConst lenR false _) (hA _))))

theorem noQHM_nserPrefixed {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : NSerI w enc lenR t π} (hA : NSerNoQHM A) : NSerNoQHM (nserPrefixed h13 pre A) :=
  fun o => noQHM_append (noQHM_wrConstSeq lenR pre o) (hA _)

theorem noQHM_nserConst {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S) (bs : List Bool) (π : List Bool) :
    NSerNoQHM (nserConst (S := S) (w := w) (enc := enc) h13 t bs π) :=
  fun o => noQHM_wrConstSeq lenR bs o

theorem noQHM_nserBranch {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserBranch h13 A B) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_iteC _ _ hB hA))

theorem noQHM_flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t) (π : List Bool), NSerNoQHM (flatSer (w := w) h13 t ht π)
  | .base b, _, π => noQHM_nserBase h13 b π
  | .unit, _, π => noQHM_nserUnit π
  | .bool, _, π => noQHM_nserBool h13 π
  | .nat, _, π => noQHM_nserNat h13 π
  | .opt t, h, _ => noQHM_nserOpt h13 (noQHM_flatSer h13 t h _)
  | .prod t u, h, _ => noQHM_nserProd h13 (noQHM_flatSer h13 t h.1 _) (noQHM_flatSer h13 u h.2 _)
  | .sum t u, h, _ => noQHM_nserSum h13 (noQHM_flatSer h13 t h.1 _) (noQHM_flatSer h13 u h.2 _)
  | .list _, h, _ | .tbl _, h, _ => h.elim

theorem noQHM_idxFlatArm (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool) :
    NSerNoQHM (idxFlatArm w idx t ht (π := π)) :=
  noQHM_nserPrefixed regLen_ge13 _ (noQHM_flatSer regLen_ge13 t ht π)

theorem noQHM_unitSer (w : Nat) (π : List Bool := []) : NSerNoQHM (unitSer w π) :=
  noQHM_flatSer regLen_ge13 .unit trivial π

theorem noQHM_boolSer (w : Nat) (π : List Bool := []) : NSerNoQHM (boolSer w π) :=
  noQHM_flatSer regLen_ge13 .bool trivial π

theorem noQHM_pbSer (w : Nat) (k : ℕ+) (π : List Bool := []) : NSerNoQHM (pbSer w k π) :=
  noQHM_flatSer regLen_ge13 (PB k) trivial π

theorem noQHM_pbPairSer (w : Nat) (a b : ℕ+) (π : List Bool := []) : NSerNoQHM (pbPairSer w a b π) :=
  noQHM_flatSer regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π

theorem noQHM_pbTripleSer (w : Nat) (a b c : ℕ+) (π : List Bool := []) :
    NSerNoQHM (pbTripleSer w a b c π) :=
  noQHM_flatSer regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π

theorem noQHM_keyIndRSer (w : Nat) (π : List Bool := []) : NSerNoQHM (keyIndRSer w π) := by
  unfold keyIndRSer
  repeat (first | refine noQHM_nserBranch regLen_ge13 ?_ ?_ | exact noQHM_idxFlatArm _ _ _ _ _ | exact noQHM_nserConst regLen_ge13 _ _ _)

theorem noQHM_authRSer (w : Nat) (π : List Bool := []) : NSerNoQHM (authRSer w π) := by
  unfold authRSer
  repeat (first | refine noQHM_nserBranch regLen_ge13 ?_ ?_ | exact noQHM_idxFlatArm _ _ _ _ _ | exact noQHM_nserConst regLen_ge13 _ _ _)

theorem noQHM_preSumSer {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {rt ch : Ty S} {rSer : NSerI w enc _ rt [true]} {chSer : NSerI w enc _ ch [true]}
    (hr : NSerNoQHM rSer) (hc : NSerNoQHM chSer) : NSerNoQHM (preSumSer rSer chSer) :=
  noQHM_nserSum _ hr hc

theorem noQHM_nwSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {S0 : NSerI w enc lenR t []} (hS : NSerNoQHM S0)
    (src : Fin numRegs) (o : Nat) : NoQHM (nwSerCode S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hS _) (noQHM_of_all rfl))

theorem noQHM_natSerSuf {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {S0 : NSerI w enc _ t []} (hS : NSerNoQHM S0) (o : Nat) :
    NoQHM (natSerSuf S0 o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode hS _ _)

private theorem noQHM_effSalt32Ser {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hw6 : 6 ≤ w) (s : ℕ+) : NSerNoQHM (effSalt32Ser h13 hw6 s) := by
  have hCp : ∀ m o, NoQHM (cpOutK lenR m o) := by
    intro m; induction m with | zero => exact fun _ => noQHM_nil | succ m ih => exact fun o => noQHM_append (noQHM_of_all rfl) (ih _)
  have hWr : ∀ m o, NoQHM (wrZeroK lenR m o) := by
    intro m; induction m with | zero => exact fun _ => noQHM_nil | succ m ih => exact fun o => noQHM_append (noQHM_wrConst lenR false o) (ih _)
  intro o; change NoQHM (effSaltCode lenR o); unfold effSaltCode effSaltInit effSaltBody
  refine noQHM_append (noQHM_cons rfl (noQHM_append (noQHM_iteC _ _ (fun _ => ?_) (fun _ => noQHM_of_all rfl)) (noQHM_of_all rfl)))
    (noQHM_loopC _ _ (fun _ => noQHM_append (noQHM_iteC _ _ (fun _ => ?_) (fun _ => hWr 8 _)) (noQHM_of_all rfl)))
  · exact noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
      (noQHM_iteC _ _ (fun _ => noQHM_nil) (fun _ => noQHM_of_all rfl)))
  · exact noQHM_append (hCp 8 _) (noQHM_append (noQHM_of_all rfl)
      (noQHM_iteC _ _ (fun _ => noQHM_nil) (fun _ => noQHM_of_all rfl)))

/-- `NoQHM` for all query serializers of a `PqIfaceQuerySer`. -/
@[expose] def QuerySerNoQHM {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w) : Prop :=
  ∀ g, NSerNoQHM (Sr.ser g)

theorem noQHM_querySerReSamp {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} {Sr : PqIfaceQuerySer B w} (hSr : QuerySerNoQHM Sr)
    (f : SampFn I) : QuerySerNoQHM (querySerReSamp Sr f) := hSr

theorem noQHM_pqAuthPrimQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqAuthPrimQuerySer hw) :=
  fun g => by cases g <;> exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)

theorem noQHM_pqAuthSigDdhQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqAuthSigDdhQuerySer hw) := by
  rintro (t | (m | u))
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_nserBase regQ_ge_13 _ _)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)

theorem noQHM_pqPrfMkQuerySer {w : Nat} (hw6 : 6 ≤ w) : QuerySerNoQHM (pqPrfMkQuerySer hw6) := by
  rintro (t | s)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer (by omega) t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_effSalt32Ser regQ_ge_13 hw6 s)

theorem noQHM_pqPrfHmacQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqPrfHmacQuerySer hw) := by
  rintro (t | m)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_nserBase regQ_ge_13 _ _)

/-- `NoQHM` for both `pre` and `suf` of a `PhaseCode`. -/
@[expose] def PhaseCodeNoQHM (pc : PhaseCode) : Prop := NoQHM pc.pre ∧ NoQHM pc.suf

theorem noQHM_natInitPC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB HB room xMax lB tD tS : Nat) {Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX)
    {SA : NSerI w enc _ At []} (hSA : NSerNoQHM SA) (dst : Nat := 3) :
    PhaseCodeNoQHM (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) :=
  ⟨noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_ndesPhaseCode w enc hw LX hLX 1) (noQHM_of_all rfl)),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSA _)⟩

theorem noQHM_natHandlePC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    {SR : NSerI w enc _ Rt []} (hSR : NSerNoQHM SR) (dst : Nat := 3) :
    PhaseCodeNoQHM (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LQ hLQ 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSR _)⟩

theorem noQHM_natFinishPC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    {SO : NSerI w enc _ Ot []} (hSO : NSerNoQHM SO) (dst : Nat := 3) :
    PhaseCodeNoQHM (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LB hLB 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSO _)⟩

theorem noQHM_natCdPC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    {SC : NSerI w enc _ Ct []} (hSC : NSerNoQHM SC) (dst : Nat := 3) :
    PhaseCodeNoQHM (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LB hLB 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSC _)⟩

theorem noQHM_natResPC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY)
    {SR : NSerI w enc _ Rt []} (hSR : NSerNoQHM SR) (dst : Nat := 3) :
    PhaseCodeNoQHM (natResPC hw FB room xMax lB tD tS LY hLY SR dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LY hLY 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSR _)⟩

theorem noQHM_natFin2PC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    {SO : NSerI w enc _ Ot []} (hSO : NSerNoQHM SO) (dst : Nat := 3) :
    PhaseCodeNoQHM (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LBY hLBY 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf hSO _)⟩

theorem noQHM_natPrePC {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (hw : 0 < w)
    (FB room xMax lB tD tS : Nat) {Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    {rSer : NSerI w enc _ Rt [true]} {chSer : NSerI w enc _ Ct [true]}
    (hr : NSerNoQHM rSer) (hc : NSerNoQHM chSer) (dst : Nat := 3) :
    PhaseCodeNoQHM (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw LQ hLQ 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_natSerSuf (noQHM_preSumSer hr hc) _)⟩

/-! ## §4. Exact `countQuery` / `countHalt` / `countMacro` for `compileComp` and `compilePhase` -/

private theorem noQHM_unifSampCodeR {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Bs : Type} {f : Bs → S.Base} [∀ b : Bs, SampleableType (S.den (f b))]
    {w : Nat} {cost : Bs → Nat}
    (R : UnifSampRand.UnifBaseRand f w) (hI : I.smp = UnifSampRand.unifSamplersR cost R) :
    ∀ s, GenNoQHM ((unifSampCodeR R hI).gS s) := by
  have hWB : ∀ cs, NoQHM (wordsBlk cs) := fun cs => by
    induction cs with | nil => exact noQHM_nil | cons _ _ ih => exact noQHM_append (noQHM_of_all rfl) ih
  cases I; dsimp only at hI; subst hI; intro s offs dst o
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base b => dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf, randBaseBlk]; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (hWB _)) (noQHM_of_all rfl)

private def GenCounts (g : Gen) (q h : Nat) : Prop :=
  ∀ offs dst o, countQuery (g offs dst o) = q ∧ countHalt (g offs dst o) = h ∧ countMacro (g offs dst o) = 0

private theorem counts_append {r : ℕ} {p₁ p₂ : RAMProgram r} {q₁ h₁ q₂ h₂ : ℕ}
    (hp₁ : countQuery p₁ = q₁ ∧ countHalt p₁ = h₁ ∧ countMacro p₁ = 0)
    (hp₂ : countQuery p₂ = q₂ ∧ countHalt p₂ = h₂ ∧ countMacro p₂ = 0) :
    countQuery (p₁ ++ p₂) = q₁ + q₂ ∧ countHalt (p₁ ++ p₂) = h₁ + h₂ ∧ countMacro (p₁ ++ p₂) = 0 := by
  simp only [countQuery_append, countHalt_append, countMacro_append,
    hp₁.1, hp₁.2.1, hp₁.2.2, hp₂.1, hp₂.2.1, hp₂.2.2]; exact ⟨trivial, trivial, trivial⟩

private theorem counts_append_noQHM_right {r : ℕ} {p₁ p₂ : RAMProgram r} {q h : ℕ}
    (hp₁ : countQuery p₁ = q ∧ countHalt p₁ = h ∧ countMacro p₁ = 0) (hp₂ : NoQHM p₂) :
    countQuery (p₁ ++ p₂) = q ∧ countHalt (p₁ ++ p₂) = h ∧ countMacro (p₁ ++ p₂) = 0 :=
  let hc := counts_append hp₁ hp₂; ⟨by omega, by omega, hc.2.2⟩

private theorem counts_append_noQHM_left {r : ℕ} {p₁ p₂ : RAMProgram r} {q h : ℕ}
    (hp₁ : NoQHM p₁) (hp₂ : countQuery p₂ = q ∧ countHalt p₂ = h ∧ countMacro p₂ = 0) :
    countQuery (p₁ ++ p₂) = q ∧ countHalt (p₁ ++ p₂) = h ∧ countMacro (p₁ ++ p₂) = 0 :=
  let hc := counts_append hp₁ hp₂; ⟨by omega, by omega, hc.2.2⟩

local macro "counts_go" : tactic => `(tactic|
  repeat' (first
    | exact noQHM_of_all rfl
    | (apply counts_append_noQHM_right; swap; exact noQHM_of_all rfl)
    | (apply counts_append_noQHM_left; exact noQHM_of_all rfl)
    | apply counts_append))

/-- Exact `.query`/`.halt`/`.macro` instruction counts of `compileComp`. -/
theorem compileComp_counts_asm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : Nat) (t : InlineTbl O) (ht : InlineTblNoQHM t)
    (sc : SampCode I) (hsc : ∀ s, GenNoQHM (sc.gS s))
    (qc : QueryCode I)
    (hqc : ∀ g offs dst o,
      countQuery (qc.gQ g offs dst o) = 1 ∧
      countHalt (qc.gQ g offs dst o) = 1 ∧
      countMacro (qc.gQ g offs dst o) = 0) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) (offs : Slots) (dst o : Nat),
      let p := compileComp w (inlineE t) (asmExtCodeC sc qc concreteCompMapCfmCode) cm offs dst o
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm ∧ countMacro p = 0 := by
  intro Γ u cm
  change GenCounts (compileComp w (inlineE t) (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
    (compQueries cm) (compQueries cm)
  have hE : ∀ {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u),
      GenNoQHM (compileExpr w (inlineE t) e) := fun e => compileExpr_inlineE_noQHM w t ht e
  induction cm with
  | ret e => exact hE e
  | bind _ _ ihc ihk =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeLet]
      exact counts_append_noQHM_right (counts_append (ihc _ _ _) (ihk _ _ _)) (noQHM_of_all rfl)
  | ite b _ _ ihc ihd =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeIte]
      rw [Nat.add_comm (compQueries _) (compQueries _)]
      refine counts_append (counts_append_noQHM_right (counts_append_noQHM_left ?_ (ihd _ _ _)) (noQHM_of_all rfl)) (ihc _ _ _)
      noqhm_go; exact hE b _ _ _
  | caseOpt e _ _ ihn ihs =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeCaseOpt]
      counts_go
      · exact counts_append_noQHM_left (by noqhm_go; exact hE e _ _ _) (ihn _ _ _)
      · exact ihs _ _ _
  | caseSum e _ _ ihl ihr =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeCaseSum]
      counts_go
      · exact counts_append_noQHM_left (by noqhm_go; exact hE e _ _ _) (ihl _ _ _)
      · exact ihr _ _ _
  | sample s e =>
      intro offs dst o; dsimp only [compileComp, compQueries, asmExtCodeC, codePrim]
      exact counts_append_noQHM_right (counts_append_noQHM_left (hE e _ _ _) (hsc s _ _ _)) (noQHM_of_all rfl)
  | query g e =>
      intro offs dst o; dsimp only [compileComp, compQueries, asmExtCodeC, codePrim]
      exact counts_append_noQHM_right (counts_append_noQHM_left (hE e _ _ _) (hqc g _ _ _)) (noQHM_of_all rfl)
  | iter _ e _ ih =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeIter]
      counts_go; exact counts_append_noQHM_left (by noqhm_go; exact hE e _ _ _) (ih _ _ _)
  | findM _ l _ ih | anyM _ l _ ih =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeLoopM]
      counts_go; exact counts_append_noQHM_left (by noqhm_go; exact hE l _ _ _) (ih _ _ _)
  | mapM _ l _ ih =>
      intro offs dst o; dsimp only [compileComp, compQueries, asmExtCodeC, concreteCompMapCfmCode, codeMapM]
      counts_go; exact counts_append_noQHM_left (by noqhm_go; exact hE l _ _ _) (ih _ _ _)
  | consumeFirstM _ l _ mk ih =>
      intro offs dst o; dsimp only [compileComp, compQueries, asmExtCodeC, concreteCompMapCfmCode, codeConsumeFirstM]
      refine counts_append_noQHM_right (counts_append_noQHM_right ?_ (hE mk _ _ _)) (noQHM_of_all rfl)
      counts_go; exact counts_append_noQHM_left (by noqhm_go; exact hE l _ _ _) (ih _ _ _)
  | foldM _ l z _ ih =>
      intro offs dst o; dsimp only [compileComp, compQueries, codeFoldM]
      counts_go; exact counts_append_noQHM_left (by noqhm_go; exact hE l _ _ _; exact hE z _ _ _) (ih _ _ _)

private theorem compilePhase_counts_core {ιT : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {w : Nat} (hw : 0 < w)
    (t : InlineTbl pqAtomicOps) (ht : InlineTblNoQHM t)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw)
    (qc : QueryCode (reSampI I f))
    (hqc : ∀ g offs dst o, countQuery (qc.gQ g offs dst o) = 1 ∧
      countHalt (qc.gQ g offs dst o) = 1 ∧ countMacro (qc.gQ g offs dst o) = 0)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (inlineE t) (asmExtCodeC (atomicSampCodeR w hw hI) qc concreteCompMapCfmCode) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 := by
  have hb := compileComp_counts_asm w t ht (atomicSampCodeR w hw hI) (noQHM_unifSampCodeR _ hI)
    qc hqc cm pc.offs pc.dst pc.pre.length
  have hh : countQuery [RAMInstr.halt pc.ptr pc.len] = 0 ∧
      countHalt [RAMInstr.halt pc.ptr pc.len] = 1 ∧ countMacro [RAMInstr.halt pc.ptr pc.len] = 0 := ⟨rfl, rfl, rfl⟩
  have hr := counts_append (counts_append_noQHM_left hpc.1 hb) (counts_append_noQHM_left hpc.2 hh)
  exact ⟨hr.1.trans (Nat.add_zero _), hr.2.1, hr.2.2⟩

private theorem nativeQueryCode_counts {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (hw : 0 < w)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr) (cap : Nat) :
    ∀ g offs dst o,
      countQuery ((Sr.nativeQueryCode hw cap).gQ g offs dst o) = 1 ∧
      countHalt ((Sr.nativeQueryCode hw cap).gQ g offs dst o) = 1 ∧
      countMacro ((Sr.nativeQueryCode hw cap).gQ g offs dst o) = 0 := by
  intro g offs dst o; dsimp only [PqIfaceQuerySer.nativeQueryCode, codeQueryN]
  have h1 : NoQHM (QueryG.qSeg1 (offs.headD 0)) := noQHM_of_all rfl
  have h2 : NoQHM (Sr.serCode g (o + 4)) := noQHM_nwSerCode (hSr g) _ (o + 4)
  have h3 : countQuery (PqQueryCodes.pqLenGuardBlk cap (o + 4 + Sr.serLen g + 1)) = 0 ∧
      countHalt (PqQueryCodes.pqLenGuardBlk cap (o + 4 + Sr.serLen g + 1)) = 1 ∧
      countMacro (PqQueryCodes.pqLenGuardBlk cap (o + 4 + Sr.serLen g + 1)) = 0 := ⟨rfl, rfl, rfl⟩
  have h4 : NoQHM qSeg3N := noQHM_of_all rfl
  have h5 : NoQHM (B.desCode w hw g (o + 4 + Sr.serLen g + 1 + 5 + 4)) := by
    dsimp only [PqIfaceAnsBridge.desCode]; exact noQHM_nwCode _ (noQHM_ndes w sEnc hw _ _) _ _ _ _
  have h6 : NoQHM (Prims.storeSlot Phase.regX QueryG.regD dst) := noQHM_of_all rfl
  simp only [countQuery_append, countHalt_append, countMacro_append,
    h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
    h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2]
  exact ⟨rfl, rfl, rfl⟩

/-- **Exact `.query`/`.halt`/`.macro` counts for `compilePhase` with `pqEMF` + `pqECNatReSamp`.** -/
theorem compilePhase_counts_pqEMF {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqEMF w) (pqECNatReSamp w hw f hI Sr cap) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqMFTbl w) (noQHM_pqMFTbl w) f hI
    ((querySerReSamp Sr f).nativeQueryCode hw cap)
    (nativeQueryCode_counts hw _ (noQHM_querySerReSamp hSr f) cap) pc hpc cm

/-- **Exact `.query`/`.halt`/`.macro` counts for `compilePhase` with `pqEMF` + `pqECNatReSampG`.** -/
theorem compilePhase_counts_pqEMF_G {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (capG : (reSampI I f).Tag → Nat)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqEMF w) (pqECNatReSampG w hw f hI Sr capG) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqMFTbl w) (noQHM_pqMFTbl w) f hI
    (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    (fun g => nativeQueryCode_counts hw _ (noQHM_querySerReSamp hSr f) (capG g) g) pc hpc cm

/-- **Exact `.query`/`.halt`/`.macro` counts for `compilePhase` with `pqAuthEMF` + `pqECNatReSampG`.** -/
theorem compilePhase_counts_pqAuthEMF_G {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (capG : (reSampI I f).Tag → Nat)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqAuthEMF w) (pqECNatReSampG w hw f hI Sr capG) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqAuthMFTbl w) (noQHM_pqAuthMFTbl w) f hI
    (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    (fun g => nativeQueryCode_counts hw _ (noQHM_querySerReSamp hSr f) (capG g) g) pc hpc cm

end Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
