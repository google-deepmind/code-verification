/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.InterpreterBulk -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Compile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CoreLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Driver1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.StaticSafety -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.CompileBytes
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhQueryBounds
import Computational.Proofs.WordRAMVM.Stmt

/-!
# GDH 1-Stage Witness FunVM Program (`GdhWitnessProg`)

Appends the four thin 1-stage `Driver1` wrapper functions (`guardRespFn`,
`gdhWInitFn`, `gdhWHandleFn`, `gdhWFinishFn`) onto `gdhFProg`, and proves
well-formedness, register/local/step-multiplier statistics, code-fit bounds,
and a tight compiled instruction-count bound (`totalInstrs ≤ 98000`, well under
the `2 ^ 27` descriptor budget).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg

open MainSecurity (Fits)
open _root_.SignalPqxdh (Setup QueryBudget)
open Computational.Proofs.WordRAMVM.Stmt (Stmt stmtCodeLen compileFunc)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FStmt FFunc FProg FEnv OracleHandler WireSchema evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.Compile
  (progMaxLocals progStepMult progMaxOwnRegs progSumLocals
   compileFProg compileFFunc compileFFuncBody compileFStmt compileOracle
   totalInstrs_wireRTFuncs_le funcOwnRegs stmtOracleRegs wireRTIdsAt initUnitLocals
   stmtCodeLen_compileCall)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps
  (stmtCodeLen_compileIfTrue stmtCodeLen_compileWhileTrue stmtCodeLen_compileCoreScalarOp
   stmtCodeLen_straightStmt isStraightInstr)
open Computational.Proofs.WordRAMVM.FunVM.CompileBytes
  (stmtCodeLen_compileMkTuple stmtCodeLen_compileSetField stmtCodeLen_compileConstZeroBytes
   stmtCodeLen_compileConstBytesLit stmtCodeLen_compileBytesLen stmtCodeLen_compileBytesEq
   stmtCodeLen_compileBytesLt stmtCodeLen_compileBytesConcat stmtCodeLen_compileBytesSlice
   stmtCodeLen_compileBytesXor stmtCodeLen_compileBytesAt stmtCodeLen_compileBytesOfByte
   stmtCodeLen_compileRandBytes)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
  (WireRTIds compileEncSchema compileEncBranches compileDecSchema compileDecBranches
   call3Ret1 call4Ret1 call3Ret3 call4Ret3 alloc1Stmt alloc2Stmt alloc3Stmt alloc4Stmt)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase
  (totalInstrs_append totalInstrs_singleton stmtCodeLen_seq)
open Computational.Proofs.WordRAMVM.FunVM.Driver1
  (drv1Prog drv1CodecRegs drv1EntryStmt drv1EntryStmt_codeLen_le drv1Prog_size)
open Computational.Proofs.WordRAMVM.FunVM.CoreLink (bootLen)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety
  (stmtCallsLt stmtCallsLt_of_wf evalFStmt_append_prefix)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (HasAvlFns avlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (PrimSigDdhInstalled primSigDdhCryptoFns primSigDdhCryptoFns_size
   gdhInSchema gdhOutSchema primSigDdhQuerySchema primSigDdhRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
  (avlBaseId cryptoBaseId keyIndQuerySchema keyIndRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (guardRespFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg
  (GdhCfg gdhFProg gdhTailFns gdhTailFnsRaw gdhFProgCount
   gdhFProg_array_size gdhFProg_hasAvlFns gdhFProg_primSigDdhInstalled gdhFProg_wf
   idGdhInit idGdhHandle idGdhFinish
   gdhHandleInitPrinFn gdhHandleGenSPKFn gdhHandleGenOPKFn gdhHandleInitiateFn
   gdhAcceptFinishFn gdhHandleAcceptFn gdhHandleRoQueryFn gdhInitFn gdhFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase
  (gdhFProg_get_init gdhFProg_get_handle gdhFProg_get_finish)

public section

/-- Function ID of `guardRespFn` inside `gdhWitnessProg`. -/
@[expose] def idGdhGuardResp : Nat := 81

/-- Function ID of `gdhWInitFn` inside `gdhWitnessProg`. -/
@[expose] def idGdhWInit : Nat := 82

/-- Function ID of `gdhWHandleFn` inside `gdhWitnessProg`. -/
@[expose] def idGdhWHandle : Nat := 83

/-- Function ID of `gdhWFinishFn` inside `gdhWitnessProg`. -/
@[expose] def idGdhWFinish : Nat := 84

/-- Output bit-length cap for GDH (`Bytes` of length `≤ 2 ^ 14`: `9 * 16384 + 1 = 147457`). -/
@[expose] def gdhOutMaxBits : Nat := 150000

/-- 1-stage driver `init` wrapper: calls `idGdhInit` and pairs `vs` with `(0, 0)`. -/
@[expose] def gdhWInitFn : FFunc :=
  { arity := 1, nLocals := 5, body := seqList [
      .call 1 idGdhInit [0],
      .constNat 2 0,
      .constNat 3 0,
      .mkTuple 4 [2, 3],
      .mkTuple 0 [1, 4]] }

/-- 1-stage driver `handle` wrapper: checks `(mOn, mOff)` caps, calls `idGdhHandle`
    and `idGdhGuardResp`, increments the active counter, and repacks state. -/
@[expose] def gdhWHandleFn (mOnCap mOffCap : Nat) : FFunc :=
  let mkShort := seqList [
    .constUnit 8,
    .mkTag 8 0 8,
    .mkTuple 0 [0, 8]]
  { arity := 2, nLocals := 12, body := seqList [
      .getField 2 0 0,
      .getField 3 0 1,
      .getField 4 3 0,
      .getField 5 3 1,
      .getTag 6 1,
      .constNat 7 9,
      .natOp 8 .eq 6 7,
      .ifTrue 8
        (seqList [
          .constNat 7 mOffCap,
          .natOp 8 .lt 5 7,
          .ifTrue 8
            (seqList [
              .call 9 idGdhHandle [2, 1],
              .getField 2 9 0,
              .getField 10 9 1,
              .call 10 idGdhGuardResp [10],
              .constNat 7 1,
              .natOp 5 .add 5 7,
              .mkTuple 3 [4, 5],
              .mkTuple 2 [2, 3],
              .mkTuple 0 [2, 10]])
            mkShort])
        (seqList [
          .constNat 7 mOnCap,
          .natOp 8 .lt 4 7,
          .ifTrue 8
            (seqList [
              .call 9 idGdhHandle [2, 1],
              .getField 2 9 0,
              .getField 10 9 1,
              .call 10 idGdhGuardResp [10],
              .constNat 7 1,
              .natOp 4 .add 4 7,
              .mkTuple 3 [4, 5],
              .mkTuple 2 [2, 3],
              .mkTuple 0 [2, 10]])
            mkShort])] }

/-- 1-stage driver `finish` wrapper: extracts `vs` from `(vs, counters)` and calls `idGdhFinish`. -/
@[expose] def gdhWFinishFn : FFunc :=
  { arity := 2, nLocals := 5, body := seqList [
      .getField 2 0 0,
      .call 0 idGdhFinish [2, 1]] }

/-- The 4 appended wrapper functions `[guardRespFn, gdhWInitFn, gdhWHandleFn, gdhWFinishFn]`. -/
@[expose] def gdhWrapFns (b : QueryBudget) : Array FFunc :=
  #[guardRespFn, gdhWInitFn, gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total), gdhWFinishFn]

/-- Full 85-function GDH 1-stage witness program (`gdhFProg ++ gdhWrapFns`). -/
@[expose] def gdhWitnessProg (cfg : GdhCfg) (S : Setup) (b : QueryBudget) : FProg :=
  gdhFProg cfg S b ++ gdhWrapFns b

theorem gdhWitnessProg_size (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    Array.size (gdhWitnessProg cfg S b) = 85 := by
  simp [gdhWitnessProg, gdhWrapFns, gdhFProg_array_size, gdhFProgCount]

theorem gdhWitnessProg_get_lt (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {i : Nat} (hi : i < 81) :
    (gdhWitnessProg cfg S b)[i]? = (gdhFProg cfg S b)[i]? := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  simp only [gdhWitnessProg, Array.getElem?_append, hSz, hi, ↓reduceIte]

theorem gdhWitnessProg_get_guardResp (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b)[idGdhGuardResp]? = some guardRespFn := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  simp only [gdhWitnessProg, idGdhGuardResp, Array.getElem?_append, hSz,
    Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, gdhWrapFns]
  rfl

theorem gdhWitnessProg_get_wInit (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b)[idGdhWInit]? = some gdhWInitFn := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  simp only [gdhWitnessProg, idGdhWInit, Array.getElem?_append, hSz, gdhWrapFns]
  rfl

theorem gdhWitnessProg_get_wHandle (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b)[idGdhWHandle]? =
      some (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)) := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  simp only [gdhWitnessProg, idGdhWHandle, Array.getElem?_append, hSz, gdhWrapFns]
  rfl

theorem gdhWitnessProg_get_wFinish (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b)[idGdhWFinish]? = some gdhWFinishFn := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  simp only [gdhWitnessProg, idGdhWFinish, Array.getElem?_append, hSz, gdhWrapFns]
  rfl

theorem gdhWitnessProg_hasAvlFns (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    HasAvlFns (gdhWitnessProg cfg S b) avlBaseId := by
  have hBase := gdhFProg_hasAvlFns cfg S b
  intro i hi
  have hLt : avlBaseId + i < 81 := by
    change 0 + i < 81
    rw [Nat.zero_add]
    exact Nat.lt_trans hi (by decide)
  rw [gdhWitnessProg_get_lt cfg S b hLt]
  exact hBase i hi

theorem gdhWitnessProg_primSigDdhInstalled (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    PrimSigDdhInstalled cryptoBaseId (gdhWitnessProg cfg S b) := by
  have hBase := gdhFProg_primSigDdhInstalled cfg S b
  intro i hi
  have hi31 : i < 31 := by
    rw [primSigDdhCryptoFns_size] at hi
    exact hi
  have hLt : cryptoBaseId + i < 81 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi31 cryptoBaseId) (by decide)
  rw [gdhWitnessProg_get_lt cfg S b hLt]
  exact hBase i hi

end

/-! ### Private WF, Stats, and Exact Instruction-Count Helpers -/

private theorem array_getElem_eq_of_getElem? {α : Type} {a b : Array α} {i : Nat}
    (ha : i < a.size) (hb : i < b.size) (h : a[i]? = b[i]?) : a[i]'ha = b[i]'hb := by
  rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb] at h
  exact Option.some.inj h

private theorem fits_of_lt_pow64 {w k : Nat} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw)

private theorem idx_81_to_84 {i : Nat} (hGe : 81 ≤ i) (hLt : i < 85) :
    i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 := by
  cases Nat.eq_or_lt_of_le hGe with
  | inl h => exact Or.inl h.symm
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl h => exact Or.inr (Or.inl h.symm)
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl h => exact Or.inr (Or.inr (Or.inl h.symm))
      | inr h => exact Or.inr (Or.inr (Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hLt) h)))

private theorem arities_gdhWitnessProg (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b).map FFunc.arity =
      (gdhFProg cfg S b).map FFunc.arity ++ #[1, 1, 2, 2] := by
  simp only [gdhWitnessProg, gdhWrapFns, Array.map_append]
  congr 1
  simp [guardRespFn, gdhWInitFn, gdhWHandleFn, gdhWFinishFn]

private def gdhWitnessRef : FProg :=
  avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId ++
    gdhTailFnsRaw false false false false 0 0 0 0 0 0 ++
    #[guardRespFn, gdhWInitFn, gdhWHandleFn 0 0, gdhWFinishFn]

private theorem arity_init (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ((gdhWitnessProg cfg S b).map FFunc.arity)[idGdhInit]? = some 1 := by
  rw [Array.getElem?_map, gdhWitnessProg_get_lt cfg S b (by decide), gdhFProg_get_init]
  cases cfg.swapUV <;> rfl

private theorem arity_handle (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ((gdhWitnessProg cfg S b).map FFunc.arity)[idGdhHandle]? = some 2 := by
  rw [Array.getElem?_map, gdhWitnessProg_get_lt cfg S b (by decide), gdhFProg_get_handle]
  rfl

private theorem arity_finish (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ((gdhWitnessProg cfg S b).map FFunc.arity)[idGdhFinish]? = some 2 := by
  rw [Array.getElem?_map, gdhWitnessProg_get_lt cfg S b (by decide), gdhFProg_get_finish]
  rfl

private theorem arity_guardResp (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ((gdhWitnessProg cfg S b).map FFunc.arity)[idGdhGuardResp]? = some 1 := by
  rw [Array.getElem?_map, gdhWitnessProg_get_guardResp]
  rfl

private theorem stmt_wf_mono_arities {a1 a2 : Array Nat} {w nL : Nat}
    (hExt : ∀ i (_hi : i < a1.size), a2[i]? = a1[i]?) :
    ∀ {s : FStmt}, s.wf a1 w nL → s.wf a2 w nL
  | .seq s1 s2, h => by
      rw [FStmt.wf_seq] at h ⊢
      exact ⟨stmt_wf_mono_arities hExt h.1, stmt_wf_mono_arities hExt h.2⟩
  | .ifTrue _ sT sE, h => by
      rw [FStmt.wf_ifTrue] at h ⊢
      exact ⟨h.1, stmt_wf_mono_arities hExt h.2.1, stmt_wf_mono_arities hExt h.2.2⟩
  | .whileTrue _ body, h => by
      rw [FStmt.wf_whileTrue] at h ⊢
      exact ⟨h.1, stmt_wf_mono_arities hExt h.2⟩
  | .call d fnId args, h => by
      simp only [FStmt.wf, FStmt.wfMeta] at h ⊢
      rcases h with ⟨hVar, ar, hAr, hLen⟩
      refine ⟨hVar, ar, ?_, hLen⟩
      have hLt : fnId < a1.size := by
        by_contra hGe
        have hN : a1[fnId]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
        rw [hN] at hAr; cases hAr
      rw [hExt fnId hLt]; exact hAr
  | .skip, h | .mov .., h | .constUnit _, h | .constBool .., h | .constNat .., h
  | .constBytesLit .., h | .constZeroBytes .., h | .natOp .., h | .boolNot .., h
  | .mkTuple .., h | .getField .., h | .setField .., h | .mkTag .., h
  | .getTag .., h | .getPay .., h | .mkNil _, h | .mkCons .., h | .isNil .., h
  | .head .., h | .tail .., h | .bytesLen .., h | .bytesEq .., h | .bytesLt .., h
  | .bytesConcat .., h | .bytesSlice .., h | .bytesXor .., h | .bytesAt .., h
  | .bytesOfByte .., h | .randBytes .., h | .oracle .., h => h

/-- Boolean checker for `FStmt.wfMeta` on call-free, oracle-free statements with immediates `< kMax`. -/
private def stmtWfMetaNoCall (kMax : Nat) : FStmt → Bool
  | .seq s1 s2 => stmtWfMetaNoCall kMax s1 && stmtWfMetaNoCall kMax s2
  | .ifTrue _ sT sE => stmtWfMetaNoCall kMax sT && stmtWfMetaNoCall kMax sE
  | .whileTrue _ body => stmtWfMetaNoCall kMax body
  | .constNat _ n | .getField _ _ n | .setField _ _ n _ | .mkTag _ n _ | .randBytes _ n =>
      decide (n < kMax)
  | .constBytesLit _ bs => decide (bs.length < kMax)
  | .mkTuple _ args => decide (args.length < kMax)
  | .call .. | .oracle .. => false
  | _ => true

private theorem stmtWfMetaNoCall_sound {arities : Array Nat} {kMax w : Nat}
    (hK : kMax ≤ 2 ^ w) :
    ∀ (s : FStmt), stmtWfMetaNoCall kMax s = true → s.wfMeta arities w
  | .seq s1 s2 => fun h => by
      simp only [stmtWfMetaNoCall, Bool.and_eq_true] at h
      exact ⟨stmtWfMetaNoCall_sound hK s1 h.1, stmtWfMetaNoCall_sound hK s2 h.2⟩
  | .ifTrue _ sT sE => fun h => by
      simp only [stmtWfMetaNoCall, Bool.and_eq_true] at h
      exact ⟨stmtWfMetaNoCall_sound hK sT h.1, stmtWfMetaNoCall_sound hK sE h.2⟩
  | .whileTrue _ body => fun h => stmtWfMetaNoCall_sound hK body h
  | .constNat _ _ | .getField _ _ _ | .setField _ _ _ _ | .mkTag _ _ _ | .randBytes _ _ =>
      fun h => Nat.lt_of_lt_of_le (of_decide_eq_true h) hK
  | .constBytesLit _ _ => fun h => Nat.lt_of_lt_of_le (of_decide_eq_true h) hK
  | .mkTuple _ _ => fun h => Nat.lt_of_lt_of_le (of_decide_eq_true h) hK
  | .call .. | .oracle .. => fun h => by cases h
  | .skip | .mov .. | .constUnit _ | .constBool .. | .constZeroBytes ..
  | .natOp .. | .boolNot .. | .getTag .. | .getPay .. | .mkNil _
  | .mkCons .. | .isNil .. | .head .. | .tail .. | .bytesLen ..
  | .bytesEq .. | .bytesLt .. | .bytesConcat .. | .bytesSlice ..
  | .bytesXor .. | .bytesAt .. | .bytesOfByte .. => fun _ => trivial

private theorem guardRespFn_wf {arities : Array Nat} {w : Nat} (hw : 64 ≤ w) :
    guardRespFn.wf arities w := by
  have hK : 65536 ≤ 2 ^ w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨by decide, by decide, fits_of_lt_pow64 hw (by decide),
    by decide, stmtWfMetaNoCall_sound hK guardRespFn.body (by decide)⟩

private theorem gdhWInitFn_wf {arities : Array Nat} {w : Nat} (hw : 64 ≤ w)
    (hAr78 : arities[idGdhInit]? = some 1) :
    gdhWInitFn.wf arities w := by
  have h0 : Fits w 0 := fits_of_lt_pow64 hw (by decide)
  have h2 : Fits w 2 := fits_of_lt_pow64 hw (by decide)
  refine ⟨by decide, by decide, fits_of_lt_pow64 hw (by decide), by decide, ?_⟩
  simp only [gdhWInitFn, seqList, FStmt.wfMeta, hAr78]
  exact ⟨⟨1, rfl, rfl⟩, h0, h0, h2, h2⟩

private theorem gdhWFinishFn_wf {arities : Array Nat} {w : Nat} (hw : 64 ≤ w)
    (hAr80 : arities[idGdhFinish]? = some 2) :
    gdhWFinishFn.wf arities w := by
  have h0 : Fits w 0 := fits_of_lt_pow64 hw (by decide)
  refine ⟨by decide, by decide, fits_of_lt_pow64 hw (by decide), by decide, ?_⟩
  simp only [gdhWFinishFn, seqList, FStmt.wfMeta, hAr80]
  exact ⟨h0, ⟨2, rfl, rfl⟩⟩

private theorem gdhWHandleFn_wf {arities : Array Nat} {w mOnCap mOffCap : Nat} (hw : 64 ≤ w)
    (hOn : Fits w mOnCap) (hOff : Fits w mOffCap)
    (hAr79 : arities[idGdhHandle]? = some 2)
    (hAr81 : arities[idGdhGuardResp]? = some 1) :
    (gdhWHandleFn mOnCap mOffCap).wf arities w := by
  have h0 : Fits w 0 := fits_of_lt_pow64 hw (by decide)
  have h1 : Fits w 1 := fits_of_lt_pow64 hw (by decide)
  have h2 : Fits w 2 := fits_of_lt_pow64 hw (by decide)
  have h9 : Fits w 9 := fits_of_lt_pow64 hw (by decide)
  have hMaxV : (gdhWHandleFn mOnCap mOffCap).body.maxVar ≤ 12 := by
    have hEq : (gdhWHandleFn mOnCap mOffCap).body.maxVar = (gdhWHandleFn 0 0).body.maxVar := (rfl)
    rw [hEq]; decide
  refine ⟨show 1 ≤ 12 by decide, show 2 ≤ 12 by decide,
    fits_of_lt_pow64 hw (show 12 < 2 ^ 64 by decide), hMaxV, ?_⟩
  simp only [gdhWHandleFn, seqList, FStmt.wfMeta, hAr79, hAr81]
  exact ⟨h0, h1, h0, h1, trivial, h9, trivial,
    ⟨hOff, trivial,
      ⟨⟨2, rfl, rfl⟩, h0, h1, ⟨1, rfl, rfl⟩, h1, trivial, h2, h2, h2⟩,
      ⟨trivial, h0, h2⟩⟩,
    ⟨hOn, trivial,
      ⟨⟨2, rfl, rfl⟩, h0, h1, ⟨1, rfl, rfl⟩, h1, trivial, h2, h2, h2⟩,
      ⟨trivial, h0, h2⟩⟩⟩

public section

theorem gdhWitnessProg_wf {w : Nat} (hw : 64 ≤ w)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) :
    FProg.wf w (gdhWitnessProg cfg S b) := by
  have hBase := (gdhFProg_wf hw cfg S b hQ).2
  have hSzBase : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  have hSzW : Array.size (gdhWitnessProg cfg S b) = 85 := gdhWitnessProg_size cfg S b
  have hGetLt : ∀ {i : Nat}, i < 81 → (gdhWitnessProg cfg S b)[i]? = (gdhFProg cfg S b)[i]? :=
    fun h => gdhWitnessProg_get_lt cfg S b h
  have hAr := arities_gdhWitnessProg cfg S b
  have h81 : (gdhWitnessProg cfg S b)[81]? = some guardRespFn := gdhWitnessProg_get_guardResp cfg S b
  have h82 : (gdhWitnessProg cfg S b)[82]? = some gdhWInitFn := gdhWitnessProg_get_wInit cfg S b
  have h83 : (gdhWitnessProg cfg S b)[83]? =
      some (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)) :=
    gdhWitnessProg_get_wHandle cfg S b
  have h84 : (gdhWitnessProg cfg S b)[84]? = some gdhWFinishFn := gdhWitnessProg_get_wFinish cfg S b
  have hAr78 := arity_init cfg S b
  have hAr79 := arity_handle cfg S b
  have hAr80 := arity_finish cfg S b
  have hAr81 := arity_guardResp cfg S b
  have hOn : Fits w (min b.q_on b.q_total) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  have hOff : Fits w (min b.q_ro b.q_total) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  revert hBase hSzBase hSzW hGetLt hAr h81 h82 h83 h84 hAr78 hAr79 hAr80 hAr81
  generalize gdhWitnessProg cfg S b = pW
  generalize gdhFProg cfg S b = pF
  intro hBase hSzBase hSzW hGetLt hAr h81 h82 h83 h84 hAr78 hAr79 hAr80 hAr81
  refine ⟨fits_of_lt_pow64 hw (by rw [hSzW]; decide), ?_⟩
  intro i hi
  have hi85 : i < 85 := by rw [← hSzW]; exact hi
  by_cases hLt : i < 81
  · have hiF : i < Array.size pF := by rw [hSzBase]; exact hLt
    have hEq : pW[i]'hi = pF[i]'hiF := array_getElem_eq_of_getElem? hi hiF (hGetLt hLt)
    rw [hEq]
    have hFi := hBase i hiF
    refine ⟨hFi.1, hFi.2.1, hFi.2.2.1, stmt_wf_mono_arities (fun j hj => ?_) hFi.2.2.2⟩
    simp only [hAr, Array.getElem?_append, hj, ↓reduceIte]
  · rcases idx_81_to_84 (Nat.le_of_not_lt hLt) hi85 with rfl | rfl | rfl | rfl
    · rw [Array.getElem?_eq_getElem hi] at h81; rw [Option.some.inj h81]; exact guardRespFn_wf hw
    · rw [Array.getElem?_eq_getElem hi] at h82; rw [Option.some.inj h82]; exact gdhWInitFn_wf hw hAr78
    · rw [Array.getElem?_eq_getElem hi] at h83; rw [Option.some.inj h83]
      exact gdhWHandleFn_wf hw hOn hOff hAr79 hAr81
    · rw [Array.getElem?_eq_getElem hi] at h84; rw [Option.some.inj h84]; exact gdhWFinishFn_wf hw hAr80

theorem evalFStmt_gdhWitnessProg_prefix {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (fuel : Nat) (s : FStmt) (env : FEnv) (hs : stmtCallsLt 81 s = true) :
    evalFStmt oracleSem (gdhWitnessProg cfg S b) fuel s env =
      evalFStmt oracleSem (gdhFProg cfg S b) fuel s env := by
  have hSz : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  have hFits : Fits (max 64 (b.q_total + 2)) (b.q_total + 1) := by
    have hLt : b.q_total + 1 < max 64 (b.q_total + 2) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    exact Nat.lt_trans hLt (Nat.lt_pow_self (by decide))
  have hWF := (gdhFProg_wf (Nat.le_max_left 64 (b.q_total + 2)) cfg S b hFits).2
  refine evalFStmt_append_prefix oracleSem (fun i hi => ?_) fuel s env (by rw [hSz]; exact hs)
  have hArSz : ((gdhFProg cfg S b).map FFunc.arity).size = Array.size (gdhFProg cfg S b) :=
    Array.size_map
  have hC := stmtCallsLt_of_wf (hWF i hi).2.2.2
  rw [hArSz] at hC
  exact hC

end

/-! ### Private Helpers for Exact Program Stats -/

private theorem foldl_map_eq {α β γ : Type} (g : α → γ) (f : β → γ → β) (init : β) (a : Array α) :
    Array.foldl (fun acc x => f acc (g x)) init a = Array.foldl f init (a.map g) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]

private theorem nLocals_initPrin (f : Bool) (k : Nat) :
    (gdhHandleInitPrinFn f k).nLocals = (gdhHandleInitPrinFn false 0).nLocals := by cases f <;> rfl
private theorem nLocals_genSpk (k : Nat) :
    (gdhHandleGenSPKFn k).nLocals = (gdhHandleGenSPKFn 0).nLocals := rfl
private theorem nLocals_genOpk (f : Bool) (k : Nat) :
    (gdhHandleGenOPKFn f k).nLocals = (gdhHandleGenOPKFn false 0).nLocals := by cases f <;> rfl
private theorem nLocals_initiate (f1 f2 : Bool) (k : Nat) :
    (gdhHandleInitiateFn f1 f2 k).nLocals = (gdhHandleInitiateFn false false 0).nLocals := by
  cases f1 <;> cases f2 <;> rfl
private theorem nLocals_acceptFinish (f : Bool) :
    (gdhAcceptFinishFn f).nLocals = (gdhAcceptFinishFn false).nLocals := by cases f <;> rfl
private theorem nLocals_accept (f : Bool) :
    (gdhHandleAcceptFn f).nLocals = (gdhHandleAcceptFn false).nLocals := by cases f <;> rfl
private theorem nLocals_roQuery (m : Nat) :
    (gdhHandleRoQueryFn m).nLocals = (gdhHandleRoQueryFn 0).nLocals := rfl
private theorem nLocals_init (f : Bool) (s : Nat) :
    (gdhInitFn f s).nLocals = (gdhInitFn false 0).nLocals := by cases f <;> rfl
private theorem nLocals_finish (m : Nat) :
    (gdhFinishFn m).nLocals = (gdhFinishFn 0).nLocals := rfl

private theorem gdhTailFns_nLocals_eq (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhTailFns cfg S b).map FFunc.nLocals =
      (gdhTailFnsRaw false false false false 0 0 0 0 0 0).map FFunc.nLocals := by
  apply Array.ext'
  rw [Array.toList_map, Array.toList_map]
  unfold gdhTailFns gdhTailFnsRaw
  simp only [List.map_cons, List.map_nil,
    nLocals_initPrin, nLocals_genSpk, nLocals_genOpk, nLocals_initiate,
    nLocals_acceptFinish, nLocals_accept, nLocals_roQuery, nLocals_init, nLocals_finish]

private theorem gdhWrapFns_nLocals_eq (b : QueryBudget) :
    (gdhWrapFns b).map FFunc.nLocals =
      (#[guardRespFn, gdhWInitFn, gdhWHandleFn 0 0, gdhWFinishFn]).map FFunc.nLocals := by
  simp [gdhWrapFns, gdhWHandleFn]

private theorem gdhWitnessProg_nLocals_eq (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    (gdhWitnessProg cfg S b).map FFunc.nLocals = gdhWitnessRef.map FFunc.nLocals := by
  unfold gdhWitnessProg gdhFProg gdhWitnessRef
  simp only [Array.map_append, gdhTailFns_nLocals_eq, gdhWrapFns_nLocals_eq]

private theorem list_foldl_split15 (f : Nat → Nat → Nat) (init : Nat) (xs : List Nat) :
    List.foldl f init xs =
      List.foldl f (List.foldl f (List.foldl f init (xs.take 15)) ((xs.drop 15).take 15))
        ((xs.drop 15).drop 15) := by
  rw [← List.foldl_append, ← List.foldl_append,
    List.take_append_drop, List.take_append_drop]

private theorem foldl_gdhWitnessRef_eq (g : FFunc → Nat) (f : Nat → Nat → Nat) (init : Nat) :
    Array.foldl f init (gdhWitnessRef.map g) =
      List.foldl f
        (List.foldl f
          (List.foldl f
            (List.foldl f init ((avlFns avlBaseId).toList.map g))
            ((primSigDdhCryptoFns cryptoBaseId).toList.map g))
          ((gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList.map g))
        ((#[guardRespFn, gdhWInitFn, gdhWHandleFn 0 0, gdhWFinishFn]).toList.map g) := by
  unfold gdhWitnessRef
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_append, Array.toList_append,
    Array.toList_append, List.map_append, List.map_append, List.map_append,
    List.foldl_append, List.foldl_append, List.foldl_append]

private theorem list_foldl_max_fn_le {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (a k : Nat), a ≤ k → (∀ x ∈ xs, g x ≤ k) →
      List.foldl (fun acc x => max acc (g x)) a xs ≤ k
  | [], _, _, ha, _ => ha
  | x :: xs, a, k, ha, hxs =>
      list_foldl_max_fn_le g xs (max a (g x)) k
        (Nat.max_le.mpr ⟨ha, hxs x (List.mem_cons_self ..)⟩)
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem listMax_append (xs ys : List Nat) :
    listMax (xs ++ ys) = max (listMax xs) (listMax ys) := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih => simp [listMax, ih, Nat.max_assoc]

private theorem list_foldl_max_eq (xs : List Nat) :
    ∀ a : Nat, List.foldl max a xs = max a (listMax xs) := by
  induction xs with
  | nil => intro a; simp [listMax]
  | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, listMax]
      rw [ih (max a x), Nat.max_assoc]

private theorem listMax_split15 (xs : List Nat) :
    listMax xs = max (listMax (xs.take 15))
      (max (listMax ((xs.drop 15).take 15)) (listMax ((xs.drop 15).drop 15))) := by
  rw [← listMax_append, ← listMax_append, List.take_append_drop, List.take_append_drop]

public section

theorem gdhWitnessProg_progMaxLocals (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progMaxLocals (gdhWitnessProg cfg S b) = 24 := by
  unfold progMaxLocals
  rw [foldl_map_eq FFunc.nLocals max, gdhWitnessProg_nLocals_eq, ← Array.foldl_toList,
    Array.toList_map, list_foldl_max_eq, Nat.zero_max]
  unfold gdhWitnessRef
  rw [Array.toList_append, Array.toList_append, Array.toList_append,
    List.map_append, List.map_append, List.map_append,
    listMax_append, listMax_append, listMax_append]
  rw [listMax_split15 ((primSigDdhCryptoFns cryptoBaseId).toList.map FFunc.nLocals)]
  rw [listMax_split15 ((gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList.map FFunc.nLocals)]
  exact (rfl)

theorem gdhWitnessProg_progStepMult (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progStepMult (gdhWitnessProg cfg S b) = 27 := by
  unfold progStepMult
  rw [gdhWitnessProg_progMaxLocals]
  exact (rfl)

theorem gdhWitnessProg_progMaxOwnRegs (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (gdhWitnessProg cfg S b) ≤ 80 := by
  unfold progMaxOwnRegs gdhWitnessProg
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append]
  have hBase : List.foldl (fun m f => max m (funcOwnRegs f)) 0 (gdhFProg cfg S b).toList ≤ 80 := by
    rw [Array.foldl_toList]
    exact GdhQueryBounds.gdhFProg_progMaxOwnRegs cfg S b
  have hWrap : ∀ f ∈ (gdhWrapFns b).toList, funcOwnRegs f ≤ 80 := by
    intro f hf
    unfold gdhWrapFns at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · decide
    · decide
    · have hW : funcOwnRegs (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)) =
          funcOwnRegs (gdhWHandleFn 0 0) := by
        have hO : stmtOracleRegs (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).body = 0 := (rfl)
        have hO0 : stmtOracleRegs (gdhWHandleFn 0 0).body = 0 := (rfl)
        unfold funcOwnRegs; rw [hO, hO0]; rfl
      rw [hW]; decide
    · decide
  exact list_foldl_max_fn_le funcOwnRegs (gdhWrapFns b).toList _ 80 hBase hWrap

theorem gdhWitnessProg_progSumLocals (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progSumLocals (gdhWitnessProg cfg S b) = 861 := by
  unfold progSumLocals
  rw [foldl_map_eq FFunc.nLocals (· + ·), gdhWitnessProg_nLocals_eq, foldl_gdhWitnessRef_eq]
  rw [list_foldl_split15 (· + ·) _ ((primSigDdhCryptoFns cryptoBaseId).toList.map FFunc.nLocals)]
  rw [list_foldl_split15 (· + ·) _ ((gdhTailFnsRaw false false false false 0 0 0 0 0 0).toList.map FFunc.nLocals)]
  exact (rfl)

theorem gdhWitnessProg_codeFit {w : Nat} (hw : 64 ≤ w)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    ∀ i (hi : i < Array.size (gdhWitnessProg cfg S b)),
      Fits w ((gdhWitnessProg cfg S b)[i].nLocals + 50 * (gdhWitnessProg cfg S b)[i].body.size + 1) := by
  have hSzBase : Array.size (gdhFProg cfg S b) = 81 := gdhFProg_array_size cfg S b
  have hSzW : Array.size (gdhWitnessProg cfg S b) = 85 := gdhWitnessProg_size cfg S b
  have hGetLt : ∀ {i : Nat}, i < 81 → (gdhWitnessProg cfg S b)[i]? = (gdhFProg cfg S b)[i]? :=
    fun h => gdhWitnessProg_get_lt cfg S b h
  have hStatsF : ∀ {i : Nat} {f : FFunc}, (gdhFProg cfg S b)[i]? = some f →
      f.nLocals ≤ 29 ∧ f.body.size ≤ 512 := fun h =>
    let s := GdhProg.gdhFProg_fn_stats cfg S b h; ⟨s.1, s.2.2⟩
  have h81 : (gdhWitnessProg cfg S b)[81]? = some guardRespFn := gdhWitnessProg_get_guardResp cfg S b
  have h82 : (gdhWitnessProg cfg S b)[82]? = some gdhWInitFn := gdhWitnessProg_get_wInit cfg S b
  have h83 : (gdhWitnessProg cfg S b)[83]? =
      some (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)) :=
    gdhWitnessProg_get_wHandle cfg S b
  have h84 : (gdhWitnessProg cfg S b)[84]? = some gdhWFinishFn := gdhWitnessProg_get_wFinish cfg S b
  revert hSzBase hSzW hGetLt hStatsF h81 h82 h83 h84
  generalize gdhWitnessProg cfg S b = pW
  generalize gdhFProg cfg S b = pF
  intro hSzBase hSzW hGetLt hStatsF h81 h82 h83 h84 i hi
  have hi85 : i < 85 := by rw [← hSzW]; exact hi
  by_cases hLt : i < 81
  · have hiF : i < Array.size pF := by rw [hSzBase]; exact hLt
    have hEq : pW[i]'hi = pF[i]'hiF := array_getElem_eq_of_getElem? hi hiF (hGetLt hLt)
    rw [hEq]
    have hStats := hStatsF (Array.getElem?_eq_getElem hiF)
    refine fits_of_lt_pow64 hw ?_
    calc (pF[i]'hiF).nLocals + 50 * (pF[i]'hiF).body.size + 1
        ≤ 29 + 50 * 512 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add hStats.1 (Nat.mul_le_mul_left 50 hStats.2)) 1
      _ < 2 ^ 64 := by decide
  · have hBound : (pW[i]'hi).nLocals + 50 * (pW[i]'hi).body.size + 1 ≤ 20000 := by
      rcases idx_81_to_84 (Nat.le_of_not_lt hLt) hi85 with rfl | rfl | rfl | rfl
      · rw [Array.getElem?_eq_getElem hi] at h81; rw [Option.some.inj h81]; decide
      · rw [Array.getElem?_eq_getElem hi] at h82; rw [Option.some.inj h82]; decide
      · rw [Array.getElem?_eq_getElem hi] at h83; rw [Option.some.inj h83]
        have hEqSz : (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).body.size =
            (gdhWHandleFn 0 0).body.size := (rfl)
        have hEqLoc : (gdhWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).nLocals = 12 := rfl
        rw [hEqLoc, hEqSz]; decide
      · rw [Array.getElem?_eq_getElem hi] at h84; rw [Option.some.inj h84]; decide
    exact fits_of_lt_pow64 hw (Nat.lt_of_le_of_lt hBound (by decide))

theorem gdh_keyIndQuerySchema_size (S : Setup) :
    (keyIndQuerySchema S).size = 131 := by
  simp [keyIndQuerySchema, ShcrProg.keyIndQueryBranches, ShcrProg.sessionIdSchema,
    ShcrProg.sessionIdBranches, ShcrProg.preKeyBundleInputSchema, ShcrProg.handshakeHdrSchema,
    WireSchema.size, WireSchema.sizeList]

theorem gdh_keyIndRespSchema_size :
    keyIndRespSchema.size = 75 := (rfl)

theorem gdh_drv1CodecRegs_le (S : Setup) :
    drv1CodecRegs gdhInSchema (keyIndQuerySchema S) keyIndRespSchema gdhOutSchema ≤ 100 := by
  have hDecQ : WireCodecRT.decScratchRegs (keyIndQuerySchema S) ≤ 50 := by
    simp [keyIndQuerySchema, ShcrProg.keyIndQueryBranches, ShcrProg.sessionIdSchema,
      ShcrProg.sessionIdBranches, ShcrProg.preKeyBundleInputSchema, ShcrProg.handshakeHdrSchema,
      WireCodecRT.decScratchRegs, WireCodecRT.decScratchRegsBranches]
  have hEncQ : WireCodecRT.encScratchRegs (keyIndQuerySchema S) ≤ 50 := by
    simp [keyIndQuerySchema, ShcrProg.keyIndQueryBranches, ShcrProg.sessionIdSchema,
      ShcrProg.sessionIdBranches, ShcrProg.preKeyBundleInputSchema, ShcrProg.handshakeHdrSchema,
      WireCodecRT.encScratchRegs, WireCodecRT.encScratchRegsBranches]
  unfold drv1CodecRegs
  have hMax :
      max (max (WireCodecRT.decScratchRegs gdhInSchema) (WireCodecRT.decScratchRegs (keyIndQuerySchema S)))
        (max (max (WireCodecRT.decScratchRegs .bool) (WireCodecRT.encScratchRegs (keyIndQuerySchema S)))
          (max (WireCodecRT.encScratchRegs keyIndRespSchema) (WireCodecRT.encScratchRegs gdhOutSchema))) ≤ 50 := by
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, hDecQ⟩,
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, hEncQ⟩, Nat.max_le.mpr ⟨by decide, by decide⟩⟩⟩
  exact Nat.le_trans (Nat.add_le_add hMax (show WireCodecRT.rtMaxRegs ≤ 50 by decide)) (by decide)

theorem gdh_drv1Entry_len_fit {w : Nat} (hw : 64 ≤ w) (S : Setup) :
    Fits w (116 + 50 * gdhInSchema.size + 75 * (keyIndQuerySchema S).size +
      25 * keyIndRespSchema.size + 25 * gdhOutSchema.size) := by
  rw [gdh_keyIndQuerySchema_size S, gdh_keyIndRespSchema_size]
  exact fits_of_lt_pow64 hw (by decide)

end

/-! ### Exact Tight Compiled Instruction-Count Bound (`totalInstrs ≤ 98000`) -/

private theorem compileFunc_size_eq (s : Stmt) :
    (compileFunc s).size = stmtCodeLen s + 1 := by
  simp [compileFunc, Computational.Proofs.WordRAMVM.Stmt.compileStmt_length]

private theorem stmtCodeLen_call3Ret1 (fnId base a1 a2 a3 r1 : Nat) :
    stmtCodeLen (call3Ret1 fnId base a1 a2 a3 r1) = 5 := rfl

private theorem stmtCodeLen_call4Ret1 (fnId base a1 a2 a3 a4 r1 : Nat) :
    stmtCodeLen (call4Ret1 fnId base a1 a2 a3 a4 r1) = 6 := rfl

private theorem stmtCodeLen_call3Ret3 (fnId base a1 a2 a3 r1 r2 r3 : Nat) :
    stmtCodeLen (call3Ret3 fnId base a1 a2 a3 r1 r2 r3) = 7 := rfl

private theorem stmtCodeLen_call4Ret3 (fnId base a1 a2 a3 a4 r1 r2 r3 : Nat) :
    stmtCodeLen (call4Ret3 fnId base a1 a2 a3 a4 r1 r2 r3) = 8 := rfl

private theorem stmtCodeLen_alloc1Stmt (dst tmp tag : Nat) :
    stmtCodeLen (alloc1Stmt dst tmp tag) = 4 := rfl

private theorem stmtCodeLen_alloc2Stmt (dst tmp tag v1 : Nat) :
    stmtCodeLen (alloc2Stmt dst tmp tag v1) = 5 := rfl

private theorem stmtCodeLen_alloc3Stmt (dst tmp tag v1 v2 : Nat) :
    stmtCodeLen (alloc3Stmt dst tmp tag v1 v2) = 6 := rfl

private theorem stmtCodeLen_alloc4Stmt (dst tmp tag len v1 v2 : Nat) :
    stmtCodeLen (alloc4Stmt dst tmp tag len v1 v2) = 8 := rfl

mutual
  private def encCodeLen : WireSchema → Nat
    | .unit => 0
    | .bool | .nat | .fin _ => 6
    | .uint8 | .uint32 => 8
    | .bytes => 5
    | .fixedBytes _ => 16
    | .opt inner => 15 + encCodeLen inner
    | .sum a b => 10 + encCodeLen b + encCodeLen a
    | .pair a b => 2 + encCodeLen a + encCodeLen b
    | .list elem => 17 + encCodeLen elem
    | .natTagged branches => 7 + encBranchesCodeLen branches

  private def encBranchesCodeLen : List WireSchema → Nat
    | [] => 0
    | s :: ss => 3 + encBranchesCodeLen ss + encCodeLen s
end

mutual
  private theorem stmtCodeLen_compileEncSchema_eq (rt : WireRTIds) :
      ∀ (s : WireSchema) (v b p sc : Nat),
        stmtCodeLen (compileEncSchema rt s v b p sc) = encCodeLen s
    | .unit, _, _, _, _ => rfl
    | .bool, _, _, _, _ => rfl
    | .nat, _, _, _, _ => rfl
    | .fin _, _, _, _, _ => rfl
    | .uint8, _, _, _, _ => rfl
    | .uint32, _, _, _, _ => rfl
    | .bytes, _, _, _, _ => rfl
    | .fixedBytes _, _, _, _, _ => rfl
    | .opt inner, v, b, p, sc => by
        simp only [compileEncSchema, stmtCodeLen, encCodeLen,
          stmtCodeLen_call3Ret1, stmtCodeLen_compileEncSchema_eq rt inner]
        ac_rfl
    | .sum sa sb, v, b, p, sc => by
        simp only [compileEncSchema, stmtCodeLen, encCodeLen,
          stmtCodeLen_call3Ret1,
          stmtCodeLen_compileEncSchema_eq rt sa, stmtCodeLen_compileEncSchema_eq rt sb]
        ac_rfl
    | .pair sa sb, v, b, p, sc => by
        simp only [compileEncSchema, stmtCodeLen, encCodeLen,
          stmtCodeLen_compileEncSchema_eq rt sa, stmtCodeLen_compileEncSchema_eq rt sb]
        ac_rfl
    | .list elem, v, b, p, sc => by
        simp only [compileEncSchema, stmtCodeLen, encCodeLen,
          stmtCodeLen_call3Ret1, stmtCodeLen_compileEncSchema_eq rt elem]
        ac_rfl
    | .natTagged bs, v, b, p, sc => by
        simp only [compileEncSchema, stmtCodeLen, encCodeLen,
          stmtCodeLen_call3Ret1, stmtCodeLen_compileEncBranches_eq rt bs]
        ac_rfl

  private theorem stmtCodeLen_compileEncBranches_eq (rt : WireRTIds) :
      ∀ (bs : List WireSchema) (idx t pay b p sc : Nat),
        stmtCodeLen (compileEncBranches rt bs idx t pay b p sc) = encBranchesCodeLen bs
    | [], _, _, _, _, _, _ => rfl
    | s :: ss, idx, t, pay, b, p, sc => by
        simp only [compileEncBranches, stmtCodeLen, encBranchesCodeLen,
          stmtCodeLen_compileEncSchema_eq rt s, stmtCodeLen_compileEncBranches_eq rt ss]
        ac_rfl
end

mutual
  private def decCodeLen : WireSchema → Nat
    | .unit => 5
    | .bool | .nat => 15
    | .fin _ => 19
    | .uint8 | .uint32 => 17
    | .bytes => 7
    | .fixedBytes _ => 31
    | .opt inner => 32 + decCodeLen inner
    | .sum a b => 22 + decCodeLen b + decCodeLen a
    | .pair a b => 14 + decCodeLen a + decCodeLen b
    | .list elem => 45 + decCodeLen elem
    | .natTagged branches => 19 + decBranchesCodeLen branches

  private def decBranchesCodeLen : List WireSchema → Nat
    | [] => 1
    | s :: ss => 3 + decBranchesCodeLen ss + decCodeLen s
end

mutual
  private theorem stmtCodeLen_compileDecSchema_eq (rt : WireRTIds) :
      ∀ (s : WireSchema) (b p e o d sc : Nat),
        stmtCodeLen (compileDecSchema rt s b p e o d sc) = decCodeLen s
    | .unit, _, _, _, _, _, _ => rfl
    | .bool, _, _, _, _, _, _ => rfl
    | .nat, _, _, _, _, _, _ => rfl
    | .fin _, _, _, _, _, _, _ => rfl
    | .uint8, _, _, _, _, _, _ => rfl
    | .uint32, _, _, _, _, _, _ => rfl
    | .bytes, _, _, _, _, _, _ => rfl
    | .fixedBytes _, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen, stmtCodeLen_call4Ret3]
    | .opt inner, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen,
          stmtCodeLen_call3Ret3, stmtCodeLen_alloc1Stmt, stmtCodeLen_alloc3Stmt,
          stmtCodeLen_compileDecSchema_eq rt inner]
        ac_rfl
    | .sum sa sb, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen,
          stmtCodeLen_call3Ret3, stmtCodeLen_alloc3Stmt,
          stmtCodeLen_compileDecSchema_eq rt sa, stmtCodeLen_compileDecSchema_eq rt sb]
        ac_rfl
    | .pair sa sb, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen,
          stmtCodeLen_alloc4Stmt,
          stmtCodeLen_compileDecSchema_eq rt sa, stmtCodeLen_compileDecSchema_eq rt sb]
        ac_rfl
    | .list elem, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen,
          stmtCodeLen_call3Ret3, stmtCodeLen_alloc3Stmt,
          stmtCodeLen_compileDecSchema_eq rt elem]
        ac_rfl
    | .natTagged bs, b, p, e, o, d, sc => by
        simp only [compileDecSchema, stmtCodeLen, decCodeLen,
          stmtCodeLen_call3Ret3, stmtCodeLen_alloc3Stmt,
          stmtCodeLen_compileDecBranches_eq rt bs]
        ac_rfl

  private theorem stmtCodeLen_compileDecBranches_eq (rt : WireRTIds) :
      ∀ (bs : List WireSchema) (idx t b p e o pay sc : Nat),
        stmtCodeLen (compileDecBranches rt bs idx t b p e o pay sc) = decBranchesCodeLen bs
    | [], _, _, _, _, _, _, _, _ => rfl
    | s :: ss, idx, t, b, p, e, o, pay, sc => by
        simp only [compileDecBranches, stmtCodeLen, decBranchesCodeLen,
          stmtCodeLen_compileDecSchema_eq rt s, stmtCodeLen_compileDecBranches_eq rt ss]
        ac_rfl
end

private theorem stmtCodeLen_compileOracle_exact (rt : WireRTIds) (w nLocals dst : Nat)
    (qS aS : WireSchema) (qV qcV acV : Nat) :
    stmtCodeLen (compileOracle rt w nLocals dst qS aS qV qcV acV) =
      17 + encCodeLen qS + decCodeLen aS := by
  unfold compileOracle
  simp only [stmtCodeLen, stmtCodeLen_compileEncSchema_eq, stmtCodeLen_compileDecSchema_eq]
  have h1 : stmtCodeLen (CompileOps.straightStmt [
      .load (nLocals + 5) qcV 1, .const (nLocals + 6) (w - 1),
      .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6),
      .const (nLocals + 6) w, .bin .div (nLocals + 2) (nLocals + 5) (nLocals + 6),
      .mov (nLocals + 8) (nLocals + 2)]) = 6 := rfl
  have h2 : stmtCodeLen (CompileOps.straightStmt [
      .mov (nLocals + 0) (nLocals + 8), .const (nLocals + 1) 0]) = 2 := rfl
  have h3 : stmtCodeLen (CompileOps.straightStmt [
      .load (nLocals + 5) acV 1, .const (nLocals + 6) (w - 1),
      .bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6),
      .const (nLocals + 6) w, .bin .div (nLocals + 5) (nLocals + 5) (nLocals + 6),
      .alloc (nLocals + 3) (nLocals + 5)]) = 6 := rfl
  rw [h1, h2, h3]
  ac_rfl

/-- Tight per-statement compiled instruction-length upper bound, independent of
    `rt`, `w`, `lo`, `nLocals`, and `.constNat` immediate values. -/
private def fstmtCodeLenBound : FStmt → Nat
  | .skip => 0
  | .seq s1 s2 => fstmtCodeLenBound s1 + fstmtCodeLenBound s2
  | .ifTrue _ sT sE => fstmtCodeLenBound sE + fstmtCodeLenBound sT + 4
  | .whileTrue _ body => fstmtCodeLenBound body + 6
  | .call _ _ args => args.length + 2
  | .randBytes _ _ => 19
  | .oracle _ qS aS _ _ _ => 17 + encCodeLen qS + decCodeLen aS
  | .mkTuple _ args => 10 + 2 * args.length
  | .setField .. => 15
  | .constZeroBytes .. => 18
  | .constBytesLit _ bs => 10 + 3 * bs.length
  | .bytesLen .. => 7
  | .bytesEq .. => 15
  | .bytesLt .. => 18
  | .bytesConcat .. => 17
  | .bytesSlice .. => 14
  | .bytesXor .. => 24
  | .bytesAt .. => 9
  | .bytesOfByte .. => 9
  | _ => 12

private theorem stmtCodeLen_compileFStmt_bound (rt : WireRTIds) (w nLocals : Nat) :
    ∀ s : FStmt, stmtCodeLen (compileFStmt rt w nLocals s) ≤ fstmtCodeLenBound s
  | .skip => Nat.le_refl 0
  | .seq s1 s2 => by
      change stmtCodeLen (Stmt.seq (compileFStmt rt w nLocals s1) (compileFStmt rt w nLocals s2)) ≤ _
      rw [stmtCodeLen_seq]
      exact Nat.add_le_add (stmtCodeLen_compileFStmt_bound rt w nLocals s1)
        (stmtCodeLen_compileFStmt_bound rt w nLocals s2)
  | .ifTrue c sT sE => by
      change stmtCodeLen (CompileOps.compileIfTrue nLocals c (compileFStmt rt w nLocals sT)
        (compileFStmt rt w nLocals sE)) ≤ _
      rw [stmtCodeLen_compileIfTrue]
      exact Nat.add_le_add_right
        (Nat.add_le_add (stmtCodeLen_compileFStmt_bound rt w nLocals sE)
          (stmtCodeLen_compileFStmt_bound rt w nLocals sT)) 4
  | .whileTrue c body => by
      change stmtCodeLen (CompileOps.compileWhileTrue nLocals c (compileFStmt rt w nLocals body)) ≤ _
      rw [stmtCodeLen_compileWhileTrue]
      exact Nat.add_le_add_right (stmtCodeLen_compileFStmt_bound rt w nLocals body) 6
  | .call d fnId args => by
      change stmtCodeLen (Compile.compileCall nLocals d fnId args) ≤ args.length + 2
      exact Nat.le_of_eq (stmtCodeLen_compileCall nLocals d fnId args)
  | .randBytes d nb => by
      change stmtCodeLen (CompileBytes.compileRandBytes nLocals d nb) ≤ 19
      rw [stmtCodeLen_compileRandBytes]
  | .oracle d qS aS qV qcV acV =>
      Nat.le_of_eq (stmtCodeLen_compileOracle_exact rt w nLocals d qS aS qV qcV acV)
  | .mkTuple d args => by
      change stmtCodeLen (CompileBytes.compileMkTuple nLocals d args) ≤ 10 + 2 * args.length
      rw [stmtCodeLen_compileMkTuple]
  | .setField d s i v => by
      change stmtCodeLen (CompileBytes.compileSetField nLocals d s i v) ≤ 15
      rw [stmtCodeLen_compileSetField]
  | .constZeroBytes d lv => by
      change stmtCodeLen (CompileBytes.compileConstZeroBytes nLocals d lv) ≤ 18
      rw [stmtCodeLen_compileConstZeroBytes]
  | .constBytesLit d bs => by
      change stmtCodeLen (CompileBytes.compileConstBytesLit nLocals d bs) ≤ 10 + 3 * bs.length
      rw [stmtCodeLen_compileConstBytesLit]
  | .bytesLen d s => by
      change stmtCodeLen (CompileBytes.compileBytesLen nLocals d s) ≤ 7
      rw [stmtCodeLen_compileBytesLen]
  | .bytesEq d a b => by
      change stmtCodeLen (CompileBytes.compileBytesEq nLocals d a b) ≤ 15
      rw [stmtCodeLen_compileBytesEq]
  | .bytesLt d a b => by
      change stmtCodeLen (CompileBytes.compileBytesLt nLocals d a b) ≤ 18
      rw [stmtCodeLen_compileBytesLt]
  | .bytesConcat d a b => by
      change stmtCodeLen (CompileBytes.compileBytesConcat nLocals d a b) ≤ 17
      rw [stmtCodeLen_compileBytesConcat]
  | .bytesSlice d s o l => by
      change stmtCodeLen (CompileBytes.compileBytesSlice nLocals d s o l) ≤ 14
      rw [stmtCodeLen_compileBytesSlice]
  | .bytesXor d a b => by
      change stmtCodeLen (CompileBytes.compileBytesXor nLocals d a b) ≤ 24
      rw [stmtCodeLen_compileBytesXor]
  | .bytesAt d s i => by
      change stmtCodeLen (CompileBytes.compileBytesAt nLocals d s i) ≤ 9
      rw [stmtCodeLen_compileBytesAt]
  | .bytesOfByte d bv => by
      change stmtCodeLen (CompileBytes.compileBytesOfByte nLocals d bv) ≤ 9
      rw [stmtCodeLen_compileBytesOfByte]
  | .mov d a => stmtCodeLen_compileCoreScalarOp nLocals (.mov d a)
  | .constUnit d => stmtCodeLen_compileCoreScalarOp nLocals (.constUnit d)
  | .constBool d b => stmtCodeLen_compileCoreScalarOp nLocals (.constBool d b)
  | .constNat d n => stmtCodeLen_compileCoreScalarOp nLocals (.constNat d n)
  | .natOp d op a b => stmtCodeLen_compileCoreScalarOp nLocals (.natOp d op a b)
  | .boolNot d a => stmtCodeLen_compileCoreScalarOp nLocals (.boolNot d a)
  | .getField d s i => stmtCodeLen_compileCoreScalarOp nLocals (.getField d s i)
  | .mkTag d t p => stmtCodeLen_compileCoreScalarOp nLocals (.mkTag d t p)
  | .getTag d s => stmtCodeLen_compileCoreScalarOp nLocals (.getTag d s)
  | .getPay d s => stmtCodeLen_compileCoreScalarOp nLocals (.getPay d s)
  | .mkNil d => stmtCodeLen_compileCoreScalarOp nLocals (.mkNil d)
  | .mkCons d h t => stmtCodeLen_compileCoreScalarOp nLocals (.mkCons d h t)
  | .isNil d s => stmtCodeLen_compileCoreScalarOp nLocals (.isNil d s)
  | .head d s => stmtCodeLen_compileCoreScalarOp nLocals (.head d s)
  | .tail d s => stmtCodeLen_compileCoreScalarOp nLocals (.tail d s)

private theorem initUnitLocals_straight (arity nLocals lo : Nat) :
    ∀ ins ∈ initUnitLocals arity nLocals lo, isStraightInstr ins := by
  intro ins hMem
  unfold initUnitLocals at hMem
  simp only [List.mem_map] at hMem
  rcases hMem with ⟨_, _, rfl⟩
  trivial

private theorem initUnitLocals_len_le (arity nLocals lo : Nat) :
    (initUnitLocals arity nLocals lo).length ≤ nLocals := by
  unfold initUnitLocals
  simp only [List.length_map, List.length_range]
  exact Nat.sub_le nLocals arity

private def ffuncCodeLenBound (f : FFunc) : Nat :=
  f.nLocals + fstmtCodeLenBound f.body + 1

private theorem compileFFunc_size_le (rt : WireRTIds) (w lo : Nat) (f : FFunc) :
    (compileFFunc rt w lo f).size ≤ ffuncCodeLenBound f := by
  unfold compileFFunc ffuncCodeLenBound
  rw [compileFunc_size_eq]
  unfold compileFFuncBody
  rw [stmtCodeLen_seq, stmtCodeLen_straightStmt _ (initUnitLocals_straight f.arity f.nLocals lo)]
  exact Nat.add_le_add_right
    (Nat.add_le_add (initUnitLocals_len_le f.arity f.nLocals lo)
      (stmtCodeLen_compileFStmt_bound rt w f.nLocals f.body)) 1

private def progCodeLenBound (p : FProg) : Nat :=
  (p.toList.map ffuncCodeLenBound).sum

private theorem list_sum_le_of_pointwise :
    ∀ {α : Type} (f g : α → Nat) (xs : List α),
      (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | _, _, _, [], _ => Nat.le_refl 0
  | _, f, g, x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (list_sum_le_of_pointwise f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem totalInstrs_map_compileFFunc_le (rt : WireRTIds) (w lo : Nat) (p : FProg) :
    totalInstrs (p.map (compileFFunc rt w lo)) ≤ progCodeLenBound p := by
  unfold totalInstrs progCodeLenBound
  rw [Array.toList_map, List.map_map]
  exact list_sum_le_of_pointwise (fun f => (compileFFunc rt w lo f).size) ffuncCodeLenBound p.toList
    (fun f _ => compileFFunc_size_le rt w lo f)

private theorem progCodeLenBound_append (a b : FProg) :
    progCodeLenBound (a ++ b) = progCodeLenBound a + progCodeLenBound b := by
  unfold progCodeLenBound
  rw [Array.toList_append, List.map_append, List.sum_append]

private theorem codeLenBound_initPrin (f : Bool) (k : Nat) :
    ffuncCodeLenBound (gdhHandleInitPrinFn f k) ≤ ffuncCodeLenBound (gdhHandleInitPrinFn true 0) := by
  cases f
  · rw [show ffuncCodeLenBound (gdhHandleInitPrinFn false k) = ffuncCodeLenBound (gdhHandleInitPrinFn false 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhHandleInitPrinFn true k) = ffuncCodeLenBound (gdhHandleInitPrinFn true 0) from (rfl)]

private theorem codeLenBound_genSpk (k : Nat) :
    ffuncCodeLenBound (gdhHandleGenSPKFn k) = ffuncCodeLenBound (gdhHandleGenSPKFn 0) := (rfl)

private theorem codeLenBound_genOpk (f : Bool) (k : Nat) :
    ffuncCodeLenBound (gdhHandleGenOPKFn f k) ≤ ffuncCodeLenBound (gdhHandleGenOPKFn true 0) := by
  cases f
  · rw [show ffuncCodeLenBound (gdhHandleGenOPKFn false k) = ffuncCodeLenBound (gdhHandleGenOPKFn false 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhHandleGenOPKFn true k) = ffuncCodeLenBound (gdhHandleGenOPKFn true 0) from (rfl)]

private theorem codeLenBound_initiate (f1 f2 : Bool) (k : Nat) :
    ffuncCodeLenBound (gdhHandleInitiateFn f1 f2 k) ≤ ffuncCodeLenBound (gdhHandleInitiateFn true true 0) := by
  cases f1 <;> cases f2
  · rw [show ffuncCodeLenBound (gdhHandleInitiateFn false false k) = ffuncCodeLenBound (gdhHandleInitiateFn false false 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhHandleInitiateFn false true k) = ffuncCodeLenBound (gdhHandleInitiateFn false true 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhHandleInitiateFn true false k) = ffuncCodeLenBound (gdhHandleInitiateFn true false 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhHandleInitiateFn true true k) = ffuncCodeLenBound (gdhHandleInitiateFn true true 0) from (rfl)]

private theorem codeLenBound_acceptFinish (f : Bool) :
    ffuncCodeLenBound (gdhAcceptFinishFn f) ≤ ffuncCodeLenBound (gdhAcceptFinishFn true) := by
  cases f <;> decide

private theorem codeLenBound_accept (f : Bool) :
    ffuncCodeLenBound (gdhHandleAcceptFn f) ≤ ffuncCodeLenBound (gdhHandleAcceptFn true) := by
  cases f <;> decide

private theorem codeLenBound_roQuery (m : Nat) :
    ffuncCodeLenBound (gdhHandleRoQueryFn m) = ffuncCodeLenBound (gdhHandleRoQueryFn 0) := (rfl)

private theorem codeLenBound_init (f : Bool) (s : Nat) :
    ffuncCodeLenBound (gdhInitFn f s) ≤ ffuncCodeLenBound (gdhInitFn true 0) := by
  cases f
  · rw [show ffuncCodeLenBound (gdhInitFn false s) = ffuncCodeLenBound (gdhInitFn false 0) from (rfl)]; decide
  · rw [show ffuncCodeLenBound (gdhInitFn true s) = ffuncCodeLenBound (gdhInitFn true 0) from (rfl)]

private theorem codeLenBound_finish (m : Nat) :
    ffuncCodeLenBound (gdhFinishFn m) = ffuncCodeLenBound (gdhFinishFn 0) := (rfl)

private theorem list_sum_le_zip :
    ∀ (l1 l2 : List Nat), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i] ≤ l2[i]) →
      l1.sum ≤ l2.sum
  | [], [], _, _ => Nat.le_refl 0
  | x :: xs, y :: ys, hLen, hElem => by
      simp only [List.sum_cons]
      exact Nat.add_le_add (hElem 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (list_sum_le_zip xs ys (Nat.succ.inj hLen)
          (fun i h1 h2 => hElem (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))
  | [], _ :: _, hLen, _ => by cases hLen
  | _ :: _, [], hLen, _ => by cases hLen

private theorem gdhTailFns_codeLenBound_le (cfg : GdhCfg) (S : Setup) (b : QueryBudget) :
    progCodeLenBound (gdhTailFns cfg S b) ≤ 28000 := by
  unfold progCodeLenBound
  have hLe : ((gdhTailFns cfg S b).toList.map ffuncCodeLenBound).sum ≤
      ((gdhTailFnsRaw true true true true 0 0 0 0 0 0).toList.map ffuncCodeLenBound).sum := by
    unfold gdhTailFns gdhTailFnsRaw
    simp only [List.map_cons, List.map_nil]
    apply list_sum_le_zip _ _ rfl
    intro i h1 _h2
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14
    | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
        exact Nat.le_refl _
    | 29 => exact codeLenBound_initPrin _ _
    | 30 => exact Nat.le_refl _
    | 31 => exact Nat.le_of_eq (codeLenBound_genSpk _)
    | 32 => exact codeLenBound_genOpk _ _
    | 33 => exact Nat.le_refl _
    | 34 => exact codeLenBound_initiate _ _ _
    | 35 => exact codeLenBound_acceptFinish _
    | 36 => exact codeLenBound_accept _
    | 37 | 38 => exact Nat.le_refl _
    | 39 => exact Nat.le_of_eq (codeLenBound_roQuery _)
    | 40 | 41 => exact Nat.le_refl _
    | 42 => exact codeLenBound_init _ _
    | 43 => exact Nat.le_refl _
    | 44 => exact Nat.le_of_eq (codeLenBound_finish _)
    | k + 45 =>
        change k + 45 < 45 at h1
        exact absurd h1 (Nat.not_lt.mpr (Nat.le_add_left 45 k))
  let xs := (gdhTailFnsRaw true true true true 0 0 0 0 0 0).toList.map ffuncCodeLenBound
  have hSplit : xs.sum = (xs.take 15).sum + ((xs.drop 15).take 15).sum + ((xs.drop 15).drop 15).sum := by
    rw [← List.sum_append, ← List.sum_append, List.append_assoc,
      List.take_append_drop, List.take_append_drop]
  have hA : (xs.take 15).sum ≤ 4000 := by decide
  have hB : ((xs.drop 15).take 15).sum ≤ 6000 := by decide
  have hC : ((xs.drop 15).drop 15).sum ≤ 18000 := by decide
  exact Nat.le_trans hLe (by rw [hSplit]; exact Nat.add_le_add (Nat.add_le_add hA hB) hC)

private theorem gdhPrefix_codeLenBound :
    progCodeLenBound (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId) ≤ 53000 := by
  decide

private theorem gdhWrapFns_codeLenBound_le (b : QueryBudget) :
    progCodeLenBound (gdhWrapFns b) ≤ 4500 := by
  have hEq : progCodeLenBound (gdhWrapFns b) =
      progCodeLenBound #[guardRespFn, gdhWInitFn, gdhWHandleFn 0 0, gdhWFinishFn] := (rfl)
  rw [hEq]
  decide

public section

theorem drv1Prog_gdhWitness_totalInstrs_le (w lo : Nat) (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (advAMaxBits outMaxBits : Nat) :
    totalInstrs (drv1Prog w lo (gdhWitnessProg cfg S b) gdhInSchema (keyIndQuerySchema S)
      keyIndRespSchema gdhOutSchema advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish) ≤ 98000 := by
  unfold drv1Prog compileFProg
  rw [totalInstrs_append, totalInstrs_append, totalInstrs_singleton]
  have hP := totalInstrs_map_compileFFunc_le (wireRTIdsAt (Array.size (gdhWitnessProg cfg S b))) w lo
    (gdhWitnessProg cfg S b)
  have hPB : progCodeLenBound (gdhWitnessProg cfg S b) ≤ 85500 := by
    unfold gdhWitnessProg gdhFProg
    rw [progCodeLenBound_append, progCodeLenBound_append]
    calc progCodeLenBound (avlFns avlBaseId ++ primSigDdhCryptoFns cryptoBaseId) +
          progCodeLenBound (gdhTailFns cfg S b) + progCodeLenBound (gdhWrapFns b)
        ≤ 53000 + 28000 + 4500 :=
          Nat.add_le_add (Nat.add_le_add gdhPrefix_codeLenBound (gdhTailFns_codeLenBound_le cfg S b))
            (gdhWrapFns_codeLenBound_le b)
      _ = 85500 := rfl
  have hRT := totalInstrs_wireRTFuncs_le w
  have hEnt : (compileFunc (drv1EntryStmt (wireRTIdsAt (Array.size (gdhWitnessProg cfg S b))) w
      gdhInSchema (keyIndQuerySchema S) keyIndRespSchema gdhOutSchema
      advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish)).size ≤ 11991 := by
    rw [compileFunc_size_eq]
    have hL := drv1EntryStmt_codeLen_le (wireRTIdsAt (Array.size (gdhWitnessProg cfg S b))) w
      gdhInSchema (keyIndQuerySchema S) keyIndRespSchema gdhOutSchema
      advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish
    rw [gdh_keyIndQuerySchema_size S, gdh_keyIndRespSchema_size] at hL
    have hEq : 115 + 50 * gdhInSchema.size + 75 * 131 + 25 * 75 + 25 * gdhOutSchema.size + 1 = 11991 := (rfl)
    rw [← hEq]
    exact Nat.add_le_add_right hL 1
  calc totalInstrs (Array.map (compileFFunc (wireRTIdsAt (Array.size (gdhWitnessProg cfg S b))) w lo)
          (gdhWitnessProg cfg S b)) + totalInstrs (Compile.wireRTFuncs w) +
          (compileFunc (drv1EntryStmt (wireRTIdsAt (Array.size (gdhWitnessProg cfg S b))) w
            gdhInSchema (keyIndQuerySchema S) keyIndRespSchema gdhOutSchema
            advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish)).size
      ≤ 85500 + 317 + 11991 :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_trans hP hPB) hRT) hEnt
    _ ≤ 98000 := by decide

theorem bootLen_drv1Prog_gdhWitness_le (w lo : Nat) (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    (advAMaxBits outMaxBits : Nat) :
    bootLen (drv1Prog w lo (gdhWitnessProg cfg S b) gdhInSchema (keyIndQuerySchema S)
      keyIndRespSchema gdhOutSchema advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish) ≤ 1200000 := by
  unfold bootLen
  have hSz : (drv1Prog w lo (gdhWitnessProg cfg S b) gdhInSchema (keyIndQuerySchema S)
      keyIndRespSchema gdhOutSchema advAMaxBits outMaxBits idGdhWInit idGdhWHandle idGdhWFinish).size = 95 := by
    rw [drv1Prog_size, gdhWitnessProg_size]
  have hI := drv1Prog_gdhWitness_totalInstrs_le w lo cfg S b advAMaxBits outMaxBits
  rw [hSz]
  calc 46 + 3 * 95 + 12 * totalInstrs _
      ≤ 46 + 3 * 95 + 12 * 98000 := Nat.add_le_add_left (Nat.mul_le_mul_left 12 hI) _
    _ ≤ 1200000 := by decide

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhWitnessProg
