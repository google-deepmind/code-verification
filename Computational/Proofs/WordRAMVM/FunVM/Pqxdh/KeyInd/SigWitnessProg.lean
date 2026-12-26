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
public import Computational.Proofs.WordRAMVM.FunVM.Driver1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.StaticSafety -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import

import Computational.Proofs.WordRAMVM.Stmt
import Computational.Proofs.WordRAMVM.FunVM.CompileOps
import Computational.Proofs.WordRAMVM.FunVM.CompileBytes
import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
import Computational.Proofs.WordRAMVM.FunVM.DriverBase
import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv

/-!
# `SigWitnessProg`: 1-Stage `Driver1` Wrapper Program for `GapSigEufCma`

Appends the 4 thin 1-stage `Driver1` wrapper functions (`guardRespFn`, `sigWInitFn`,
`sigWHandleFn`, `sigWFinishFn`) onto `sigFProg` (`80 → 84` functions), and proves:
- well-formedness (`sigWitnessProg_wf`),
- register / step-multiplier / code-fit bounds (`progMaxLocals = 29`, `progStepMult = 32`,
  `progMaxOwnRegs = 57`, `sigWitnessProg_codeFit`),
- tight compiled instruction count (`totalInstrs (drv1Prog ...) ≤ 90000`) for `pqxdhDescH (2 ^ 27)`,
- `evalFStmt` prefix lifting from `sigFProg` to `sigWitnessProg`.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg

open MainSecurity (Fits)
open _root_.SignalPqxdh (Setup QueryBudget)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMFunc)
open Computational.Proofs.WordRAMVM.Stmt (Stmt stmtCodeLen compileFunc compileFunc_size)
open Computational.Proofs.WordRAMVM.InterpreterBulk (totalInstrs)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FStmt FFunc FProg FEnv FCost OracleHandler
  WireSchema evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.Compile (compileFStmt compileFProg compileFFunc
  compileFFuncBody initUnitLocals wireRTIdsAt wireRTFuncs funcOwnRegs stmtOracleRegs
  progMaxLocals progStepMult progMaxOwnRegs stmtCodeLen_compileCall totalInstrs_wireRTFuncs_le)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (stmtCodeLen_compileIfTrue
  stmtCodeLen_compileWhileTrue stmtCodeLen_straightStmt stmtCodeLen_compileCoreScalarOp)
open Computational.Proofs.WordRAMVM.FunVM.CompileBytes (stmtCodeLen_compilePureAtom
  stmtCodeLen_compileRandBytes stmtCodeLen_compileMkTuple stmtCodeLen_compileSetField
  stmtCodeLen_compileConstZeroBytes stmtCodeLen_compileBytesLen stmtCodeLen_compileBytesEq
  stmtCodeLen_compileBytesLt stmtCodeLen_compileBytesConcat stmtCodeLen_compileBytesSlice
  stmtCodeLen_compileBytesXor stmtCodeLen_compileBytesAt stmtCodeLen_compileBytesOfByte)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds compileEncSchema
  compileDecSchema encScratchRegs decScratchRegs rtMaxRegs)
open Computational.Proofs.WordRAMVM.FunVM.Driver1 (drv1Prog drv1CodecRegs drv1EntryStmt
  drv1EntryStmt_codeLen_le)
open Computational.Proofs.WordRAMVM.FunVM.StaticSafety (stmtCallsLt stmtCallsLt_of_wf
  evalFStmt_append_prefix)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (HasAvlFns avlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (PrimSigDdhInstalled
  primSigDdhCryptoFns primSigDdhQuerySchema primSigDdhRespSchema sigInSchema sigOutSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  keyIndQuerySchema keyIndRespSchema)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrWitnessProg (guardRespFn shcrMaxB)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigInit idSigHandle
  idSigFinish sigFProgCount sigFProg sigTailFns sigFProg_array_size sigFProg_hasAvlFns
  sigFProg_primSigDdhInstalled sigFProg_map_arity sigFProgArities sigFProg_wf)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEquiv (sigFProg_progMaxLocals
  sigFProg_progStepMult sigFProg_progMaxOwnRegs sigFProg_codeFit)

/-! ### 1. Wrapper function IDs and definitions -/

@[expose] public def idSigGuardResp : Nat := 80
@[expose] public def idSigWInit : Nat := 81
@[expose] public def idSigWHandle : Nat := 82
@[expose] public def idSigWFinish : Nat := 83

@[expose] public def sigOutMaxBits (n : Nat) : Nat := 18 * shcrMaxB n + 64

/-- 1-stage `Driver1` init wrapper: wraps `SigVMState` with counters `(mOn = 0, mOff = 0)`. -/
@[expose] public def sigWInitFn : FFunc :=
  { arity := 1, nLocals := 5,
    body := seqList
      [ .call 1 idSigInit [0],
        .constNat 2 0,
        .constNat 3 0,
        .mkTuple 4 [2, 3],
        .mkTuple 0 [1, 4] ] }

/-- 1-stage `Driver1` handle wrapper: enforces `(mOnCap, mOffCap)` counter caps, calls
    `idSigHandle`, guards the response with `idSigGuardResp`, and returns `.tuple [st', resp']`. -/
@[expose] public def sigWHandleFn (mOnCap mOffCap : Nat) : FFunc :=
  let mkShort := seqList
    [ .constUnit 8,
      .mkTag 8 0 8,
      .mkTuple 0 [0, 8] ]
  { arity := 2, nLocals := 11,
    body := seqList
      [ .getField 2 0 0,
        .getField 3 0 1,
        .getField 4 3 0,
        .getField 5 3 1,
        .getTag 6 1,
        .constNat 7 9,
        .natOp 8 .eq 6 7,
        .ifTrue 8
          (seqList
            [ .constNat 7 mOffCap,
              .natOp 8 .lt 5 7,
              .ifTrue 8
                (seqList
                  [ .call 9 idSigHandle [2, 1],
                    .getField 2 9 0,
                    .getField 10 9 1,
                    .call 10 idSigGuardResp [10],
                    .constNat 7 1,
                    .natOp 5 .add 5 7,
                    .mkTuple 3 [4, 5],
                    .mkTuple 2 [2, 3],
                    .mkTuple 0 [2, 10] ])
                mkShort ])
          (seqList
            [ .constNat 7 mOnCap,
              .natOp 8 .lt 4 7,
              .ifTrue 8
                (seqList
                  [ .call 9 idSigHandle [2, 1],
                    .getField 2 9 0,
                    .getField 10 9 1,
                    .call 10 idSigGuardResp [10],
                    .constNat 7 1,
                    .natOp 4 .add 4 7,
                    .mkTuple 3 [4, 5],
                    .mkTuple 2 [2, 3],
                    .mkTuple 0 [2, 10] ])
                mkShort ]) ] }

/-- 1-stage `Driver1` finish wrapper: unpacks `vs` and calls `idSigFinish`. -/
@[expose] public def sigWFinishFn : FFunc :=
  { arity := 2, nLocals := 5,
    body := seqList
      [ .getField 2 0 0,
        .call 0 idSigFinish [2, 1] ] }

@[expose] public def sigWrapFns (b : QueryBudget) : Array FFunc :=
  #[guardRespFn, sigWInitFn, sigWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total),
    sigWFinishFn]

@[expose] public def sigWitnessProg (targetOrd : Nat) (S : Setup) (b : QueryBudget) : FProg :=
  sigFProg targetOrd S b ++ sigWrapFns b

/-! ### 2. Array size, lookups, and installed libraries -/

private theorem array_getElem?_append_left {α : Type} (a b : Array α) {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]? = a[i]? := by
  have hi2 : i < (a ++ b).size := by
    rw [Array.size_append]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [Array.getElem?_eq_getElem hi2, Array.getElem?_eq_getElem hi, Array.getElem_append_left hi]

private theorem array_getElem_append_right_at {α : Type} (a b : Array α) {n i : Nat}
    (hSz : a.size = n) (hGe : n ≤ i) (hi : i < (a ++ b).size) :
    have hk : i - n < b.size := by
      rw [Array.size_append, hSz] at hi
      exact Nat.sub_lt_left_of_lt_add hGe hi
    (a ++ b)[i]'hi = b[i - n]'hk := by
  have hGe' : a.size ≤ i := by rw [hSz]; exact hGe
  rw [Array.getElem_append_right hGe']
  simp only [hSz]

private theorem array_getElem?_append_right_at {α : Type} (a b : Array α) {n k : Nat}
    (hSz : a.size = n) (hk : k < b.size) :
    (a ++ b)[n + k]? = some (b[k]'hk) := by
  have hLt : n + k < (a ++ b).size := by
    rw [Array.size_append, hSz]; exact Nat.add_lt_add_left hk n
  rw [Array.getElem?_eq_getElem hLt]
  have hEq := array_getElem_append_right_at a b hSz (Nat.le_add_right n k) hLt
  rw [hEq]
  congr 1
  simp only [Nat.add_sub_cancel_left]

public theorem sigWitnessProg_size (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    Array.size (sigWitnessProg targetOrd S b) = 84 := by
  simp only [sigWitnessProg, Array.size_append, sigFProg_array_size, sigFProgCount, sigWrapFns]
  rfl

public theorem sigWitnessProg_get_lt (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    {i : Nat} (hi : i < 80) :
    (sigWitnessProg targetOrd S b)[i]? = (sigFProg targetOrd S b)[i]? := by
  have hSz : i < Array.size (sigFProg targetOrd S b) := by
    rw [sigFProg_array_size]; exact hi
  exact array_getElem?_append_left (sigFProg targetOrd S b) (sigWrapFns b) hSz

private theorem sigWitnessProg_get_wrap (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    {k : Nat} (hk : k < 4) :
    (sigWitnessProg targetOrd S b)[80 + k]? = some ((sigWrapFns b)[k]'hk) :=
  array_getElem?_append_right_at (sigFProg targetOrd S b) (sigWrapFns b)
    (sigFProg_array_size targetOrd S b) hk

public theorem sigWitnessProg_get_guardResp (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigWitnessProg targetOrd S b)[idSigGuardResp]? = some guardRespFn :=
  sigWitnessProg_get_wrap targetOrd S b (k := 0) (by decide)

public theorem sigWitnessProg_get_wInit (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigWitnessProg targetOrd S b)[idSigWInit]? = some sigWInitFn :=
  sigWitnessProg_get_wrap targetOrd S b (k := 1) (by decide)

public theorem sigWitnessProg_get_wHandle (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigWitnessProg targetOrd S b)[idSigWHandle]? =
      some (sigWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)) :=
  sigWitnessProg_get_wrap targetOrd S b (k := 2) (by decide)

public theorem sigWitnessProg_get_wFinish (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigWitnessProg targetOrd S b)[idSigWFinish]? = some sigWFinishFn :=
  sigWitnessProg_get_wrap targetOrd S b (k := 3) (by decide)

public theorem sigWitnessProg_hasAvlFns (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    HasAvlFns (sigWitnessProg targetOrd S b) avlBaseId := by
  have h := sigFProg_hasAvlFns targetOrd S b
  intro i hi
  have hLt : avlBaseId + i < 80 := Nat.lt_trans (Nat.add_lt_add_left hi avlBaseId) (by decide)
  rw [sigWitnessProg_get_lt _ _ _ hLt]
  exact h i hi

public theorem sigWitnessProg_primSigDdhInstalled (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    PrimSigDdhInstalled cryptoBaseId (sigWitnessProg targetOrd S b) := by
  have h := sigFProg_primSigDdhInstalled targetOrd S b
  intro i hi
  have hLt : cryptoBaseId + i < 80 := Nat.lt_trans (Nat.add_lt_add_left hi cryptoBaseId) (by decide)
  rw [sigWitnessProg_get_lt _ _ _ hLt]
  exact h i hi

/-! ### 3. Well-formedness and prefix lifting -/

private theorem fits_of_le {w a b : Nat} (hle : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt hle hb

private theorem fits_small {w k : Nat} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw)

private def sigWitnessArities : Array Nat :=
  sigFProgArities ++ #[1, 1, 2, 2]

private theorem sigWitnessProg_map_arity (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    (sigWitnessProg targetOrd S b).map FFunc.arity = sigWitnessArities := by
  have hWrap : (sigWrapFns b).map FFunc.arity = #[1, 1, 2, 2] := by
    apply Array.ext'
    simp only [sigWrapFns, Array.toList_map, List.map_cons, List.map_nil,
      guardRespFn, sigWInitFn, sigWHandleFn, sigWFinishFn]
  simp only [sigWitnessProg, sigWitnessArities, Array.map_append, sigFProg_map_arity, hWrap]

private theorem stmt_wf_monotone_arities {ar1 ar2 : Array Nat} {w nLoc : Nat}
    (hExt : ∀ i, i < ar1.size → ar2[i]? = ar1[i]?) :
    ∀ {s : FStmt}, s.wf ar1 w nLoc → s.wf ar2 w nLoc
  | .skip, h => h
  | .mov .., h | .constUnit _, h | .constBool .., h | .constNat .., h
  | .constBytesLit .., h | .constZeroBytes .., h | .natOp .., h | .boolNot .., h
  | .mkTuple .., h | .getField .., h | .setField .., h | .mkTag .., h
  | .getTag .., h | .getPay .., h | .mkNil _, h | .mkCons .., h | .isNil .., h
  | .head .., h | .tail .., h | .bytesLen .., h | .bytesEq .., h | .bytesLt .., h
  | .bytesConcat .., h | .bytesSlice .., h | .bytesXor .., h | .bytesAt .., h
  | .bytesOfByte .., h | .randBytes .., h | .oracle .., h => h
  | .seq s1 s2, h => by
      rw [FStmt.wf_seq] at h ⊢
      exact ⟨stmt_wf_monotone_arities hExt h.1, stmt_wf_monotone_arities hExt h.2⟩
  | .ifTrue c sT sE, h => by
      rw [FStmt.wf_ifTrue] at h ⊢
      exact ⟨h.1, stmt_wf_monotone_arities hExt h.2.1, stmt_wf_monotone_arities hExt h.2.2⟩
  | .whileTrue c body, h => by
      rw [FStmt.wf_whileTrue] at h ⊢
      exact ⟨h.1, stmt_wf_monotone_arities hExt h.2⟩
  | .call dst fnId args, h => by
      simp only [FStmt.wf, FStmt.wfMeta] at h ⊢
      rcases h with ⟨hd, hArgs, hAr, hLen⟩
      have hLt : fnId < ar1.size := by
        by_contra hGe
        have hNone : ar1[fnId]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hGe)
        rw [hNone] at hAr
        cases hAr
      refine ⟨hd, hArgs, ?_, hLen⟩
      rw [hExt fnId hLt]
      exact hAr

private theorem guardRespFn_wf {w : Nat} (hw : 64 ≤ w) :
    guardRespFn.wf sigWitnessArities w := by
  have h4096 : Fits w 4096 := fits_small hw (by decide)
  have h0 : Fits w 0 := fits_small hw (by decide)
  have h1 : Fits w 1 := fits_small hw (by decide)
  have h2 : Fits w 2 := fits_small hw (by decide)
  have h3 : Fits w 3 := fits_small hw (by decide)
  have h4 : Fits w 4 := fits_small hw (by decide)
  have h5 : Fits w 5 := fits_small hw (by decide)
  have h6 : Fits w 6 := fits_small hw (by decide)
  have h7 : Fits w 7 := fits_small hw (by decide)
  have h8 : Fits w 8 := fits_small hw (by decide)
  have h10 : Fits w 10 := fits_small hw (by decide)
  simp only [FFunc.wf, guardRespFn, ShcrWitnessProg.guardDispatch, ShcrWitnessProg.guardBranches,
    ShcrWitnessProg.guardBranch, ShcrWitnessProg.guardWrap, ShcrWitnessProg.guardMkNoneStmt,
    ShcrWitnessProg.guardCheckSumStmt, ShcrWitnessProg.sumPairStmt, ShcrWitnessProg.sumBytesStmt,
    ShcrWitnessProg.sumBundleStmt, ShcrWitnessProg.sumHdrStmt, ShcrWitnessProg.sumDrKeyStmt,
    ShcrWitnessProg.sumUnfreshStmt, ShcrWitnessProg.shcrRespByteCap, seqList,
    FStmt.wf, FStmt.wfMeta, FStmt.maxVar]
  refine ⟨by decide, ?_⟩
  repeat
    first
    | exact h4096 | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6 | exact h7 | exact h8 | exact h10
    | decide | constructor

private theorem sigWInitFn_wf {w : Nat} (hw : 64 ≤ w) :
    sigWInitFn.wf sigWitnessArities w := by
  have hAr77 : sigWitnessArities[idSigInit]? = some 1 := (rfl)
  simp only [FFunc.wf, sigWInitFn, seqList, FStmt.wf, FStmt.wfMeta, FStmt.maxVar,
    hAr77]
  refine ⟨by decide, ?_⟩
  repeat
    first | exact ⟨1, rfl, rfl⟩ | exact fits_small hw (by decide) | decide | constructor

private theorem sigWHandleFn_wf {w mOnCap mOffCap : Nat} (hw : 64 ≤ w)
    (hOn : Fits w mOnCap) (hOff : Fits w mOffCap) :
    (sigWHandleFn mOnCap mOffCap).wf sigWitnessArities w := by
  have hAr78 : sigWitnessArities[idSigHandle]? = some 2 := (rfl)
  have hAr80 : sigWitnessArities[idSigGuardResp]? = some 1 := (rfl)
  simp only [FFunc.wf, sigWHandleFn, seqList, FStmt.wf,
    FStmt.wfMeta, FStmt.maxVar, hAr78, hAr80]
  refine ⟨by decide, ?_⟩
  repeat
    first
    | exact hOn | exact hOff
    | exact ⟨2, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩
    | exact fits_small hw (by decide) | decide | constructor

private theorem sigWFinishFn_wf {w : Nat} (hw : 64 ≤ w) :
    sigWFinishFn.wf sigWitnessArities w := by
  have hAr79 : sigWitnessArities[idSigFinish]? = some 2 := (rfl)
  simp only [FFunc.wf, sigWFinishFn, seqList, FStmt.wf, FStmt.wfMeta, FStmt.maxVar,
    hAr79]
  refine ⟨by decide, ?_⟩
  repeat
    first | exact ⟨2, rfl, rfl⟩ | exact fits_small hw (by decide) | decide | constructor

private theorem fprog_wf_append {w : Nat} {p1 p2 : FProg} {n1 n2 : Nat}
    (h1 : p1.wf w) (hSz1 : Array.size p1 = n1) (hSz2 : Array.size p2 = n2)
    (hFit : Fits w (n1 + n2))
    (h2 : ∀ k (hk : k < Array.size p2), (p2[k]'hk).wf ((p1 ++ p2).map FFunc.arity) w) :
    (p1 ++ p2).wf w := by
  have hArExt : ∀ i (hi : i < (p1.map FFunc.arity).size),
      ((p1 ++ p2).map FFunc.arity)[i]? = (p1.map FFunc.arity)[i]? := by
    intro i hi
    rw [Array.map_append]
    exact array_getElem?_append_left (p1.map FFunc.arity) (p2.map FFunc.arity) hi
  refine ⟨by rw [Array.size_append, hSz1, hSz2]; exact hFit, ?_⟩
  intro i hi
  by_cases hLt : i < Array.size p1
  · rw [Array.getElem_append_left hLt]
    have hFi := h1.2 i hLt
    exact ⟨hFi.1, hFi.2.1, hFi.2.2.1, stmt_wf_monotone_arities hArExt hFi.2.2.2⟩
  · have hGe : Array.size p1 ≤ i := Nat.le_of_not_lt hLt
    rw [Array.getElem_append_right hGe]
    exact h2 (i - Array.size p1) _

public theorem sigWitnessProg_wf {w : Nat} (hw : 64 ≤ w) (targetOrd : Nat) (S : Setup)
    (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) :
    FProg.wf w (sigWitnessProg targetOrd S b) := by
  have hBase := sigFProg_wf hw targetOrd S b hQ
  have hOn : Fits w (min b.q_on b.q_total) :=
    fits_of_le (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  have hOff : Fits w (min b.q_ro b.q_total) :=
    fits_of_le (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)) hQ
  have hSzW : Array.size (sigWrapFns b) = 4 := rfl
  exact fprog_wf_append hBase (sigFProg_array_size targetOrd S b) hSzW
    (fits_small hw (by decide)) (fun k hk => by
      change ((sigWrapFns b)[k]'hk).wf ((sigWitnessProg targetOrd S b).map FFunc.arity) w
      rw [sigWitnessProg_map_arity]
      have hk4 : k < 4 := hk
      match k with
      | 0 => exact guardRespFn_wf hw
      | 1 => exact sigWInitFn_wf hw
      | 2 => exact sigWHandleFn_wf hw hOn hOff
      | 3 => exact sigWFinishFn_wf hw
      | _ + 4 => exact absurd hk4 (Nat.not_lt_of_ge (Nat.le_add_left 4 _)))

private theorem evalFStmt_append_prefix_of_wf {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) {p1 p2 : FProg} {w n1 : Nat}
    (h1 : p1.wf w) (hSz1 : Array.size p1 = n1)
    (fuel : Nat) (s : FStmt) (env : FEnv) (hs : stmtCallsLt n1 s = true) :
    evalFStmt oracleSem (p1 ++ p2) fuel s env = evalFStmt oracleSem p1 fuel s env := by
  have hWF : ∀ (i : Nat) (hi : i < Array.size p1),
      stmtCallsLt (Array.size p1) (p1[i]'hi).body = true := by
    intro i hi
    have hSt := stmtCallsLt_of_wf (h1.2 i hi).2.2.2
    simpa [Array.size_map] using hSt
  have hs' : stmtCallsLt (Array.size p1) s = true := by rw [hSz1]; exact hs
  exact evalFStmt_append_prefix oracleSem hWF fuel s env hs'

/-- Lift any `evalFStmt` over `sigFProg` to `sigWitnessProg` when `s` only calls IDs `< 80`. -/
public theorem evalFStmt_sigWitnessProg_prefix {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (targetOrd : Nat) (S : Setup) (b : QueryBudget)
    (fuel : Nat) (s : FStmt) (env : FEnv) (hs : stmtCallsLt 80 s = true) :
    evalFStmt oracleSem (sigWitnessProg targetOrd S b) fuel s env =
      evalFStmt oracleSem (sigFProg targetOrd S b) fuel s env := by
  have hw : 64 ≤ max 64 (b.q_total + 2) := Nat.le_max_left _ _
  have hQ : Fits (max 64 (b.q_total + 2)) (b.q_total + 1) := by
    have h1 : b.q_total + 1 < max 64 (b.q_total + 2) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    exact Nat.lt_trans h1 Nat.lt_two_pow_self
  exact evalFStmt_append_prefix_of_wf oracleSem (sigFProg_wf hw targetOrd S b hQ)
    (sigFProg_array_size targetOrd S b) fuel s env hs

/-! ### 4. Program metadata bounds (`progMaxLocals`, `progStepMult`, `progMaxOwnRegs`, `codeFit`) -/

private theorem foldl_max_append {α : Type} (f : α → Nat) (a b : Array α) (init : Nat) :
    (a ++ b).foldl (fun acc x => max acc (f x)) init =
      b.foldl (fun acc x => max acc (f x)) (a.foldl (fun acc x => max acc (f x)) init) := by
  simp only [← Array.foldl_toList, Array.toList_append, List.foldl_append]

public theorem sigWitnessProg_progMaxLocals (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxLocals (sigWitnessProg targetOrd S b) = 29 := by
  unfold progMaxLocals sigWitnessProg
  rw [foldl_max_append]
  have hBase : (sigFProg targetOrd S b).foldl (fun acc f => max acc f.nLocals) 0 = 29 :=
    sigFProg_progMaxLocals targetOrd S b
  rw [hBase]
  simp only [sigWrapFns, ← Array.foldl_toList, List.foldl,
    guardRespFn, sigWInitFn, sigWHandleFn, sigWFinishFn]
  rfl

public theorem sigWitnessProg_progStepMult (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progStepMult (sigWitnessProg targetOrd S b) = 32 := by
  unfold progStepMult
  rw [sigWitnessProg_progMaxLocals]
  rfl

private theorem wrap_funcOwnRegs :
    funcOwnRegs guardRespFn = 18 ∧
    funcOwnRegs sigWInitFn = 13 ∧
    ∀ mOn mOff, funcOwnRegs (sigWHandleFn mOn mOff) = 19 ∧
    funcOwnRegs sigWFinishFn = 13 := by
  refine ⟨?_, ?_, fun mOn mOff => ⟨?_, ?_⟩⟩
  · decide
  · decide
  · simp only [funcOwnRegs, sigWHandleFn, seqList, stmtOracleRegs]
    rfl
  · decide

public theorem sigWitnessProg_progMaxOwnRegs (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    progMaxOwnRegs (sigWitnessProg targetOrd S b) = 57 := by
  unfold progMaxOwnRegs sigWitnessProg
  rw [foldl_max_append]
  have hBase : (sigFProg targetOrd S b).foldl
      (fun acc f => max acc (funcOwnRegs f)) 0 = 57 :=
    sigFProg_progMaxOwnRegs targetOrd S b
  rw [hBase]
  rcases wrap_funcOwnRegs with ⟨h0, h1, h23⟩
  rcases h23 (min b.q_on b.q_total) (min b.q_ro b.q_total) with ⟨h2, h3⟩
  simp only [sigWrapFns, ← Array.foldl_toList, List.foldl]
  change max (max (max (max 57 (funcOwnRegs guardRespFn))
      (funcOwnRegs sigWInitFn))
      (funcOwnRegs (sigWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total))))
      (funcOwnRegs sigWFinishFn) = 57
  rw [h0, h1, h2, h3]
  rfl

private theorem wrap_body_sizes :
    guardRespFn.body.size ≤ 400 ∧
    sigWInitFn.body.size ≤ 400 ∧
    ∀ mOn mOff, (sigWHandleFn mOn mOff).body.size ≤ 400 ∧
    sigWFinishFn.body.size ≤ 400 := by
  refine ⟨?_, ?_, fun mOn mOff => ⟨?_, ?_⟩⟩
  · decide
  · decide
  · simp only [sigWHandleFn, seqList, FStmt.size]
    decide
  · decide

private theorem fprog_codeFit_append {w : Nat} {p1 p2 : FProg}
    (h1 : ∀ i (hi : i < Array.size p1), Fits w (p1[i].nLocals + 50 * p1[i].body.size + 1))
    (h2 : ∀ k (hk : k < Array.size p2), Fits w (p2[k].nLocals + 50 * p2[k].body.size + 1)) :
    ∀ i (hi : i < Array.size (p1 ++ p2)),
      Fits w ((p1 ++ p2)[i].nLocals + 50 * (p1 ++ p2)[i].body.size + 1) := by
  intro i hi
  by_cases hLt : i < Array.size p1
  · rw [Array.getElem_append_left hLt]
    exact h1 i hLt
  · have hGe : Array.size p1 ≤ i := Nat.le_of_not_lt hLt
    rw [Array.getElem_append_right hGe]
    exact h2 (i - Array.size p1) _

public theorem sigWitnessProg_codeFit {w : Nat} (hw : 64 ≤ w) (targetOrd : Nat) (S : Setup)
    (b : QueryBudget) :
    ∀ i (hi : i < Array.size (sigWitnessProg targetOrd S b)),
      Fits w ((sigWitnessProg targetOrd S b)[i].nLocals +
        50 * (sigWitnessProg targetOrd S b)[i].body.size + 1) := by
  refine fprog_codeFit_append (sigFProg_codeFit hw targetOrd S b) ?_
  intro k hk
  rcases wrap_body_sizes with ⟨hs0, hs1, hs23⟩
  rcases hs23 (min b.q_on b.q_total) (min b.q_ro b.q_total) with ⟨hs2, hs3⟩
  have hCap : Fits w (11 + 50 * 400 + 1) := fits_small hw (by decide)
  have hk4 : k < 4 := hk
  match k with
  | 0 =>
    change Fits w (10 + 50 * guardRespFn.body.size + 1)
    exact fits_of_le (Nat.add_le_add_right
      (Nat.add_le_add (by decide) (Nat.mul_le_mul_left 50 hs0)) 1) hCap
  | 1 =>
    change Fits w (5 + 50 * sigWInitFn.body.size + 1)
    exact fits_of_le (Nat.add_le_add_right
      (Nat.add_le_add (by decide) (Nat.mul_le_mul_left 50 hs1)) 1) hCap
  | 2 =>
    change Fits w (11 + 50 * (sigWHandleFn (min b.q_on b.q_total) (min b.q_ro b.q_total)).body.size + 1)
    exact fits_of_le (Nat.add_le_add_right
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 50 hs2)) 1) hCap
  | 3 =>
    change Fits w (5 + 50 * sigWFinishFn.body.size + 1)
    exact fits_of_le (Nat.add_le_add_right
      (Nat.add_le_add (by decide) (Nat.mul_le_mul_left 50 hs3)) 1) hCap
  | _ + 4 => exact absurd hk4 (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

/-! ### 5. Tight instruction-count bound (`totalInstrs (drv1Prog ...) ≤ 90000`) -/

mutual
  private theorem stmtCodeLen_compileEncSchema_const (rt1 rt2 : WireRTIds) :
      ∀ (s : WireSchema) (v1 b1 p1 sc1 v2 b2 p2 sc2 : Nat),
        stmtCodeLen (compileEncSchema rt1 s v1 b1 p1 sc1) =
          stmtCodeLen (compileEncSchema rt2 s v2 b2 p2 sc2)
    | .unit, _, _, _, _, _, _, _, _ => rfl
    | .bool, _, _, _, _, _, _, _, _ => rfl
    | .nat, _, _, _, _, _, _, _, _ => rfl
    | .fin _, _, _, _, _, _, _, _, _ => rfl
    | .uint8, _, _, _, _, _, _, _, _ => rfl
    | .uint32, _, _, _, _, _, _, _, _ => rfl
    | .bytes, _, _, _, _, _, _, _, _ => rfl
    | .fixedBytes _, _, _, _, _, _, _, _, _ => rfl
    | .opt inner, v1, b1, p1, sc1, v2, b2, p2, sc2 => by
        simp only [compileEncSchema, WireCodecRT.call3Ret1, stmtCodeLen]
        rw [stmtCodeLen_compileEncSchema_const rt1 rt2 inner (sc1 + 1) b1 p1 (sc1 + 2)
          (sc2 + 1) b2 p2 (sc2 + 2)]
    | .sum a b, v1, b1, p1, sc1, v2, b2, p2, sc2 => by
        simp only [compileEncSchema, WireCodecRT.call3Ret1, stmtCodeLen]
        rw [stmtCodeLen_compileEncSchema_const rt1 rt2 a (sc1 + 1) b1 p1 (sc1 + 3)
              (sc2 + 1) b2 p2 (sc2 + 3),
            stmtCodeLen_compileEncSchema_const rt1 rt2 b (sc1 + 1) b1 p1 (sc1 + 3)
              (sc2 + 1) b2 p2 (sc2 + 3)]
    | .pair a b, v1, b1, p1, sc1, v2, b2, p2, sc2 => by
        simp only [compileEncSchema, stmtCodeLen]
        rw [stmtCodeLen_compileEncSchema_const rt1 rt2 a sc1 b1 p1 (sc1 + 1) sc2 b2 p2 (sc2 + 1),
            stmtCodeLen_compileEncSchema_const rt1 rt2 b sc1 b1 p1 (sc1 + 1) sc2 b2 p2 (sc2 + 1)]
    | .list elem, v1, b1, p1, sc1, v2, b2, p2, sc2 => by
        simp only [compileEncSchema, WireCodecRT.call3Ret1, stmtCodeLen]
        rw [stmtCodeLen_compileEncSchema_const rt1 rt2 elem (sc1 + 2) b1 p1 (sc1 + 3)
          (sc2 + 2) b2 p2 (sc2 + 3)]
    | .natTagged bs, v1, b1, p1, sc1, v2, b2, p2, sc2 => by
        simp only [compileEncSchema, WireCodecRT.call3Ret1, stmtCodeLen]
        rw [stmtCodeLen_compileEncBranches_const rt1 rt2 bs 0 sc1 (sc1 + 1) b1 p1 (sc1 + 2)
          0 sc2 (sc2 + 1) b2 p2 (sc2 + 2)]

  private theorem stmtCodeLen_compileEncBranches_const (rt1 rt2 : WireRTIds) :
      ∀ (bs : List WireSchema) (idx1 t1 pay1 b1 p1 sc1 idx2 t2 pay2 b2 p2 sc2 : Nat),
        stmtCodeLen (WireCodecRT.compileEncBranches rt1 bs idx1 t1 pay1 b1 p1 sc1) =
          stmtCodeLen (WireCodecRT.compileEncBranches rt2 bs idx2 t2 pay2 b2 p2 sc2)
    | [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | a :: rest, idx1, t1, pay1, b1, p1, sc1, idx2, t2, pay2, b2, p2, sc2 => by
        simp only [WireCodecRT.compileEncBranches, stmtCodeLen]
        rw [stmtCodeLen_compileEncSchema_const rt1 rt2 a pay1 b1 p1 (sc1 + 1)
              pay2 b2 p2 (sc2 + 1),
            stmtCodeLen_compileEncBranches_const rt1 rt2 rest (idx1 + 1) t1 pay1 b1 p1 sc1
              (idx2 + 1) t2 pay2 b2 p2 sc2]
end

mutual
  private theorem stmtCodeLen_compileDecSchema_const (rt1 rt2 : WireRTIds) :
      ∀ (s : WireSchema) (b1 p1 e1 o1 d1 sc1 b2 p2 e2 o2 d2 sc2 : Nat),
        stmtCodeLen (compileDecSchema rt1 s b1 p1 e1 o1 d1 sc1) =
          stmtCodeLen (compileDecSchema rt2 s b2 p2 e2 o2 d2 sc2)
    | .unit, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .bool, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .nat, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .fin _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .uint8, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .uint32, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .bytes, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .fixedBytes _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | .opt inner, b1, p1, e1, o1, d1, sc1, b2, p2, e2, o2, d2, sc2 => by
        simp only [compileDecSchema, WireCodecRT.call3Ret3, WireCodecRT.alloc1Stmt,
          WireCodecRT.alloc3Stmt, stmtCodeLen]
        rw [stmtCodeLen_compileDecSchema_const rt1 rt2 inner b1 p1 e1 o1 (sc1 + 1) (sc1 + 2)
          b2 p2 e2 o2 (sc2 + 1) (sc2 + 2)]
    | .sum a b, b1, p1, e1, o1, d1, sc1, b2, p2, e2, o2, d2, sc2 => by
        simp only [compileDecSchema, WireCodecRT.call3Ret3, WireCodecRT.alloc3Stmt, stmtCodeLen]
        rw [stmtCodeLen_compileDecSchema_const rt1 rt2 a b1 p1 e1 o1 (sc1 + 1) (sc1 + 2)
              b2 p2 e2 o2 (sc2 + 1) (sc2 + 2),
            stmtCodeLen_compileDecSchema_const rt1 rt2 b b1 p1 e1 o1 (sc1 + 1) (sc1 + 2)
              b2 p2 e2 o2 (sc2 + 1) (sc2 + 2)]
    | .pair a b, b1, p1, e1, o1, d1, sc1, b2, p2, e2, o2, d2, sc2 => by
        simp only [compileDecSchema, WireCodecRT.alloc4Stmt, stmtCodeLen]
        rw [stmtCodeLen_compileDecSchema_const rt1 rt2 a b1 p1 e1 o1 sc1 (sc1 + 2)
              b2 p2 e2 o2 sc2 (sc2 + 2),
            stmtCodeLen_compileDecSchema_const rt1 rt2 b b1 p1 e1 o1 (sc1 + 1) (sc1 + 2)
              b2 p2 e2 o2 (sc2 + 1) (sc2 + 2)]
    | .list elem, b1, p1, e1, o1, d1, sc1, b2, p2, e2, o2, d2, sc2 => by
        simp only [compileDecSchema, WireCodecRT.call3Ret3, WireCodecRT.alloc3Stmt, stmtCodeLen]
        rw [stmtCodeLen_compileDecSchema_const rt1 rt2 elem b1 p1 e1 o1 (sc1 + 3) (sc1 + 4)
          b2 p2 e2 o2 (sc2 + 3) (sc2 + 4)]
    | .natTagged bs, b1, p1, e1, o1, d1, sc1, b2, p2, e2, o2, d2, sc2 => by
        simp only [compileDecSchema, WireCodecRT.call3Ret3, WireCodecRT.alloc3Stmt, stmtCodeLen]
        rw [stmtCodeLen_compileDecBranches_const rt1 rt2 bs 0 sc1 b1 p1 e1 o1 (sc1 + 1) (sc1 + 2)
          0 sc2 b2 p2 e2 o2 (sc2 + 1) (sc2 + 2)]

  private theorem stmtCodeLen_compileDecBranches_const (rt1 rt2 : WireRTIds) :
      ∀ (bs : List WireSchema) (idx1 t1 b1 p1 e1 o1 pay1 sc1 idx2 t2 b2 p2 e2 o2 pay2 sc2 : Nat),
        stmtCodeLen (WireCodecRT.compileDecBranches rt1 bs idx1 t1 b1 p1 e1 o1 pay1 sc1) =
          stmtCodeLen (WireCodecRT.compileDecBranches rt2 bs idx2 t2 b2 p2 e2 o2 pay2 sc2)
    | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | a :: rest, idx1, t1, b1, p1, e1, o1, pay1, sc1, idx2, t2, b2, p2, e2, o2, pay2, sc2 => by
        simp only [WireCodecRT.compileDecBranches, stmtCodeLen]
        rw [stmtCodeLen_compileDecSchema_const rt1 rt2 a b1 p1 e1 o1 pay1 (sc1 + 1)
              b2 p2 e2 o2 pay2 (sc2 + 1),
            stmtCodeLen_compileDecBranches_const rt1 rt2 rest (idx1 + 1) t1 b1 p1 e1 o1 pay1 sc1
              (idx2 + 1) t2 b2 p2 e2 o2 pay2 sc2]
end

private theorem stmtCodeLen_compileEncSchema_primSigDdh
    (rt : WireRTIds) (valReg bufReg posReg scratch : Nat) :
    stmtCodeLen (compileEncSchema rt primSigDdhQuerySchema valReg bufReg posReg scratch) = 351 := by
  rw [stmtCodeLen_compileEncSchema_const rt (wireRTIdsAt 0) primSigDdhQuerySchema
    valReg bufReg posReg scratch 0 0 0 0]
  decide

private theorem stmtCodeLen_compileDecSchema_primSigDdh
    (rt : WireRTIds) (bufReg posReg endReg okReg dstReg scratch : Nat) :
    stmtCodeLen (compileDecSchema rt primSigDdhRespSchema bufReg posReg endReg okReg dstReg scratch) =
      1640 := by
  rw [stmtCodeLen_compileDecSchema_const rt (wireRTIdsAt 0) primSigDdhRespSchema
    bufReg posReg endReg okReg dstReg scratch 0 0 0 0 0 0]
  decide

private theorem stmtCodeLen_compileOracle_primSigDdh
    (rt : WireRTIds) (w nLocals dst qV qcV acV : Nat) :
    stmtCodeLen (Compile.compileOracle rt w nLocals dst primSigDdhQuerySchema
      primSigDdhRespSchema qV qcV acV) = 2008 := by
  simp only [Compile.compileOracle, stmtCodeLen,
    stmtCodeLen_compileEncSchema_primSigDdh, stmtCodeLen_compileDecSchema_primSigDdh,
    CompileOps.straightStmt, CompileOps.seqList, CompileOps.instrToStmt, List.map]

private def fstmtLenTight : FStmt → Nat
  | .skip => 0
  | .seq s1 s2 => fstmtLenTight s1 + fstmtLenTight s2
  | .ifTrue _ sT sE => fstmtLenTight sE + fstmtLenTight sT + 4
  | .whileTrue _ body => fstmtLenTight body + 6
  | .call _ _ args => args.length + 2
  | .randBytes _ _ => 19
  | .oracle _ qS aS _ _ _ =>
    if (StaticSafety.wireSchemaEqb qS primSigDdhQuerySchema &&
        StaticSafety.wireSchemaEqb aS primSigDdhRespSchema) then
      2008
    else
      17 + 25 * qS.size + 50 * aS.size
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

private theorem stmtCodeLen_compileFStmt_le_tight (rt : WireRTIds) (w nLocals : Nat) :
    ∀ s : FStmt, stmtCodeLen (compileFStmt rt w nLocals s) ≤ fstmtLenTight s
  | .skip => Nat.le_refl 0
  | .seq s1 s2 => by
      simp only [compileFStmt, stmtCodeLen, fstmtLenTight]
      exact Nat.add_le_add (stmtCodeLen_compileFStmt_le_tight rt w nLocals s1)
        (stmtCodeLen_compileFStmt_le_tight rt w nLocals s2)
  | .ifTrue cond sT sE => by
      simp only [compileFStmt, stmtCodeLen_compileIfTrue, fstmtLenTight]
      exact Nat.add_le_add_right
        (Nat.add_le_add (stmtCodeLen_compileFStmt_le_tight rt w nLocals sE)
          (stmtCodeLen_compileFStmt_le_tight rt w nLocals sT)) 4
  | .whileTrue cond body => by
      simp only [compileFStmt, fstmtLenTight]
      rw [stmtCodeLen_compileWhileTrue]
      exact Nat.add_le_add_right (stmtCodeLen_compileFStmt_le_tight rt w nLocals body) 6
  | .call dst fnId args => by
      simp only [compileFStmt, stmtCodeLen_compileCall, fstmtLenTight]
      exact Nat.le_refl _
  | .randBytes dst nBytes => by
      simp only [compileFStmt, fstmtLenTight]
      rw [stmtCodeLen_compileRandBytes]
  | .oracle dst qS aS qV qcV acV => by
      simp only [compileFStmt, fstmtLenTight]
      by_cases hEq : (StaticSafety.wireSchemaEqb qS primSigDdhQuerySchema &&
          StaticSafety.wireSchemaEqb aS primSigDdhRespSchema) = true
      · simp only [hEq, ↓reduceIte]
        have hAnd := Bool.and_eq_true_iff.mp hEq
        have hQ : qS = primSigDdhQuerySchema := StaticSafety.wireSchemaEqb_eq _ _ hAnd.1
        have hA : aS = primSigDdhRespSchema := StaticSafety.wireSchemaEqb_eq _ _ hAnd.2
        subst hQ; subst hA
        rw [stmtCodeLen_compileOracle_primSigDdh]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact Compile.stmtCodeLen_compileOracle_le rt w nLocals dst qS aS qV qcV acV
  | .mkTuple d args => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileMkTuple, fstmtLenTight]
      exact Nat.le_refl _
  | .setField d s idx v => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileSetField, fstmtLenTight]
      exact Nat.le_refl _
  | .constZeroBytes d lv => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileConstZeroBytes, fstmtLenTight]
      exact Nat.le_refl _
  | .constBytesLit d bs =>
      stmtCodeLen_compilePureAtom nLocals (.constBytesLit d bs)
  | .bytesLen d s => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesLen, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesEq d a b => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesEq, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesLt d a b => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesLt, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesConcat d a b => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesConcat, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesSlice d s o l => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesSlice, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesXor d a b => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesXor, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesAt d s idx => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesAt, fstmtLenTight]
      exact Nat.le_refl _
  | .bytesOfByte d bv => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, stmtCodeLen_compileBytesOfByte, fstmtLenTight]
      exact Nat.le_refl _
  | .mov .. | .constUnit _ | .constBool .. | .constNat .. | .natOp .. | .boolNot ..
  | .getField .. | .mkTag .. | .getTag .. | .getPay .. | .mkNil _ | .mkCons ..
  | .isNil .. | .head .. | .tail .. => by
      simp only [compileFStmt, CompileBytes.compilePureAtom, fstmtLenTight]
      exact stmtCodeLen_compileCoreScalarOp nLocals _

private def ffuncLenTight (f : FFunc) : Nat :=
  f.nLocals + fstmtLenTight f.body + 1

private def fprogLenTight (p : FProg) : Nat :=
  (p.toList.map ffuncLenTight).sum

private theorem stmtCodeLen_initUnitLocals_le (arity nLocals lo : Nat) :
    stmtCodeLen (CompileOps.straightStmt (initUnitLocals arity nLocals lo)) ≤ nLocals := by
  have hStraight : ∀ ins ∈ initUnitLocals arity nLocals lo, CompileOps.isStraightInstr ins := by
    intro ins hMem
    simp only [initUnitLocals, List.mem_map] at hMem
    rcases hMem with ⟨_, _, rfl⟩
    exact trivial
  rw [stmtCodeLen_straightStmt _ hStraight]
  simp only [initUnitLocals, List.length_map, List.length_range]
  exact Nat.sub_le _ _

private theorem compileFFunc_size_le_tight (rt : WireRTIds) (w lo : Nat) (f : FFunc) :
    (compileFFunc rt w lo f).size ≤ ffuncLenTight f := by
  unfold compileFFunc compileFFuncBody ffuncLenTight
  rw [compileFunc_size]
  simp only [stmtCodeLen]
  exact Nat.add_le_add_right
    (Nat.add_le_add (stmtCodeLen_initUnitLocals_le f.arity f.nLocals lo)
      (stmtCodeLen_compileFStmt_le_tight rt w f.nLocals f.body)) 1

private theorem totalInstrs_append (p1 p2 : VMProg) :
    totalInstrs (p1 ++ p2) = totalInstrs p1 + totalInstrs p2 := by
  simp only [totalInstrs, Array.toList_append, List.map_append, List.sum_append]

private theorem totalInstrs_map_compileFFunc_le (rt : WireRTIds) (w lo : Nat) (p : FProg) :
    totalInstrs (p.map (compileFFunc rt w lo)) ≤ fprogLenTight p := by
  have hAux : ∀ l : List FFunc,
      ((l.map (compileFFunc rt w lo)).map Array.size).sum ≤ (l.map ffuncLenTight).sum := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (compileFFunc_size_le_tight rt w lo f) ih
  simp only [totalInstrs, fprogLenTight, Array.toList_map]
  exact hAux p.toList

private theorem fprogLenTight_append (p1 p2 : FProg) :
    fprogLenTight (p1 ++ p2) = fprogLenTight p1 + fprogLenTight p2 := by
  simp only [fprogLenTight, Array.toList_append, List.map_append, List.sum_append]

private theorem ffuncLenTight_sigHandleInitPrin (k : Nat) :
    ffuncLenTight (SigProg.sigHandleInitPrinFn k) =
      ffuncLenTight (SigProg.sigHandleInitPrinFn 0) := by
  simp only [ffuncLenTight, SigProg.sigHandleInitPrinFn, seqList, fstmtLenTight]

private theorem ffuncLenTight_sigInit (k : Nat) :
    ffuncLenTight (SigProg.sigInitFn k) =
      ffuncLenTight (SigProg.sigInitFn 0) := by
  simp only [ffuncLenTight, SigProg.sigInitFn, seqList, fstmtLenTight]

private theorem ffuncLenTight_sigWHandle (mOn mOff : Nat) :
    ffuncLenTight (sigWHandleFn mOn mOff) =
      ffuncLenTight (sigWHandleFn 0 0) := by
  simp only [ffuncLenTight, sigWHandleFn, seqList, fstmtLenTight]

private def testSetup0 : Setup :=
  { N_id := 0, N_recv := 0, N_opk := 0, N_no_opk := 0, N_send_opk := 0, N_send_no_opk := 0 }

private def testBudget0 : QueryBudget :=
  { q_ro := 0, q_roRoot := 0, q_total := 0, q_on := 0 }

private theorem fprogLenTight_avlFns : fprogLenTight (avlFns avlBaseId) ≤ 2000 := by
  decide

private theorem list_sum_take_drop (l : List Nat) (k : Nat) :
    l.sum = (l.take k).sum + (l.drop k).sum := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.sum_append]

private theorem fprogLenTight_primSigDdh_slice1 :
    (((primSigDdhCryptoFns cryptoBaseId).toList.map ffuncLenTight).take 10).sum ≤ 22000 := by
  decide

private theorem fprogLenTight_primSigDdh_slice2 :
    ((((primSigDdhCryptoFns cryptoBaseId).toList.map ffuncLenTight).drop 10).take 10).sum ≤ 21000 := by
  decide

private theorem fprogLenTight_primSigDdh_slice3 :
    (((primSigDdhCryptoFns cryptoBaseId).toList.map ffuncLenTight).drop 20).sum ≤ 10000 := by
  decide

private theorem fprogLenTight_primSigDdh :
    fprogLenTight (primSigDdhCryptoFns cryptoBaseId) ≤ 53000 := by
  unfold fprogLenTight
  let l := (primSigDdhCryptoFns cryptoBaseId).toList.map ffuncLenTight
  change l.sum ≤ 53000
  rw [list_sum_take_drop l 10, list_sum_take_drop (l.drop 10) 10, List.drop_drop]
  exact Nat.add_le_add fprogLenTight_primSigDdh_slice1
    (Nat.add_le_add fprogLenTight_primSigDdh_slice2 fprogLenTight_primSigDdh_slice3)

private theorem fprogLenTight_sigTail_slice1 :
    (((sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight).take 15).sum ≤ 5000 := by
  decide

private theorem fprogLenTight_sigTail_slice2 :
    ((((sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight).drop 15).take 15).sum ≤ 10000 := by
  decide

private theorem fprogLenTight_sigTail_slice3 :
    (((sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight).drop 30).sum ≤ 13000 := by
  decide

private theorem fprogLenTight_sigTail (targetOrd : Nat) (S : Setup) (b : QueryBudget) :
    fprogLenTight (sigTailFns targetOrd S b) ≤ 28000 := by
  have hMap : (sigTailFns targetOrd S b).toList.map ffuncLenTight =
      (sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight := by
    let l1 := (sigTailFns targetOrd S b).toList.map ffuncLenTight
    let l2 := (sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight
    change l1 = l2
    rw [← List.take_append_drop 28 l1, ← List.take_append_drop 28 l2]
    have hA : l1.take 28 = l2.take 28 := rfl
    rw [hA]
    congr 1
  unfold fprogLenTight
  rw [hMap]
  let l := (sigTailFns 0 testSetup0 testBudget0).toList.map ffuncLenTight
  change l.sum ≤ 28000
  rw [list_sum_take_drop l 15, list_sum_take_drop (l.drop 15) 15, List.drop_drop]
  exact Nat.add_le_add fprogLenTight_sigTail_slice1
    (Nat.add_le_add fprogLenTight_sigTail_slice2 fprogLenTight_sigTail_slice3)

private theorem fprogLenTight_sigWrap (b : QueryBudget) :
    fprogLenTight (sigWrapFns b) ≤ 3000 := by
  have hEq : fprogLenTight (sigWrapFns b) = fprogLenTight (sigWrapFns testBudget0) := by
    simp only [sigWrapFns, fprogLenTight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [ffuncLenTight_sigWHandle, ffuncLenTight_sigWHandle (min testBudget0.q_on testBudget0.q_total)]
  rw [hEq]
  decide

public theorem sig_keyIndQuerySchema_size (S : Setup) :
    (keyIndQuerySchema S).size = 131 := by
  simp only [keyIndQuerySchema, ShcrProg.keyIndQueryBranches, ShcrProg.sessionIdSchema,
    ShcrProg.sessionIdBranches, ShcrProg.preKeyBundleInputSchema, ShcrProg.handshakeHdrSchema,
    WireSchema.size, WireSchema.sizeList]

public theorem sig_keyIndRespSchema_size :
    keyIndRespSchema.size = 75 := by
  simp only [keyIndRespSchema, ShcrProg.keyIndRespBranches, ShcrProg.preKeyBundleInputSchema,
    ShcrProg.handshakeHdrSchema, Lib.Crypto.drKeySchema, WireSchema.size, WireSchema.sizeList]

public theorem sig_drv1CodecRegs_le (S : Setup) :
    drv1CodecRegs sigInSchema (keyIndQuerySchema S) keyIndRespSchema sigOutSchema ≤ 100 := by
  simp only [drv1CodecRegs, sigInSchema, sigOutSchema, keyIndQuerySchema, keyIndRespSchema,
    ShcrProg.keyIndQueryBranches, ShcrProg.keyIndRespBranches, ShcrProg.sessionIdSchema,
    ShcrProg.sessionIdBranches, ShcrProg.preKeyBundleInputSchema, ShcrProg.handshakeHdrSchema,
    Lib.Crypto.drKeySchema, decScratchRegs, WireCodecRT.decScratchRegsBranches, encScratchRegs,
    WireCodecRT.encScratchRegsBranches, rtMaxRegs]
  decide

public theorem sig_drv1Entry_len_fit {w : Nat} (hw : 64 ≤ w) (S : Setup) :
    Fits w (116 + 50 * sigInSchema.size + 75 * (keyIndQuerySchema S).size +
      25 * keyIndRespSchema.size + 25 * sigOutSchema.size) := by
  rw [sig_keyIndQuerySchema_size, sig_keyIndRespSchema_size]
  simp only [sigInSchema, sigOutSchema, WireSchema.size]
  exact fits_small hw (by decide)

public theorem drv1Prog_sigWitness_totalInstrs_le (w lo targetOrd : Nat) (S : Setup)
    (b : QueryBudget) (advAMaxBits outMaxBits : Nat) :
    totalInstrs (drv1Prog w lo (sigWitnessProg targetOrd S b) sigInSchema (keyIndQuerySchema S)
      keyIndRespSchema sigOutSchema advAMaxBits outMaxBits idSigWInit idSigWHandle idSigWFinish) ≤
      99000 := by
  unfold drv1Prog
  rw [totalInstrs_append]
  have hCF : totalInstrs (compileFProg w lo (sigWitnessProg targetOrd S b)) ≤ 86317 := by
    unfold compileFProg
    rw [totalInstrs_append]
    have hF : totalInstrs ((sigWitnessProg targetOrd S b).map
        (compileFFunc (wireRTIdsAt (Array.size (sigWitnessProg targetOrd S b))) w lo)) ≤ 86000 := by
      calc totalInstrs _ ≤ fprogLenTight (sigWitnessProg targetOrd S b) :=
            totalInstrs_map_compileFFunc_le _ w lo _
        _ = fprogLenTight (avlFns avlBaseId) +
            fprogLenTight (primSigDdhCryptoFns cryptoBaseId) +
            fprogLenTight (sigTailFns targetOrd S b) +
            fprogLenTight (sigWrapFns b) := by
            simp only [sigWitnessProg, sigFProg, fprogLenTight_append]
        _ ≤ 2000 + 53000 + 28000 + 3000 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              fprogLenTight_avlFns fprogLenTight_primSigDdh)
              (fprogLenTight_sigTail targetOrd S b))
              (fprogLenTight_sigWrap b)
        _ ≤ 86000 := by decide
    have hRT : totalInstrs (wireRTFuncs w) ≤ 317 := totalInstrs_wireRTFuncs_le w
    exact Nat.add_le_add hF hRT
  have hEntry : totalInstrs #[compileFunc (drv1EntryStmt
      (wireRTIdsAt (Array.size (sigWitnessProg targetOrd S b))) w sigInSchema
      (keyIndQuerySchema S) keyIndRespSchema sigOutSchema advAMaxBits outMaxBits
      idSigWInit idSigWHandle idSigWFinish)] ≤ 12000 := by
    simp only [totalInstrs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, compileFunc_size]
    have hE := drv1EntryStmt_codeLen_le
      (wireRTIdsAt (Array.size (sigWitnessProg targetOrd S b))) w sigInSchema
      (keyIndQuerySchema S) keyIndRespSchema sigOutSchema advAMaxBits outMaxBits
      idSigWInit idSigWHandle idSigWFinish
    rw [sig_keyIndQuerySchema_size, sig_keyIndRespSchema_size] at hE
    simp only [sigInSchema, sigOutSchema, WireSchema.size] at hE
    exact Nat.le_trans (Nat.add_le_add_right hE 1) (by decide)
  exact Nat.le_trans (Nat.add_le_add hCF hEntry) (by decide)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigWitnessProg
