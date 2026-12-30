/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain

meta import Lean
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86MemrchrCerts
import VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
import VerifiedLibraries.RustStdX86.Proofs.MemchrLeaves
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves

/-!
# Verified Stdout Write Chain Part 2 (`VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain2`)

Placement-generic tight-stack ProofLib V5 proofs completing the x86-64 `Stdout` write pipeline:
1. `core::slice::memchr::memrchr` (`memrchr_fnSpecAt`, `stackNeed = 128`, exact equivalence with
   `findLastByte` across tail scalar, 16-byte SWAR, and head scalar loops).
2. `BufWriter<StdoutRaw>::flush_buf` (`bufWriterFlushBuf_fnSpecAt`, arbitrary POSIX partial writes
   + trailing zero-length `memmove` + `len := 0`).
3. `<StdoutLock as Write>::write_all` (`stdoutLockWriteAll_fnSpecAt`, composing `memrchr`,
   `bufWriterFlushBuf`, `unixStdoutWriteAll`, `bufWriterWriteAllCold_tight`, and `memcpy`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86MemrchrCerts
open VerifiedLibraries.RustStdX86.Generated.RustStdX86StdoutCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6_swc2 :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2_swc2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem gotSlot_to_ptsTo_swc2 {pl : LinkPlacement} {ctx : X86.SepProp}
    {sym : String} {addr : BitVec 64}
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) (hEq : pl.symAddr sym = addr) :
    ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded (AsmCore.leBytes64 addr) := by
  have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
    rw [← hEq]; rfl
  have h1 : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded
      (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false))) := hGot
  rwa [hBytes] at h1

private theorem fnSpecAt_sysv6_to_ret2_swc2 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Ret2Cc
        stackNeed := s.stackNeed
        lm := s.lm
        tls := s.tls
        spec :=
          { cc := ccSysv6Ret2
            pre := s.spec.pre
            post := fun args rets =>
              match rets with
              | [r0, _] => s.spec.post args [r0]
              | _ => ⌜False⌝ } } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hCc] at hRun
  have hArgs : readCallConvArgs sysv6Ret2Cc rb = readCallConvArgs sysv6Cc rb := rfl
  rw [hArgs]
  refine X86.Reaches.mono_post (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hPres2 : SysvPreserved sysv6Ret2Cc rb rb' := hPres
  refine X86.pure_sepConj_intro_left hPres2 ?_
  have hRets1 : readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] := rfl
  have hRets2 : readCallConvRets sysv6Ret2Cc rb' =
      [.int .w64 (rb'.readReg64 .rax), .int .w64 (rb'.readReg64 .rdx)] := rfl
  rw [hRets1, hRets2]
  exact X86.Entails.rfl

private theorem entails_lhs_eq_swc2 {P P' Q : X86.SepProp} (h : P = P') (hQ : P' ⊢ Q) : P ⊢ Q :=
  h ▸ hQ

private theorem sep_ite_true_swc2 {b : Bool} {P A B : X86.SepProp} {inst : Decidable (b = true)}
    (hb : b = true) (hA : P ⊢ A) : P ⊢ @ite X86.SepProp (b = true) inst A B := by
  have : inst = instDecidableEqBool b true := Subsingleton.elim _ _
  subst this; simp [hb]; exact hA

private theorem sep_ite_false_swc2 {b : Bool} {P A B : X86.SepProp} {inst : Decidable (b = true)}
    (hb : b = false) (hB : P ⊢ B) : P ⊢ @ite X86.SepProp (b = true) inst A B := by
  have : inst = instDecidableEqBool b true := Subsingleton.elim _ _
  subst this; simp [hb]; exact hB

private theorem encodeLE_w64_len_swc2 (v : Val) (h : v.ty = .int .w64) :
    (Val.encodeLE .w64 v).length = 8 := by
  cases v with
  | int w _ => cases w <;> simp_all [Val.ty, Val.encodeLE, AsmCore.leBytes64]
  | _ => simp_all [Val.ty]

local macro "rw_lhs " "[" rules:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (apply entails_lhs_eq_swc2; · rw [$rules,*]))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

private theorem memrchr_l2_block_eq (blkId : BlockId) (b0 bOut : V4Block)
    (hGet : rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn.blocks[blkId]? = some b0)
    (hRaise : L2.raiseBlock .erased {} b0 = bOut) :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn.blocks[blkId]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn {} blkId (Or.inl rfl) hGet hRaise

private theorem memrchr_l2_cc :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn.cc = ccSysv6Ret2 :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn {}).1

private theorem memrchr_l2_entry :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn.entry = 0 :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn {}).2.1

private theorem memrchr_l2_allocas :
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn.allocas =
      [{ size := 8, align := 8 }] :=
  (L2.raiseFn_meta .erased rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn {}).2.2

meta section
open Lean Meta Elab Tactic

/-- Enter a `memrchr` L2 block by reducing ONLY that single block via `memrchr_l2_block_eq`. -/
private def runMemrchrEnter : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "memrchr_enter: goal is not an entailment"
  let rhs ← whnfR rhs0
  if !rhs.isAppOfArity ``wpBlockTerm 12 then
    throwError "memrchr_enter: RHS is not `wpBlockTerm`"
  let ba := rhs.getAppArgs
  let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
  let some blkIdx ← evalNatLit? blkId | throwError "memrchr_enter: non-literal block id"
  let l1Fn := mkConst ``rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrL1Fn
  let l1Lookup ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) l1Fn, mkNatLit blkIdx])
  if !l1Lookup.isAppOfArity ``Option.some 2 then
    throwError "memrchr_enter: L1 block lookup failed"
  let someL1 := l1Lookup.getAppArgs
  let b0 := someL1[1]!
  let emptyHints ← elabTerm (← `(({} : ProofLib.V4.L2.L2Hints))) (some (mkConst ``L2.L2Hints))
  let blkW ← whnfDefault (mkApp3 (mkConst ``L2.raiseBlock) (mkConst ``LeakModel.erased) emptyHints b0)
  let paramsRed ← whnfDefault (mkApp (mkConst ``V4Block.params) blkW)
  let opsRed ← whnfDefault (mkApp (mkConst ``V4Block.ops) blkW)
  let termRed ← whnfDefault (mkApp (mkConst ``V4Block.term) blkW)
  let bOut := mkApp3 (mkConst ``V4Block.mk) paramsRed opsRed termRed
  let hGet ← mkEqRefl l1Lookup
  let hRaise ← mkEqRefl bOut
  let hBlk := mkApp5 (mkConst ``memrchr_l2_block_eq) (mkNatLit blkIdx) b0 bOut hGet hRaise
  let (argElems, _) ← unpackListPrefix args
  let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
  let hRev ← mkEqRefl revArgs
  let jumpFn := mkAppN (mkConst ``wpBlockTerm)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
  let valListTy := mkApp (mkConst ``List [0]) (mkConst ``Val)
  let kLam ← withLocalDeclD `env' valListTy fun env' =>
    mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
      #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termRed, env'])
  let nextWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsRed, revArgs, kLam]
  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic pre nextWp)
  goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
    #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
      blkId, args, revArgs, bOut, pre, hBlk, hRev, mv])
  replaceMainGoal [mv.mvarId!]
  restoreConcreteEntailsGoal

end

local syntax "memrchr_enter" : tactic
local elab_rules : tactic | `(tactic| memrchr_enter) => runMemrchrEnter

private theorem flush_l2_block_eq (blkId : BlockId) (b0 bOut : V4Block)
    (hGet : rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn.blocks[blkId]? = some b0)
    (hRaise : L2.raiseBlock .erased {} b0 = bOut) :
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn.blocks[blkId]? = some bOut :=
  L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn {} blkId (Or.inl rfl) hGet hRaise

private theorem flush_l2_cc :
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn.cc = ccSysv6 :=
  (L2.raiseFn_meta .erased rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn {}).1

private theorem flush_l2_entry :
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn.entry = 0 :=
  (L2.raiseFn_meta .erased rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn {}).2.1

private theorem flush_l2_allocas :
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn.allocas =
      [{ size := 56, align := 8 }] :=
  (L2.raiseFn_meta .erased rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn {}).2.2

meta section
open Lean Meta Elab Tactic

/-- Enter a `flush_buf` L2 block by reducing ONLY that single block via `flush_l2_block_eq`. -/
private def runFlushEnter : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "flush_enter: goal is not an entailment"
  let rhs ← whnfR rhs0
  if !rhs.isAppOfArity ``wpBlockTerm 12 then
    throwError "flush_enter: RHS is not `wpBlockTerm`"
  let ba := rhs.getAppArgs
  let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
  let some blkIdx ← evalNatLit? blkId | throwError "flush_enter: non-literal block id"
  let l1Fn := mkConst ``rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaL1Fn
  let l1Lookup ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) l1Fn, mkNatLit blkIdx])
  if !l1Lookup.isAppOfArity ``Option.some 2 then
    throwError "flush_enter: L1 block lookup failed"
  let someL1 := l1Lookup.getAppArgs
  let b0 := someL1[1]!
  let emptyHints ← elabTerm (← `(({} : ProofLib.V4.L2.L2Hints))) (some (mkConst ``L2.L2Hints))
  let blkW ← whnfDefault (mkApp3 (mkConst ``L2.raiseBlock) (mkConst ``LeakModel.erased) emptyHints b0)
  let paramsRed ← whnfDefault (mkApp (mkConst ``V4Block.params) blkW)
  let opsRed ← whnfDefault (mkApp (mkConst ``V4Block.ops) blkW)
  let termRed ← whnfDefault (mkApp (mkConst ``V4Block.term) blkW)
  let bOut := mkApp3 (mkConst ``V4Block.mk) paramsRed opsRed termRed
  let hGet ← mkEqRefl l1Lookup
  let hRaise ← mkEqRefl bOut
  let hBlk := mkApp5 (mkConst ``flush_l2_block_eq) (mkNatLit blkIdx) b0 bOut hGet hRaise
  let (argElems, _) ← unpackListPrefix args
  let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
  let hRev ← mkEqRefl revArgs
  let jumpFn := mkAppN (mkConst ``wpBlockTerm)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
  let valListTy := mkApp (mkConst ``List [0]) (mkConst ``Val)
  let kLam ← withLocalDeclD `env' valListTy fun env' =>
    mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
      #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termRed, env'])
  let nextWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsRed, revArgs, kLam]
  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``AtomSep.IPM.IpmLogic.Entails) ops.propTy ops.logic pre nextWp)
  goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
    #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
      blkId, args, revArgs, bOut, pre, hBlk, hRev, mv])
  replaceMainGoal [mv.mvarId!]
  restoreConcreteEntailsGoal

end

local syntax "flush_enter" : tactic
local elab_rules : tactic | `(tactic| flush_enter) => runFlushEnter

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `core::slice::memchr::memrchr`
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for `core::slice::memchr::memrchr(needle, dataPtr, len)`.
    Returns `Option<usize>` in `(rax, rdx)`:
    - `[1, idx]` when `findLastByte bs (needle.truncate 8) = some idx`,
    - `[0, _]` when `findLastByte bs (needle.truncate 8) = none`. -/
@[expose] def memrchrFnSpec (needle dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stackNeed : Nat := 128)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = needle ∧ a1 = dataPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64⌝ ∗
          X86.ptsTo dataPtr dq bs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜match rets with
         | [r0, r1] =>
           match findLastByte bs (needle.truncate 8) with
           | some idx => r0 = .int .w64 1#64 ∧ r1 = .int .w64 (BitVec.ofNat 64 idx)
           | none => r0 = .int .w64 0#64
         | _ => False⌝ ∗
        X86.ptsTo dataPtr dq bs }

/-- Placement-generic ProofLib V5 proof of `core::slice::memchr::memrchr` (`stackNeed = 128`). -/
theorem memrchr_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (needle dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hIdxDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false) = false)
    (hIdxGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrAtomId) ctx
      (memrchrFnSpec needle dataPtr dq bs 128 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrAtomId
        else if s = 1 then pl.atomAddr lanon_d4451b03c4bd50e8970a792d1e55417f_216AtomId
        else if s = 2 then pl.symAddr "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail"
        else pl.atomAddr lanon_d4451b03c4bd50e8970a792d1e55417f_217AtomId
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 128 else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall)
      (by show x86CertCallConvTable.lookup
            rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn.cc = some sysv6Ret2Cc
          rw [memrchr_l2_cc]; exact lookup_ccSysv6Ret2_swc2)
      (fun envCtx hSym _ hCal => ?_)
    exact rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrLowerCert
      (calleeStack := env.stackOf)
      { codeLoaded := hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨hIdxDef, by rw [hSym]; simp [env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc _ => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact gotSlot_to_ptsTo_swc2 hIdxGot (by rw [hSym]; simp [env])
        calleeStacks := fun c hc => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            simp [env, rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert]
        dataRefAddrs := fun d hd => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
        dataRefGotSlots := fun d hd hGotFlag => by
          simp only [rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> simp at hGotFlag
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6Ret2_swc2 fun args => ?_
  dsimp only [memrchrFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hLenLt⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) memrchr_l2_cc fun ab _ => ?_
    rw [memrchr_l2_allocas]
    dsimp only [midAllocaRes, midAllocaResAux, wpFnTerm]
    change (X86.ptsTo dataPtr dq bs ∗
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp, memrchr_l2_entry]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsTo dataPtr dq bs ∗ X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    let arch := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let fn := rNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchrCert.toMidFn.fn
    let post : List Val → X86.SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗
        (⌜match rets with
          | [r0, r1] =>
            match findLastByte bs (needle.truncate 8) with
            | some idx => r0 = .int .w64 1#64 ∧ r1 = .int .w64 (BitVec.ofNat 64 idx)
            | none => r0 = .int .w64 0#64
          | _ => False⌝ ∗
         X86.ptsTo dataPtr dq bs))
    memrchr_enter
    prog_steps
    rename_i uSlot huTy
    have hSlotLen : (Val.encodeLE .w64 uSlot).length = 8 := encodeLE_w64_len_swc2 uSlot huTy
    let res : X86.SepProp :=
      X86.ptsTo dataPtr dq bs ∗ X86.ptsTo (ab 0) .full (Val.encodeLE .w64 uSlot)
    have hReclaim : ∀ (P : X86.SepProp),
        (X86.ptsTo (ab 0) .full (Val.encodeLE .w64 uSlot) ∗ P) ⊢
        |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗ P) := by
      intro P
      have hUn : X86.ptsTo (ab 0) .full (Val.encodeLE .w64 uSlot) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
        have h := X86.ptsTo_to_uninit (ab 0) (Val.encodeLE .w64 uSlot)
        rwa [hSlotLen] at h
      refine X86.Entails.trans (X86.sepConj_mono_left P hUn) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ P) (X86.bupd_mono ?_)
      rw [X86.sepConj_emp]
      exact X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) (by sep_perm)
    -- Block 15: return `(rax, rdx)`
    have hBlk15_none : ∀ (r8v : Val), findLastByte bs (needle.truncate 8) = none →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 15 [.int .w64 0#64, r8v] := by
      intro r8v hNone
      memrchr_enter; prog_steps
      dsimp only [res, post]; norm_l2; rw [hNone]; dsimp only
      refine X86.Entails.trans ?_ (hReclaim _)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ab 0) .full (Val.encodeLE .w64 uSlot) ∗ X86.ptsTo dataPtr dq bs)) ?_
      exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left trivial X86.Entails.rfl)
    have hBlk15_some : ∀ (idx : Nat), findLastByte bs (needle.truncate 8) = some idx →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 15 [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)] := by
      intro idx hSome
      memrchr_enter; prog_steps
      dsimp only [res, post]; norm_l2; rw [hSome]; dsimp only
      refine X86.Entails.trans ?_ (hReclaim _)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (ab 0) .full (Val.encodeLE .w64 uSlot) ∗ X86.ptsTo dataPtr dq bs)) ?_
      exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left ⟨trivial, rfl⟩ X86.Entails.rfl)
    have hBlk14_some : ∀ (idx : Nat), findLastByte bs (needle.truncate 8) = some idx →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 14 [.int .w64 (BitVec.ofNat 64 idx)] := by
      intro idx hSome
      memrchr_enter; repeat prog_pure; prog_term
      exact hBlk15_some idx hSome
    have hBlk6_some : ∀ (idx : Nat), findLastByte bs (needle.truncate 8) = some idx →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 6 [.int .w64 (BitVec.ofNat 64 idx)] := by
      intro idx hSome
      memrchr_enter; prog_steps 1
      exact hBlk14_some idx hSome
    -- Helper: `BitVec.ofNat 64 (cur + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 cur`
    have hDec64 : ∀ cur : Nat,
        BitVec.ofNat 64 (cur + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 cur := by
      intro cur
      rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0#64 from rfl,
        BitVec.add_zero]
    -- Block 12: head scalar loop (`cur` down to `0`)
    have hBlk12 : ∀ (cur : Nat) (r8v : Val), cur ≤ bs.length →
        findLastByte bs (needle.truncate 8) = findLastByteUpTo bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 12
          [.int .w64 0#64, .int .w64 dataPtr, .int .w64 needle, r8v, .int .w64 (BitVec.ofNat 64 cur)] := by
      intro cur
      induction cur with
      | zero =>
        intro r8v _ hInv
        memrchr_enter; prog_steps
        simp only [BitVec.and_self]
        exact hBlk15_none r8v (by simpa [findLastByteUpTo_zero] using hInv)
      | succ k ih =>
        intro r8v hLe hInv
        memrchr_enter; prog_steps
        have hNz : ((BitVec.ofNat 64 (k + 1) &&& BitVec.ofNat 64 (k + 1)) == 0#64) = false := by
          rw [BitVec.and_self]; apply beq_false_of_ne; intro hEq
          have hTo := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)] at hTo
          omega
        refine sep_ite_false_swc2 hNz ?_
        memrchr_enter; prog_steps 3; norm_l2
        have hKlt : k < bs.length := by omega
        have hAddrEq : dataPtr + BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 =
            dataPtr + BitVec.ofNat 64 k := by
          rw [BitVec.add_assoc, hDec64 k]
        dsimp only [res]
        rw_lhs [ptsTo_split_byte (cur := k) hKlt hLenLt]
        rw [hAddrEq]
        prog_steps
        rw_lhs [← ptsTo_split_byte (cur := k) hKlt hLenLt]
        rw [hDec64 k]
        by_cases hMatch : bs[k]'hKlt = needle.truncate 8
        · refine sep_ite_false_swc2 (by simp [hMatch]) ?_
          exact hBlk14_some k (hInv.trans (findLastByteUpTo_succ_eq hKlt hMatch))
        · refine sep_ite_true_swc2 (by simp [hMatch]) ?_
          exact ih (.int .w64 (BitVec.ofNat 64 k)) (by omega)
            (hInv.trans (findLastByteUpTo_succ_ne hKlt hMatch))
    -- Block 10: entry to head scalar loop (`cur ≤ bs.length`)
    have hBlk10 : ∀ (cur : Nat) (r8v : Val), cur ≤ bs.length →
        findLastByte bs (needle.truncate 8) = findLastByteUpTo bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 10
          [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr, .int .w64 needle,
           r8v, .int .w64 (BitVec.ofNat 64 cur)] := by
      intro cur r8v hLe hInv
      memrchr_enter; prog_steps; norm_l2
      have hCondF : BitVec.ult (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 cur) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt,
          Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
      refine sep_ite_false_swc2 hCondF ?_
      memrchr_enter; repeat prog_pure; prog_term
      exact hBlk12 cur r8v hLe hInv
    -- Block 8: 16-byte SWAR loop (`rcxN ≤ cur ≤ bs.length`, `(cur - rcxN) % 16 = 0`)
    let repNeedle : BitVec 64 := (0x0101010101010100#64 + 1#64) * (needle.truncate 8).zeroExtend 64
    have hBlk8 : ∀ (rem cur rcxN : Nat), cur = rcxN + rem → cur ≤ bs.length → rem % 16 = 0 →
        findLastByte bs (needle.truncate 8) = findLastByteUpTo bs (needle.truncate 8) cur →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 8
          [.int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 rcxN),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr, .int .w64 needle,
           .int .w64 0x8080808080808080#64, .int .w64 0x0101010101010100#64,
           .int .w64 repNeedle] := by
      intro rem
      induction rem using Nat.strongRecOn with
      | _ rem ih =>
        intro cur rcxN hEq hLe hMod hInv
        memrchr_enter; prog_steps
        by_cases hDone : rem = 0
        · have hCurEq : cur = rcxN := by omega
          subst hCurEq
          have hUleT : BitVec.ule (BitVec.ofNat 64 cur) (BitVec.ofNat 64 cur) = true := by
            simp [BitVec.ule]
          refine sep_ite_true_swc2 hUleT ?_
          exact hBlk10 cur (.int .w64 0x8080808080808080#64) hLe hInv
        · have hGe16 : 16 ≤ rem := by omega
          have hCondF : BitVec.ule (BitVec.ofNat 64 cur) (BitVec.ofNat 64 rcxN) = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show rcxN < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
          refine sep_ite_false_swc2 hCondF ?_
          prog_steps 1; prog_steps 3
          have hSub16 : BitVec.ofNat 64 cur + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (cur - 16) := by
            have hk : BitVec.ofNat 64 cur = BitVec.ofNat 64 (cur - 16) + BitVec.ofNat 64 16 := by
              rw [← BitVec.ofNat_add, show cur - 16 + 16 = cur by omega]
            rw [hk, BitVec.add_assoc,
              show BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 from rfl, BitVec.add_zero]
          have hSub8 : BitVec.ofNat 64 cur + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (cur - 8) := by
            have hk : BitVec.ofNat 64 cur = BitVec.ofNat 64 (cur - 8) + BitVec.ofNat 64 8 := by
              rw [← BitVec.ofNat_add, show cur - 8 + 8 = cur by omega]
            rw [hk, BitVec.add_assoc,
              show BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 = 0#64 from rfl, BitVec.add_zero]
          have hA16 : dataPtr + BitVec.ofNat 64 cur + 0xfffffffffffffff0#64 =
              dataPtr + BitVec.ofNat 64 (cur - 16) := by rw [BitVec.add_assoc, hSub16]
          have hA8 : dataPtr + BitVec.ofNat 64 cur + 0xfffffffffffffff8#64 =
              dataPtr + BitVec.ofNat 64 (cur - 8) := by rw [BitVec.add_assoc, hSub8]
          dsimp only [res]
          rw_lhs [ptsTo_split_word64 (cur := cur - 16) (by omega) hLenLt]
          rw [hA16]
          prog_steps 2
          rw_lhs [← ptsTo_split_word64 (cur := cur - 16) (by omega) hLenLt]
          rw_lhs [ptsTo_split_word64 (cur := cur - 8) (by omega) hLenLt]
          rw [hA8]
          prog_steps 3
          rw_lhs [← ptsTo_split_word64 (cur := cur - 8) (by omega) hLenLt]
          rw [hSub16]
          let w0 := X86.Obj.word64OfBytesLE bs (cur - 16)
          let w1 := X86.Obj.word64OfBytesLE bs (cur - 8)
          let x0 := w0 ^^^ repNeedle
          let x1 := w1 ^^^ repNeedle
          let m := (((0x0101010101010100#64 - x0) ||| x0) &&& 0x8080808080808080#64) &&&
            ((0x0101010101010100#64 - x1) ||| x1)
          by_cases hNoHit : m = 0x8080808080808080#64
          · refine sep_ite_true_swc2 (by simp only [beq_iff_eq]; exact hNoHit) ?_
            have hNoMatch := swar16_no_match (bs := bs) (cur := cur - 16) (needle := needle)
              (by omega) (by
                dsimp only [m, x0, x1, w0, w1, repNeedle] at hNoHit
                rw [show (0x0101010101010100#64 + 1#64) = 0x0101010101010101#64 from rfl,
                  show cur - 8 = cur - 16 + 8 by omega] at hNoHit
                exact hNoHit)
            have hStep : findLastByteUpTo bs (needle.truncate 8) cur =
                findLastByteUpTo bs (needle.truncate 8) (cur - 16) := by
              have h := findLastByteUpTo_step_block (bs := bs) (needle := needle.truncate 8)
                (lo := cur - 16) (n := 16) (by omega) (fun j hj h1 h2 => by
                  simpa [show cur - 16 + (j - (cur - 16)) = j by omega] using
                    hNoMatch (j - (cur - 16)) (by omega))
              simpa [show cur - 16 + 16 = cur by omega] using h
            exact ih (rem - 16) (by omega) (cur - 16) rcxN (by omega) (by omega) (by omega)
              (hInv.trans hStep)
          · refine sep_ite_false_swc2 (by
              have hF : (m == 0x8080808080808080#64) = false := beq_false_of_ne hNoHit
              simpa [m, x0, x1, w0, w1, repNeedle] using hF) ?_
            exact hBlk10 cur (.int .w64 0x8080808080808080#64) hLe hInv
    -- Block 3: tail scalar loop (`bs.length` down to `midEnd`), then Block 7 -> Block 8
    have hBlk3 : ∀ (midEnd rcxN : Nat), rcxN ≤ midEnd → midEnd ≤ bs.length → (midEnd - rcxN) % 16 = 0 →
        res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
          (fun o _ => runCfg.onExit o) 3
          [.int .w64 (BitVec.ofNat 64 midEnd), .int .w64 (BitVec.ofNat 64 rcxN),
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr, .int .w64 needle] := by
      intro midEnd rcxN hRcxLe hMidLe hMod16
      memrchr_enter; repeat prog_pure; prog_term
      have hTailLoop : ∀ (rem cur : Nat), cur = midEnd + rem → cur ≤ bs.length →
          findLastByte bs (needle.truncate 8) = findLastByteUpTo bs (needle.truncate 8) cur →
          res ⊢ wpBlockTerm arch .erased env.toV4 env.callCfg fn ab post post
            (fun o _ => runCfg.onExit o) 4
            [.int .w64 (BitVec.ofNat 64 midEnd), .int .w64 (BitVec.ofNat 64 rcxN),
             .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr, .int .w64 needle,
             .int .w64 (-BitVec.ofNat 64 midEnd), .int .w64 (BitVec.ofNat 64 cur)] := by
        intro rem
        induction rem with
        | zero =>
          intro cur hEq hLe hInv
          have hCurEq : cur = midEnd := by omega
          subst hCurEq
          memrchr_enter; prog_steps; norm_l2
          refine sep_ite_true_swc2 (by
            have h0 : -BitVec.ofNat 64 cur + BitVec.ofNat 64 cur = 0#64 := by
              rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
            simp [h0]) ?_
          memrchr_enter; repeat prog_pure; prog_term
          exact hBlk8 (cur - rcxN) cur rcxN (by omega) hMidLe hMod16 hInv
        | succ k ih =>
          intro cur hEq hLe hInv
          memrchr_enter; prog_steps; norm_l2
          have hNz : ((-BitVec.ofNat 64 midEnd) + BitVec.ofNat 64 cur == 0#64) = false := by
            apply beq_false_of_ne; intro hZ
            have hEqBv : BitVec.ofNat 64 cur = BitVec.ofNat 64 midEnd := by
              have h1 := congrArg (· + BitVec.ofNat 64 midEnd) hZ
              rw [BitVec.add_comm (-BitVec.ofNat 64 midEnd), BitVec.add_assoc,
                BitVec.add_comm (-BitVec.ofNat 64 midEnd), ← BitVec.sub_eq_add_neg, BitVec.sub_self,
                BitVec.add_zero, BitVec.zero_add] at h1
              exact h1
            have hTo := congrArg BitVec.toNat hEqBv
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show cur < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show midEnd < 2 ^ 64 by omega)] at hTo
            omega
          refine sep_ite_false_swc2 hNz ?_
          memrchr_enter; prog_steps 3; norm_l2
          have hKlt : cur - 1 < bs.length := by omega
          have hCurSucc : cur = (cur - 1) + 1 := by omega
          have hDecCur : BitVec.ofNat 64 cur + 0xffffffffffffffff#64 = BitVec.ofNat 64 (cur - 1) := by
            rw [hCurSucc]; exact hDec64 (cur - 1)
          have hAddrEq : dataPtr + BitVec.ofNat 64 cur + 0xffffffffffffffff#64 =
              dataPtr + BitVec.ofNat 64 (cur - 1) := by rw [BitVec.add_assoc, hDecCur]
          dsimp only [res]
          rw_lhs [ptsTo_split_byte (cur := cur - 1) hKlt hLenLt]
          rw [hAddrEq]
          prog_steps
          rw_lhs [← ptsTo_split_byte (cur := cur - 1) hKlt hLenLt]
          rw [hDecCur]
          by_cases hMatch : bs[cur - 1]'hKlt = needle.truncate 8
          · refine sep_ite_false_swc2 (by simp [hMatch]) ?_
            exact hBlk6_some (cur - 1) (hInv.trans (by
              rw [hCurSucc]; exact findLastByteUpTo_succ_eq hKlt hMatch))
          · refine sep_ite_true_swc2 (by simp [hMatch]) ?_
            exact ih (cur - 1) (by omega) (by omega) (hInv.trans (by
              rw [hCurSucc]; exact findLastByteUpTo_succ_ne hKlt hMatch))
      exact hTailLoop (bs.length - midEnd) bs.length (by omega) (Nat.le_refl _) rfl
    -- Block 0: alignment calculation + branch on `len < alignOff`
    let alignBv : BitVec 64 := ((dataPtr + 7#64) &&& 0xfffffffffffffff8#64) - dataPtr
    have hAlignLe7 : alignBv.toNat ≤ 7 := alignOff_toNat_le_seven dataPtr
    have hAlignOfNat : BitVec.ofNat 64 alignBv.toNat = alignBv := by simp
    by_cases hShort : bs.length < alignBv.toNat
    · have hUltT : BitVec.ult (BitVec.ofNat 64 bs.length) alignBv = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt, decide_eq_true_eq]
        exact hShort
      refine sep_ite_true_swc2 hUltT ?_
      exact X86.Entails.trans (by dsimp only [res]; sep_perm)
        (hBlk3 bs.length bs.length (Nat.le_refl _) (Nat.le_refl _) (by omega))
    · have hUltF : BitVec.ult (BitVec.ofNat 64 bs.length) alignBv = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt, decide_eq_false_iff_not]
        exact hShort
      refine sep_ite_false_swc2 hUltF ?_
      memrchr_enter; prog_steps; norm_l2
      let tailBv : BitVec 64 :=
        (((BitVec.ofNat 64 bs.length).truncate 32 - alignBv.truncate 32) &&& 0xf#32).zeroExtend 64
      have hTailNat : tailBv.toNat = (bs.length - alignBv.toNat) % 16 := by
        have hSubMod : (((BitVec.ofNat 64 bs.length).truncate 32 - alignBv.truncate 32).toNat) % 16 =
            (bs.length - alignBv.toNat) % 16 := by
          have hA : (alignBv.truncate 32).toNat = alignBv.toNat := by
            simp [BitVec.truncate, BitVec.toNat_setWidth]; omega
          have hB : ((BitVec.ofNat 64 bs.length).truncate 32).toNat = bs.length % 2 ^ 32 := by
            simp [BitVec.truncate, BitVec.toNat_ofNat]
          rw [BitVec.toNat_sub, hA, hB]
          have hDvd : 16 ∣ 2 ^ 32 := by decide
          omega
        have hAnd15 : ∀ x : BitVec 32, (x &&& 0xf#32).toNat = x.toNat % 16 := by
          intro x
          have h : (x &&& 0xf#32).toNat = x.toNat &&& (2 ^ 4 - 1) := by
            simp [BitVec.toNat_and]
          rw [h, Nat.and_two_pow_sub_one_eq_mod]
        dsimp only [tailBv]
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hAnd15, hSubMod]
        exact Nat.mod_eq_of_lt (by omega)
      have hTailLe : tailBv.toNat ≤ bs.length - alignBv.toNat := by
        rw [hTailNat]; exact Nat.mod_le _ _
      have hNoUnderflow : BitVec.ult (BitVec.ofNat 64 bs.length) tailBv = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt, decide_eq_false_iff_not]
        omega
      refine sep_ite_false_swc2 hNoUnderflow ?_
      memrchr_enter; prog_steps 1; norm_l2
      have hMidEq : BitVec.ofNat 64 bs.length - tailBv =
          BitVec.ofNat 64 (bs.length - tailBv.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt]; omega))]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt,
          Nat.mod_eq_of_lt (show bs.length - tailBv.toNat < 2 ^ 64 by omega)]
      rw [hMidEq, show ((dataPtr + 7#64 &&& 0xfffffffffffffff8#64) - dataPtr) =
          BitVec.ofNat 64 alignBv.toNat from hAlignOfNat.symm]
      exact X86.Entails.trans (by dsimp only [res]; sep_perm)
        (hBlk3 (bs.length - tailBv.toNat) alignBv.toNat (by omega) (by omega) (by omega))
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. `BufWriter<StdoutRaw>::flush_buf`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Placement-generic ProofLib V5 proof of `BufWriter<StdoutRaw>::flush_buf`.
    Handles arbitrary POSIX partial writes (`1 ≤ n ≤ rem`), trailing zero-length `memmove`,
    and resets `[selfPtr + 0x10] := 0`. -/
theorem bufWriterFlushBuf_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfPtr bufPtr len : BitVec 64) (panicked : BitVec 8)
    (Inv : Nat → X86.SepProp)
    (writeStackNeed memmoveStackNeed stackNeed : Nat)
    (hLenNeNeg : len ≠ 0xffffffffffffffff#64)
    (hStackMin : 256 ≤ stackNeed)
    (hWriteStack : writeStackNeed + 112 ≤ stackNeed)
    (hMemmoveStack : memmoveStackNeed + 112 ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym "write" false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym "write" false))
    (hErrnoDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hErrnoGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hOsFnDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false) = false)
    (hOsFnGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hGetOsDef : pl.isUndefWeakTarget (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false) = false)
    (hGetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions" false))
    (hSetOsDef : pl.isUndefWeakTarget (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false) = false)
    (hSetOsGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner" false))
    (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemmoveGot : ctx ⊢ GotSlotFrozen pl (.sym "memmove" false))
    (hIdxDef : pl.isUndefWeakTarget (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false) = false)
    (hIdxGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail" false))
    (hUnwDef : pl.isUndefWeakTarget (.sym "_Unwind_Resume" false) = false)
    (hPanDef : pl.isUndefWeakTarget (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false) = false)
    (hPanGot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup" false))
    (hWrite : ∀ (k : Nat), k < len.toNat →
      FnSpecAt runCfg (pl.symAddr "write") ctx
        (posixWriteStdoutFnSpec (bufPtr + BitVec.ofNat 64 k) (len - BitVec.ofNat 64 k)
          (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls))
    (hMemmove : len ≠ 0#64 →
      FnSpecAt runCfg (pl.symAddr "memmove") ctx
        (memmoveZeroFnSpec bufPtr (bufPtr + len) (Inv len.toNat) memmoveStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
      (flushBufOkFnSpec selfPtr
        (X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Inv 0)
        (X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full 0#64 ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [if len = 0#64 then panicked else 0#8] ∗ Inv len.toNat)
        stackNeed tls) := by
  let cert := { rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert with
    stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert_ok
      hStackMin
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId
        else if s = 1 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_327AtomId
        else if s = 2 then pl.symAddr "write"
        else if s = 3 then pl.symAddr "__errno_location"
        else if s = 4 then pl.symAddr "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS"
        else if s = 5 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_71AtomId
        else if s = 6 then pl.symAddr "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions16get_os_functions"
        else if s = 7 then pl.symAddr "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner"
        else if s = 8 then pl.symAddr "memmove"
        else if s = 9 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_370AtomId
        else if s = 10 then pl.symAddr "_RNvNtNtCs9L9tuJX2du2_4core5slice5index16slice_index_fail"
        else if s = 11 then pl.atomAddr rINvNtCs9L9tuJX2du2_4core3ptr9drop_glueNtNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtBI_9BufWriterpE9flush_buf8BufGuardEBOAtomId
        else if s = 12 then pl.symAddr "_Unwind_Resume"
        else pl.symAddr "_RNvNtCs9L9tuJX2du2_4core9panicking16panic_in_cleanup"
      calls := fun s cId sp =>
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ ∃ (k : Nat), k < len.toNat ∧
          let base := (posixWriteStdoutFnSpec (bufPtr + BitVec.ofNat 64 k) (len - BitVec.ofNat 64 k)
            (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls).spec
          sp = { cc := ccSysv6Ret2, pre := base.pre,
                 post := fun args rets => match rets with | [r0, _] => base.post args [r0] | _ => ⌜False⌝ }) ∨
        (s = 8 ∧ cId = ccSysv6 ∧ len ≠ 0#64 ∧
          sp = (memmoveZeroFnSpec bufPtr (bufPtr + len) (Inv len.toNat) memmoveStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then stackNeed else if s = 2 then writeStackNeed else if s = 8 then memmoveStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0 cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6_swc2
      (fun envCtx hSym hIndEq hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, k, hk, rfl⟩ | ⟨rfl, rfl, hNe, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_swc2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2_swc2 rfl (hWrite k hk)
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6_swc2] at hLk
        cases hLk; exact hMemmove hNe
    · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_swc2 hCertOk
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hWriteDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hErrnoDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hGetOsDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hSetOsDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hMemmoveDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hMemmoveDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hIdxDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hUnwDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hPanDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact gotSlot_to_ptsTo_swc2 hWriteGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hErrnoGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hGetOsGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hSetOsGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hMemmoveGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hMemmoveGot (by rw [hSym]; simp [env])
            · exact gotSlot_to_ptsTo_swc2 hIdxGot (by rw [hSym]; simp [env])
            · simp at hGotFlag
            · simp at hGotFlag
            · exact gotSlot_to_ptsTo_swc2 hPanGot (by rw [hSym]; simp [env])
          calleeStacks := fun c hc => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [env, cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert]; omega)
          dataRefAddrs := fun d hd => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨hOsFnDef, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGotFlag => by
            simp only [cert, rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl
            · simp at hGotFlag
            · exact gotSlot_to_ptsTo_swc2 hOsFnGot (by rw [hSym]; simp [env])
            · simp at hGotFlag
            · simp at hGotFlag
            · simp at hGotFlag
          callIndSound := fun _ _ _ _ _ _ hInd => by rw [hIndEq] at hInd; cases hInd
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_swc2 fun args => ?_
  dsimp only [flushBufOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hSelf => ?_
    rcases hSelf.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) flush_l2_cc fun ab _ => ?_
    have hFnEq : cert.toMidFn.fn =
        rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn := rfl
    rw [hFnEq, flush_l2_allocas]
    dsimp only [midAllocaRes, midAllocaResAux, wpFnTerm]
    change ((X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
             X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
             X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Inv 0) ∗
            (⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 56 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp, flush_l2_entry]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗
        (X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Inv 0 ∗
         X86.ptsToUninit (ab 0) 56))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    let postFn : List Val → X86.SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 56 ∗ X86.emp)) ∗
        (⌜rets = [.int .w64 0#64]⌝ ∗
         X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full 0#64 ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [if len = 0#64 then panicked else 0#8] ∗
         Inv len.toNat))
    unfold X86.ptsToU64
    flush_enter; prog_steps
    by_cases hZero : len = 0#64
    · subst hZero
      simp only [beq_self_eq_true, ↓reduceIte]
      flush_enter; prog_steps
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      norm_l2; rw [X86.sepConj_emp]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit (ab 0) 56 ∗
          (X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
           X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 0#64) ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Inv 0))) ?_
      refine X86.sepConj_mono (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
      exact X86.pure_sepConj_intro_left trivial (by sep_perm)
    · have hNz : (len == 0#64) = false := beq_false_of_ne hZero
      simp only [hNz, Bool.false_eq_true, ↓reduceIte]
      -- Split 56-byte frame `[ab 0 .. ab 0 + 56)` into `24 + 8 + 8 + 8 + 8`
      have hSplit56 : X86.ptsToUninit (ab 0) 56 =
          X86.ptsToUninit (ab 0) 24 ∗
          X86.ptsToUninit (ab 0 + 24#64) 8 ∗
          X86.ptsToUninit (ab 0 + 32#64) 8 ∗
          X86.ptsToUninit (ab 0 + 40#64) 8 ∗
          X86.ptsToUninit (ab 0 + 48#64) 8 := by
        have h1 := X86.ptsToUninit_add (addr := ab 0) (n := 24) (m := 32) (by omega)
        have h2 := X86.ptsToUninit_add (addr := ab 0 + 24#64) (n := 8) (m := 24) (by omega)
        have h3 := X86.ptsToUninit_add (addr := ab 0 + 32#64) (n := 8) (m := 16) (by omega)
        have h4 := X86.ptsToUninit_add (addr := ab 0 + 40#64) (n := 8) (m := 8) (by omega)
        rw [show ab 0 + BitVec.ofNat 64 24 = ab 0 + 24#64 by rfl] at h1
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) + BitVec.ofNat 64 8 = 32#64 from rfl] at h2
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 8 = 40#64 from rfl] at h3
        rw [BitVec.add_assoc, show (40#64 : BitVec 64) + BitVec.ofNat 64 8 = 48#64 from rfl] at h4
        rw [h1, h2, h3, h4]
      refine X86.Entails.trans (by rw [hSplit56]; sep_perm :
        _ ⊢ (X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
             X86.ptsToUninit (ab 0 + 32#64) 8 ∗
             X86.ptsToUninit (ab 0 + 40#64) 8 ∗
             X86.ptsToUninit (ab 0 + 48#64) 8 ∗
             X86.ptsToUninit (ab 0 + 24#64) 8 ∗
             X86.ptsToUninit (ab 0) 24 ∗
             X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len) ∗
             X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Inv 0)) ?_
      flush_enter
      repeat (first | prog_load | prog_store | prog_pure)
      prog_term
      let locAddr : BitVec 64 := pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_327AtomId
      let frameRes : X86.SepProp :=
        X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
        X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len) ∗
        X86.ptsToUninit (ab 0) 24 ∗
        X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ∗
        X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ∗
        X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ∗
        X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr)
      have hFrameReclaim : ∀ (R : X86.SepProp),
          (X86.ptsToUninit (ab 0) 24 ∗
           X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ∗
           X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ∗
           X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ∗
           X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr) ∗ R) ⊢
          |==> ((⌜(ab 0).toNat + 56 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 56 ∗ X86.emp)) ∗ R) := by
        intro R
        have u1 : X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ⊢
            |==> X86.ptsToUninit (ab 0 + 24#64) 8 := X86.ptsTo_to_uninit _ _
        have u2 : X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ⊢
            |==> X86.ptsToUninit (ab 0 + 32#64) 8 := X86.ptsTo_to_uninit _ _
        have u3 : X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ⊢
            |==> X86.ptsToUninit (ab 0 + 40#64) 8 := X86.ptsTo_to_uninit _ _
        have u4 : X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr) ⊢
            |==> X86.ptsToUninit (ab 0 + 48#64) 8 := X86.ptsTo_to_uninit _ _
        have hAll :
            (X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ∗
             X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ∗
             X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ∗
             X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr)) ⊢
            |==> (X86.ptsToUninit (ab 0 + 24#64) 8 ∗
                  X86.ptsToUninit (ab 0 + 32#64) 8 ∗
                  X86.ptsToUninit (ab 0 + 40#64) 8 ∗
                  X86.ptsToUninit (ab 0 + 48#64) 8) :=
          X86.Entails.trans (X86.sepConj_mono u1 (X86.Entails.trans (X86.sepConj_mono u2
            (X86.Entails.trans (X86.sepConj_mono u3 u4) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)))
            (X86.bupd_sepConj _ _)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ∗
                X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ∗
                X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr)) ∗
               (X86.ptsToUninit (ab 0) 24 ∗ R))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hAll) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        rw [X86.sepConj_emp]
        refine X86.Entails.trans (by rw [hSplit56]; sep_perm :
          _ ⊢ (X86.ptsToUninit (ab 0) 56 ∗ R)) ?_
        exact X86.sepConj_mono_left R (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl)
      -- Write loop at Block 3: `k` written so far (`k < len.toNat`)
      have hLoop : ∀ (rem k : Nat) (pByte : BitVec 8) (p0 p4 p5 : Val),
          k + rem = len.toNat → 0 < rem →
          (frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [pByte] ∗ Inv k) ⊢
          wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
            .erased env.toV4 env.callCfg
            rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaCert.toMidFn.fn
            ab postFn postFn
            (fun o _ => runCfg.onExit o) 3
            [p0, .int .w64 len, .int .w64 selfPtr, .int .w64 (ab 0 + 96#64), p4, p5,
             .int .w64 (BitVec.ofNat 64 k)] := by
        intro rem
        induction rem using Nat.strongRecOn with
        | _ rem ih =>
          intro k pByte p0 p4 p5 hSum hPos
          have hkLt : k < len.toNat := by omega
          let baseSpec := (posixWriteStdoutFnSpec (bufPtr + BitVec.ofNat 64 k)
            (len - BitVec.ofNat 64 k) (Inv k) (fun n => Inv (k + n.toNat)) writeStackNeed tls).spec
          let ret2Spec : V4CallSpec X86.SepProp :=
            { cc := ccSysv6Ret2, pre := baseSpec.pre,
              post := fun args rets => match rets with | [r0, _] => baseSpec.post args [r0] | _ => ⌜False⌝ }
          dsimp only [frameRes]
          flush_enter; prog_steps
          refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
            (sym := 2) (cc := ccSysv6Ret2) (spec := ret2Spec)
            (F := frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [1#8])
            (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
            (Or.inl ⟨rfl, rfl, k, hkLt, rfl⟩) ?_ ?_
          · change _ ⊢ (_ ∗ _)
            dsimp only [ret2Spec, baseSpec, posixWriteStdoutFnSpec, envGetList, envGet]
            simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            refine X86.Entails.trans (by dsimp only [frameRes]; sep_perm :
              _ ⊢ (Inv k ∗ (frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [1#8]))) ?_
            refine X86.sepConj_mono_left _ ?_
            have hSubPos : 0 < (len - BitVec.ofNat 64 k).toNat := by
              have hlt : k < 2 ^ 64 := Nat.lt_trans hkLt len.isLt
              have hOfNat : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hOfNat]; omega)), hOfNat]; omega
            exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hSubPos⟩ X86.Entails.rfl
          · intro rets
            change (_ ∗ _) ⊢ _
            dsimp only [ret2Spec, baseSpec, posixWriteStdoutFnSpec]
            match rets with
            | [r0, r1] =>
              dsimp only
              refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
              refine X86.sepExists_elim fun n => ?_
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (⌜[r0] = [.int .w64 n] ∧ 1 ≤ n.toNat ∧ n.toNat ≤ (len - BitVec.ofNat 64 k).toNat⌝ ∗
                     (Inv (k + n.toNat) ∗ frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [1#8]))) ?_
              refine X86.pure_sepConj_elim_left fun ⟨hR0, hN1, hNLe⟩ => ?_
              injection hR0 with hR0'; subst hR0'
              have hSubNat : (len - BitVec.ofNat 64 k).toNat = rem := by
                have hlt : k < 2 ^ 64 := Nat.lt_trans hkLt len.isLt
                have hOfNat : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hOfNat]; omega)), hOfNat]; omega
              have hNLeRem : n.toNat ≤ rem := hSubNat ▸ hNLe
              have hNNeNeg : n ≠ 0xffffffffffffffff#64 := by
                intro heq; subst heq
                have hLenLt : len.toNat < (0xffffffffffffffff#64 : BitVec 64).toNat := by
                  have h1 : len.toNat < 2 ^ 64 := len.isLt
                  have h2 : len.toNat ≠ (0xffffffffffffffff#64 : BitVec 64).toNat :=
                    fun h => hLenNeNeg (BitVec.eq_of_toNat_eq h)
                  have h3 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
                  omega
                omega
              have hNNeZero : n ≠ 0#64 := by intro heq; subst heq; simp at hN1
              prog_steps
              have hCmpNeg : (n == 0xffffffffffffffff#64) = false := beq_false_of_ne hNNeNeg
              have hCmpZero : (n &&& n == 0#64) = false := by
                rw [BitVec.and_self]; exact beq_false_of_ne hNNeZero
              simp only [hCmpNeg, Bool.false_eq_true, ↓reduceIte]
              dsimp only [frameRes]
              flush_enter; prog_steps
              refine sep_ite_false_swc2 (by
                dsimp [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux]
                exact hCmpZero) ?_
              flush_enter; prog_steps
              have hKNext : BitVec.ofNat 64 k + n = BitVec.ofNat 64 (k + n.toNat) := by
                apply BitVec.eq_of_toNat_eq
                have hlt1 : k < 2 ^ 64 := Nat.lt_trans hkLt len.isLt
                have hlt2 : k + n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) len.isLt
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
              simp only [show ∀ n, L2.Fact.resolveAlias [] n = n from fun _ => rfl,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                ↓reduceDIte, hKNext]
              by_cases hDone : k + n.toNat = len.toNat
              · have hBvLen : BitVec.ofNat 64 len.toNat = len :=
                  BitVec.eq_of_toNat_eq (by simp)
                have hBvEq : BitVec.ofNat 64 (k + n.toNat) = len := by rw [hDone]; exact hBvLen
                have hUleT : len.ule (BitVec.ofNat 64 (k + n.toNat)) = true := by
                  rw [hBvEq]; simp [BitVec.ule]
                have hUltF : len.ult (BitVec.ofNat 64 (k + n.toNat)) = false := by
                  rw [hBvEq]; simp [BitVec.ult]
                refine sep_ite_true_swc2 hUleT ?_
                flush_enter; rw [hUltF]
                simp only [show ∀ n, L2.Fact.resolveAlias [] n = n from fun _ => rfl]
                prog_steps
                rw [hDone, hBvLen]
                refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
                  (sym := 8) (cc := ccSysv6)
                  (spec := (memmoveZeroFnSpec bufPtr (bufPtr + len) (Inv len.toNat) memmoveStackNeed tls).spec)
                  (F := frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [0#8])
                  (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
                  (Or.inr ⟨rfl, rfl, hZero, rfl⟩) ?_ ?_
                · change _ ⊢ (_ ∗ _)
                  dsimp only [memmoveZeroFnSpec, envGetList, envGet]
                  simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                  refine X86.Entails.trans (by dsimp only [frameRes]; sep_perm :
                    _ ⊢ (Inv len.toNat ∗ (frameRes ∗ X86.ptsTo (selfPtr + 0x18#64) .full [0#8]))) ?_
                  refine X86.sepConj_mono_left _ ?_
                  exact X86.pure_sepConj_intro_left ⟨trivial, by bv_omega, by bv_omega⟩ X86.Entails.rfl
                · intro rets
                  change (_ ∗ _) ⊢ _
                  dsimp only [memmoveZeroFnSpec, frameRes]
                  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 bufPtr]⌝ ∗ _)) ?_
                  refine X86.pure_sepConj_elim_left fun hRets => ?_
                  subst hRets
                  prog_steps
                  dsimp only [postFn]
                  simp only [show ∀ n, L2.Fact.resolveAlias [] n = n from fun _ => rfl,
                    List.getD, List.getElem?_cons_zero, Option.getD_some]
                  rw [BitVec.sub_self, show (if len = 0#64 then panicked else 0#8) = 0#8 by simp [hZero]]
                  unfold X86.ptsToU64
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (X86.ptsToUninit (ab 0) 24 ∗
                         X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 len) ∗
                         X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 bufPtr) ∗
                         X86.ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 locAddr) ∗
                         X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 selfPtr) ∗
                         (X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                          X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 0#64) ∗
                          X86.ptsTo (selfPtr + 0x18#64) .full [0#8] ∗ Inv len.toNat))) ?_
                  refine X86.Entails.trans ?_ (hFrameReclaim _)
                  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                      (X86.pure_sepConj_intro_left trivial X86.Entails.rfl)))))
              · have hRem'Pos : 0 < rem - n.toNat := by omega
                have hUleF : len.ule (BitVec.ofNat 64 (k + n.toNat)) = false := by
                  have hlt2 : k + n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) len.isLt
                  have hOf2 : (BitVec.ofNat 64 (k + n.toNat)).toNat = k + n.toNat := by
                    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
                  simp only [BitVec.ule, hOf2, decide_eq_false_iff_not]; omega
                refine sep_ite_false_swc2 hUleF ?_
                refine X86.Entails.trans (by dsimp only [frameRes]; sep_perm)
                  (ih (rem - n.toNat) (by omega) (k + n.toNat) 0#8 _ _ _ (by omega) hRem'Pos)
            | [] | [_] | _ :: _ :: _ :: _ =>
              exact X86.pure_sepConj_elim_left False.elim
      have hPos : 0 < len.toNat :=
        Nat.pos_of_ne_zero fun h0 => hZero (BitVec.eq_of_toNat_eq (by simpa using h0))
      refine X86.Entails.trans (by dsimp only [frameRes, Val.encodeLE, Val.asInt]; sep_perm)
        (hLoop len.toNat 0 panicked _ _ _ (by omega) hPos)
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
