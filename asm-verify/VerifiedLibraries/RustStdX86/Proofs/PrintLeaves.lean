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
public import VerifiedLibraries.RustStdX86.Proofs.FmtLeaves
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86FmtCerts

/-!
# Verified Print & `write_char` Leaves (`VerifiedLibraries.RustStdX86.Proofs.PrintLeaves`)

Placement-generic ProofLib V5 proofs for x86-64 Rust standard library printing and character
formatting leaves:
- `std::io::stdio::_print` (`stdioPrint_fnSpecAt`): non-capture, already-initialized `STDOUT` fast
  path forwarding to `(&Stdout as io::Write)::write_fmt`.
- `Adapter<StdoutLock>::write_char` (`adapterStdoutLockWriteChar_ascii_fnSpecAt`) and
  `Adapter<Stderr>::write_char` (`adapterStderrWriteChar_ascii_fnSpecAt`): ASCII single-byte
  `fmt::Write::write_char` path forwarding to `write_all`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86FmtCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6 :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem fnSpecAt_sysv6_to_ret2_print {runCfg : X86.RunCfg} {addr : BitVec 64}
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

private theorem entails_lhs_eq {P P' Q : X86.SepProp} (h : P = P') (hQ : P' ⊢ Q) : P ⊢ Q :=
  h ▸ hQ

private theorem bupd_bind {P Q R : X86.SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) :
    P ⊢ |==> R := by
  have h := X86.Entails.trans h1 (X86.bupd_mono h2)
  rwa [X86.bupd_trans] at h

private theorem ptsTo_to_uninit_head {a : BitVec 64} {bs : List (BitVec 8)} {F R : X86.SepProp}
    (h : X86.ptsToUninit a bs.length ∗ F ⊢ |==> R) :
    X86.ptsTo a .full bs ∗ F ⊢ |==> R :=
  bupd_bind (X86.Entails.trans (X86.sepConj_mono_left F (X86.ptsTo_to_uninit a bs))
    (X86.bupd_frame_r _ F)) h

local macro "rw_lhs " "[" rules:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (apply entails_lhs_eq; · rw [$rules,*]))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

private theorem ptsToU32_zero_split1 (addr : BitVec 64) :
    X86.ptsTo addr .full (AsmCore.leBytes32 0#32) =
      (X86.ptsTo addr .full [0#8] ∗ X86.ptsTo (addr + 1#64) .full [0#8, 0#8, 0#8]) := by
  have h := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8]) (by decide)
  simpa [AsmCore.leBytes32] using h

private theorem ptsTo_merge_1_3_uninit (addr : BitVec 64) (b : BitVec 8) :
    X86.ptsTo addr .full [b] ∗ X86.ptsTo (addr + 1#64) .full [0#8, 0#8, 0#8] ⊢
      |==> X86.ptsToUninit addr 4 := by
  have h := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := [b]) (bs2 := [0#8, 0#8, 0#8]) (by simp)
  rw [show ([b] : List (BitVec 8)).length = 1 from rfl] at h
  rw [← h]
  have hLen : ([b] ++ [0#8, 0#8, 0#8]).length = 4 := rfl
  simpa [hLen] using X86.ptsTo_to_uninit addr ([b] ++ [0#8, 0#8, 0#8])

public section

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `std::io::stdio::_print`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Callee `FnSpec` for `print_to_buffer_if_capture_used(args0, args1)` when capture is inactive
    (returns `0` in `al`/`rax`). -/
@[expose] def printCaptureFalseFnSpec (args0 args1 : BitVec 64)
    (P : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, _, _, _, _] =>
          ⌜a0 = args0 ∧ a1 = args1⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ P }

/-- Callee `FnSpec` for `(&Stdout as io::Write)::write_fmt(stdoutRefPtr, args0, args1)`
    returning `0` (`Ok`), where `stdoutRefPtr ↦ stdoutHandlePtr` and
    `stdoutHandlePtr ↦ stdoutGlobal`. -/
@[expose] def stdoutRefWriteFmtOkFnSpec (stdoutRefPtr stdoutHandlePtr stdoutGlobal args0 args1 : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = stdoutRefPtr ∧ a1 = args0 ∧ a2 = args1⌝ ∗
          X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
          X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 stdoutRefPtr .full stdoutHandlePtr ∗
        X86.ptsToU64 stdoutHandlePtr .full stdoutGlobal ∗ Q }

/-- `FnSpec` for `std::io::stdio::_print(args0, args1)` on the non-capture, already-initialized
    `STDOUT` fast path. -/
@[expose] def stdioPrintFnSpec (pl : LinkPlacement) (args0 args1 : BitVec 64)
    (qInit : AtomSep.Dfrac) (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = args0 ∧ a1 = args1⌝ ∗
          X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `std::io::stdio::_print` on the non-capture,
    already-initialized `STDOUT` fast path. -/
theorem stdioPrint_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (args0 args1 : BitVec 64) (qInit : AtomSep.Dfrac) (P Q : X86.SepProp)
    (capStackNeed writeFmtStackNeed : Nat)
    (hCapStack : capStackNeed + 96 ≤ 8192)
    (hWriteFmtStack : writeFmtStackNeed + 96 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteFmtDef : pl.isUndefWeakTarget (.sym stdoutRefWriteFmtSym false) = false)
    (hWriteFmtGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutRefWriteFmtSym false))
    (hCapture : FnSpecAt runCfg
      (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio31print_to_buffer_if_capture_usedAtomId) ctx
      (printCaptureFalseFnSpec args0 args1 P capStackNeed tls))
    (hWriteFmt : ∀ refPtr handlePtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutRefWriteFmtSym) ctx
        (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl) args0 args1
          P Q writeFmtStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printAtomId) ctx
      (stdioPrintFnSpec pl args0 args1 qInit P Q 8192 tls) := by
  let capRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := (printCaptureFalseFnSpec args0 args1 P capStackNeed tls).spec.pre
      post := fun args rets =>
        match rets with
        | [r0, _] => (printCaptureFalseFnSpec args0 args1 P capStackNeed tls).spec.post args [r0]
        | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printAtomId
        else if s = 1 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId
        else if s = 2 then pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio31print_to_buffer_if_capture_usedAtomId
        else if s = 3 then stdoutGlobalAddr pl + 0x38#64
        else if s = 4 then stdoutGlobalAddr pl
        else if s = 5 then pl.symAddr stdoutRefWriteFmtSym
        else pl.atomAddr rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_6stdout0E0zEB7AtomId
      calls := fun s cId sp =>
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ sp = capRet2Spec) ∨
        (s = 5 ∧ cId = ccSysv6 ∧ ∃ refPtr handlePtr : BitVec 64,
          sp = (stdoutRefWriteFmtOkFnSpec refPtr handlePtr (stdoutGlobalAddr pl) args0 args1
            P Q writeFmtStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then 8192 else if s = 2 then capStackNeed else if s = 5 then writeFmtStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, refPtr, handlePtr, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2_print rfl hCapture
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hWriteFmt refPtr handlePtr
    · exact rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hWriteFmtDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutRefWriteFmtSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 5) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym stdoutRefWriteFmtSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutRefWriteFmtSym false))) := hWriteFmtGot
              rw [hBytes] at hGot; exact hGot
            · simp at hGotFlag
          calleeStacks := fun c hc => by
            simp only [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert] using hCapStack
            · simpa [env, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert] using hWriteFmtStack
            · simp [env, rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert]
          dataRefAddrs := fun d hd => by
            simp only [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdoutGlobalAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
            · exact ⟨rfl, by rw [hSym]; simp [env, stdoutGlobalAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> simp at hGot
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [stdioPrintFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6_printCert.toMidFn.fn.allocas =
        [{ size := 64, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ P) ∗
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 64 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗ P ∗ X86.ptsToUninit (ab 0) 64))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit64 : X86.ptsToUninit (ab 0) 64 =
        (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗
         X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 24 ∗
         X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8) := by
      have h1 : X86.ptsToUninit (ab 0) 64 =
          (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 56) := by
        exact X86.ptsToUninit_add (addr := ab 0) (n := 8) (m := 56) (by omega)
      have h2 : X86.ptsToUninit (ab 0 + 8#64) 56 =
          (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 48) := by
        have h := X86.ptsToUninit_add (addr := ab 0 + 8#64) (n := 8) (m := 48) (by omega)
        rwa [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_omega] at h
      have h3 : X86.ptsToUninit (ab 0 + 16#64) 48 =
          (X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 40) := by
        have h := X86.ptsToUninit_add (addr := ab 0 + 16#64) (n := 8) (m := 40) (by omega)
        rwa [show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_omega] at h
      have h4 : X86.ptsToUninit (ab 0 + 24#64) 40 =
          (X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 48#64) 16) := by
        have h := X86.ptsToUninit_add (addr := ab 0 + 24#64) (n := 24) (m := 16) (by omega)
        rwa [show ab 0 + 24#64 + 24#64 = ab 0 + 48#64 by bv_omega] at h
      have h5 : X86.ptsToUninit (ab 0 + 48#64) 16 =
          (X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8) := by
        have h := X86.ptsToUninit_add (addr := ab 0 + 48#64) (n := 8) (m := 8) (by omega)
        rwa [show ab 0 + 48#64 + 8#64 = ab 0 + 56#64 by bv_omega] at h
      rw [h1, h2, h3, h4, h5]
    rw_lhs [hSplit64]
    prog_steps
    -- Call `print_to_buffer_if_capture_used(args0, args1)`
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 2) (cc := ccSysv6Ret2)
      (spec := capRet2Spec)
      (F := X86.ptsTo (ab 0) .full
              (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
            X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗
            X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 24 ∗
            X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [capRet2Spec, printCaptureFalseFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (P ∗ (X86.ptsTo (ab 0) .full
                (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
              X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗
              X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 24 ∗
              X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [capRet2Spec, printCaptureFalseFnSpec]
      rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · exact X86.pure_sepConj_elim_left False.elim
      · exact X86.pure_sepConj_elim_left False.elim
      rotate_left
      · exact X86.pure_sepConj_elim_left False.elim
      dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜[r0] = [.int .w64 0#64]⌝ ∗
         (P ∗ X86.ptsTo (ab 0) .full
                (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
          X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) qInit 0#32 ∗
          X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 24 ∗
          X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; injection hRets with hR0; subst hR0
      -- Branch on capture == 0 -> block 1; load `STDOUT + 0x38 == 0` -> block 2
      unfold X86.ptsToU32
      prog_steps
      -- Call `(&Stdout as Write)::write_fmt(ab 0 + 16, args0, args1)`
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 5) (cc := ccSysv6)
        (spec := (stdoutRefWriteFmtOkFnSpec (ab 0 + 16#64) (ab 0 + 48#64) (stdoutGlobalAddr pl)
          args0 args1 P Q writeFmtStackNeed tls).spec)
        (F := X86.ptsTo (ab 0) .full
                (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
              X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗
              X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inr ⟨rfl, rfl, ab 0 + 16#64, ab 0 + 48#64, rfl⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [stdoutRefWriteFmtOkFnSpec, envGetList, envGet]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm : _ ⊢
          ((X86.ptsToU64 (ab 0 + 16#64) .full (ab 0 + 48#64) ∗
            X86.ptsToU64 (ab 0 + 48#64) .full (stdoutGlobalAddr pl) ∗ P) ∗
           (X86.ptsTo (ab 0) .full
              (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8))) ?_
        refine X86.sepConj_mono_left _ ?_
        exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
      · intro rets2
        change (_ ∗ _) ⊢ _
        dsimp only [stdoutRefWriteFmtOkFnSpec]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜rets2 = [.int .w64 0#64]⌝ ∗
           (X86.ptsToU64 (ab 0 + 16#64) .full (ab 0 + 48#64) ∗
            X86.ptsToU64 (ab 0 + 48#64) .full (stdoutGlobalAddr pl) ∗ Q ∗
            X86.ptsTo (ab 0) .full
              (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8))) ?_
        refine X86.pure_sepConj_elim_left fun hRets2 => ?_; subst hRets2
        unfold X86.ptsToU64
        prog_steps
        -- Reclaim the 4 initialized 8-byte slots in `ab 0`
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0) .full
              (AsmCore.leBytes64 (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_377AtomId)) ∗
           (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (ab 0 + 48#64)) ∗
            X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 (stdoutGlobalAddr pl)) ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗ Q))) ?_
        refine ptsTo_to_uninit_head ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 6#64) ∗
           (X86.ptsToUninit (ab 0) 8 ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (ab 0 + 48#64)) ∗
            X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 (stdoutGlobalAddr pl)) ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗ Q))) ?_
        refine ptsTo_to_uninit_head ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (ab 0 + 48#64)) ∗
           (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗
            X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 (stdoutGlobalAddr pl)) ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗ Q))) ?_
        refine ptsTo_to_uninit_head ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes64 (stdoutGlobalAddr pl)) ∗
           (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗
            X86.ptsToUninit (ab 0 + 16#64) 8 ∗
            X86.ptsToUninit (ab 0 + 24#64) 24 ∗ X86.ptsToUninit (ab 0 + 56#64) 8 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗ Q))) ?_
        refine ptsTo_to_uninit_head (X86.Entails.trans ?_ (X86.bupd_intro _))
        change _ ⊢ ((⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 64 ∗ X86.emp)) ∗ _)
        rw [X86.sepConj_emp, hSplit64]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗
            X86.ptsToUninit (ab 0 + 16#64) 8 ∗ X86.ptsToUninit (ab 0 + 24#64) 24 ∗
            X86.ptsToUninit (ab 0 + 48#64) 8 ∗ X86.ptsToUninit (ab 0 + 56#64) 8) ∗
           (X86.ptsTo (stdoutGlobalAddr pl + 0x38#64) qInit (AsmCore.leBytes32 0#32) ∗ Q))) ?_
        refine X86.sepConj_mono ?_ X86.Entails.rfl
        exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `Adapter<StdoutLock>::write_char` & `Adapter<Stderr>::write_char` (ASCII)
-- ═════════════════════════════════════════════════════════════════════════════

/-- `FnSpec` for `Adapter<StdoutLock>::write_char(adapterPtr, ch)` on ASCII code points
    (`(ch.truncate 32).toNat < 0x80`). -/
@[expose] def adapterStdoutLockWriteCharAsciiFnSpec (adapterPtr lockPtr ch : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ a1 = ch ∧ (ch.truncate 32).toNat < 0x80⌝ ∗
          X86.ptsToU64 adapterPtr .full lockPtr ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 adapterPtr .full lockPtr ∗ Q }

/-- `FnSpec` for `Adapter<Stderr>::write_char(adapterPtr, ch)` on ASCII code points
    (`(ch.truncate 32).toNat < 0x80`). -/
@[expose] def adapterStderrWriteCharAsciiFnSpec (adapterPtr ch : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ a1 = ch ∧ (ch.truncate 32).toNat < 0x80⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `Adapter<StdoutLock>::write_char` on ASCII characters. -/
theorem adapterStdoutLockWriteChar_ascii_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr lockPtr ch : BitVec 64) (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hWriteStack : writeStackNeed + 64 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym stdoutLockWriteAllSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutLockWriteAllSym false))
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hWrite : ∀ bufPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr stdoutLockWriteAllSym) ctx
        (writeAllOkFnSpec lockPtr bufPtr 1#64
          (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ P)
          (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ Q)
          writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9AtomId) ctx
      (adapterStdoutLockWriteCharAsciiFnSpec adapterPtr lockPtr ch P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9AtomId
        else if s = 1 then pl.symAddr stdoutLockWriteAllSym
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ ∃ bufPtr : BitVec 64,
          sp = (writeAllOkFnSpec lockPtr bufPtr 1#64
            (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ P)
            (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ Q)
            writeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then writeStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, bufPtr, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hWrite bufPtr
    · exact rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9LowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hWriteDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutLockWriteAllSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 1) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym stdoutLockWriteAllSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym stdoutLockWriteAllSym false))) := hWriteGot
              rw [hBytes] at hGot; exact hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] using hWriteStack
            · simp [env,
                rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert]
          dataRefAddrs := fun _ hd => by
            simp [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [adapterStdoutLockWriteCharAsciiFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, hAscii⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert.toMidFn.fn.allocas =
        [{ size := 32, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 adapterPtr .full lockPtr ∗ P) ∗
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 adapterPtr .full lockPtr ∗ P ∗ X86.ptsToUninit (ab 0) 32))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit32 : X86.ptsToUninit (ab 0) 32 =
        (X86.ptsToUninit (ab 0) 28 ∗ X86.ptsToUninit (ab 0 + 28#64) 4) := by
      rw [show (32 : Nat) = 28 + 4 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit32]
    unfold X86.ptsToU64
    prog_steps
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU32_zero_split1 (ab 0 + 28#64)))) ?_
    norm_l2
    have hCmpF : (BitVec.ule (BitVec.truncate 32 0x80#64) (BitVec.truncate 32 ch)) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]
      change ¬ (0x80 ≤ (ch.truncate 32).toNat); omega
    simp only [hCmpF, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (writeAllOkFnSpec lockPtr (ab 0 + 28#64) 1#64
        (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ P)
        (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ Q)
        writeStackNeed tls).spec)
      (F := X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
            X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ X86.ptsToUninit (ab 0) 28)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 28#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [writeAllOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ P) ∗
         (X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
          X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ X86.ptsToUninit (ab 0) 28))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [writeAllOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ Q ∗
          X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗
          X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ X86.ptsToUninit (ab 0) 28))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      simp only [BitVec.and_self]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗
          X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8]) ∗
         (X86.ptsToUninit (ab 0) 28 ∗ X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ Q))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (ptsTo_merge_1_3_uninit (ab 0 + 28#64) (ch.truncate 8))) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, hSplit32]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 28 ∗ X86.ptsToUninit (ab 0 + 28#64) 4) ∗
         (X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ Q))) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl; decide
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `Adapter<Stderr>::write_char` on ASCII characters. -/
theorem adapterStderrWriteChar_ascii_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr ch : BitVec 64) (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hWriteStack : writeStackNeed + 64 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hWrite : ∀ bufPtr : BitVec 64,
      FnSpecAt runCfg
        (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtomId) ctx
        (writeAllOkFnSpec adapterPtr bufPtr 1#64
          (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ P)
          (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ Q)
          writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9AtomId) ctx
      (adapterStderrWriteCharAsciiFnSpec adapterPtr ch P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9AtomId
        else if s = 1 then
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtomId
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ ∃ bufPtr : BitVec 64,
          sp = (writeAllOkFnSpec adapterPtr bufPtr 1#64
            (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ P)
            (X86.ptsTo bufPtr .full [ch.truncate 8] ∗ Q)
            writeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then writeStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, bufPtr, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hWrite bufPtr
    · exact rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9LowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] using hWriteStack
            · simp [env,
                rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert]
          dataRefAddrs := fun _ hd => by
            simp [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [adapterStderrWriteCharAsciiFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, hAscii⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvYINtNvNtCsiaXzZB6mOEP_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write10write_charB9Cert.toMidFn.fn.allocas =
        [{ size := 32, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change (P ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (P ∗ X86.ptsToUninit (ab 0) 32))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit32 : X86.ptsToUninit (ab 0) 32 =
        (X86.ptsToUninit (ab 0) 28 ∗ X86.ptsToUninit (ab 0 + 28#64) 4) := by
      rw [show (32 : Nat) = 28 + 4 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit32]
    prog_steps
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU32_zero_split1 (ab 0 + 28#64)))) ?_
    norm_l2
    have hCmpF : (BitVec.ule (BitVec.truncate 32 0x80#64) (BitVec.truncate 32 ch)) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]
      change ¬ (0x80 ≤ (ch.truncate 32).toNat); omega
    simp only [hCmpF, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (writeAllOkFnSpec adapterPtr (ab 0 + 28#64) 1#64
        (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ P)
        (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ Q)
        writeStackNeed tls).spec)
      (F := X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗ X86.ptsToUninit (ab 0) 28)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 28#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [writeAllOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ P) ∗
         (X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗ X86.ptsToUninit (ab 0) 28))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [writeAllOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗ Q ∗
          X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8] ∗ X86.ptsToUninit (ab 0) 28))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      simp only [BitVec.and_self]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 28#64) .full [ch.truncate 8] ∗
          X86.ptsTo (ab 0 + 28#64 + 1#64) .full [0#8, 0#8, 0#8]) ∗
         (X86.ptsToUninit (ab 0) 28 ∗ Q))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (ptsTo_merge_1_3_uninit (ab 0 + 28#64) (ch.truncate 8))) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, hSplit32]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 28 ∗ X86.ptsToUninit (ab 0 + 28#64) 4) ∗ Q)) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl; decide
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
