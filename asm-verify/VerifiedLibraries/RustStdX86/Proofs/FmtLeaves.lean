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
public import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86FmtCerts

/-!
# Verified Formatting & Adapter Leaves (`VerifiedLibraries.RustStdX86.Proofs.FmtLeaves`)

Placement-generic ProofLib V5 proofs for x86-64 Rust standard library formatting and I/O buffer leaves:
- `<u64 as core::fmt::Display>::fmt` (`displayU64_fnSpecAt`): formats a `u64` into a 20-byte stack
  buffer via `_fmt_inner` and delegates padding/output to `Formatter::pad_integral`.
- `BufWriter<StdoutRaw>::write_all_cold` (`bufWriterStdoutWriteAllCold_fnSpecAt`): flushes when
  needed and either copies into the buffer (`dataLen < cap`) or writes directly to `StdoutRaw`
  (`dataLen ≥ cap`).
- `Adapter<StdoutLock>::write_str` (`adapterStdoutLockWriteStr_fnSpecAt`) and
  `Adapter<Stderr>::write_str` (`adapterStderrWriteStr_fnSpecAt`): `fmt::Write::write_str`
  adapters forwarding to `write_all`.
- `Adapter<Vec<u8>>::write_str` (`adapterVecWriteStr_fnSpecAt`): fast-path `Vec<u8>` append
  (with optional `do_reserve_and_handle` growth) returning `fmt::Result::Ok`.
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

private theorem encodeLE_w64_len (v : Val) (h : v.ty = .int .w64) :
    (Val.encodeLE .w64 v).length = 8 := by
  cases v with
  | int w _ => cases w <;> simp_all [Val.ty, Val.encodeLE, AsmCore.leBytes64]
  | _ => simp_all [Val.ty]

private theorem fnSpecAt_sysv6_to_ret2_fmt {runCfg : X86.RunCfg} {addr : BitVec 64}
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

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

public section

/-- Symbol name for `core::fmt::Formatter::pad_integral`. -/
abbrev formatterPadIntegralSym : String :=
  "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter12pad_integral"

-- ═════════════════════════════════════════════════════════════════════════════
-- 1. `<u64 as core::fmt::Display>::fmt`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Callee `FnSpec` for `core::fmt::num::imp::u64::_fmt_inner(v, bufPtr, 20)`:
    populates a 20-byte uninitialized stack buffer with `bufBs` (`bufBs.length = 20`)
    and returns `startIdx` (`startIdx ≤ 20`). -/
@[expose] def u64FmtInnerFnSpec (v bufPtr startIdx : BitVec 64) (bufBs : List (BitVec 8))
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
          ⌜a0 = v ∧ a1 = bufPtr ∧ a2 = 20#64⌝ ∗ X86.ptsToUninit bufPtr 20
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 startIdx]⌝ ∗ X86.ptsTo bufPtr .full bufBs }

/-- Callee `FnSpec` for `Formatter::pad_integral(fmtPtr, 1, 1, 0, digitsPtr, digitsLen)`
    operating on a formatted 20-byte decimal buffer `bufPtr ↦ bufBs`. -/
@[expose] def padIntegralU64FnSpec (fmtPtr bufPtr startIdx retVal : BitVec 64)
    (bufBs : List (BitVec 8)) (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] =>
          ⌜a0 = fmtPtr ∧ a1 = 1#64 ∧ a2 = 1#64 ∧ a3 = 0#64 ∧
           a4 = bufPtr + startIdx ∧ a5 = 20#64 - startIdx⌝ ∗
          X86.ptsTo bufPtr .full bufBs ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 retVal]⌝ ∗ X86.ptsTo bufPtr .full bufBs ∗ Q }

/-- `FnSpec` for `<u64 as core::fmt::Display>::fmt(valPtr, fmtPtr)`. -/
@[expose] def displayU64FnSpec (valPtr fmtPtr v retVal : BitVec 64)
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
          ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗ X86.ptsToU64 valPtr .full v ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 retVal]⌝ ∗ X86.ptsToU64 valPtr .full v ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `<u64 as core::fmt::Display>::fmt`. -/
theorem displayU64_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (valPtr fmtPtr v startIdx retVal : BitVec 64) (bufBs : List (BitVec 8))
    (P Q : X86.SepProp) (innerStackNeed padStackNeed : Nat)
    (hLen : bufBs.length = 20)
    (hInnerStack : innerStackNeed + 64 ≤ 8192)
    (hPadStack : padStackNeed + 64 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPadDef : pl.isUndefWeakTarget (.sym formatterPadIntegralSym false) = false)
    (hPadGot : ctx ⊢ GotSlotFrozen pl (.sym formatterPadIntegralSym false))
    (hInner : ∀ bufPtr : BitVec 64,
      FnSpecAt runCfg
        (pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId) ctx
        (u64FmtInnerFnSpec v bufPtr startIdx bufBs innerStackNeed tls))
    (hPad : ∀ bufPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr formatterPadIntegralSym) ctx
        (padIntegralU64FnSpec fmtPtr bufPtr startIdx retVal bufBs P Q padStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId) ctx
      (displayU64FnSpec valPtr fmtPtr v retVal P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
        else if s = 1 then
          pl.atomAddr rNvMsf_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impy10_fmt_innerAtomId
        else pl.symAddr formatterPadIntegralSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6 ∧ ∃ bufPtr,
          sp = (u64FmtInnerFnSpec v bufPtr startIdx bufBs innerStackNeed tls).spec) ∨
        (s = 2 ∧ cId = ccSysv6 ∧ ∃ bufPtr,
          sp = (padIntegralU64FnSpec fmtPtr bufPtr startIdx retVal bufBs P Q padStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then innerStackNeed else padStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, bufPtr, rfl⟩ | ⟨rfl, rfl, bufPtr, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hInner bufPtr
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hPad bufPtr
    · exact rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hPadDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym formatterPadIntegralSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym formatterPadIntegralSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym formatterPadIntegralSym false))) := hPadGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert] using hInnerStack
            · simpa [env,
                rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert] using hPadStack
          dataRefAddrs := fun _ hd => by
            simp [rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [displayU64FnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1⟩ => ?_; rcases h0.symm with rfl; rcases h1.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtCert.toMidFn.fn.allocas =
        [{ size := 32, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 valPtr .full v ∗ P) ∗
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 valPtr .full v ∗ P ∗ X86.ptsToUninit (ab 0) 32))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit32 : X86.ptsToUninit (ab 0) 32 =
        (X86.ptsToUninit (ab 0) 12 ∗ X86.ptsToUninit (ab 0 + 12#64) 20) := by
      rw [show (32 : Nat) = 12 + 20 from rfl, X86.ptsToUninit_add (by omega)]
    rw [hSplit32]
    unfold X86.ptsToU64
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (u64FmtInnerFnSpec v (ab 0 + 12#64) startIdx bufBs innerStackNeed tls).spec)
      (F := X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ P ∗ X86.ptsToUninit (ab 0) 12)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, rfl, ab 0 + 12#64, rfl⟩) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [u64FmtInnerFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsToUninit (ab 0 + 12#64) 20 ∗
         (X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ P ∗ X86.ptsToUninit (ab 0) 12))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [u64FmtInnerFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 startIdx]⌝ ∗
         (X86.ptsTo (ab 0 + 12#64) .full bufBs ∗
          X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ P ∗ X86.ptsToUninit (ab 0) 12))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 2) (cc := ccSysv6)
        (spec := (padIntegralU64FnSpec fmtPtr (ab 0 + 12#64) startIdx retVal bufBs P Q padStackNeed tls).spec)
        (F := X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ X86.ptsToUninit (ab 0) 12)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inr ⟨rfl, rfl, ab 0 + 12#64, rfl⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [padIntegralU64FnSpec, envGetList, envGet]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsTo (ab 0 + 12#64) .full bufBs ∗ P) ∗
           (X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ X86.ptsToUninit (ab 0) 12))) ?_
        refine X86.sepConj_mono_left _ ?_
        have hPtr : startIdx + (ab 0 + 48#64) + 0xffffffffffffffdc#64 =
            ab 0 + 12#64 + startIdx := by bv_omega
        exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, trivial, hPtr, trivial⟩ X86.Entails.rfl
      · intro rets2
        change (_ ∗ _) ⊢ _
        dsimp only [padIntegralU64FnSpec]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜rets2 = [.int .w64 retVal]⌝ ∗
           (X86.ptsTo (ab 0 + 12#64) .full bufBs ∗ Q ∗
            X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ X86.ptsToUninit (ab 0) 12))) ?_
        refine X86.pure_sepConj_elim_left fun hRets2 => ?_; subst hRets2
        prog_steps
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        rw [hLen]
        change _ ⊢ ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp)) ∗ _)
        rw [X86.sepConj_emp, hSplit32]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsToUninit (ab 0) 12 ∗ X86.ptsToUninit (ab 0 + 12#64) 20) ∗
           (X86.ptsTo valPtr .full (AsmCore.leBytes64 v) ∗ Q))) ?_
        refine X86.sepConj_mono ?_ ?_
        · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
        · exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. `Adapter<StdoutLock>::write_str` & `Adapter<Stderr>::write_str`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Callee `FnSpec` for a `Write::write_all(writerPtr, dataPtr, dataLen)` returning `0` (`Ok`). -/
@[expose] def writeAllOkFnSpec (writerPtr dataPtr dataLen : BitVec 64)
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
          ⌜a0 = writerPtr ∧ a1 = dataPtr ∧ a2 = dataLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- `FnSpec` for `Adapter<StdoutLock>::write_str(adapterPtr, strPtr, strLen)` on the `Ok` path:
    loads `lockPtr = *adapterPtr`, calls `StdoutLock::write_all`, and returns `0` (`Ok`). -/
@[expose] def adapterStdoutLockWriteStrFnSpec (adapterPtr lockPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ a1 = strPtr ∧ a2 = strLen⌝ ∗
          X86.ptsToU64 adapterPtr .full lockPtr ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 adapterPtr .full lockPtr ∗ Q }

/-- `FnSpec` for `Adapter<Stderr>::write_str(adapterPtr, strPtr, strLen)` on the `Ok` path:
    calls `Stderr::write_all` and returns `0` (`Ok`). -/
@[expose] def adapterStderrWriteStrFnSpec (adapterPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ a1 = strPtr ∧ a2 = strLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `Adapter<StdoutLock>::write_str` (`Ok` path). -/
theorem adapterStdoutLockWriteStr_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr lockPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hWriteStack : writeStackNeed + 48 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteDef : pl.isUndefWeakTarget (.sym stdoutLockWriteAllSym false) = false)
    (hWriteGot : ctx ⊢ GotSlotFrozen pl (.sym stdoutLockWriteAllSym false))
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hWrite : FnSpecAt runCfg (pl.symAddr stdoutLockWriteAllSym) ctx
      (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) ctx
      (adapterStdoutLockWriteStrFnSpec adapterPtr lockPtr strPtr strLen P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId
        else if s = 1 then pl.symAddr stdoutLockWriteAllSym
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ sp = (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then writeStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hWrite
    · exact rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6LowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hWriteDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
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
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] using hWriteStack
            · simp [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert]
          dataRefAddrs := fun _ hd => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [adapterStdoutLockWriteStrFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    let allocaR : X86.SepProp := midAllocaRes x86V4Arch.logic
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert.toMidFn.fn.allocas ab
    unfold X86.ptsToU64
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (writeAllOkFnSpec lockPtr strPtr strLen P Q writeStackNeed tls).spec)
      (F := X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [writeAllOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (P ∗ (X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [writeAllOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (Q ∗ X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ allocaR))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      simp only [BitVec.and_self]
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (allocaR ∗ (X86.ptsTo adapterPtr .full (AsmCore.leBytes64 lockPtr) ∗ Q))) ?_
      refine X86.sepConj_mono_right _ ?_
      exact X86.pure_sepConj_intro_left (by decide) X86.Entails.rfl
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `Adapter<Stderr>::write_str` (`Ok` path). -/
theorem adapterStderrWriteStr_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (writeStackNeed : Nat)
    (hWriteStack : writeStackNeed + 48 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hWrite : FnSpecAt runCfg
      (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtomId) ctx
      (writeAllOkFnSpec adapterPtr strPtr strLen P Q writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) ctx
      (adapterStderrWriteStrFnSpec adapterPtr strPtr strLen P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId
        else if s = 1 then
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtomId
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ sp = (writeAllOkFnSpec adapterPtr strPtr strLen P Q writeStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then writeStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hWrite
    · exact rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6LowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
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
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] using hWriteStack
            · simp [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert]
          dataRefAddrs := fun _ hd => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [adapterStderrWriteStrFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    let allocaR : X86.SepProp := midAllocaRes x86V4Arch.logic
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert.toMidFn.fn.allocas ab
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6)
      (spec := (writeAllOkFnSpec adapterPtr strPtr strLen P Q writeStackNeed tls).spec)
      (F := allocaR)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [writeAllOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [writeAllOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗ (Q ∗ allocaR))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      prog_steps
      simp only [BitVec.and_self]
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans (by sep_perm : _ ⊢ (allocaR ∗ Q)) ?_
      refine X86.sepConj_mono_right _ ?_
      exact X86.pure_sepConj_intro_left (by decide) X86.Entails.rfl
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. `Adapter<Vec<u8>>::write_str` (fast path with sufficient spare capacity)
-- ═════════════════════════════════════════════════════════════════════════════

/-- Generic `memcpy(dst, src, len)` callee `FnSpec` returning `dst` and transforming `P → Q`. -/
@[expose] def memcpyGenericFnSpec (dst src len : BitVec 64)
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
          ⌜a0 = dst ∧ a1 = src ∧ a2 = len⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 dst]⌝ ∗ Q }

/-- `FnSpec` for `Adapter<Vec<u8>>::write_str(adapterPtr, strPtr, strLen)` when the underlying
    `Vec<u8>` has enough spare capacity (`strLen ≤ cap - len`, `len ≤ cap`). Copies `strLen`
    bytes via `memcpy` (when `strLen ≠ 0`), updates `vec.len := len + strLen`, and returns `0`. -/
@[expose] def adapterVecWriteStrFastFnSpec (adapterPtr vecPtr cap bufPtr len strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = adapterPtr ∧ a1 = strPtr ∧ a2 = strLen ∧
           len.toNat ≤ cap.toNat ∧ strLen.toNat ≤ cap.toNat - len.toNat⌝ ∗
          X86.ptsToU64 adapterPtr .full vecPtr ∗
          X86.ptsToU64 vecPtr .full cap ∗
          X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (vecPtr + 0x10#64) .full len ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 adapterPtr .full vecPtr ∗
        X86.ptsToU64 vecPtr .full cap ∗
        X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (vecPtr + 0x10#64) .full (len + strLen) ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `Adapter<Vec<u8>>::write_str` on the fast path
    (sufficient spare capacity, covering both `strLen = 0` and `strLen ≠ 0`). -/
theorem adapterVecWriteStrFast_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (adapterPtr vecPtr cap bufPtr len strPtr strLen : BitVec 64)
    (P Q : X86.SepProp) (memcpyStackNeed : Nat)
    (hMemcpyStack : memcpyStackNeed + 48 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hMemcpy : strLen ≠ 0#64 →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec (bufPtr + len) strPtr strLen P Q memcpyStackNeed tls))
    (hZero : strLen = 0#64 → P ⊢ Q) :
    FnSpecAt runCfg
      (pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId) ctx
      (adapterVecWriteStrFastFnSpec adapterPtr vecPtr cap bufPtr len strPtr strLen P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6AtomId
        else if s = 1 then pl.symAddr "memcpy"
        else
          pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtomId
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6 ∧ strLen ≠ 0#64 ∧
        sp = (memcpyGenericFnSpec (bufPtr + len) strPtr strLen P Q memcpyStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 1 then memcpyStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hNe, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hMemcpy hNe
    · exact rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6LowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 1) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memcpy" false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false))) := hMemcpyGot
              rw [hBytes] at hGot; exact hGot
            · simp at hGotFlag
          calleeStacks := fun c hc => by
            simp only [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] using hMemcpyStack
            · simp [env,
                rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert]
          dataRefAddrs := fun _ hd => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvXNvNtCsiaXzZB6mOEP_3std2io17default_write_fmtINtB2_7AdapterINtNtCs8WDM7dFiV1N_5alloc3vec3VechEENtNtCs9L9tuJX2du2_4core3fmt5Write9write_strB6Cert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [adapterVecWriteStrFastFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hLenCap, hSpare⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    unfold X86.ptsToU64
    prog_steps; norm_l2
    have hFits : (BitVec.ult (cap - len) strLen) = false := by
      simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_false_iff_not]
      have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
        have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hNotNeedGrow : (!((cap - len).ult strLen || (cap - len == strLen))) = false ∨
        (cap - len).ult strLen = false := Or.inr hFits
    have hCmpF : (BitVec.ule strLen (cap - len)) = true := by
      simp only [BitVec.ule, BitVec.toNat_sub, decide_eq_true_eq]
      have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
        have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hFits, Bool.false_eq_true, ↓reduceIte]
    prog_steps; norm_l2
    by_cases hZ : strLen = 0#64
    · rw [hZ]; simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (P ∗ (X86.ptsTo adapterPtr .full (AsmCore.leBytes64 vecPtr) ∗
              X86.ptsTo vecPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (vecPtr + 0x10#64) .full (AsmCore.leBytes64 (len + 0#64))))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (hZero hZ)) ?_
      rw [BitVec.add_zero]
      exact X86.pure_sepConj_intro_left trivial (by sep_perm)
    · have hNeAnd : ((strLen &&& strLen) == 0#64) = false := by
        simp [beq_eq_false_iff_ne, hZ]
      simp only [hNeAnd, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 1) (cc := ccSysv6)
        (spec := (memcpyGenericFnSpec (bufPtr + len) strPtr strLen P Q memcpyStackNeed tls).spec)
        (F := X86.ptsTo adapterPtr .full (AsmCore.leBytes64 vecPtr) ∗
              X86.ptsTo vecPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (vecPtr + 0x10#64) .full (AsmCore.leBytes64 len))
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, hZ, rfl⟩ ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [memcpyGenericFnSpec, envGetList, envGet]
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (P ∗ (X86.ptsTo adapterPtr .full (AsmCore.leBytes64 vecPtr) ∗
                X86.ptsTo vecPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (vecPtr + 0x10#64) .full (AsmCore.leBytes64 len)))) ?_
        refine X86.sepConj_mono_left _ ?_
        exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
      · intro rets
        change (_ ∗ _) ⊢ _
        dsimp only [memcpyGenericFnSpec]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜rets = [.int .w64 (bufPtr + len)]⌝ ∗
           (Q ∗ X86.ptsTo adapterPtr .full (AsmCore.leBytes64 vecPtr) ∗
            X86.ptsTo vecPtr .full (AsmCore.leBytes64 cap) ∗
            X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
            X86.ptsTo (vecPtr + 0x10#64) .full (AsmCore.leBytes64 len)))) ?_
        refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
        prog_steps
        refine X86.pure_sepConj_intro_left ?_ ?_
        · rfl
        · norm_l2; sep_perm
  · exact X86.pure_elim False.elim

-- ═════════════════════════════════════════════════════════════════════════════
-- 4. `BufWriter<StdoutRaw>::write_all_cold`
-- ═════════════════════════════════════════════════════════════════════════════

/-- Callee `FnSpec` for `StdoutRaw::write_all(dataPtr, dataLen)` returning `0` (`Ok`). -/
@[expose] def stdoutRawWriteAllOkFnSpec (dataPtr dataLen : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, _, _, _, _] =>
          ⌜a0 = dataPtr ∧ a1 = dataLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- `FnSpec` for `BufWriter<StdoutRaw>::write_all_cold(selfPtr, dataPtr, dataLen)` on the
    `Ok` path:
    - If `dataLen > cap - len`, flushes the existing buffer via `flush_buf` (resetting `len` to `len1`).
    - If `dataLen < cap`, appends `dataPtr[0..dataLen]` into `bufPtr + len1` via `memcpy` and
      updates `len := len1 + dataLen`.
    - If `dataLen ≥ cap`, writes directly via `StdoutRaw::write_all` (toggling `panicked` 0→1→0). -/
@[expose] def bufWriterWriteAllColdOkFnSpec (selfPtr cap bufPtr len lenOut dataPtr dataLen : BitVec 64)
    (panicked : BitVec 8) (P Q : X86.SepProp) (stackNeed : Nat := 8192)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 _, .int .w64 _, .int .w64 _] =>
          ⌜a0 = selfPtr ∧ a1 = dataPtr ∧ a2 = dataLen ∧ len.toNat ≤ cap.toNat⌝ ∗
          X86.ptsToU64 selfPtr .full cap ∗
          X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
          X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 selfPtr .full cap ∗
        X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (selfPtr + 0x10#64) .full lenOut ∗
        X86.ptsTo (selfPtr + 0x18#64) .full [if dataLen.toNat < cap.toNat then panicked else 0#8] ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `BufWriter<StdoutRaw>::write_all_cold` (`Ok` path,
    covering both flush/no-flush and buffer-append/direct-bypass branches). -/
theorem bufWriterStdoutWriteAllCold_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (selfPtr cap bufPtr len len1 dataPtr dataLen : BitVec 64) (panicked : BitVec 8)
    (P Pmid Q : X86.SepProp) (flushStackNeed memcpyStackNeed writeStackNeed : Nat)
    (hFlushStack : flushStackNeed + 48 ≤ 8192)
    (hMemcpyStack : memcpyStackNeed + 48 ≤ 8192)
    (hWriteStack : writeStackNeed + 48 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hFlush : cap.toNat - len.toNat < dataLen.toNat →
      FnSpecAt runCfg
        (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
        (flushBufOkFnSpec selfPtr
          (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
           X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P)
          (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
           X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
           X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid)
          flushStackNeed tls))
    (hNoFlush : dataLen.toNat ≤ cap.toNat - len.toNat → len1 = len ∧ (P ⊢ Pmid))
    (hMemcpy : dataLen.toNat < cap.toNat →
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls))
    (hDirect : cap.toNat ≤ dataLen.toNat →
      FnSpecAt runCfg
        (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId) ctx
        (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtomId) ctx
      (bufWriterWriteAllColdOkFnSpec selfPtr cap bufPtr len
        (if dataLen.toNat < cap.toNat then len1 + dataLen else len1)
        dataPtr dataLen panicked P Q 8192 tls) := by
  let flushSpec := (flushBufOkFnSpec selfPtr
    (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
     X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P)
    (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
     X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid)
    flushStackNeed tls).spec
  let flushRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := flushSpec.pre
      post := fun args rets => match rets with | [r0, _] => flushSpec.post args [r0] | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaAtomId
        else if s = 1 then
          pl.atomAddr rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId
        else if s = 2 then pl.symAddr "memcpy"
        else
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtomId
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6Ret2 ∧ cap.toNat - len.toNat < dataLen.toNat ∧ sp = flushRet2Spec) ∨
        (s = 2 ∧ cId = ccSysv6 ∧ dataLen.toNat < cap.toNat ∧
          sp = (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls).spec) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ cap.toNat ≤ dataLen.toNat ∧
          sp = (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then 8192 else if s = 1 then flushStackNeed else if s = 2 then memcpyStackNeed else writeStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hGt, rfl⟩ | ⟨rfl, rfl, hLt, rfl⟩ | ⟨rfl, rfl, hGe, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2_fmt rfl (hFlush hGt)
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hMemcpy hLt
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hDirect hGe
    · exact rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hMemcpyDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simp at hGotFlag
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memcpy" false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym "memcpy" false))) := hMemcpyGot
              rw [hBytes] at hGot; exact hGot
            · simp at hGotFlag
          calleeStacks := fun c hc => by
            simp only [rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hFlushStack
            · simpa [env,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hMemcpyStack
            · simpa [env,
                rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] using hWriteStack
          dataRefAddrs := fun _ hd => by
            simp [rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [bufWriterWriteAllColdOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, hLenCap⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas :
        rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert.toMidFn.fn.allocas =
        [{ size := 8, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
             X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
             X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P) ∗
            (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
        X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P ∗
        X86.ptsToUninit (ab 0) 8))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    -- Shared continuation at block 3 (`cmp dataLen, cap`)
    let postFn : List Val → X86.SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗
        (⌜rets = [.int .w64 0#64]⌝ ∗
         X86.ptsToU64 selfPtr .full cap ∗
         X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
         X86.ptsToU64 (selfPtr + 0x10#64) .full (if dataLen.toNat < cap.toNat then len1 + dataLen else len1) ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [if dataLen.toNat < cap.toNat then panicked else 0#8] ∗ Q))
    have hBlk3 : ∀ (slotBs : List (BitVec 8)) (_hSlotLen : slotBs.length = 8) (p1 p2 p5 p6 : Val),
        (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
         X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
         X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
         X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid ∗
         X86.ptsTo (ab 0) .full slotBs) ⊢
        wpBlockTerm (progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
          .erased env.toV4 env.callCfg
          rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBaCert.toMidFn.fn
          ab postFn postFn (fun o _ => runCfg.onExit o) 3
          [.int .w64 cap, p1, p2, .int .w64 selfPtr, .int .w64 dataPtr, p5, p6, .int .w64 dataLen] := by
      intro slotBs hSlotLen p1 p2 p5 p6
      have hReclaim : ∀ (R : X86.SepProp),
          (X86.ptsTo (ab 0) .full slotBs ∗ R) ⊢
          |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 8 ∗ X86.emp)) ∗ R) := by
        intro R
        have hUn : X86.ptsTo (ab 0) .full slotBs ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
          have h := X86.ptsTo_to_uninit (ab 0) slotBs
          rwa [hSlotLen] at h
        refine X86.Entails.trans (X86.sepConj_mono_left R hUn) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ R) ?_
        refine X86.bupd_mono ?_
        rw [X86.sepConj_emp]
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
        sep_perm
      prog_steps; norm_l2
      by_cases hLt : dataLen.toNat < cap.toNat
      · have hGeF : (cap.ule dataLen) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not]; omega
        simp only [hGeF, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 2) (cc := ccSysv6)
          (spec := (memcpyGenericFnSpec (bufPtr + len1) dataPtr dataLen Pmid Q memcpyStackNeed tls).spec)
          (F := X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                X86.ptsTo (ab 0) .full slotBs)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr (Or.inl ⟨rfl, rfl, hLt, rfl⟩)) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [memcpyGenericFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (Pmid ∗ (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                     X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                     X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                     X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
                     X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.sepConj_mono_left _ ?_
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [memcpyGenericFnSpec]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜rets = [.int .w64 (bufPtr + len1)]⌝ ∗
             (Q ∗ X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗
              X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
          prog_steps
          dsimp only [postFn]
          simp only [hLt, ↓reduceIte]
          unfold X86.ptsToU64
          refine X86.Entails.trans ?_ (hReclaim _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full slotBs ∗ _)) ?_
          exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl (by sep_perm))
      · have hGe : cap.toNat ≤ dataLen.toNat := Nat.le_of_not_lt hLt
        have hGeT : (cap.ule dataLen) = true := by
          simp only [BitVec.ule, decide_eq_true_eq]; omega
        simp only [hGeT, ↓reduceIte]
        prog_steps
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 3) (cc := ccSysv6)
          (spec := (stdoutRawWriteAllOkFnSpec dataPtr dataLen Pmid Q writeStackNeed tls).spec)
          (F := X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
                X86.ptsTo (ab 0) .full slotBs)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr (Or.inr ⟨rfl, rfl, hGe, rfl⟩)) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [stdoutRawWriteAllOkFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (Pmid ∗ (X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
                     X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
                     X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
                     X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
                     X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.sepConj_mono_left _ ?_
          exact X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [stdoutRawWriteAllOkFnSpec]
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜rets = [.int .w64 0#64]⌝ ∗
             (Q ∗ X86.ptsTo selfPtr .full (AsmCore.leBytes64 cap) ∗
              X86.ptsTo (selfPtr + 8#64) .full (AsmCore.leBytes64 bufPtr) ∗
              X86.ptsTo (selfPtr + 0x10#64) .full (AsmCore.leBytes64 len1) ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [1#8] ∗
              X86.ptsTo (ab 0) .full slotBs))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
          prog_steps
          dsimp only [postFn]
          simp only [hLt, ↓reduceIte]
          unfold X86.ptsToU64
          refine X86.Entails.trans ?_ (hReclaim _)
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full slotBs ∗ _)) ?_
          exact X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl (by sep_perm))
    unfold X86.ptsToU64
    prog_steps
    rename_i slotVal hSlotTy
    by_cases hFits : dataLen.toNat ≤ cap.toNat - len.toNat
    · have hCond : (BitVec.ule dataLen (cap - len)) = true := by
        simp only [BitVec.ule, BitVec.toNat_sub, decide_eq_true_eq]
        have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
          have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hCond, ↓reduceIte]
      rcases hNoFlush hFits with ⟨hLenEq, hEnt⟩
      rw [← hLenEq]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hEnt) ?_
      refine X86.Entails.trans ?_
        (hBlk3 _ (encodeLE_w64_len _ ‹_›) _ _ _ _)
      sep_perm
    · have hNeedFlush : cap.toNat - len.toNat < dataLen.toNat := Nat.lt_of_not_ge hFits
      have hCond : (BitVec.ule dataLen (cap - len)) = false := by
        simp only [BitVec.ule, BitVec.toNat_sub, decide_eq_false_iff_not]
        have hSub : (2 ^ 64 - len.toNat + cap.toNat) % 2 ^ 64 = cap.toNat - len.toNat := by
          have h1 : 2 ^ 64 - len.toNat + cap.toNat = 2 ^ 64 + (cap.toNat - len.toNat) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 1) (cc := ccSysv6Ret2) (spec := flushRet2Spec)
        (F := X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal))
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inl ⟨rfl, rfl, hNeedFlush, rfl⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [flushRet2Spec, flushSpec, flushBufOkFnSpec, envGetList, envGet]
        norm_l2
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm : _ ⊢
          ((X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
            X86.ptsToU64 (selfPtr + 0x10#64) .full len ∗
            X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ P) ∗
           X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal))) ?_
        refine X86.sepConj_mono_left _ ?_
        exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
      · intro rets
        change (_ ∗ _) ⊢ _
        dsimp only [flushRet2Spec, flushSpec, flushBufOkFnSpec]
        match rets with
        | [r0, _] =>
          dsimp only
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (⌜[r0] = [.int .w64 0#64]⌝ ∗
             (X86.ptsToU64 selfPtr .full cap ∗ X86.ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
              X86.ptsToU64 (selfPtr + 0x10#64) .full len1 ∗
              X86.ptsTo (selfPtr + 0x18#64) .full [panicked] ∗ Pmid ∗
              X86.ptsTo (ab 0) .full (Val.encodeLE MemW.w64 slotVal)))) ?_
          refine X86.pure_sepConj_elim_left fun hRets => ?_; injection hRets with hR0; subst hR0
          unfold X86.ptsToU64
          prog_steps
          simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
            List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, ↓reduceDIte, evalCmpPred, L2.cmpPredInvert, BitVec.and_self,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine X86.Entails.trans ?_
            (hBlk3 _ (encodeLE_w64_len slotVal hSlotTy) _ _ _ _)
          sep_perm
        | [] | [_] | _ :: _ :: _ :: _ =>
          exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
