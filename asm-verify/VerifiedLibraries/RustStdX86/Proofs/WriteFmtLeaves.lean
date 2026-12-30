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
# Verified `write_fmt` & `write_char` Leaves (`VerifiedLibraries.RustStdX86.Proofs.WriteFmtLeaves`)

Placement-generic ProofLib V5 proofs for x86-64 Rust standard library `io::Write::write_fmt`
and `fmt::Write::write_char` leaves:
- `<Vec<u8> as io::Write>::write_fmt` (`vecWriteFmt_fnSpecAt`) and
  `<Stderr as io::Write>::write_fmt` (`stderrWriteFmt_fnSpecAt`): allocate an `Adapter` on the stack,
  invoke `core::fmt::write`, and return `io::Result::Ok` (`0`).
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

private theorem entails_lhs_eq {P P' Q : X86.SepProp} (h : P = P') (hQ : P' ⊢ Q) : P ⊢ Q :=
  h ▸ hQ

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

private theorem ptsTo_merge_2_64_uninit (addr : BitVec 64) (v0 v1 : BitVec 64) :
    X86.ptsTo addr .full (AsmCore.leBytes64 v0) ∗
    X86.ptsTo (addr + 8#64) .full (AsmCore.leBytes64 v1) ⊢
      |==> X86.ptsToUninit addr 16 := by
  have h := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := AsmCore.leBytes64 v0) (bs2 := AsmCore.leBytes64 v1) (by simp [AsmCore.leBytes64])
  have hlen : (AsmCore.leBytes64 v0).length = 8 := by simp [AsmCore.leBytes64]
  rw [hlen] at h
  rw [← h]
  have hLen16 : (AsmCore.leBytes64 v0 ++ AsmCore.leBytes64 v1).length = 16 := by
    simp [AsmCore.leBytes64]
  simpa [hLen16] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v0 ++ AsmCore.leBytes64 v1)

public section

/-- Callee `FnSpec` for `core::fmt::write(adapterPtr, vtablePtr, args0, args1)` returning `0`
    (`fmt::Result::Ok`) and keeping `adapter.error = 0` (`None`). -/
@[expose] def coreFmtWriteAdapterOkFnSpec (adapterPtr innerPtr vtablePtr args0 args1 : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, _, _] =>
          ⌜a0 = adapterPtr ∧ a1 = vtablePtr ∧ a2 = args0 ∧ a3 = args1⌝ ∗
          X86.ptsToU64 adapterPtr .full innerPtr ∗
          X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 adapterPtr .full innerPtr ∗
        X86.ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ Q }

/-- `FnSpec` for `<T as io::Write>::write_fmt(selfPtr, args0, args1)` returning `0` (`Ok`). -/
@[expose] def writeFmtOkFnSpec (selfPtr args0 args1 : BitVec 64)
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
          ⌜a0 = selfPtr ∧ a1 = args0 ∧ a2 = args1⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `<Vec<u8> as io::Write>::write_fmt` (`Ok` path). -/
theorem vecWriteFmt_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (vecPtr args0 args1 : BitVec 64) (P Q : X86.SepProp) (fmtWriteStackNeed : Nat)
    (hFmtWriteStack : fmtWriteStackNeed + 64 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hFmtDef : pl.isUndefWeakTarget (.sym coreFmtWriteSym false) = false)
    (hFmtGot : ctx ⊢ GotSlotFrozen pl (.sym coreFmtWriteSym false))
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hFmtWrite : ∀ adapterPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr coreFmtWriteSym) ctx
        (coreFmtWriteAdapterOkFnSpec adapterPtr vecPtr
          (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_49AtomId)
          args0 args1 P Q fmtWriteStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFAtomId) ctx
      (writeFmtOkFnSpec vecPtr args0 args1 P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFAtomId
        else if s = 1 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_49AtomId
        else if s = 2 then pl.symAddr coreFmtWriteSym
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 2 ∧ cId = ccSysv6 ∧ ∃ adapterPtr : BitVec 64,
          sp = (coreFmtWriteAdapterOkFnSpec adapterPtr vecPtr
            (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_49AtomId)
            args0 args1 P Q fmtWriteStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 2 then fmtWriteStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, adapterPtr, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hFmtWrite adapterPtr
    · exact rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hFmtDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym coreFmtWriteSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym coreFmtWriteSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym coreFmtWriteSym false))) := hFmtGot
              rw [hBytes] at hGot; exact hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 3) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert] using hFmtWriteStack
            · simp [env,
                rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert]
          dataRefAddrs := fun d hd => by
            simp only [rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert,
              List.mem_singleton] at hd
            subst hd
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert,
              List.mem_singleton] at hd
            subst hd; simp at hGot
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [writeFmtOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvYINtNtCs8WDM7dFiV1N_5alloc3vec3VechENtNtCsiaXzZB6mOEP_3std2io5Write9write_fmtBFCert.toMidFn.fn.allocas =
        [{ size := 40, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change (P ∗ (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 40 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (P ∗ X86.ptsToUninit (ab 0) 40))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit40 : X86.ptsToUninit (ab 0) 40 =
        (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 8 ∗
         X86.ptsToUninit (ab 0 + 32#64) 8) := by
      have h1 : X86.ptsToUninit (ab 0) 40 =
          (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) := by
        rw [show (40 : Nat) = 24 + 16 from rfl, X86.ptsToUninit_add (by omega)]
      have h2 : X86.ptsToUninit (ab 0 + 24#64) 16 =
          (X86.ptsToUninit (ab 0 + 24#64) 8 ∗ X86.ptsToUninit (ab 0 + 32#64) 8) := by
        rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega),
            show ab 0 + 24#64 + 8#64 = ab 0 + 32#64 by bv_omega]
      rw [h1, h2]
    rw_lhs [hSplit40]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 2) (cc := ccSysv6)
      (spec := (coreFmtWriteAdapterOkFnSpec (ab 0 + 24#64) vecPtr
        (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_49AtomId)
        args0 args1 P Q fmtWriteStackNeed tls).spec)
      (F := X86.ptsToUninit (ab 0) 24)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 24#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [coreFmtWriteAdapterOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm : _ ⊢
        ((X86.ptsToU64 (ab 0 + 24#64) .full vecPtr ∗
          X86.ptsToU64 (ab 0 + 24#64 + 8#64) .full 0#64 ∗ P) ∗
         X86.ptsToUninit (ab 0) 24)) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, rfl, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [coreFmtWriteAdapterOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (X86.ptsToU64 (ab 0 + 24#64 + 8#64) .full 0#64 ∗
          X86.ptsToU64 (ab 0 + 24#64) .full vecPtr ∗ Q ∗
          X86.ptsToUninit (ab 0) 24))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      unfold X86.ptsToU64
      rw_lhs [show ab 0 + 24#64 + 8#64 = ab 0 + 32#64 by bv_omega]
      prog_steps
      norm_l2
      simp only [BitVec.and_self,
        show Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (AsmCore.leBytes64 0#64))) =
          Val.int W.w64 0#64 by decide,
        ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 vecPtr) ∗
          X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 0#64)) ∗
         (X86.ptsToUninit (ab 0) 24 ∗ Q))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (by rw [show ab 0 + 32#64 = (ab 0 + 24#64) + 8#64 by bv_omega]
            exact ptsTo_merge_2_64_uninit (ab 0 + 24#64) vecPtr 0#64)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ ((⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 40 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, show X86.ptsToUninit (ab 0) 40 =
        (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) from by
          rw [show (40 : Nat) = 24 + 16 from rfl, X86.ptsToUninit_add (by omega)]]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) ∗ Q)) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl; rfl
  · exact X86.pure_elim False.elim

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `<Stderr as io::Write>::write_fmt` (`Ok` path). -/
theorem stderrWriteFmt_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (stderrPtr args0 args1 : BitVec 64) (P Q : X86.SepProp) (fmtWriteStackNeed : Nat)
    (hFmtWriteStack : fmtWriteStackNeed + 64 ≤ 8192)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hFmtDef : pl.isUndefWeakTarget (.sym coreFmtWriteSym false) = false)
    (hFmtGot : ctx ⊢ GotSlotFrozen pl (.sym coreFmtWriteSym false))
    (hDropDef : pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false)
    (hDropGot : ctx ⊢ GotSlotFrozen pl (.sym customOwnerDropSym false))
    (hFmtWrite : ∀ adapterPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr coreFmtWriteSym) ctx
        (coreFmtWriteAdapterOkFnSpec adapterPtr stderrPtr
          (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_55AtomId)
          args0 args1 P Q fmtWriteStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtomId) ctx
      (writeFmtOkFnSpec stderrPtr args0 args1 P Q 8192 tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtomId
        else if s = 1 then pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_55AtomId
        else if s = 2 then pl.symAddr coreFmtWriteSym
        else pl.symAddr customOwnerDropSym
      calls := fun s cId sp =>
        s = 2 ∧ cId = ccSysv6 ∧ ∃ adapterPtr : BitVec 64,
          sp = (coreFmtWriteAdapterOkFnSpec adapterPtr stderrPtr
            (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_55AtomId)
            args0 args1 P Q fmtWriteStackNeed tls).spec
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 8192 else if s = 2 then fmtWriteStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, adapterPtr, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
      cases hLk; exact hFmtWrite adapterPtr
    · exact rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hFmtDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hDropDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym coreFmtWriteSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 2) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym coreFmtWriteSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym coreFmtWriteSym false))) := hFmtGot
              rw [hBytes] at hGot; exact hGot
            · have hBytes : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false)) =
                  AsmCore.leBytes64 (envCtx.symAddr 3) := by
                rw [hSym]; simp [env, X86.ObjLink.LinkPlacement.targetBase]; rfl
              have hGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym customOwnerDropSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym customOwnerDropSym false))) := hDropGot
              rw [hBytes] at hGot; exact hGot
          calleeStacks := fun c hc => by
            simp only [rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · simpa [env,
                rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert] using hFmtWriteStack
            · simp [env,
                rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert]
          dataRefAddrs := fun d hd => by
            simp only [rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert,
              List.mem_singleton] at hd
            subst hd
            exact ⟨rfl, by rw [hSym]; simp [env, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩
          dataRefGotSlots := fun d hd hGot => by
            simp only [rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert,
              List.mem_singleton] at hd
            subst hd; simp at hGot
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [writeFmtOkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas : rNvYNtNtNtNtCsiaXzZB6mOEP_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaCert.toMidFn.fn.allocas =
        [{ size := 40, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change (P ∗ (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 40 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (P ∗ X86.ptsToUninit (ab 0) 40))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hSplit40 : X86.ptsToUninit (ab 0) 40 =
        (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 8 ∗
         X86.ptsToUninit (ab 0 + 32#64) 8) := by
      have h1 : X86.ptsToUninit (ab 0) 40 =
          (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) := by
        rw [show (40 : Nat) = 24 + 16 from rfl, X86.ptsToUninit_add (by omega)]
      have h2 : X86.ptsToUninit (ab 0 + 24#64) 16 =
          (X86.ptsToUninit (ab 0 + 24#64) 8 ∗ X86.ptsToUninit (ab 0 + 32#64) 8) := by
        rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega),
            show ab 0 + 24#64 + 8#64 = ab 0 + 32#64 by bv_omega]
      rw [h1, h2]
    rw_lhs [hSplit40]
    prog_steps
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 2) (cc := ccSysv6)
      (spec := (coreFmtWriteAdapterOkFnSpec (ab 0 + 24#64) stderrPtr
        (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_55AtomId)
        args0 args1 P Q fmtWriteStackNeed tls).spec)
      (F := X86.ptsToUninit (ab 0) 24)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 24#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [coreFmtWriteAdapterOkFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm : _ ⊢
        ((X86.ptsToU64 (ab 0 + 24#64) .full stderrPtr ∗
          X86.ptsToU64 (ab 0 + 24#64 + 8#64) .full 0#64 ∗ P) ∗
         X86.ptsToUninit (ab 0) 24)) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, rfl, trivial, trivial⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [coreFmtWriteAdapterOkFnSpec]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (⌜rets = [.int .w64 0#64]⌝ ∗
         (X86.ptsToU64 (ab 0 + 24#64 + 8#64) .full 0#64 ∗
          X86.ptsToU64 (ab 0 + 24#64) .full stderrPtr ∗ Q ∗
          X86.ptsToUninit (ab 0) 24))) ?_
      refine X86.pure_sepConj_elim_left fun hRets => ?_; subst hRets
      unfold X86.ptsToU64
      rw_lhs [show ab 0 + 24#64 + 8#64 = ab 0 + 32#64 by bv_omega]
      prog_steps
      norm_l2
      simp only [BitVec.and_self,
        show Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (AsmCore.leBytes64 0#64))) =
          Val.int W.w64 0#64 by decide,
        ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 stderrPtr) ∗
          X86.ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 0#64)) ∗
         (X86.ptsToUninit (ab 0) 24 ∗ Q))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (by rw [show ab 0 + 32#64 = (ab 0 + 24#64) + 8#64 by bv_omega]
            exact ptsTo_merge_2_64_uninit (ab 0 + 24#64) stderrPtr 0#64)) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ ((⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 40 ∗ X86.emp)) ∗ _)
      rw [X86.sepConj_emp, show X86.ptsToUninit (ab 0) 40 =
        (X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) from by
          rw [show (40 : Nat) = 24 + 16 from rfl, X86.ptsToUninit_add (by omega)]]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0) 24 ∗ X86.ptsToUninit (ab 0 + 24#64) 16) ∗ Q)) ?_
      refine X86.sepConj_mono ?_ ?_
      · exact X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl
      · refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl; rfl
  · exact X86.pure_elim False.elim

end

end VerifiedLibraries.RustStdX86
