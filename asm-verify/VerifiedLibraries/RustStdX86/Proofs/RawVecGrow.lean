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
public import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultRead

import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import VerifiedLibraries.RustStdX86.Generated.RustStdX86RawVecCerts
import VerifiedLibraries.RustStdX86.Generated.RustStdX86RawVecReserveCerts

/-!
# Verified `RawVec` Growth Proofs (`VerifiedLibraries.RustStdX86.Proofs.RawVecGrow`)

Placement-generic ProofLib V5 (`X86AtomCert`) proofs closing `Vec<u8>` heap growth for
`std::io::Stdin::read_to_end`:
- `finishGrowVecU8_fnSpecAt`: `alloc::raw_vec::RawVecInner::finish_grow` for BOTH the fresh
  allocation path (`oldCap = 0`, calling `__rust_no_alloc_shim_is_unstable_v2` + `__rust_alloc`)
  and the grow/realloc path (`oldCap > 0`, calling `__rust_realloc`), matching
  `StdinDefaultRead.finishGrowVecU8OkFnSpec`.
- `doReserveAndHandle_fnSpecAt`: `alloc::raw_vec::RawVecInner::do_reserve_and_handle` for
  `Vec<u8>` (`elemAlign = 1, elemSize = 1`), matching `StdinDefaultRead.doReserveVecU8FnSpec`.
- `doReserveVecU8_end_to_end_fnSpecAt`: Composes `do_reserve_and_handle` with `finish_grow`.
- `fnSpecAt_sysv6_to_ret2`: Reusable ABI adapter lifting any `sysv6Cc` `FnSpecAt` to `sysv6Ret2Cc`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Generated.RustStdX86RawVecCerts
open VerifiedLibraries.RustStdX86.Generated.RustStdX86RawVecReserveCerts
open scoped X86.SepNotation

private theorem lookup_ccSysv6 :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2 :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private theorem bupd_bind {P Q R : X86.SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) :
    P ⊢ |==> R := by
  have h := X86.Entails.trans h1 (X86.bupd_mono h2)
  rwa [X86.bupd_trans] at h

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.stepOp, L2.opMapVars, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
    List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, evalBinOp, evalCmpPred, L2.cmpPredInvert])

private theorem ptsToU64_zero_to_u32_uninit4 (addr : BitVec 64) :
    X86.ptsTo addr .full (AsmCore.leBytes64 0#64) ⊢
      |==> (X86.ptsToU32 addr .full 0#32 ∗ X86.ptsToUninit (addr + 4#64) 4) := by
  have hCat : AsmCore.leBytes64 0#64 = AsmCore.leBytes32 0#32 ++ AsmCore.leBytes32 0#32 := rfl
  rw [hCat]
  have hApp := X86.ptsTo_append (addr := addr) (q := .full)
    (bs1 := AsmCore.leBytes32 0#32) (bs2 := AsmCore.leBytes32 0#32) (by decide)
  rw [show (AsmCore.leBytes32 0#32).length = 4 from rfl] at hApp
  rw [hApp]
  have hUn := X86.ptsTo_to_uninit (addr + 4#64) (AsmCore.leBytes32 0#32)
  rw [show (AsmCore.leBytes32 0#32).length = 4 from rfl] at hUn
  exact X86.Entails.trans (X86.sepConj_mono_right (X86.ptsToU32 addr .full 0#32) hUn)
    (X86.bupd_frame_l (X86.ptsToU32 addr .full 0#32) _)

private theorem ptsToU64_to_uninit8 (addr v : BitVec 64) :
    X86.ptsTo addr .full (AsmCore.leBytes64 v) ⊢ |==> X86.ptsToUninit addr 8 := by
  have hLen : (AsmCore.leBytes64 v).length = 8 := by simp [AsmCore.leBytes64]
  simpa [hLen] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)

private theorem gotSlot_bytes_eq {pl : LinkPlacement} {sym : String} {addr : BitVec 64}
    (hEq : pl.targetBase (.sym sym false) = addr) :
    AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
  rw [hEq]; rfl

public section

/-- Symbol name for `alloc::raw_vec::handle_error`. -/
abbrev rawVecHandleErrorSym : String :=
  "_RNvNtCs8WDM7dFiV1N_5alloc7raw_vec12handle_error"

/-- Reusable ABI adapter lifting any `sysv6Cc` `FnSpecAt` to `sysv6Ret2Cc` (ignoring `rdx`). -/
theorem fnSpecAt_sysv6_to_ret2 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Ret2Cc
        stackNeed := s.stackNeed
        lm := s.lm
        tls := s.tls
        spec :=
          { cc := ccSysv6Ret2StdinId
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

/-- Lift any `tls := none` `FnSpecAt` to an arbitrary `tls : Option (BitVec 64)` by framing
    `tlsRes tls`. -/
theorem fnSpecAt_withTls {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hTls : s.tls = none) (tls : Option (BitVec 64))
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx { s with tls := tls } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hTls] at hRun
  have hF := X86.Reaches.frame (tlsRes tls) hRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hF
  · change _ ⊢ ((ctx ∗ X86.emp ∗ _) ∗ tlsRes tls)
    rw [X86.emp_sepConj]; sep_perm
  · dsimp only; exact X86.sepConj_elim_left _ _

/-- Restrict `FnSpecAt` proof obligation for a `sysv6Cc` spec to exact 6-element `.int .w64`
    argument lists (matching `readCallConvArgs sysv6Cc rb`). -/
theorem fnSpecAt_of_sysv6_exact6 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx
      { s with
        spec :=
          { cc := s.spec.cc
            pre := fun args =>
              match args with
              | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
                s.spec.pre args
              | _ => ⌜False⌝
            post := s.spec.post } }) :
    FnSpecAt runCfg addr ctx s := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hCc] at hRun ⊢
  have hArgs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl
  simpa [hArgs] using hRun

/-- Allow a basic update (`|==>`) in the postcondition of any `FnSpecAt`. -/
theorem fnSpecAt_bupd_post {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec}
    (h : FnSpecAt runCfg entryAddr ctx
      { s with spec := { s.spec with post := fun args rets => |==> s.spec.post args rets } }) :
    FnSpecAt runCfg entryAddr ctx s := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) (h rb retAddr cap hsp hdf hcap))
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  refine X86.sepExists_elim fun rb' => ?_
  dsimp only
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((|==> s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) ∗ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.pure_sepConj_intro_left hPc ?_
  exact X86.Entails.trans (by sep_perm) (X86.sepExists_intro (fun rb' => _) rb')

/-- Abstract non-null `FnSpec` for `__rustc::__rust_alloc(size, 1)` existentially returning
    `newPtr ≠ 0`. -/
@[expose] def rustAllocBytesOkFnSpec (size : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sz :: .int .w64 al :: _ =>
          ⌜sz = BitVec.ofNat 64 size ∧ al = 1#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗ Q newPtr }

/-- Abstract non-null `FnSpec` for `__rustc::__rust_realloc(oldPtr, oldSize, 1, newSize)`
    existentially returning `newPtr ≠ 0`. -/
@[expose] def rustReallocBytesOkFnSpec (oldPtr : BitVec 64) (oldSize newSize : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 op :: .int .w64 osz :: .int .w64 al :: .int .w64 nsz :: _ =>
          ⌜op = oldPtr ∧ osz = BitVec.ofNat 64 oldSize ∧ al = 1#64 ∧
           nsz = BitVec.ofNat 64 newSize⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗ Q newPtr }

/-- Abstract no-op `FnSpec` for `__rustc::__rust_no_alloc_shim_is_unstable_v2()` with `tls`. -/
@[expose] def rustNoAllocShimTlsFnSpec (stackNeed : Nat := 0)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

/-- Computed new capacity of `RawVecInner::do_reserve_and_handle` for `Vec<u8>` (`elemSize = 1`):
    `max (max (2 * oldCap) (len + additional)) 8`. -/
@[expose] def rawVecU8NextCap (oldCap len additional : Nat) : Nat :=
  max (max (2 * oldCap) (len + additional)) 8

set_option maxRecDepth 4000 in
/-- Placement-generic ProofLib V5 proof of `alloc::raw_vec::RawVecInner::finish_grow` for `Vec<u8>`
    (`elemAlign = 1`, `elemSize = 1`), covering BOTH `oldCap = 0` (`__rust_alloc`) AND `oldCap > 0`
    (`__rust_realloc`), directly producing `StdinDefaultRead.finishGrowVecU8OkFnSpec`. -/
theorem finishGrowVecU8_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (sretPtr : BitVec 64) (oldCap : Nat) (oldPtr : BitVec 64) (newCap : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (allocStackNeed reallocStackNeed shimStackNeed : Nat)
    (hOldCapLt : oldCap < 2 ^ 64)
    (hNewCapPos : 1 ≤ newCap)
    (hNewCapMax : newCap + 1 ≤ 0x8000000000000000)
    (hAllocStack : allocStackNeed + 48 ≤ 4096)
    (hReallocStack : reallocStackNeed + 48 ≤ 4096)
    (hShimStack : shimStackNeed + 48 ≤ 4096)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hReallocDef : pl.isUndefWeakTarget (.sym rustReallocSym false) = false)
    (hReallocGot : ctx ⊢ GotSlotFrozen pl (.sym rustReallocSym false))
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hRealloc : oldCap ≠ 0 →
      FnSpecAt runCfg (pl.symAddr rustReallocSym) ctx
        (rustReallocBytesOkFnSpec oldPtr oldCap newCap P Q reallocStackNeed tls))
    (hShim : oldCap = 0 →
      FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
        (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : oldCap = 0 →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (rustAllocBytesOkFnSpec newCap P Q allocStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId)
      ctx
      (finishGrowVecU8OkFnSpec sretPtr oldCap oldPtr newCap P Q 4096 tls) := by
  let shimRet2Spec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := fun _ => X86.emp
      post := fun _ rets => match rets with | [_, _] => X86.emp | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId
        else if s = 1 then pl.symAddr rustReallocSym
        else if s = 2 then pl.symAddr rustNoAllocShimSym
        else pl.symAddr rustAllocSym
      calls := fun s cId sp =>
        (s = 1 ∧ cId = ccSysv6 ∧ oldCap ≠ 0 ∧
          sp = (rustReallocBytesOkFnSpec oldPtr oldCap newCap P Q reallocStackNeed tls).spec) ∨
        (s = 2 ∧ cId = ccSysv6Ret2 ∧ oldCap = 0 ∧ sp = shimRet2Spec) ∨
        (s = 3 ∧ cId = ccSysv6 ∧ oldCap = 0 ∧
          sp = (rustAllocBytesOkFnSpec newCap P Q allocStackNeed tls).spec)
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s =>
        if s = 0 then 4096
        else if s = 1 then reallocStackNeed
        else if s = 2 then shimStackNeed
        else allocStackNeed
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, hNe, rfl⟩ | ⟨rfl, rfl, hEq0, rfl⟩ | ⟨rfl, rfl, hEq0, rfl⟩
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hRealloc hNe
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
        cases hLk
        exact fnSpecAt_sysv6_to_ret2 rfl (hShim hEq0)
      · rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6] at hLk
        cases hLk; exact hAlloc hEq0
    · exact rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨hReallocDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hShimDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hAllocDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc _ => by
            simp only [rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustReallocSym)
                (addr := envCtx.symAddr 1) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustReallocSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustReallocSym false))) := hReallocGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustNoAllocShimSym)
                (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustNoAllocShimSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustNoAllocShimSym false))) := hShimGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rustAllocSym)
                (addr := envCtx.symAddr 3) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rustAllocSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rustAllocSym false))) := hAllocGot
              rwa [hB] at hG
          calleeStacks := fun c hc => by
            simp only [rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env,
                rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert] using hReallocStack
            · simpa [env,
                rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert] using hShimStack
            · simpa [env,
                rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert] using hAllocStack
          dataRefAddrs := fun _ hd => by
            simp [rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine fnSpecAt_bupd_post (fnSpecAt_of_sysv6_exact6 rfl ?_)
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [finishGrowVecU8OkFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    rcases h3.symm with rfl; rcases h4.symm with rfl; rcases h5.symm with rfl
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    -- Split 24-byte uninit sret buffer into three 8-byte slots
    have hSretSplit : X86.ptsToUninit sretPtr 24 =
        (X86.ptsToUninit sretPtr 8 ∗
         X86.ptsToUninit (sretPtr + 8#64) 8 ∗
         X86.ptsToUninit (sretPtr + 16#64) 8) := by
      rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by decide)]
      rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
    rw [hSretSplit]
    -- Shared arithmetic facts for elemSize = 1, elemAlign = 1
    have hNewCapLt : newCap < 2 ^ 64 := by omega
    have hMul1 : (1#64 : BitVec 64) * BitVec.ofNat 64 newCap = BitVec.ofNat 64 newCap := by
      simp
    have hDivZero : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat / 2 ^ W.w64.bits = 0 := by
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt, Nat.one_mul]
      exact Nat.div_eq_of_lt hNewCapLt
    have hLeMax : BitVec.ult (0x8000000000000000#64 - 1#64) (BitVec.ofNat 64 newCap) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]
      rw [show (0x8000000000000000#64 - 1#64 : BitVec 64).toNat = 0x7fffffffffffffff from rfl]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt]
      omega
    -- Step through the overflow check
    prog_steps; norm_l2
    simp only [hMul1, hLeMax, hDivZero, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofNat W.w64.bits 0 != 0#64) = false by decide,
      show ((BitVec.truncate W.w8.bits 0#64 ||| BitVec.truncate W.w8.bits 0#64) == 0#8) = true by decide]
    prog_steps; norm_l2
    -- Helper to finish postcondition once [sret+0]=0, [sret+8]=newPtr, [sret+16]=newCap
    have hFinish : ∀ (newPtr v16 : BitVec 64),
        (X86.ptsTo sretPtr .full (AsmCore.leBytes64 0#64) ∗
         X86.ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
         X86.ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 v16) ∗ Q newPtr) ⊢
        |==> (∃ₛ newPtr : BitVec 64,
              X86.ptsToU32 sretPtr .full 0#32 ∗
              X86.ptsToUninit (sretPtr + 4#64) 4 ∗
              X86.ptsToU64 (sretPtr + 8#64) .full newPtr ∗
              X86.ptsToUninit (sretPtr + 16#64) 8 ∗ Q newPtr) := by
      intro newPtr v16
      refine bupd_bind
        (X86.Entails.trans
          (X86.sepConj_mono_left _ (ptsToU64_zero_to_u32_uninit4 sretPtr))
          (X86.bupd_frame_r _ _)) ?_
      refine bupd_bind
        (X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 v16) ∗
           (X86.ptsToU32 sretPtr .full 0#32 ∗ X86.ptsToUninit (sretPtr + 4#64) 4 ∗
            X86.ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗ Q newPtr)))
          (X86.Entails.trans
            (X86.sepConj_mono_left _ (ptsToU64_to_uninit8 (sretPtr + 16#64) v16))
            (X86.bupd_frame_r _ _))) ?_
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      refine X86.Entails.trans ?_ (X86.sepExists_intro (fun np =>
        X86.ptsToU32 sretPtr .full 0#32 ∗
        X86.ptsToUninit (sretPtr + 4#64) 4 ∗
        X86.ptsToU64 (sretPtr + 8#64) .full np ∗
        X86.ptsToUninit (sretPtr + 16#64) 8 ∗ Q np) newPtr)
      unfold X86.ptsToU64; sep_perm
    by_cases hOld0 : oldCap = 0
    · -- Fresh allocation path (`oldCap = 0`)
      have hOldBv : BitVec.ofNat 64 oldCap = 0#64 := by rw [hOld0]
      rw [hOldBv]
      simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps; norm_l2
      have hNewNe0 : ((BitVec.ofNat 64 newCap &&& BitVec.ofNat 64 newCap) == 0#64) = false := by
        rw [BitVec.and_self]
        apply beq_eq_false_iff_ne.mpr
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt] at this
        change newCap = 0 at this; omega
      simp only [hNewNe0, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      -- Call `__rust_no_alloc_shim_is_unstable_v2` (sym 2, ccSysv6Ret2)
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 2) (cc := ccSysv6Ret2) (spec := shimRet2Spec)
        (F := X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
              X86.ptsToUninit (sretPtr + 16#64) 8 ∗ P)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inr (Or.inl ⟨rfl, rfl, hOld0, rfl⟩)) ?_ ?_
      · change _ ⊢ (X86.emp ∗ _)
        rw [X86.emp_sepConj]; sep_perm
      · intro retsShim
        change (_ ∗ _) ⊢ _
        dsimp only [shimRet2Spec]
        match retsShim with
        | [_, _] =>
          rw [X86.emp_sepConj]
          prog_steps
          -- Call `__rust_alloc(newCap, 1)` (sym 3, ccSysv6)
          refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
            (sym := 3) (cc := ccSysv6)
            (spec := (rustAllocBytesOkFnSpec newCap P Q allocStackNeed tls).spec)
            (F := X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
                  X86.ptsToUninit (sretPtr + 16#64) 8)
            (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
            (Or.inr (Or.inr ⟨rfl, rfl, hOld0, rfl⟩)) ?_ ?_
          · change _ ⊢ (_ ∗ _)
            dsimp only [rustAllocBytesOkFnSpec]
            simp only [envGetList, envGet, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, List.map, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (P ∗ (X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
                    X86.ptsToUninit (sretPtr + 16#64) 8))) ?_
            exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl)
          · intro retsAlloc
            change (_ ∗ _) ⊢ _
            dsimp only [rustAllocBytesOkFnSpec]
            rw [X86.sepExists_sepConj_left]
            refine X86.sepExists_elim fun newPtr => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (⌜retsAlloc = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗
               (Q newPtr ∗ X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
                X86.ptsToUninit (sretPtr + 16#64) 8))) ?_
            refine X86.pure_sepConj_elim_left fun ⟨hRets, hNpNe⟩ => ?_
            subst hRets
            prog_steps; norm_l2
            have hNpTrue : ((newPtr &&& newPtr) != 0#64) = true := by
              rw [BitVec.and_self]; exact bne_iff_ne.mpr hNpNe
            simp only [hNpTrue, ↓reduceIte]
            prog_steps
            refine X86.Entails.trans (by sep_perm : _ ⊢
              (X86.ptsTo sretPtr .full (AsmCore.leBytes64 0#64) ∗
               X86.ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
               X86.ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗ Q newPtr))
              (hFinish newPtr _)
        | [] | [_] | _ :: _ :: _ :: _ =>
          exact X86.pure_sepConj_elim_left False.elim
    · -- Realloc path (`oldCap > 0`)
      have hOldNe0 : ((BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 oldCap) == 0#64) = false := by
        rw [BitVec.and_self]
        apply beq_eq_false_iff_ne.mpr
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOldCapLt] at this
        exact hOld0 this
      rw [hOldNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      have hOldMul1 : (1#64 : BitVec 64) * BitVec.ofNat 64 oldCap = BitVec.ofNat 64 oldCap := by
        simp
      -- Call `__rust_realloc(oldPtr, oldCap, 1, newCap)` (sym 1, ccSysv6)
      refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
        (sym := 1) (cc := ccSysv6)
        (spec := (rustReallocBytesOkFnSpec oldPtr oldCap newCap P Q reallocStackNeed tls).spec)
        (F := X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
              X86.ptsToUninit (sretPtr + 16#64) 8)
        (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        (Or.inl ⟨rfl, rfl, hOld0, rfl⟩) ?_ ?_
      · change _ ⊢ (_ ∗ _)
        dsimp only [rustReallocBytesOkFnSpec, envGetList, envGet]
        norm_l2
        simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, hOldMul1]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (P ∗ (X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
                X86.ptsToUninit (sretPtr + 16#64) 8))) ?_
        exact X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, trivial⟩ X86.Entails.rfl)
      · intro retsRealloc
        change (_ ∗ _) ⊢ _
        dsimp only [rustReallocBytesOkFnSpec]
        rw [X86.sepExists_sepConj_left]
        refine X86.sepExists_elim fun newPtr => ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (⌜retsRealloc = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗
           (Q newPtr ∗ X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
            X86.ptsToUninit (sretPtr + 16#64) 8))) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hRets, hNpNe⟩ => ?_
        subst hRets
        prog_steps; norm_l2
        have hNpTrue : ((newPtr &&& newPtr) != 0#64) = true := by
          rw [BitVec.and_self]; exact bne_iff_ne.mpr hNpNe
        simp only [hNpTrue, ↓reduceIte]
        prog_steps
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo sretPtr .full (AsmCore.leBytes64 0#64) ∗
           X86.ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
           X86.ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗ Q newPtr))
          (hFinish newPtr _)
  · exact X86.pure_elim False.elim

set_option maxRecDepth 8000 in
/-- Placement-generic ProofLib V5 proof of `alloc::raw_vec::RawVecInner::do_reserve_and_handle`
    for `Vec<u8>` (`elemAlign = 1, elemSize = 1`), matching `StdinDefaultRead.doReserveVecU8FnSpec`. -/
theorem doReserveAndHandle_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (vecPtr : BitVec 64) (oldCap : Nat) (oldPtr : BitVec 64)
    (len additional : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (fgStackNeed : Nat)
    (hLenAddLt : len + additional < 2 ^ 64)
    (hDoubleCapLt : 2 * oldCap < 2 ^ 64)
    (hFgStack : fgStackNeed + 64 ≤ 4608)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hFinishGrow : ∀ sretPtr : BitVec 64,
      FnSpecAt runCfg
        (pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId)
        ctx
        (finishGrowVecU8OkFnSpec sretPtr oldCap oldPtr (rawVecU8NextCap oldCap len additional)
          P Q fgStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtomId)
      ctx
      (doReserveVecU8FnSpec vecPtr oldCap oldPtr len additional
        (rawVecU8NextCap oldCap len additional) P Q 4608 tls) := by
  let newCap := rawVecU8NextCap oldCap len additional
  let fgRet2 (sretPtr : BitVec 64) : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := (finishGrowVecU8OkFnSpec sretPtr oldCap oldPtr newCap P Q fgStackNeed tls).spec.pre
      post := fun args rets =>
        match rets with
        | [r0, _] =>
          (finishGrowVecU8OkFnSpec sretPtr oldCap oldPtr newCap P Q fgStackNeed tls).spec.post
            args [r0]
        | _ => ⌜False⌝ }
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then
          pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtomId
        else if s = 1 then
          pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId
        else pl.symAddr rawVecHandleErrorSym
      calls := fun s cId sp =>
        s = 1 ∧ cId = ccSysv6Ret2 ∧ ∃ sretPtr : BitVec 64, sp = fgRet2 sretPtr
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 4608 else if s = 1 then fgStackNeed else 0
      tls := tls }
  let prog : MidProg := MidProg.empty.add 0
    rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, sretPtr, rfl⟩
      rw [show env.callConvs = x86CertCallConvTable from rfl, lookup_ccSysv6Ret2] at hLk
      cases hLk
      exact fnSpecAt_sysv6_to_ret2 rfl (hFinishGrow sretPtr)
    · exact rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdLowerCert
        (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨rfl, by rw [hSym]; simp [env]⟩
            · exact ⟨hErrDef, by rw [hSym]; simp [env]; rfl⟩
            · exact ⟨hErrDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeGotSlots := fun c hc hGotFlag => by
            simp only [rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simp at hGotFlag
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rawVecHandleErrorSym)
                (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rawVecHandleErrorSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rawVecHandleErrorSym false))) := hErrGot
              rwa [hB] at hG
            · have hB := gotSlot_bytes_eq (pl := pl) (sym := rawVecHandleErrorSym)
                (addr := envCtx.symAddr 2) (by rw [hSym]; simp [env, LinkPlacement.targetBase])
              have hG : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym rawVecHandleErrorSym false)) .discarded
                  (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym rawVecHandleErrorSym false))) := hErrGot
              rwa [hB] at hG
          calleeStacks := fun c hc => by
            simp only [rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · simpa [env,
                rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert] using hFgStack
            · simp [env,
                rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert]
            · simp [env,
                rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert]
          dataRefAddrs := fun _ hd => by
            simp [rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert] at hd
          dataRefGotSlots := fun _ hd _ => by
            simp [rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert] at hd
          callIndSound := fun hCI => by cases hCI
          switchTables := fun _ hsw => by cases hsw }
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6 fun args => ?_
  dsimp only [doReserveVecU8FnSpec]; split
  · refine X86.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4⟩ => ?_
    rcases h0.symm with rfl; rcases h1.symm with rfl; rcases h2.symm with rfl
    rcases h3.symm with rfl; rcases h4.symm with rfl
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hAllocas :
        rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdCert.toMidFn.fn.allocas =
        [{ size := 32, align := 8 }] := rfl
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
             X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
             X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗ P) ∗
            (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
       (X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
        X86.ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗ P ∗
        X86.ptsToUninit (ab 0) 32))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    -- Split 32-byte alloca into 8-byte pad + 24-byte sret at ab 0 + 8
    have hAbSplit : X86.ptsToUninit (ab 0) 32 =
        (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 24) := by
      rw [show (32 : Nat) = 8 + 24 from rfl, X86.ptsToUninit_add (by decide)]
    rw [hAbSplit]
    unfold X86.ptsToU64
    prog_steps
    -- Prove no unsigned carry on `len + additional`
    have hNoCarry :
        evalOvfPred .addU .w64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 additional) = false := by
      simp only [evalOvfPred, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : additional < 2 ^ 64)]
      change ¬(2 ^ 64 ≤ len + additional); omega
    simp only [hNoCarry, Bool.false_eq_true, ↓reduceIte]
    prog_steps; norm_l2
    -- Compute exact `newCap` bitvector
    have hCalcNewCap :
        (if BitVec.ule
            (if BitVec.ult (BitVec.ofNat 64 oldCap + BitVec.ofNat 64 oldCap)
                (BitVec.ofNat 64 len + BitVec.ofNat 64 additional)
             then BitVec.ofNat 64 len + BitVec.ofNat 64 additional
             else BitVec.ofNat 64 oldCap + BitVec.ofNat 64 oldCap)
            8#64
         then 8#64
         else if BitVec.ult (BitVec.ofNat 64 oldCap + BitVec.ofNat 64 oldCap)
                (BitVec.ofNat 64 len + BitVec.ofNat 64 additional)
              then BitVec.ofNat 64 len + BitVec.ofNat 64 additional
              else BitVec.ofNat 64 oldCap + BitVec.ofNat 64 oldCap) =
        BitVec.ofNat 64 newCap := by
      have h2c : BitVec.ofNat 64 oldCap + BitVec.ofNat 64 oldCap = BitVec.ofNat 64 (2 * oldCap) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      have hLa : BitVec.ofNat 64 len + BitVec.ofNat 64 additional = BitVec.ofNat 64 (len + additional) := by
        rw [← BitVec.ofNat_add]
      rw [h2c, hLa]
      apply BitVec.eq_of_toNat_eq
      dsimp only [newCap, rawVecU8NextCap]
      have hNewLt : max (max (2 * oldCap) (len + additional)) 8 < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt]
      by_cases h1 : 2 * oldCap < len + additional
      · have hUlt : BitVec.ult (BitVec.ofNat 64 (2 * oldCap)) (BitVec.ofNat 64 (len + additional)) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDoubleCapLt,
            Nat.mod_eq_of_lt hLenAddLt, decide_eq_true_eq]; exact h1
        rw [hUlt]; simp only [↓reduceIte]
        by_cases h2 : len + additional ≤ 8
        · have hUle : BitVec.ule (BitVec.ofNat 64 (len + additional)) 8#64 = true := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenAddLt,
              decide_eq_true_eq]; exact h2
          rw [hUle]; simp only [↓reduceIte]; change 8 = _; omega
        · have hUle : BitVec.ule (BitVec.ofNat 64 (len + additional)) 8#64 = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenAddLt,
              decide_eq_false_iff_not]; exact h2
          rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hLenAddLt]; omega
      · have hUlt : BitVec.ult (BitVec.ofNat 64 (2 * oldCap)) (BitVec.ofNat 64 (len + additional)) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDoubleCapLt,
            Nat.mod_eq_of_lt hLenAddLt, decide_eq_false_iff_not]; exact h1
        rw [hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : 2 * oldCap ≤ 8
        · have hUle : BitVec.ule (BitVec.ofNat 64 (2 * oldCap)) 8#64 = true := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDoubleCapLt,
              decide_eq_true_eq]; exact h2
          rw [hUle]; simp only [↓reduceIte]; change 8 = _; omega
        · have hUle : BitVec.ule (BitVec.ofNat 64 (2 * oldCap)) 8#64 = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDoubleCapLt,
              decide_eq_false_iff_not]; exact h2
          rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hDoubleCapLt]; omega
    -- Call `finish_grow` (sym 1, ccSysv6Ret2) with sretPtr = ab 0 + 8#64
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 1) (cc := ccSysv6Ret2) (spec := fgRet2 (ab 0 + 8#64))
      (F := X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 oldCap)) ∗
            X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 oldPtr) ∗
            X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗
            X86.ptsToUninit (ab 0) 8)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0 + 8#64, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [fgRet2, finishGrowVecU8OkFnSpec]
      simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToUninit (ab 0 + 8#64) 24 ∗ P) ∗
         (X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 oldCap)) ∗
          X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 oldPtr) ∗
          X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗
          X86.ptsToUninit (ab 0) 8))) ?_
      exact X86.sepConj_mono_left _
        (X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hCalcNewCap, trivial, trivial⟩ X86.Entails.rfl)
    · intro retsFg
      change (_ ∗ _) ⊢ _
      dsimp only [fgRet2, finishGrowVecU8OkFnSpec]
      match retsFg with
      | [_, _] =>
        rw [X86.sepExists_sepConj_left]
        refine X86.sepExists_elim fun newPtr => ?_
        unfold X86.ptsToU32 X86.ptsToU64
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          BitVec.add_assoc,
          show (8#64 : BitVec 64) + 4#64 = 12#64 by decide,
          show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
          show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]
        wp_erased_pure1
        wp_erased_pure1
        simp only [BitVec.add_assoc,
          show (48#64 : BitVec 64) + 18446744073709551576#64 = 8#64 by decide]
        prog_steps
        simp only [show (1#64 <<< 2 + 4#64 : BitVec 64) = 8#64 by decide]
        refine X86.Entails.trans
          (X86.sepConj_mono_left _
            (X86.Entails.of_eq (congrArg (fun x => X86.ptsTo vecPtr .full (AsmCore.leBytes64 x)) hCalcNewCap))) ?_
        -- Reclaim ab 0 (32 bytes = 8 + 4 + 4 + 8 + 8)
        refine bupd_bind
          (X86.Entails.trans (by sep_perm : _ ⊢
            (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes32 0#32) ∗
             (X86.ptsToUninit (ab 0) 8 ∗
              X86.ptsToUninit (ab 0 + 12#64) 4 ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 newPtr) ∗
              X86.ptsToUninit (ab 0 + 24#64) 8 ∗
              X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗
              X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
              X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗ Q newPtr)))
            (X86.Entails.trans
              (X86.sepConj_mono_left _ (by
                have h := X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes32 0#32)
                simpa [AsmCore.leBytes32] using h))
              (X86.bupd_frame_r _ _))) ?_
        refine bupd_bind
          (X86.Entails.trans (by sep_perm : _ ⊢
            (X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 newPtr) ∗
             (X86.ptsToUninit (ab 0) 8 ∗
              X86.ptsToUninit (ab 0 + 8#64) 4 ∗
              X86.ptsToUninit (ab 0 + 12#64) 4 ∗
              X86.ptsToUninit (ab 0 + 24#64) 8 ∗
              X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗
              X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
              X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗ Q newPtr)))
            (X86.Entails.trans
              (X86.sepConj_mono_left _ (ptsToU64_to_uninit8 (ab 0 + 16#64) newPtr))
              (X86.bupd_frame_r _ _))) ?_
        refine X86.Entails.trans ?_ (X86.bupd_intro _)
        have hMerge :
            (X86.ptsToUninit (ab 0) 8 ∗
             X86.ptsToUninit (ab 0 + 8#64) 4 ∗
             X86.ptsToUninit (ab 0 + 12#64) 4 ∗
             X86.ptsToUninit (ab 0 + 16#64) 8 ∗
             X86.ptsToUninit (ab 0 + 24#64) 8) =
            X86.ptsToUninit (ab 0) 32 := by
          rw [show (32 : Nat) = 8 + 24 from rfl, X86.ptsToUninit_add (by decide)]
          rw [show (24 : Nat) = 4 + 20 from rfl, X86.ptsToUninit_add (by decide)]
          rw [show (20 : Nat) = 4 + 16 from rfl, X86.ptsToUninit_add (by decide)]
          rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc,
            show (8#64 : BitVec 64) + 4#64 = 12#64 from rfl,
            show (12#64 : BitVec 64) + 4#64 = 16#64 from rfl,
            show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
        change _ ⊢ ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 32 ∗ X86.emp)) ∗ _)
        rw [X86.sepConj_emp, ← hMerge]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 4 ∗
           X86.ptsToUninit (ab 0 + 12#64) 4 ∗ X86.ptsToUninit (ab 0 + 16#64) 8 ∗
           X86.ptsToUninit (ab 0 + 24#64) 8 ∗
           (X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗
            X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
            X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗ Q newPtr))) ?_
        refine X86.Entails.trans (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
            (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 4 ∗
             X86.ptsToUninit (ab 0 + 12#64) 4 ∗ X86.ptsToUninit (ab 0 + 16#64) 8 ∗
             X86.ptsToUninit (ab 0 + 24#64) 8)) ∗
           (X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗
            X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 newPtr) ∗
            X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗ Q newPtr))) ?_
        exact X86.sepConj_mono_right _ (X86.sepExists_intro (fun np =>
          X86.ptsTo vecPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 newCap)) ∗
          X86.ptsTo (vecPtr + 8#64) .full (AsmCore.leBytes64 np) ∗
          X86.ptsTo (vecPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 len)) ∗ Q np) newPtr)
      | [] | [_] | _ :: _ :: _ :: _ =>
        exact X86.pure_sepConj_elim_left False.elim
  · exact X86.pure_elim False.elim

/-- Turnkey end-to-end `FnSpecAt` for `RawVecInner::do_reserve_and_handle` composing
    `doReserveAndHandle_fnSpecAt` with `finishGrowVecU8_fnSpecAt`. -/
theorem doReserveVecU8_end_to_end_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (vecPtr : BitVec 64) (oldCap : Nat) (oldPtr : BitVec 64)
    (len additional : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (allocStackNeed reallocStackNeed shimStackNeed : Nat)
    (hLenAddLt : len + additional < 2 ^ 64)
    (hDoubleCapLt : 2 * oldCap < 2 ^ 64)
    (hNewCapMax : rawVecU8NextCap oldCap len additional + 1 ≤ 0x8000000000000000)
    (hAllocStack : allocStackNeed + 48 ≤ 4096)
    (hReallocStack : reallocStackNeed + 48 ≤ 4096)
    (hShimStack : shimStackNeed + 48 ≤ 4096)
    (hDoReserveCode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom pl)
    (hFinishGrowCode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hReallocDef : pl.isUndefWeakTarget (.sym rustReallocSym false) = false)
    (hReallocGot : ctx ⊢ GotSlotFrozen pl (.sym rustReallocSym false))
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hRealloc : oldCap ≠ 0 →
      FnSpecAt runCfg (pl.symAddr rustReallocSym) ctx
        (rustReallocBytesOkFnSpec oldPtr oldCap (rawVecU8NextCap oldCap len additional)
          P Q reallocStackNeed tls))
    (hShim : oldCap = 0 →
      FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
        (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : oldCap = 0 →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (rustAllocBytesOkFnSpec (rawVecU8NextCap oldCap len additional) P Q allocStackNeed tls)) :
    FnSpecAt runCfg
      (pl.atomAddr rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtomId)
      ctx
      (doReserveVecU8FnSpec vecPtr oldCap oldPtr len additional
        (rawVecU8NextCap oldCap len additional) P Q 4608 tls) := by
  have hFgPos : 1 ≤ rawVecU8NextCap oldCap len additional := by
    dsimp only [rawVecU8NextCap]; omega
  refine doReserveAndHandle_fnSpecAt vecPtr oldCap oldPtr len additional P Q 4096
    hLenAddLt hDoubleCapLt (by omega) hDoReserveCode hNoExt hErrDef hErrGot ?_
  intro sretPtr
  exact finishGrowVecU8_fnSpecAt sretPtr oldCap oldPtr (rawVecU8NextCap oldCap len additional)
    P Q allocStackNeed reallocStackNeed shimStackNeed (by omega) hFgPos hNewCapMax
    hAllocStack hReallocStack hShimStack hFinishGrowCode hNoExt
    hReallocDef hReallocGot hShimDef hShimGot hAllocDef hAllocGot hRealloc hShim hAlloc

end

end VerifiedLibraries.RustStdX86
