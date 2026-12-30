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
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

import ProofLib.X86.Program.Tiers
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Lowering.CertReloc
import VerifiedLibraries.RustStdX86.Generated.RustStdX86LangStartCerts
import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves

/-!
# Verified `stack_overflow::imp::make_handler` (`VerifiedLibraries.RustStdX86.Proofs.MakeHandler`)

Placement-generic ProofLib V5 proofs of `std::sys::pal::unix::stack_overflow::imp::make_handler`
(lifted via `RustStdX86LangStartCerts`) for `main_thread = true`:
- `makeHandler_install_fnSpecAt`: when `sigaltstack(NULL, &old)` reports `SS_DISABLE`
  (`(old.ss_flags &&& 2) ≠ 0`), queries `getauxval(AT_MINSIGSTKSZ)`, allocates the guard page +
  altstack via `mmap`, marks the guard page `PROT_NONE` via `mprotect`, installs the altstack
  via `sigaltstack(&new, NULL)`, and returns `mmapPtr + pageSize`.
- `makeHandler_active_fnSpecAt`: when `sigaltstack(NULL, &old)` reports an already active
  altstack (`(old.ss_flags &&& 2) = 0`), returns `0#64`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering ProofLib.X86.Program
open VerifiedLibraries.RustStdX86.Generated.RustStdX86LangStartCerts
open scoped X86.SepNotation

public section

/-- Callee `FnSpec` for `sigaltstack(0, uoss)` writing `oldBs` (`oldBs.length = 24`) to `uoss`. -/
@[expose] def mhSigaltstackQueryFnSpec (uoss : BitVec 64) (oldBs : List (BitVec 8))
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = 0#64 ∧ a1 = uoss ∧ uoss ≠ 0#64⌝ ∗ X86.ptsTo uoss .full (List.replicate 24 0#8) ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsTo uoss .full oldBs ∗ Q }

/-- Callee `FnSpec` for `getauxval(0x33)` (`AT_MINSIGSTKSZ`) returning `minSigStkSz`. -/
@[expose] def mhGetauxvalFnSpec (minSigStkSz : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = 0x33#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 minSigStkSz]⌝ ∗ Q }

/-- Callee `FnSpec` for `mmap(0, totalLen, 3, 0x20022, -1, 0)` returning an existentially
    quantified `mmapPtr ≠ -1` inside `post`. -/
@[expose] def mhMmapFnSpec (totalLen : BitVec 64) (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 ::
          .int .w64 a3 :: .int .w64 a4 :: .int .w64 a5 :: _ =>
          ⌜a0 = 0#64 ∧ a1 = totalLen ∧ a2 = 3#64 ∧ a3 = 0x20022#64 ∧
           a4 = 0xffffffff#64 ∧ a5 = 0#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ mmapPtr : BitVec 64,
          ⌜rets = [.int .w64 mmapPtr] ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗ Q mmapPtr }

/-- Callee `FnSpec` for `mprotect(mmapPtr, pageSize, 0)` returning `0`. -/
@[expose] def mhMprotectFnSpec (mmapPtr pageSize : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
          ⌜a0 = mmapPtr ∧ a1 = pageSize ∧ a2 = 0#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- Callee `FnSpec` for `sigaltstack(uss, 0)` installing `(ss_sp, ss_flags = 0, ss_size)`. -/
@[expose] def mhSigaltstackSetFnSpec (uss ssSp ssSize : BitVec 64) (pad4 : List (BitVec 8))
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = 0#64 ∧ pad4.length = 4 ∧ uss ≠ 0#64⌝ ∗
          X86.ptsToU64 uss .full ssSp ∗
          X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
          X86.ptsTo (uss + 12#64) .full pad4 ∗
          X86.ptsToU64 (uss + 16#64) .full ssSize ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [_] =>
          X86.ptsToU64 uss .full ssSp ∗
          X86.ptsToU32 (uss + 8#64) .full 0#32 ∗
          X86.ptsTo (uss + 12#64) .full pad4 ∗
          X86.ptsToU64 (uss + 16#64) .full ssSize ∗ Q
        | _ => ⌜False⌝ }

private theorem lookup_ccSysv6_mh :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

private theorem lookup_ccSysv6Ret2_mh :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

private abbrev mhCertBase : X86AtomCert :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert

public abbrev mhUnusedGotSyms : List String :=
  [ "pthread_self", "pthread_getattr_np", "pthread_attr_getguardsize",
    "pthread_attr_getstack", "pthread_attr_destroy", "__errno_location",
    "_RNvNtCs9L9tuJX2du2_4core9panicking9panic_fmt",
    "_RINvNtCs9L9tuJX2du2_4core9panicking13assert_failedllECsiaXzZB6mOEP_3std",
    "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner",
    "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS",
    "_RNvXs3_NtNtCs9L9tuJX2du2_4core2io5errorNtB5_5ErrorNtNtB9_3fmt7Display3fmt" ]

/-- GOT placement assumptions for `stack_overflow::imp::make_handler` (needed to validate the
    atom's relocation table even on untaken error/non-main branches). -/
public structure MakeHandlerGotCtx (pl : LinkPlacement) (ctx : X86.SepProp) : Prop where
  hCode : ctx ⊢ CodeAtomLoaded
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom pl
  hDefSigalt : pl.isUndefWeakTarget (.sym "sigaltstack" false) = false
  hGotSigalt : ctx ⊢ GotSlotFrozen pl (.sym "sigaltstack" false)
  hDefAuxval : pl.isUndefWeakTarget (.sym "getauxval" false) = false
  hGotAuxval : ctx ⊢ GotSlotFrozen pl (.sym "getauxval" false)
  hDefMmap : pl.isUndefWeakTarget (.sym "mmap" false) = false
  hGotMmap : ctx ⊢ GotSlotFrozen pl (.sym "mmap" false)
  hDefMprot : pl.isUndefWeakTarget (.sym "mprotect" false) = false
  hGotMprot : ctx ⊢ GotSlotFrozen pl (.sym "mprotect" false)
  hDefUnused : ∀ s ∈ mhUnusedGotSyms, pl.isUndefWeakTarget (.sym s false) = false
  hGotUnused : ∀ s ∈ mhUnusedGotSyms, ctx ⊢ GotSlotFrozen pl (.sym s false)

private theorem gotSlot_of_frozen_mh {ctx : X86.SepProp} {pl : LinkPlacement}
    {sym : String} {addr : BitVec 64}
    (hG : ctx ⊢ GotSlotFrozen pl (.sym sym false))
    (hEq : pl.targetBase (.sym sym false) = addr) :
    ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded (AsmCore.leBytes64 addr) := by
  have hB : AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = AsmCore.leBytes64 addr := by
    rw [hEq]; rfl
  have hG' : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym sym false)) .discarded
      (AsmCore.Obj.bytesLE 8 (pl.targetBase (.sym sym false))) := hG
  rwa [hB] at hG'

private def mhSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr lsMakeHandlerAtomId
  | 1  => pl.atomAddr lsNeedAltstackAtomId
  | 2  => pl.symAddr "pthread_self"
  | 3  => pl.symAddr "pthread_getattr_np"
  | 4  => pl.symAddr "pthread_attr_getguardsize"
  | 5  => pl.atomAddr lsPageSizeAtomId
  | 6  => pl.symAddr "pthread_attr_getstack"
  | 7  => pl.symAddr "pthread_attr_destroy"
  | 8  => pl.atomAddr rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info16set_current_infoAtomId
  | 9  => pl.symAddr "sigaltstack"
  | 10 => pl.symAddr "getauxval"
  | 11 => pl.symAddr "mmap"
  | 12 => pl.symAddr "mprotect"
  | 13 => pl.symAddr "__errno_location"
  | 14 => pl.symAddr "_RNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions12OS_FUNCTIONS"
  | 15 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_71AtomId
  | 16 => pl.symAddr "_RNvXs3_NtNtCs9L9tuJX2du2_4core2io5errorNtB5_5ErrorNtNtB9_3fmt7Display3fmt"
  | 17 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_532AtomId
  | 18 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_533AtomId
  | 19 => pl.symAddr "_RNvNtCs9L9tuJX2du2_4core9panicking9panic_fmt"
  | 20 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_530AtomId
  | 21 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_531AtomId
  | 22 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_102AtomId
  | 23 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_529AtomId
  | 24 => pl.symAddr "_RINvNtCs9L9tuJX2du2_4core9panicking13assert_failedllECsiaXzZB6mOEP_3std"
  | 25 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_528AtomId
  | 26 => pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_527AtomId
  | 27 => pl.symAddr "_RNvNvNtNtNtCs9L9tuJX2du2_4core2io5error12os_functions13set_functions19set_functions_inner"
  | _  => 0#64

private theorem mh_calleeAddrs {pl : LinkPlacement} {ctx : X86.SepProp}
    (hGot : MakeHandlerGotCtx pl ctx) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (hSym : envCtx.symAddr = mhSymAddr pl)
    (c : X86CalleeSite) (hc : c ∈ mhCertBase.callees) :
    pl.isUndefWeakTarget c.target = false ∧
      envCtx.symAddr c.symId =
        pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int))) := by
  simp only [mhCertBase,
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by first
      | exact hGot.hDefSigalt | exact hGot.hDefAuxval
      | exact hGot.hDefMmap | exact hGot.hDefMprot
      | exact hGot.hDefUnused _ (by simp [mhUnusedGotSyms])
      | rfl,
      by rw [hSym]; simp [mhSymAddr, LinkPlacement.targetBase]⟩

private theorem mh_calleeGotSlots {pl : LinkPlacement} {ctx : X86.SepProp}
    (hGot : MakeHandlerGotCtx pl ctx) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (hSym : envCtx.symAddr = mhSymAddr pl)
    (c : X86CalleeSite) (hc : c ∈ mhCertBase.callees) (hG : c.isGot = true) :
    ctx ⊢ X86.ptsTo (pl.gotSlot c.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr c.symId)) := by
  simp only [mhCertBase,
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    (dsimp only
     first
     | contradiction
     | (apply gotSlot_of_frozen_mh
        · first
          | exact hGot.hGotSigalt | exact hGot.hGotAuxval
          | exact hGot.hGotMmap | exact hGot.hGotMprot
          | exact hGot.hGotUnused _ (by simp [mhUnusedGotSyms])
        · rw [hSym]; simp [mhSymAddr, LinkPlacement.targetBase]))

private theorem mh_dataRefAddrs {pl : LinkPlacement} {ctx : X86.SepProp}
    (hGot : MakeHandlerGotCtx pl ctx) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (hSym : envCtx.symAddr = mhSymAddr pl)
    (d : X86DataRefSite) (hd : d ∈ mhCertBase.dataRefs) :
    pl.isUndefWeakTarget d.target = false ∧
      envCtx.symAddr d.symId = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend := by
  simp only [mhCertBase,
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by first | exact hGot.hDefUnused _ (by simp [mhUnusedGotSyms]) | rfl,
      by rw [hSym]; simp [mhSymAddr, X86DataRefSite.effAddend, LinkPlacement.targetBase]⟩

private theorem mh_dataRefGotSlots {pl : LinkPlacement} {ctx : X86.SepProp}
    (hGot : MakeHandlerGotCtx pl ctx) (envCtx : ProofLib.X86.V4.X86EnvCtx)
    (hSym : envCtx.symAddr = mhSymAddr pl)
    (d : X86DataRefSite) (hd : d ∈ mhCertBase.dataRefs) (hG : d.isGot = true) :
    ctx ⊢ X86.ptsTo (pl.gotSlot d.target) .discarded (AsmCore.leBytes64 (envCtx.symAddr d.symId)) := by
  simp only [mhCertBase,
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    (dsimp only
     first
     | contradiction
     | (apply gotSlot_of_frozen_mh
        · exact hGot.hGotUnused _ (by simp [mhUnusedGotSyms])
        · rw [hSym]; simp [mhSymAddr, LinkPlacement.targetBase]))

private theorem mh_calleeStacks {stackNeed : Nat} {stackOf : SymId → Nat}
    (h9 : stackOf 9 + 144 ≤ stackNeed)
    (h10 : stackOf 10 + 144 ≤ stackNeed)
    (h11 : stackOf 11 + 144 ≤ stackNeed)
    (h12 : stackOf 12 + 144 ≤ stackNeed)
    (hOther : ∀ s, s ≠ 0 → s ≠ 9 → s ≠ 10 → s ≠ 11 → s ≠ 12 → stackOf s = 0)
    (hMin : 144 ≤ stackNeed)
    (c : X86CalleeSite) (hc : c ∈ mhCertBase.callees) :
    (if c.isTail then stackOf c.symId else stackOf c.symId + 8 + mhCertBase.frameSize) ≤ stackNeed := by
  simp only [mhCertBase,
    rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [mhCertBase, rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert]
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | omega
    | (rw [hOther _ (by decide) (by decide) (by decide) (by decide) (by decide)]; omega)

private theorem bupd_sepConj_both_mh {A A' B B' : X86.SepProp}
    (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') :=
  X86.Entails.trans (X86.sepConj_mono_left B hA)
    (X86.Entails.trans (X86.bupd_frame_r _ _)
      (X86.Entails.trans (X86.bupd_mono (X86.Entails.trans (X86.sepConj_mono_right A' hB) (X86.bupd_frame_l _ _)))
        (X86.bupd_idemp _)))

private theorem leBytes128_zero_eq : AsmCore.leBytes128 0#128 = List.replicate 16 0#8 := by decide
private theorem leBytes64_zero_eq : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := by decide

private theorem le_pow64_mh {n : Nat} (h : n ≤ 256) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))

private theorem mh_assert_head_eq (x : BitVec 64) (h : x = 0#64) (rest : List Val)
    (inst : BEq (BitVec 64)) (hRefl : @BEq.beq (BitVec 64) inst 0#64 0#64 = true) :
    (envGet (Val.bool (@BEq.beq (BitVec 64) inst x 0#64) :: rest) 0).asBool = true := by
  subst h; exact hRefl

private def mhQueryRet2 (uoss : BitVec 64) (oldBs : List (BitVec 8)) (P Q : X86.SepProp)
    (sigaltStackNeed : Nat) (tls : Option (BitVec 64)) : V4CallSpec X86.SepProp :=
  { cc := ccSysv6Ret2
    pre := (mhSigaltstackQueryFnSpec uoss oldBs P Q sigaltStackNeed tls).spec.pre
    post := fun args rets =>
      match rets with
      | [r0, _] => (mhSigaltstackQueryFnSpec uoss oldBs P Q sigaltStackNeed tls).spec.post args [r0]
      | _ => ⌜False⌝ }

private def mhRet2OfFnSpec (f : FnSpec) : V4CallSpec X86.SepProp :=
  { cc := ccSysv6Ret2
    pre := f.spec.pre
    post := fun args rets =>
      match rets with
      | [r0, _] => f.spec.post args [r0]
      | _ => ⌜False⌝ }

private def mhActiveEnv (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (oldBs : List (BitVec 8)) (P Q : X86.SepProp) (sigaltStackNeed stackNeed : Nat)
    (tls : Option (BitVec 64)) : ProofLib.X86.Program.X86EnvCtx :=
  { symAddr := mhSymAddr pl
    calls := fun s cId sp =>
      s = 9 ∧ cId = ccSysv6Ret2 ∧ ∃ uoss : BitVec 64, sp = mhQueryRet2 uoss oldBs P Q sigaltStackNeed tls
    callsInd := fun _ _ _ => False
    callConvs := x86CertCallConvTable
    ctx := ctx, ctxPers := inferInstance
    stackOf := fun s => if s = 0 then stackNeed else if s = 9 then sigaltStackNeed else 0
    tls := tls }

private def mhMidFn (stackNeed : Nat) : MidFn :=
  { fn := rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerL2Fn
    cc := ccSysv6
    abPred := ({ mhCertBase with stackNeed := stackNeed }).abPred }

private theorem mh_abPred_align {stackNeed : Nat} {ab : AllocaId → BitVec 64}
    (hAbPred : (mhMidFn stackNeed).abPred ab) : (ab 0).toNat % 16 = 0 := by
  have hSz : certAllocaSize { mhCertBase with stackNeed := stackNeed } = 104 := rfl
  have hFr : ({ mhCertBase with stackNeed := stackNeed }).frameSize = 136 := rfl
  rcases hAbPred with h0 | ⟨hMod, _⟩
  · rw [hSz] at h0; omega
  · rw [hFr] at hMod
    have h144 : (ab 0 + BitVec.ofNat 64 (136 + 8)).toNat % 16 = (ab 0).toNat % 16 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    omega

private theorem mh_abPred_ne_zero {stackNeed : Nat} {ab : AllocaId → BitVec 64}
    (hStackMin : 256 ≤ stackNeed)
    (hAbPred : (mhMidFn stackNeed).abPred ab) : ab 0 ≠ 0#64 := by
  have hSz : certAllocaSize { mhCertBase with stackNeed := stackNeed } = 104 := rfl
  have hFr : ({ mhCertBase with stackNeed := stackNeed }).frameSize = 136 := rfl
  have hSn : ({ mhCertBase with stackNeed := stackNeed }).stackNeed = stackNeed := rfl
  rcases hAbPred with h0 | ⟨_, hNe⟩
  · rw [hSz] at h0; omega
  · exact hNe (Or.inl (by rw [hFr, hSn]; omega))

private theorem mh_allocas_eq (stackNeed : Nat) :
    (mhMidFn stackNeed).fn.allocas = [{ size := 104, align := 8 }] := rfl

private theorem mh_active_linked {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (oldBs : List (BitVec 8)) (P Q : X86.SepProp) (sigaltStackNeed stackNeed : Nat)
    (hStackMin : 256 ≤ stackNeed)
    (hSigaltStack : sigaltStackNeed + 144 ≤ stackNeed)
    (hGot : MakeHandlerGotCtx pl ctx)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hQuery : ∀ uoss : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackQueryFnSpec uoss oldBs P Q sigaltStackNeed tls)) :
    X86ProgLinked runCfg .erased (MidProg.empty.add 0 (mhMidFn stackNeed))
      (mhActiveEnv pl ctx oldBs P Q sigaltStackNeed stackNeed tls) := by
  let cert := { mhCertBase with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert_ok
      hStackMin
  have hMidEq : cert.toMidFn = mhMidFn stackNeed := rfl
  rw [← hMidEq]
  refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6_mh
    (fun envCtx hSym _ hCal => ?_)
  · rcases hCall with ⟨rfl, rfl, uoss, rfl⟩
    rw [show (mhActiveEnv pl ctx oldBs P Q sigaltStackNeed stackNeed tls).callConvs =
      x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_mh] at hLk
    cases hLk
    exact fnSpecAt_sysv6_to_ret2 rfl (hQuery uoss)
  · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_mh hCertOk
      (calleeStack := (mhActiveEnv pl ctx oldBs P Q sigaltStackNeed stackNeed tls).stackOf)
      { codeLoaded := hGot.hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => mh_calleeAddrs hGot envCtx hSym c hc
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc hG => mh_calleeGotSlots hGot envCtx hSym c hc hG
        calleeStacks := fun c hc => mh_calleeStacks (stackNeed := stackNeed)
          (stackOf := (mhActiveEnv pl ctx oldBs P Q sigaltStackNeed stackNeed tls).stackOf)
          (by dsimp only [mhActiveEnv]; simp; exact hSigaltStack)
          (by dsimp only [mhActiveEnv]; simp; omega)
          (by dsimp only [mhActiveEnv]; simp; omega)
          (by dsimp only [mhActiveEnv]; simp; omega)
          (fun s h0 h9 _ _ _ => by dsimp only [mhActiveEnv]; simp [h0, h9])
          (by omega) c hc
        dataRefAddrs := fun d hd => mh_dataRefAddrs hGot envCtx hSym d hd
        dataRefGotSlots := fun d hd hG => mh_dataRefGotSlots hGot envCtx hSym d hd hG
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }

/-- Placement-generic ProofLib V5 proof of `make_handler(true)` when `NEED_ALTSTACK = 1` and
    `sigaltstack(NULL, &old)` reports an already-active altstack (`oldBs[8] &&& 2 = 0`),
    returning `0#64`. -/
theorem makeHandler_active_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (qNeed : Dfrac) (oldBs : List (BitVec 8)) (P Q : X86.SepProp)
    (sigaltStackNeed : Nat)
    (stackNeed : Nat := max 256 (sigaltStackNeed + 144))
    (hStackMin : 256 ≤ stackNeed)
    (hSigaltStack : sigaltStackNeed + 144 ≤ stackNeed)
    (hOldLen : oldBs.length = 24)
    (hOldActive : (oldBs[8]'(by omega) &&& 2#8) = 0#8)
    (hGot : MakeHandlerGotCtx pl ctx)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hQuery : ∀ uoss : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackQueryFnSpec uoss oldBs P Q sigaltStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ P)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ (⌜altstackPtr = 0#64⌝ ∗ Q))
        stackNeed tls) := by
  let env := mhActiveEnv pl ctx oldBs P Q sigaltStackNeed stackNeed tls
  let prog : MidProg := MidProg.empty.add 0 (mhMidFn stackNeed)
  have hLinked : X86ProgLinked runCfg .erased prog env :=
    mh_active_linked oldBs P Q sigaltStackNeed stackNeed hStackMin hSigaltStack hGot hNoExt hQuery
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_mh fun args => ?_
  dsimp only [lsMakeHandlerFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hA0 => ?_
    subst hA0
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab hAbPred => ?_
    have hAbAlign : (ab 0).toNat % 16 = 0 := mh_abPred_align hAbPred
    have hAbNe : ab 0 ≠ 0#64 := mh_abPred_ne_zero hStackMin hAbPred
    rw [mh_allocas_eq stackNeed]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ P) ∗
            (⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 104 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗
       (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ P ∗ X86.ptsToUninit (ab 0) 104))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hAl16 : (ab 0 &&& 15#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      simpa using hAbAlign
    prog_steps_block
    prog_steps 5
    refine ProofLib.V4.Tactics.wpOps_assert_erased
      (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (mh_assert_head_eq _ hAl16 _ _ rfl) ?_
    prog_steps
    rw [show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_omega, show 104 - 16 - 8 = 80 from rfl]
    have hUossPts0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ⊢
        X86.ptsTo (ab 0) .full (List.replicate 16 0#8) := by
      rw [leBytes128_zero_eq]; exact X86.Entails.rfl
    have hUossPts16 : X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 0#64) ⊢
        X86.ptsTo (ab 0 + 16#64) .full (List.replicate 8 0#8) := by
      rw [leBytes64_zero_eq]; exact X86.Entails.rfl
    have hJoin24 : (X86.ptsTo (ab 0) .full (List.replicate 16 0#8) ∗
        X86.ptsTo (ab 0 + 16#64) .full (List.replicate 8 0#8)) ⊢
        X86.ptsTo (ab 0) .full (List.replicate 24 0#8) := by
      have h := X86.ptsTo_append (addr := ab 0) (q := .full)
        (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 8 0#8)
        (by
          simp only [List.length_replicate]
          exact Nat.le_trans (by decide : 24 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
      rw [show (List.replicate 16 (0#8 : BitVec 8)).length = 16 from rfl,
        show ab 0 + BitVec.ofNat 64 16 = ab 0 + 16#64 from rfl] at h
      rw [show List.replicate 16 (0#8 : BitVec 8) ++ List.replicate 8 0#8 = List.replicate 24 0#8 by decide] at h
      exact X86.Entails.of_eq h.symm
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 0#64)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepConj_mono hUossPts0 hUossPts16) hJoin24)) ?_
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 9) (cc := ccSysv6Ret2) (spec := mhQueryRet2 (ab 0) oldBs P Q sigaltStackNeed tls)
      (F := X86.ptsToUninit (ab 0 + 24#64) 80 ∗ X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8])
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      ⟨rfl, rfl, ab 0, rfl⟩ ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [mhQueryRet2, mhSigaltstackQueryFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0) .full (List.replicate 24 0#8) ∗ P) ∗
         (X86.ptsToUninit (ab 0 + 24#64) 80 ∗ X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8]))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, hAbNe⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [mhQueryRet2, mhSigaltstackQueryFnSpec]
      rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · dsimp only
        -- Split `oldBs` at index 8 to read `oldBs[8]`
        have hSpOld : X86.ptsTo (ab 0) .full oldBs ⊢
            (X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
             X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
             X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9)) := by
          have hLenLe : oldBs.length ≤ 2 ^ 64 := by
            rw [hOldLen]
            exact Nat.le_trans (by decide : 24 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide))
          have h1 := X86.ptsTo_split (addr := ab 0) (q := .full) (bs := oldBs) (k := 8) (by omega) hLenLe
          have h2 := X86.ptsTo_split (addr := ab 0 + 8#64) (q := .full) (bs := oldBs.drop 8) (k := 1)
            (by simp [hOldLen]) (by simp only [List.length_drop, hOldLen]; exact Nat.le_trans (by decide : 16 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
          have hT1 : (oldBs.drop 8).take 1 = [oldBs[8]'(by omega)] := by
            rcases hD : oldBs.drop 8 with _ | ⟨x, xs⟩
            · exfalso; have hL := congrArg List.length hD; simp [hOldLen] at hL
            · simp only [List.take_succ_cons, List.take_zero]
              have h0 := congrArg (fun l => l[0]?) hD
              simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
                List.getElem?_eq_getElem (by omega : 8 < oldBs.length)] at h0
              cases h0; rfl
          rw [show ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 from rfl] at h1
          rw [show ab 0 + 8#64 + BitVec.ofNat 64 1 = ab 0 + 9#64 by bv_omega,
            List.drop_drop, hT1] at h2
          rw [h1, h2]; exact X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full oldBs ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hSpOld) ?_
        prog_steps
        simp only [hOldActive, beq_self_eq_true, ↓reduceIte]
        prog_steps
        -- Merge oldBs back into uninit(ab 0, 104)
        have hBupd24 : (X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
            X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
            X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9) ∗
            X86.ptsToUninit (ab 0 + 24#64) 80) ⊢ |==> X86.ptsToUninit (ab 0) 104 := by
          have hU1 := X86.ptsTo_to_uninit (addr := ab 0) (bs := oldBs.take 8)
          have hU2 := X86.ptsTo_to_uninit (addr := ab 0 + 8#64) (bs := [oldBs[8]'(by omega)])
          have hU3 := X86.ptsTo_to_uninit (addr := ab 0 + 9#64) (bs := oldBs.drop 9)
          rw [show (oldBs.take 8).length = 8 by simp [hOldLen]] at hU1
          rw [show ([oldBs[8]'(by omega)] : List (BitVec 8)).length = 1 from rfl] at hU2
          rw [show (oldBs.drop 9).length = 15 by simp [hOldLen]] at hU3
          have hB1 := bupd_sepConj_both_mh hU1 (bupd_sepConj_both_mh hU2 hU3)
          have hJ1 := X86.ptsToUninit_add (addr := ab 0) (n := 8) (m := 1) (le_pow64_mh (by decide))
          have hJ2 := X86.ptsToUninit_add (addr := ab 0) (n := 9) (m := 15) (le_pow64_mh (by decide))
          have hJ3 := X86.ptsToUninit_add (addr := ab 0) (n := 24) (m := 80) (le_pow64_mh (by decide))
          rw [show ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 from rfl] at hJ1
          rw [show ab 0 + BitVec.ofNat 64 9 = ab 0 + 9#64 from rfl] at hJ2
          rw [show ab 0 + BitVec.ofNat 64 24 = ab 0 + 24#64 from rfl] at hJ3
          refine X86.Entails.trans (by sep_perm : _ ⊢
            ((X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
              (X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
               X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9))) ∗ X86.ptsToUninit (ab 0 + 24#64) 80)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ hB1) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          rw [hJ3, hJ2, hJ1]; sep_perm
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
            X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
            X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9) ∗
            X86.ptsToUninit (ab 0 + 24#64) 80) ∗
           (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ Q))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hBupd24) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        change _ ⊢ ((⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 104 ∗ X86.emp)) ∗ _)
        rw [X86.sepConj_emp]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsToUninit (ab 0) 104 ∗ (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ Q))) ?_
        refine X86.sepConj_mono
          (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl)
          (X86.Entails.trans ?_
            (X86.sepExists_intro
              (fun altstackPtr =>
                ⌜[Val.int .w64 0#64] = [Val.int .w64 altstackPtr]⌝ ∗
                (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗ (⌜altstackPtr = 0#64⌝ ∗ Q)))
              0#64))
        exact X86.pure_sepConj_intro_left rfl
          (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
  · exact X86.pure_elim fun h => False.elim h

private def mhInstallEnv (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (oldBs : List (BitVec 8)) (minSigStkSz totalLen pageSize ssSize : BitVec 64)
    (P0 P1 P2 : X86.SepProp) (P3 P4 Q : BitVec 64 → X86.SepProp)
    (sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed : Nat)
    (tls : Option (BitVec 64)) : ProofLib.X86.Program.X86EnvCtx :=
  { symAddr := mhSymAddr pl
    calls := fun s cId sp =>
      (s = 9 ∧
        ((cId = ccSysv6Ret2 ∧ ∃ uoss : BitVec 64, sp = mhQueryRet2 uoss oldBs P0 P1 sigaltStackNeed tls) ∨
         (cId = ccSysv6 ∧ ∃ mmapPtr uss : BitVec 64, ∃ pad4 : List (BitVec 8),
           sp = (mhSigaltstackSetFnSpec uss (mmapPtr + pageSize) ssSize pad4 (P4 mmapPtr) (Q mmapPtr) sigaltStackNeed tls).spec))) ∨
      (s = 10 ∧ cId = ccSysv6 ∧
        sp = (mhGetauxvalFnSpec minSigStkSz P1 P2 auxvalStackNeed tls).spec) ∨
      (s = 11 ∧ cId = ccSysv6Ret2 ∧
        sp = mhRet2OfFnSpec (mhMmapFnSpec totalLen P2 P3 mmapStackNeed tls)) ∨
      (s = 12 ∧ cId = ccSysv6Ret2 ∧ ∃ mmapPtr : BitVec 64,
        sp = mhRet2OfFnSpec (mhMprotectFnSpec mmapPtr pageSize (P3 mmapPtr) (P4 mmapPtr) mprotStackNeed tls))
    callsInd := fun _ _ _ => False
    callConvs := x86CertCallConvTable
    ctx := ctx, ctxPers := inferInstance
    stackOf := fun s =>
      if s = 0 then stackNeed
      else if s = 9 then sigaltStackNeed
      else if s = 10 then auxvalStackNeed
      else if s = 11 then mmapStackNeed
      else if s = 12 then mprotStackNeed
      else 0
    tls := tls }

private theorem mh_install_linked {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (oldBs : List (BitVec 8)) (minSigStkSz totalLen pageSize ssSize : BitVec 64)
    (P0 P1 P2 : X86.SepProp) (P3 P4 Q : BitVec 64 → X86.SepProp)
    (sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed : Nat)
    (hStackMin : 256 ≤ stackNeed)
    (hSigaltStack : sigaltStackNeed + 144 ≤ stackNeed)
    (hAuxvalStack : auxvalStackNeed + 144 ≤ stackNeed)
    (hMmapStack : mmapStackNeed + 144 ≤ stackNeed)
    (hMprotStack : mprotStackNeed + 144 ≤ stackNeed)
    (hGot : MakeHandlerGotCtx pl ctx)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hQuery : ∀ uoss : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackQueryFnSpec uoss oldBs P0 P1 sigaltStackNeed tls))
    (hAuxval : FnSpecAt runCfg (pl.symAddr "getauxval") ctx
      (mhGetauxvalFnSpec minSigStkSz P1 P2 auxvalStackNeed tls))
    (hMmap : FnSpecAt runCfg (pl.symAddr "mmap") ctx
      (mhMmapFnSpec totalLen P2 P3 mmapStackNeed tls))
    (hMprot : ∀ mmapPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "mprotect") ctx
        (mhMprotectFnSpec mmapPtr pageSize (P3 mmapPtr) (P4 mmapPtr) mprotStackNeed tls))
    (hSet : ∀ (mmapPtr uss : BitVec 64) (pad4 : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackSetFnSpec uss (mmapPtr + pageSize) ssSize pad4 (P4 mmapPtr) (Q mmapPtr) sigaltStackNeed tls)) :
    X86ProgLinked runCfg .erased (MidProg.empty.add 0 (mhMidFn stackNeed))
      (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
        P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls) := by
  let cert := { mhCertBase with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert cert .erased = true :=
    checkX86AtomCert_mono_stackNeed
      rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerCert_ok
      hStackMin
  have hMidEq : cert.toMidFn = mhMidFn stackNeed := rfl
  rw [← hMidEq]
  refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_ccSysv6_mh
    (fun envCtx hSym _ hCal => ?_)
  · rcases hCall with ⟨rfl, h9⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, mmapPtr, rfl⟩
    · rcases h9 with ⟨rfl, uoss, rfl⟩ | ⟨rfl, mmapPtr, uss, pad4, rfl⟩
      · rw [show (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
            P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).callConvs =
          x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_mh] at hLk
        cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl (hQuery uoss)
      · rw [show (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
            P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).callConvs =
          x86CertCallConvTable from rfl, lookup_ccSysv6_mh] at hLk
        cases hLk; exact hSet mmapPtr uss pad4
    · rw [show (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
          P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).callConvs =
        x86CertCallConvTable from rfl, lookup_ccSysv6_mh] at hLk
      cases hLk; exact hAuxval
    · rw [show (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
          P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).callConvs =
        x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_mh] at hLk
      cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl hMmap
    · rw [show (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
          P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).callConvs =
        x86CertCallConvTable from rfl, lookup_ccSysv6Ret2_mh] at hLk
      cases hLk; exact fnSpecAt_sysv6_to_ret2 rfl (hMprot mmapPtr)
  · exact x86LowerCert_of_check_ext (cert := cert) (cc := sysv6Cc) lookup_ccSysv6_mh hCertOk
      (calleeStack := (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
        P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).stackOf)
      { codeLoaded := hGot.hCode, noExtern := hNoExt
        calleeAddrs := fun c hc => mh_calleeAddrs hGot envCtx hSym c hc
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc hG => mh_calleeGotSlots hGot envCtx hSym c hc hG
        calleeStacks := fun c hc => mh_calleeStacks (stackNeed := stackNeed)
          (stackOf := (mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
            P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls).stackOf)
          (by dsimp only [mhInstallEnv]; simp; exact hSigaltStack)
          (by dsimp only [mhInstallEnv]; simp; exact hAuxvalStack)
          (by dsimp only [mhInstallEnv]; simp; exact hMmapStack)
          (by dsimp only [mhInstallEnv]; simp; exact hMprotStack)
          (fun s h0 h9 h10 h11 h12 => by dsimp only [mhInstallEnv]; simp [h0, h9, h10, h11, h12])
          (by omega) c hc
        dataRefAddrs := fun d hd => mh_dataRefAddrs hGot envCtx hSym d hd
        dataRefGotSlots := fun d hd hG => mh_dataRefGotSlots hGot envCtx hSym d hd hG
        callIndSound := fun hCI => by cases hCI
        switchTables := fun _ hsw => by cases hsw }

/-- Placement-generic ProofLib V5 proof of `make_handler(true)` when `NEED_ALTSTACK = 1` and
    `sigaltstack(NULL, &old)` reports `SS_DISABLE` (`oldBs[8] &&& 2 ≠ 0`): queries
    `getauxval(AT_MINSIGSTKSZ)`, allocates the guard page + altstack via `mmap`, marks the
    guard page `PROT_NONE` via `mprotect`, installs the altstack via `sigaltstack(&new, NULL)`,
    and returns an existentially quantified `altstackPtr = mmapPtr + pageSize` inside `post`. -/
theorem makeHandler_install_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (qNeed qPage : Dfrac) (oldBs : List (BitVec 8))
    (minSigStkSz totalLen pageSize ssSize : BitVec 64)
    (P0 P1 P2 : X86.SepProp) (P3 P4 Q : BitVec 64 → X86.SepProp)
    (sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed : Nat)
    (stackNeed : Nat := max 256 (max (sigaltStackNeed + 144)
      (max (auxvalStackNeed + 144) (max (mmapStackNeed + 144) (mprotStackNeed + 144)))))
    (hStackMin : 256 ≤ stackNeed)
    (hSigaltStack : sigaltStackNeed + 144 ≤ stackNeed)
    (hAuxvalStack : auxvalStackNeed + 144 ≤ stackNeed)
    (hMmapStack : mmapStackNeed + 144 ≤ stackNeed)
    (hMprotStack : mprotStackNeed + 144 ≤ stackNeed)
    (hOldLen : oldBs.length = 24)
    (hOldDisabled : (oldBs[8]'(by omega) &&& 2#8) ≠ 0#8)
    (hSsSize : ssSize = if (8193#64).ule minSigStkSz then minSigStkSz else 8192#64)
    (hTotalLen : totalLen = ssSize + pageSize)
    (hGot : MakeHandlerGotCtx pl ctx)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hQuery : ∀ uoss : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackQueryFnSpec uoss oldBs P0 P1 sigaltStackNeed tls))
    (hAuxval : FnSpecAt runCfg (pl.symAddr "getauxval") ctx
      (mhGetauxvalFnSpec minSigStkSz P1 P2 auxvalStackNeed tls))
    (hMmap : FnSpecAt runCfg (pl.symAddr "mmap") ctx
      (mhMmapFnSpec totalLen P2 P3 mmapStackNeed tls))
    (hMprot : ∀ mmapPtr : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "mprotect") ctx
        (mhMprotectFnSpec mmapPtr pageSize (P3 mmapPtr) (P4 mmapPtr) mprotStackNeed tls))
    (hSet : ∀ (mmapPtr uss : BitVec 64) (pad4 : List (BitVec 8)),
      FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
        (mhSigaltstackSetFnSpec uss (mmapPtr + pageSize) ssSize pad4 (P4 mmapPtr) (Q mmapPtr) sigaltStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗ P0)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
         (∃ₛ mmapPtr : BitVec 64,
           ⌜altstackPtr = mmapPtr + pageSize ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗ Q mmapPtr))
        stackNeed tls) := by
  let env := mhInstallEnv pl ctx oldBs minSigStkSz totalLen pageSize ssSize
    P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed tls
  let prog : MidProg := MidProg.empty.add 0 (mhMidFn stackNeed)
  have hLinked : X86ProgLinked runCfg .erased prog env :=
    mh_install_linked oldBs minSigStkSz totalLen pageSize ssSize
      P0 P1 P2 P3 P4 Q sigaltStackNeed auxvalStackNeed mmapStackNeed mprotStackNeed stackNeed
      hStackMin hSigaltStack hAuxvalStack hMmapStack hMprotStack hGot hNoExt
      hQuery hAuxval hMmap hMprot hSet
  refine fnSpecAt_of_sysv6_exact6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_ccSysv6_mh fun args => ?_
  dsimp only [lsMakeHandlerFnSpec]; split
  · refine X86.pure_sepConj_elim_left fun hA0 => ?_
    subst hA0
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab hAbPred => ?_
    have hAbAlign : (ab 0).toNat % 16 = 0 := mh_abPred_align hAbPred
    have hAbNe : ab 0 ≠ 0#64 := mh_abPred_ne_zero hStackMin hAbPred
    rw [mh_allocas_eq stackNeed]
    dsimp only [midAllocaRes, midAllocaResAux]
    change ((X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
             X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗ P0) ∗
            (⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 104 ∗ X86.emp))) ⊢ _
    rw [X86.sepConj_emp]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗
       (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗ P0 ∗
        X86.ptsToUninit (ab 0) 104))) ?_
    refine X86.pure_sepConj_elim_left fun hAbBd => ?_
    have hAl16 : (ab 0 &&& 15#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      simpa using hAbAlign
    prog_steps_block
    prog_steps 5
    refine ProofLib.V4.Tactics.wpOps_assert_erased
      (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (mh_assert_head_eq _ hAl16 _ _ rfl) ?_
    prog_steps
    rw [show ab 0 + 16#64 + 8#64 = ab 0 + 24#64 by bv_omega, show 104 - 16 - 8 = 80 from rfl]
    have hUossPts0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ⊢
        X86.ptsTo (ab 0) .full (List.replicate 16 0#8) := by
      rw [leBytes128_zero_eq]; exact X86.Entails.rfl
    have hUossPts16 : X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 0#64) ⊢
        X86.ptsTo (ab 0 + 16#64) .full (List.replicate 8 0#8) := by
      rw [leBytes64_zero_eq]; exact X86.Entails.rfl
    have hJoin24 : (X86.ptsTo (ab 0) .full (List.replicate 16 0#8) ∗
        X86.ptsTo (ab 0 + 16#64) .full (List.replicate 8 0#8)) ⊢
        X86.ptsTo (ab 0) .full (List.replicate 24 0#8) := by
      have h := X86.ptsTo_append (addr := ab 0) (q := .full)
        (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 8 0#8) (le_pow64_mh (by decide))
      rw [show (List.replicate 16 (0#8 : BitVec 8)).length = 16 from rfl,
        show ab 0 + BitVec.ofNat 64 16 = ab 0 + 16#64 from rfl] at h
      rw [show List.replicate 16 (0#8 : BitVec 8) ++ List.replicate 8 0#8 = List.replicate 24 0#8 by decide] at h
      exact X86.Entails.of_eq h.symm
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo (ab 0) .full (AsmCore.leBytes128 0#128) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 0#64)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans (X86.sepConj_mono hUossPts0 hUossPts16) hJoin24)) ?_
    refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
      (sym := 9) (cc := ccSysv6Ret2) (spec := mhQueryRet2 (ab 0) oldBs P0 P1 sigaltStackNeed tls)
      (F := X86.ptsToUninit (ab 0 + 24#64) 80 ∗
            X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
            X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize)
      (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
      (Or.inl ⟨rfl, Or.inl ⟨rfl, ab 0, rfl⟩⟩) ?_ ?_
    · change _ ⊢ (_ ∗ _)
      dsimp only [mhQueryRet2, mhSigaltstackQueryFnSpec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsTo (ab 0) .full (List.replicate 24 0#8) ∗ P0) ∗
         (X86.ptsToUninit (ab 0 + 24#64) 80 ∗
          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize))) ?_
      refine X86.sepConj_mono_left _ ?_
      exact X86.pure_sepConj_intro_left ⟨trivial, trivial, hAbNe⟩ X86.Entails.rfl
    · intro rets
      change (_ ∗ _) ⊢ _
      dsimp only [mhQueryRet2, mhSigaltstackQueryFnSpec]
      rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · dsimp only
        have hSpOld : X86.ptsTo (ab 0) .full oldBs ⊢
            (X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
             X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
             X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9)) := by
          have h1 := X86.ptsTo_split (addr := ab 0) (q := .full) (bs := oldBs) (k := 8) (by omega)
            (by rw [hOldLen]; exact le_pow64_mh (by decide))
          have h2 := X86.ptsTo_split (addr := ab 0 + 8#64) (q := .full) (bs := oldBs.drop 8) (k := 1)
            (by simp [hOldLen]) (by simp only [List.length_drop, hOldLen]; exact le_pow64_mh (by decide))
          have hT1 : (oldBs.drop 8).take 1 = [oldBs[8]'(by omega)] := by
            rcases hD : oldBs.drop 8 with _ | ⟨x, xs⟩
            · exfalso; have hL := congrArg List.length hD; simp [hOldLen] at hL
            · simp only [List.take_succ_cons, List.take_zero]
              have h0 := congrArg (fun l => l[0]?) hD
              simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
                List.getElem?_eq_getElem (by omega : 8 < oldBs.length)] at h0
              cases h0; rfl
          rw [show ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 from rfl] at h1
          rw [show ab 0 + 8#64 + BitVec.ofNat 64 1 = ab 0 + 9#64 by bv_omega,
            List.drop_drop, hT1] at h2
          rw [h1, h2]; exact X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (ab 0) .full oldBs ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hSpOld) ?_
        prog_steps
        have hNeqF : ((oldBs[8]'(by omega) &&& 2#8) == 0#8) = false := beq_false_of_ne hOldDisabled
        simp only [hNeqF, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        -- Call getauxval(0x33)
        refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
          (sym := 10) (cc := ccSysv6) (spec := (mhGetauxvalFnSpec minSigStkSz P1 P2 auxvalStackNeed tls).spec)
          (F := X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9) ∗
                X86.ptsToUninit (ab 0 + 24#64) 80 ∗
                X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize)
          (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_
        · change _ ⊢ (_ ∗ _)
          dsimp only [mhGetauxvalFnSpec, envGetList, envGet]
          simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine X86.Entails.trans (by sep_perm : _ ⊢ (P1 ∗ _)) ?_
          exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left trivial X86.Entails.rfl)) (by sep_perm)
        · intro rets
          change (_ ∗ _) ⊢ _
          dsimp only [mhGetauxvalFnSpec]
          refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [Val.int .w64 minSigStkSz]⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun hRetAux => ?_
          subst hRetAux
          prog_steps
          -- Call mmap(0, totalLen, 3, 0x20022, 0xffffffff, 0)
          refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
            (sym := 11) (cc := ccSysv6Ret2)
            (spec := mhRet2OfFnSpec (mhMmapFnSpec totalLen P2 P3 mmapStackNeed tls))
            (F := X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                  X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                  X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9) ∗
                  X86.ptsToUninit (ab 0 + 24#64) 80 ∗
                  X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                  X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize)
            (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) ?_ ?_
          · change _ ⊢ (_ ∗ _)
            dsimp only [mhRet2OfFnSpec, mhMmapFnSpec, envGetList, envGet]
            simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            refine X86.pure_sepConj_elim_left fun _ => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢ (P2 ∗ _)) ?_
            refine X86.sepConj_mono_left _ ?_
            exact X86.pure_sepConj_intro_left (by
              rw [hTotalLen, hSsSize]
              refine ⟨trivial, ?_, trivial, trivial, trivial, trivial⟩
              by_cases hU : (8193#64).ule minSigStkSz = true <;> simp [hU]) X86.Entails.rfl
          · intro retsMmap
            change (_ ∗ _) ⊢ _
            dsimp only [mhRet2OfFnSpec, mhMmapFnSpec]
            rcases retsMmap with _ | ⟨rm0, _ | ⟨rm1, _ | _⟩⟩
            · dsimp only
              exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
            · dsimp only
              exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
            · dsimp only
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((∃ₛ mmapPtr : BitVec 64,
                      ⌜[rm0] = [Val.int .w64 mmapPtr] ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗ P3 mmapPtr) ∗ _)) ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.sepExists_elim fun mmapPtr => ?_
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (⌜[rm0] = [Val.int .w64 mmapPtr] ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗ _)) ?_
              refine X86.pure_sepConj_elim_left fun ⟨hRm0, hMmapNe⟩ => ?_
              injection hRm0 with hRm0Eq
              subst hRm0Eq
              prog_steps
              have hMmapF : (mmapPtr == 0xffffffffffffffff#64) = false := beq_false_of_ne hMmapNe
              simp only [hMmapF, Bool.false_eq_true, ↓reduceIte]
              prog_steps
              -- Call mprotect(mmapPtr, pageSize, 0)
              refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
                (sym := 12) (cc := ccSysv6Ret2)
                (spec := mhRet2OfFnSpec (mhMprotectFnSpec mmapPtr pageSize (P3 mmapPtr) (P4 mmapPtr) mprotStackNeed tls))
                (F := X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                      X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                      X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9) ∗
                      X86.ptsToUninit (ab 0 + 24#64) 80 ∗
                      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize)
                (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
                (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, mmapPtr, rfl⟩))) ?_ ?_
              · change _ ⊢ (_ ∗ _)
                dsimp only [mhRet2OfFnSpec, mhMprotectFnSpec, envGetList, envGet]
                simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                refine X86.pure_sepConj_elim_left fun _ => ?_
                refine X86.Entails.trans (by sep_perm : _ ⊢ (P3 mmapPtr ∗ _)) ?_
                exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ X86.Entails.rfl)
              · intro retsMp
                change (_ ∗ _) ⊢ _
                dsimp only [mhRet2OfFnSpec, mhMprotectFnSpec]
                rcases retsMp with _ | ⟨rp0, _ | ⟨rp1, _ | _⟩⟩
                · dsimp only
                  exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
                · dsimp only
                  exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
                · dsimp only
                  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜[rp0] = [Val.int .w64 0#64]⌝ ∗ _)) ?_
                  refine X86.pure_sepConj_elim_left fun hRp0 => ?_
                  injection hRp0 with hRp0Eq
                  subst hRp0Eq
                  refine X86.pure_sepConj_elim_left fun _ => ?_
                  -- Convert overwritten uss fields [0..8), [8..12), [16..24) to uninit, keeping pad4 at [12..16)
                  have hPrepUss :
                      (X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                       X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                       X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9)) ⊢
                      |==> (X86.ptsToUninit (ab 0) 8 ∗
                            X86.ptsToUninit (ab 0 + 8#64) 4 ∗
                            X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4) ∗
                            X86.ptsToUninit (ab 0 + 16#64) 8) := by
                    have hS1 := X86.ptsTo_split (addr := ab 0 + 9#64) (q := .full) (bs := oldBs.drop 9) (k := 3)
                      (by simp [hOldLen]) (by simp only [List.length_drop, hOldLen]; exact le_pow64_mh (by decide))
                    have hS2 := X86.ptsTo_split (addr := ab 0 + 12#64) (q := .full) (bs := oldBs.drop 12) (k := 4)
                      (by simp [hOldLen]) (by simp only [List.length_drop, hOldLen]; exact le_pow64_mh (by decide))
                    have hA1 := X86.ptsTo_append (addr := ab 0 + 8#64) (q := .full)
                      (bs1 := [oldBs[8]'(by omega)]) (bs2 := (oldBs.drop 9).take 3)
                      (by simp only [List.length_cons, List.length_nil, List.length_take, List.length_drop, hOldLen]; exact le_pow64_mh (by decide))
                    rw [show ab 0 + 9#64 + BitVec.ofNat 64 3 = ab 0 + 12#64 by bv_omega, List.drop_drop] at hS1
                    rw [show ab 0 + 12#64 + BitVec.ofNat 64 4 = ab 0 + 16#64 by bv_omega, List.drop_drop] at hS2
                    rw [show ([oldBs[8]'(by omega)] : List (BitVec 8)).length = 1 from rfl,
                      show ab 0 + 8#64 + BitVec.ofNat 64 1 = ab 0 + 9#64 by bv_omega, List.singleton_append] at hA1
                    have hU0 := X86.ptsTo_to_uninit (addr := ab 0) (bs := oldBs.take 8)
                    have hU8 := X86.ptsTo_to_uninit (addr := ab 0 + 8#64) (bs := oldBs[8]'(by omega) :: (oldBs.drop 9).take 3)
                    have hU16 := X86.ptsTo_to_uninit (addr := ab 0 + 16#64) (bs := oldBs.drop 16)
                    rw [show (oldBs.take 8).length = 8 by simp [hOldLen]] at hU0
                    rw [show (oldBs[8]'(by omega) :: (oldBs.drop 9).take 3).length = 4 by simp [hOldLen]] at hU8
                    rw [show (oldBs.drop 16).length = 8 by simp [hOldLen]] at hU16
                    have hB := bupd_sepConj_both_mh hU0 (bupd_sepConj_both_mh hU8 hU16)
                    rw [hS1, hS2]
                    refine X86.Entails.trans (by sep_perm : _ ⊢
                      ((X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                        X86.ptsTo (ab 0 + 9#64) .full ((oldBs.drop 9).take 3)) ∗
                       (X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                        X86.ptsTo (ab 0 + 16#64) .full (oldBs.drop (12 + 4)) ∗
                        X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4)))) ?_
                    rw [← hA1]
                    refine X86.Entails.trans (by sep_perm : _ ⊢
                      ((X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                        (X86.ptsTo (ab 0 + 8#64) .full (oldBs[8]'(by omega) :: (oldBs.drop 9).take 3) ∗
                         X86.ptsTo (ab 0 + 16#64) .full (oldBs.drop 16))) ∗
                       X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4))) ?_
                    refine X86.Entails.trans (X86.sepConj_mono_left _ hB) ?_
                    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))
                  prog_steps_block; prog_steps_block
                  refine X86.Entails.trans (by sep_perm : _ ⊢
                    ((X86.ptsTo (ab 0) .full (oldBs.take 8) ∗
                      X86.ptsTo (ab 0 + 8#64) .full [oldBs[8]'(by omega)] ∗
                      X86.ptsTo (ab 0 + 9#64) .full (oldBs.drop 9)) ∗ _)) ?_
                  refine X86.Entails.trans (X86.sepConj_mono_left _ hPrepUss) ?_
                  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
                  refine X86.Entails.trans (X86.bupd_mono ?_)
                    (ProofLib.Core.V5.instElimBupdWpOpsStore
                      (A := progArch x86V4Arch .erased prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
                      _ _ _ _ _ _ _ _ _ _).elim_bupd
                  prog_steps
                  -- Call sigaltstack(ab 0, 0)
                  refine wpProgOps_call_ext (A := x86V4Arch) (P := prog) (ext := env.toV4)
                    (sym := 9) (cc := ccSysv6)
                    (spec := (mhSigaltstackSetFnSpec (ab 0) (mmapPtr + pageSize) ssSize
                      ((oldBs.drop 12).take 4) (P4 mmapPtr) (Q mmapPtr) sigaltStackNeed tls).spec)
                    (F := X86.ptsToUninit (ab 0 + 24#64) 80 ∗
                          X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize)
                    (by simp [prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
                    (Or.inl ⟨rfl, Or.inr ⟨rfl, mmapPtr, ab 0, (oldBs.drop 12).take 4, rfl⟩⟩) ?_ ?_
                  · change _ ⊢ (_ ∗ _)
                    dsimp only [mhSigaltstackSetFnSpec, envGetList, envGet]
                    simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                      Option.getD_some]
                    have hSsPts : X86.ptsTo (ab 0 + 16#64) .full
                        (AsmCore.leBytes64 (if (8193#64).ule minSigStkSz = true then minSigStkSz else 8192#64)) ⊢
                        X86.ptsToU64 (ab 0 + 16#64) .full ssSize := by
                      rw [hSsSize]; exact X86.Entails.rfl
                    refine X86.Entails.trans (X86.sepConj_mono_left _ hSsPts) ?_
                    refine X86.Entails.trans (by dsimp only [Val.encodeLE, Val.asInt]; unfold X86.ptsToU64 X86.ptsToU32; sep_perm : _ ⊢
                      ((X86.ptsToU64 (ab 0) .full (mmapPtr + pageSize) ∗
                        X86.ptsToU32 (ab 0 + 8#64) .full 0#32 ∗
                        X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4) ∗
                        X86.ptsToU64 (ab 0 + 16#64) .full ssSize ∗ P4 mmapPtr) ∗
                       (X86.ptsToUninit (ab 0 + 24#64) 80 ∗
                        X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize))) ?_
                    refine X86.sepConj_mono_left _ ?_
                    exact X86.pure_sepConj_intro_left ⟨trivial, trivial, by simp [hOldLen], hAbNe⟩ X86.Entails.rfl
                  · intro retsSet
                    change (_ ∗ _) ⊢ _
                    dsimp only [mhSigaltstackSetFnSpec]
                    rcases retsSet with _ | ⟨rs0, _ | _⟩
                    · dsimp only
                      exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
                    · dsimp only
                      unfold X86.ptsToU64
                      prog_steps
                      -- Reclaim uss (24 bytes) + 80 uninit bytes into uninit(ab 0, 104)
                      have hBupdUss :
                          (X86.ptsToU64 (ab 0) .full (mmapPtr + pageSize) ∗
                           X86.ptsToU32 (ab 0 + 8#64) .full 0#32 ∗
                           X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4) ∗
                           X86.ptsToU64 (ab 0 + 16#64) .full ssSize ∗
                           X86.ptsToUninit (ab 0 + 24#64) 80) ⊢ |==> X86.ptsToUninit (ab 0) 104 := by
                        have hU0 := X86.ptsTo_to_uninit (addr := ab 0) (bs := AsmCore.leBytes64 (mmapPtr + pageSize))
                        have hU8 := X86.ptsTo_to_uninit (addr := ab 0 + 8#64) (bs := AsmCore.leBytes32 0#32)
                        have hU12 := X86.ptsTo_to_uninit (addr := ab 0 + 12#64) (bs := (oldBs.drop 12).take 4)
                        have hU16 := X86.ptsTo_to_uninit (addr := ab 0 + 16#64) (bs := AsmCore.leBytes64 ssSize)
                        rw [show (AsmCore.leBytes64 (mmapPtr + pageSize)).length = 8 from rfl] at hU0
                        rw [show (AsmCore.leBytes32 0#32).length = 4 from rfl] at hU8
                        rw [show ((oldBs.drop 12).take 4).length = 4 by simp [hOldLen]] at hU12
                        rw [show (AsmCore.leBytes64 ssSize).length = 8 from rfl] at hU16
                        have hB := bupd_sepConj_both_mh hU0 (bupd_sepConj_both_mh hU8 (bupd_sepConj_both_mh hU12 hU16))
                        have hJ1 := X86.ptsToUninit_add (addr := ab 0) (n := 8) (m := 4) (le_pow64_mh (by decide))
                        have hJ2 := X86.ptsToUninit_add (addr := ab 0) (n := 12) (m := 4) (le_pow64_mh (by decide))
                        have hJ3 := X86.ptsToUninit_add (addr := ab 0) (n := 16) (m := 8) (le_pow64_mh (by decide))
                        have hJ4 := X86.ptsToUninit_add (addr := ab 0) (n := 24) (m := 80) (le_pow64_mh (by decide))
                        rw [show ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 from rfl] at hJ1
                        rw [show ab 0 + BitVec.ofNat 64 12 = ab 0 + 12#64 from rfl] at hJ2
                        rw [show ab 0 + BitVec.ofNat 64 16 = ab 0 + 16#64 from rfl] at hJ3
                        rw [show ab 0 + BitVec.ofNat 64 24 = ab 0 + 24#64 from rfl] at hJ4
                        refine X86.Entails.trans (by sep_perm : _ ⊢
                          ((X86.ptsToU64 (ab 0) .full (mmapPtr + pageSize) ∗
                            (X86.ptsToU32 (ab 0 + 8#64) .full 0#32 ∗
                             (X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4) ∗
                              X86.ptsToU64 (ab 0 + 16#64) .full ssSize))) ∗
                           X86.ptsToUninit (ab 0 + 24#64) 80)) ?_
                        refine X86.Entails.trans (X86.sepConj_mono_left _ hB) ?_
                        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                        rw [hJ4, hJ3, hJ2, hJ1]; sep_perm
                      refine X86.Entails.trans (by sep_perm : _ ⊢
                        ((X86.ptsToU64 (ab 0) .full (mmapPtr + pageSize) ∗
                          X86.ptsToU32 (ab 0 + 8#64) .full 0#32 ∗
                          X86.ptsTo (ab 0 + 12#64) .full ((oldBs.drop 12).take 4) ∗
                          X86.ptsToU64 (ab 0 + 16#64) .full ssSize ∗
                          X86.ptsToUninit (ab 0 + 24#64) 80) ∗
                         (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗ Q mmapPtr))) ?_
                      refine X86.Entails.trans (X86.sepConj_mono_left _ hBupdUss) ?_
                      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                      change _ ⊢ ((⌜(ab 0).toNat + 104 ≤ 2 ^ 64⌝ ∗ (X86.ptsToUninit (ab 0) 104 ∗ X86.emp)) ∗ _)
                      rw [X86.sepConj_emp]
                      refine X86.Entails.trans (by sep_perm : _ ⊢
                        (X86.ptsToUninit (ab 0) 104 ∗
                         (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗ Q mmapPtr))) ?_
                      refine X86.sepConj_mono
                        (X86.pure_sepConj_intro_left hAbBd X86.Entails.rfl)
                        (X86.Entails.trans ?_
                          (X86.sepExists_intro
                            (fun altstackPtr =>
                              ⌜[Val.int .w64 (mmapPtr + pageSize)] = [Val.int .w64 altstackPtr]⌝ ∗
                              (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) qNeed [1#8] ∗
                               X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
                               (∃ₛ mmapPtr' : BitVec 64,
                                 ⌜altstackPtr = mmapPtr' + pageSize ∧ mmapPtr' ≠ 0xffffffffffffffff#64⌝ ∗ Q mmapPtr')))
                            (mmapPtr + pageSize)))
                      refine X86.pure_sepConj_intro_left rfl
                        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
                      refine X86.Entails.trans ?_
                        (X86.sepExists_intro
                          (fun mmapPtr' =>
                            ⌜mmapPtr + pageSize = mmapPtr' + pageSize ∧ mmapPtr' ≠ 0xffffffffffffffff#64⌝ ∗ Q mmapPtr')
                          mmapPtr)
                      exact X86.pure_sepConj_intro_left ⟨rfl, hMmapNe⟩ X86.Entails.rfl
                    · dsimp only
                      exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
                · dsimp only
                  exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
            · dsimp only
              exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
      · dsimp only
        exact X86.Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∗ _)) (X86.pure_sepConj_elim_left False.elim)
  · exact X86.pure_elim fun h => False.elim h

end

end VerifiedLibraries.RustStdX86
