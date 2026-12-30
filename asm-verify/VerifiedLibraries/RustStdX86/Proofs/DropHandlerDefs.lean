/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

/-!
# Shared Definitions for `stack_overflow::imp::drop_handler` (`DropHandlerDefs`)

Lightweight contract definitions (`dropHandlerAtom`, `threadInfo*AtomId`,
`dropHandlerGlobals`, `dhSigaltstackDisableFnSpec`, `dhMunmapFnSpec`, `dropHandlerFnSpec`)
extracted from `DropHandler` so `LangStartCleanupBase`/`Swap`/`Warm` do not serialize
behind the `drop_handler` machine proof.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

/-- Code atom for `std::sys::pal::unix::stack_overflow::imp::drop_handler`. -/
public abbrev dropHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom

public abbrev threadInfoLockAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtomId

public abbrev threadInfoSpinAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info9SPIN_LOCKAtomId

public abbrev threadInfoRootAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info11THREAD_INFO_0AtomId

/-- Thread-info globals owned by `drop_handler` when `THREAD_INFO` is empty and uncontended. -/
@[expose] def dropHandlerGlobals (pl : LinkPlacement)
    (qPanic qPoison qRoot : Dfrac) (poisonByte : BitVec 8) : X86.SepProp :=
  X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 0#32 ∗
  X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
  X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
  X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗
  X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64

/-- Callee `FnSpec` for `sigaltstack(uss, 0)` with `SS_DISABLE = 2#32`. -/
@[expose] def dhSigaltstackDisableFnSpec (uss ssSize : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = 0#64 ∧ uss ≠ 0#64⌝ ∗
          X86.ptsToU64 uss .full 0#64 ∗
          X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
          X86.ptsToUninit (uss + 12#64) 4 ∗
          X86.ptsToU64 (uss + 16#64) .full ssSize ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 uss .full 0#64 ∗
        X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
        X86.ptsToUninit (uss + 12#64) 4 ∗
        X86.ptsToU64 (uss + 16#64) .full ssSize ∗ Q }

/-- Callee `FnSpec` for `munmap(addr, len)`. -/
@[expose] def dhMunmapFnSpec (addr len : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ => ⌜a0 = addr ∧ a1 = len⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => Q }

/-- `FnSpec` for `stack_overflow::imp::drop_handler(handlerVal)` returning `1#64`. -/
@[expose] def dropHandlerFnSpec (handlerVal : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = handlerVal⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 1#64]⌝ ∗ Q }

end

end VerifiedLibraries.RustStdX86
