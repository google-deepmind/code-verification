/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA
public import SpecsX86.SepLogic

/-!
# OS- & ABI-Parametric x86-64 Subroutine Hoare Specifications (`SpecsX86.Core`, Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) support (`X86`, `SpecsX86`, `ProofLib.X86`) is
**experimental** and under active review; interfaces may change without notice.

- **Role:** Opt-in OS-independent x86-64 library specification vocabulary (`Lib::SpecsX86`,
  `Role::Spec`, `TrustCategory::CaseStudiesTcb`, `0` `X86.Trusted.Linux` / `Process` / `Syscalls` /
  `Arm64` / `Specs` / `ProofLib` / `Iris` imports, `0` theorems). Isolated via
  `LIBRARY_SPEC_MODULES`.
- **Purpose:** Defines System V AMD64 calling-convention preservation (`mxcsrCtrlMask`,
  `mxcsrReservedMask`, `AbiPolicy`, `CalleeSavedPreserved`, `CallingConventionPreserved`,
  `CallingConventionPreservedWith`, `Returned`, `SubroutineStop`, `SysvEntry`), OS-parametric
  relational subroutine specifications (`SpecFor`, `BaseSpecFor`, `ToBaseSpecFor`,
  `SubroutineOutcomeWith`), and framed total-correctness subroutine judgments (`subroutine_ok_with`)
  with exclusive caller return-slot framing (`(rsp ↦₆₄ retAddr) ∗ spec.pre ... ∗ R` on entry and
  `(rsp ↦₆₄ retAddr) ∗ spec.post ... ∗ R` on normal return). Linux-specific wrappers
  (`WellFormedEntry`, `Program.pureMem`, `ElfLib`) live in `SpecsX86.Linux`.
-/

set_option autoImplicit false

@[expose] public section

namespace SpecsX86

open AsmCore X86
open scoped SpecsX86

/-! ## System V AMD64 ABI Policy & MXCSR Masks -/

/-- Control-bit mask for `MXCSR[15:6]` (`FTZ`, rounding mode `RC`, exception masks `PM..IM`,
    `DAZ`), preserved across System V AMD64 calls while excluding caller-saved sticky status
    flags `MXCSR[5:0]` and reserved bits `MXCSR[31:16]`. -/
def mxcsrCtrlMask : BitVec 32 := 0x0000FFC0#32

/-- Reserved upper-half mask for `MXCSR[31:16]`, which must remain zero (`#GP` guard in
    `X86.Trusted.ISA.Eval`). -/
def mxcsrReservedMask : BitVec 32 := 0xFFFF0000#32

/-- Calling-convention policy for `CallingConventionPreservedWith` and `subroutine_ok_with`. -/
inductive AbiPolicy where
  /-- Standard Linux System V AMD64 ABI (`rbx, rbp, r12..r15`, `fsBase`, `gsBase`, `DF = false`,
      `MXCSR[15:6]` preserved; `rsp` popped by `8` bytes on return). -/
  | sysv
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Additional policy-specific obligations beyond `CallingConventionPreserved`. -/
def AbiPolicyPreserved {OsExt VmExt : Type} (abi : AbiPolicy)
    (_s0 _sf : CpuState OsExt VmExt) : Prop :=
  match abi with
  | .sysv => True

/-! ## System V AMD64 Calling Convention & Return State -/

/-- The six System V AMD64 callee-saved general-purpose registers (`rbx, rbp, r12, r13, r14, r15`)
    have identical values in `s0` and `sf`. (All `xmm0..xmm15` registers and arithmetic status
    flags `CF..OF` are caller-saved under System V AMD64.) -/
def CalleeSavedPreserved {OsExt VmExt : Type} (s0 sf : CpuState OsExt VmExt) : Prop :=
  sf.readReg64 .rbx = s0.readReg64 .rbx ∧
  sf.readReg64 .rbp = s0.readReg64 .rbp ∧
  sf.readReg64 .r12 = s0.readReg64 .r12 ∧
  sf.readReg64 .r13 = s0.readReg64 .r13 ∧
  sf.readReg64 .r14 = s0.readReg64 .r14 ∧
  sf.readReg64 .r15 = s0.readReg64 .r15

/-- System V AMD64 calling-convention preservation between entry state `s0` and normal-return
    state `sf`:
    - `ret` popped the 8-byte return slot (`sf.rsp = s0.rsp + 8`),
    - all six callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) are preserved,
    - TLS/segment bases `fsBase` and `gsBase` are preserved,
    - direction flag `DF` is clear (`sf.rflags.df = false`),
    - `MXCSR` control bits `[15:6]` are preserved (excluding caller-saved status flags `CF..OF`
      and sticky `MXCSR[5:0]`) and reserved bits `MXCSR[31:16]` remain zero so `SysvEntry`
      composes across sequential calls. -/
def CallingConventionPreserved {OsExt VmExt : Type} (s0 sf : CpuState OsExt VmExt) : Prop :=
  sf.readReg64 .rsp = s0.readReg64 .rsp + 8#64 ∧
  CalleeSavedPreserved s0 sf ∧
  sf.fsBase = s0.fsBase ∧
  sf.gsBase = s0.gsBase ∧
  sf.rflags.df = false ∧
  (sf.mxcsr &&& mxcsrCtrlMask) = (s0.mxcsr &&& mxcsrCtrlMask) ∧
  (sf.mxcsr &&& mxcsrReservedMask) = 0#32

/-- ABI-policy-parametric calling-convention preservation between entry state `s0` and return
    state `sf`. -/
def CallingConventionPreservedWith {OsExt VmExt : Type} (abi : AbiPolicy)
    (s0 sf : CpuState OsExt VmExt) : Prop :=
  CallingConventionPreserved s0 sf ∧ AbiPolicyPreserved abi s0 sf

/-- The machine has returned to the caller of entry state `s0` at `retAddr`: `rip` equals
    `retAddr`, `rsp` equals `s0.readReg64 .rsp + 8#64` (popped return slot), and
    `status = .Running`. -/
def Returned {OsExt VmExt : Type} (retAddr : BitVec 64) (s0 s : CpuState OsExt VmExt) : Prop :=
  s.rip = retAddr ∧ s.readReg64 .rsp = s0.readReg64 .rsp + 8#64 ∧ s.status = .Running

/-- Terminal stopping condition for a subroutine entered at `s0` with return address `retAddr`. -/
def SubroutineStop {OsExt VmExt : Type} (retAddr : BitVec 64) (s0 s : CpuState OsExt VmExt) :
    Prop :=
  Returned retAddr s0 s ∨ s.status = .Panicked ∨ (∃ code, s.status = .Exited code) ∨
    s.status = .OutOfMemory

/-- Standard System V AMD64 subroutine entry invariant (immediately after `call`):
    - machine is `.Running` at `entry_rip`,
    - stack pointer satisfies `(rsp &&& 0xF#64) = 8#64` (`rsp + 8` is 16-byte aligned),
    - direction flag `DF` is clear (`rflags.df = false`, SysV AMD64 §3.2.1),
    - reserved `MXCSR[31:16]` bits are zero (`(mxcsr &&& 0xFFFF0000#32) = 0#32`). -/
def SysvEntry {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (entry_rip : BitVec 64) : Prop :=
  s0.rip = entry_rip ∧
  s0.status = .Running ∧
  (s0.readReg64 .rsp &&& 0xF#64) = 8#64 ∧
  s0.rflags.df = false ∧
  (s0.mxcsr &&& mxcsrReservedMask) = 0#32

/-! ## OS- & ABI-Parametric Relational Specifications (`SpecFor`, `subroutine_ok_with`) -/

/-- Separation-logic specification over x86-64 `CpuState OsExt VmExt`, parameterized by logical
    ghost state `α` (defaulting to `Unit`). -/
structure SpecFor (OsExt : Type := Unit) (VmExt : Type := Unit) (α : Type := Unit) where
  pre     : α → CpuState OsExt VmExt → SepProp
  post    : α → CpuState OsExt VmExt → CpuState OsExt VmExt → SepProp
  onPanic : α → CpuState OsExt VmExt → CpuState OsExt VmExt → SepProp := fun _ _ _ => ⌜False⌝
  onExit  : α → BitVec 64 → CpuState OsExt VmExt → CpuState OsExt VmExt → SepProp :=
    fun _ _ _ _ => ⌜False⌝
  onOom   : α → CpuState OsExt VmExt → CpuState OsExt VmExt → SepProp := fun _ _ _ => ⌜False⌝

/-- Specification over `CpuState OsExt VmExt` parameterized by the load (base) address `BitVec 64`
    of the containing image. -/
abbrev BaseSpecFor (OsExt : Type := Unit) (VmExt : Type := Unit) (α : Type := Unit) : Type :=
  BitVec 64 → SpecFor OsExt VmExt α

/-- Lift either a position-independent `SpecFor` or a base-parameterized `BaseSpecFor` into a
    `BaseSpecFor`. -/
class ToBaseSpecFor (OsExt VmExt : Type) (σ : Type) (α : outParam Type) where
  toBaseSpec : σ → BaseSpecFor OsExt VmExt α

instance instToBaseSpecForSpec {OsExt VmExt α : Type} :
    ToBaseSpecFor OsExt VmExt (SpecFor OsExt VmExt α) α where
  toBaseSpec s := fun _ => s

instance instToBaseSpecForBase {OsExt VmExt α : Type} :
    ToBaseSpecFor OsExt VmExt (BaseSpecFor OsExt VmExt α) α where
  toBaseSpec s := s

/-- Terminal outcome of an x86-64 subroutine execution from entry state `s0` (with return address
    `retAddr`) to final state `sf` with caller frame `R` under calling-convention policy `abi`.
    The normal-return (`Returned`) branch exclusively frames the untouched caller return-address
    slot `(s0.readReg64 .rsp ↦₆₄ retAddr) ∗ spec.post x s0 sf ∗ R`, whereas abnormal termination
    branches (`onPanic`, `onExit`, `onOom`) do not require return-slot preservation. -/
def SubroutineOutcomeWith {OsExt VmExt α : Type} [VmMeta VmExt]
    (abi : AbiPolicy) (spec : SpecFor OsExt VmExt α)
    (retAddr : BitVec 64) (x : α) (R : SepProp) (s0 sf : CpuState OsExt VmExt) : Prop :=
  (Returned retAddr s0 sf ∧ CallingConventionPreservedWith abi s0 sf ∧
    (sf.mem ⊨ (s0.readReg64 .rsp ↦₆₄ retAddr) ∗ spec.post x s0 sf ∗ R)) ∨
  (sf.status = .Panicked ∧ (sf.mem ⊨ spec.onPanic x s0 sf ∗ R)) ∨
  (∃ code, sf.status = .Exited code ∧ (sf.mem ⊨ spec.onExit x code s0 sf ∗ R)) ∨
  (sf.status = .OutOfMemory ∧ (sf.mem ⊨ spec.onOom x s0 sf ∗ R))

/-- OS- and ABI-parametric framed total-correctness x86-64 subroutine Hoare triple under an
    arbitrary `prog : CpuProgram OsExt VmExt`, with exclusive return-slot framing on entry and
    normal return, and no Linux `WellFormedEntry` precondition (an optional `entryInv` defaults to
    `fun _ => True`). -/
def subroutine_ok_with {OsExt VmExt α : Type} [VmMeta VmExt]
    (abi : AbiPolicy) (prog : CpuProgram OsExt VmExt)
    (codeLoaded : Mem VmExt → Prop) (entry_rip : BitVec 64)
    (spec : SpecFor OsExt VmExt α)
    (entryInv : CpuState OsExt VmExt → Prop := fun _ => True) : Prop :=
  ∀ (retAddr : BitVec 64) (x : α) (R : SepProp) (s0 : CpuState OsExt VmExt),
    SysvEntry s0 entry_rip →
    entryInv s0 →
    codeLoaded s0.mem →
    (s0.mem ⊨ (s0.readReg64 .rsp ↦₆₄ retAddr) ∗ spec.pre x s0 ∗ R) →
    StepReaches prog (SubroutineOutcomeWith abi spec retAddr x R s0) s0

end SpecsX86
