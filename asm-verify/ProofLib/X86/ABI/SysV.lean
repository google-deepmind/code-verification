/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.V4.Arch
public import ProofLib.X86.V4.L1StateRel

/-!
# System V AMD64 ABI Definitions & Invariants (`ProofLib.X86.ABI.SysV`)

- **Layer / Role**: Untrusted x86-64 ABI foundation (`ProofLib.X86:Proof`, zero `Iris` and
  zero `Arm64` imports).
- **Purpose**: Canonical System V AMD64 calling-convention definitions and lemmas over
  `X86.Reg64`, `X86.XmmReg`, `X86.X86Regs`, `ProofLib.X86.V4.X86Loc`, and `x86CallConvTable`:
  1. Register classifications (`argGprs`, `retGprs`, `calleeSavedGprs`, `callerSavedGprs`,
     `argXmms`, `retXmms`);
  2. Calling-convention argument/return projections (`readCallConvArgs`, `readCallConvRets`)
     and invariance under `call`'s `rsp` push (`readCallConvArgs_writeRsp`);
  3. Uniform return preservation (`SysvPreserved`) capturing `rsp' = rsp + 8`, preserved `DF`,
     and all callee-saved locations (`rbx, rbp, r12..r15`);
  4. Uniform optional TLS resource (`tlsRes : Option (BitVec 64) → X86.SepProp`) backed by
     persistent `X86.fsBaseOwnAt .discarded` and paired with `mkCallCfg`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.ABI

open _root_.X86 (Reg64 XmmReg X86Regs)
open ProofLib.V4 ProofLib.X86.V4
open scoped X86.SepNotation

/-! ## 1. System V AMD64 Register Classes -/

/-- Integer/pointer argument registers in System V AMD64 (`rdi, rsi, rdx, rcx, r8, r9`). -/
@[expose] def argGprs : List Reg64 :=
  [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Integer/pointer return registers in System V AMD64 (`rax, rdx`). -/
@[expose] def retGprs : List Reg64 :=
  [.rax, .rdx]

/-- Callee-saved general-purpose registers in System V AMD64 (`rbx, rbp, r12..r15`). -/
@[expose] def calleeSavedGprs : List Reg64 :=
  X86.calleeSavedRegs

/-- Caller-saved (scratch) general-purpose registers in System V AMD64. -/
@[expose] def callerSavedGprs : List Reg64 :=
  [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- Vector/floating-point argument registers in System V AMD64 (`xmm0..xmm7`). -/
@[expose] def argXmms : List XmmReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]

/-- Vector/floating-point return registers in System V AMD64 (`xmm0, xmm1`). -/
@[expose] def retXmms : List XmmReg :=
  [.xmm0, .xmm1]

theorem calleeSaved_disjoint_callerSaved :
    ∀ r ∈ calleeSavedGprs, r ∉ callerSavedGprs := by
  intro r hr
  simp only [calleeSavedGprs, X86.calleeSavedRegs, callerSavedGprs, List.mem_cons,
    List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem argGprs_subset_callerSaved :
    ∀ r ∈ argGprs, r ∈ callerSavedGprs := by
  intro r hr
  simp only [argGprs, callerSavedGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rsp_not_in_argGprs : Reg64.rsp ∉ argGprs := by
  simp [argGprs]

theorem rsp_not_in_calleeSavedGprs : Reg64.rsp ∉ calleeSavedGprs := by
  simp [calleeSavedGprs, X86.calleeSavedRegs]

/-! ## 2. Calling-Convention Value Projections & `x86CallConvTable` Invariants -/

/-- Read the argument values of calling convention `cc` from a concrete `X86Regs` bank. -/
@[expose] def readCallConvArgs (cc : CallConv X86Loc) (rb : X86Regs) : List Val :=
  cc.argLocs.map (x86LocEnv rb)

/-- Read the return values of calling convention `cc` from a concrete `X86Regs` bank. -/
@[expose] def readCallConvRets (cc : CallConv X86Loc) (rb : X86Regs) : List Val :=
  cc.retLocs.map (x86LocEnv rb)

@[simp] theorem readCallConvArgs_length (cc : CallConv X86Loc) (rb : X86Regs) :
    (readCallConvArgs cc rb).length = cc.argLocs.length :=
  List.length_map _

@[simp] theorem readCallConvRets_length (cc : CallConv X86Loc) (rb : X86Regs) :
    (readCallConvRets cc rb).length = cc.retLocs.length :=
  List.length_map _

private theorem regFile_get_set_ne (rf : X86.RegFile) {r1 r2 : Reg64} (hne : r1 ≠ r2)
    (v : BitVec 64) : (rf.set r2 v).get r1 = rf.get r1 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem x86LocEnv_writeReg64_ne (rb : X86Regs) {r : Reg64} {loc : X86Loc}
    (hne : loc ≠ .gpr r) (v : BitVec 64) :
    x86LocEnv (rb.writeReg64 r v) loc = x86LocEnv rb loc := by
  cases loc with
  | gpr r' =>
      have hrr : r' ≠ r := fun h => hne (congrArg X86Loc.gpr h)
      simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ hrr]
  | xmm _ => rfl
  | flag f => cases f <;> rfl
  | ymmHi _ => rfl

/-- Updating `rsp` (as `call` does when pushing the return address) leaves `readCallConvArgs`
    unchanged whenever `rsp` is not an argument location. -/
theorem readCallConvArgs_writeRsp {cc : CallConv X86Loc} (rb : X86Regs) (v : BitVec 64)
    (hNoRsp : X86Loc.gpr .rsp ∉ cc.argLocs) :
    readCallConvArgs cc (rb.writeReg64 .rsp v) = readCallConvArgs cc rb := by
  unfold readCallConvArgs
  apply List.map_congr_left
  intro loc hmem
  exact x86LocEnv_writeReg64_ne rb (fun h => hNoRsp (h ▸ hmem)) v

/-- Every convention registered in `x86CallConvTable` is well-formed and obeys System V AMD64
    structural invariants: caller return slot on stack, 16-byte stack alignment, standard
    callee-saved GPRs (`rbx, rbp, r12..r15`), and `rsp ∉ argLocs`. -/
theorem sysvCallConv_invariants {id : CallConvId} {cc : CallConv X86Loc}
    (h : x86CallConvTable.lookup id = some cc) :
    cc.wf ∧ cc.callerReturnSlot = true ∧ cc.stackAlign = 16 ∧
      cc.preservedLocs = x86PreservedLocs ∧ X86Loc.gpr .rsp ∉ cc.argLocs := by
  have hmem : cc ∈ x86CallConvs := List.mem_of_getElem? h
  have hsysv : ∀ c ∈ x86CallConvs,
      c.callerReturnSlot = true ∧ c.stackAlign = 16 ∧
        c.preservedLocs = x86PreservedLocs ∧ X86Loc.gpr .rsp ∉ c.argLocs := by
    intro c hc
    simp only [x86CallConvs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, by simp [mkX86Cc]⟩
  rcases hsysv cc hmem with ⟨hret, halign, hpres, hnoRsp⟩
  exact ⟨x86CallConvTable_wf id cc h, hret, halign, hpres, hnoRsp⟩

@[simp] theorem lookup_ccSysv6 :
    x86CallConvTable.lookup ccSysv6 =
      some (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
        (List.replicate 6 (.int .w64)) [.int .w64]) := rfl

@[simp] theorem lookup_ccSysvSret :
    x86CallConvTable.lookup ccSysvSret =
      some (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
        (List.replicate 6 (.int .w64)) [.int .w64]) := rfl

@[simp] theorem lookup_ccSysv2 :
    x86CallConvTable.lookup ccSysv2 =
      some (mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax]
        [.int .w64, .int .w64] [.int .w64]) := rfl

@[simp] theorem readCallConvArgs_sysv2 (rb : X86Regs) :
    readCallConvArgs (mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64]) rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl

@[simp] theorem readCallConvArgs_sysv6 (rb : X86Regs) :
    readCallConvArgs (mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
      [.gpr .rax] (List.replicate 6 (.int .w64)) [.int .w64]) rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

@[simp] theorem readCallConvRets_rax (argLocs : List X86Loc) (argTys : List Ty) (rb : X86Regs) :
    readCallConvRets (mkX86Cc argLocs [.gpr .rax] argTys [.int .w64]) rb =
      [.int .w64 (rb.readReg64 .rax)] := rfl

/-! ## 3. Callee-Saved & Return-Register Preservation (`SysvPreserved`) -/

/-- System V AMD64 post-`ret` register preservation relative to callee entry `rb`:
    `ret` popped the 8-byte return slot (`rsp' = rsp + 8`), direction flag `DF` is preserved,
    and every `loc ∈ cc.preservedLocs` retains its entry value. -/
@[expose] def SysvPreserved (cc : CallConv X86Loc) (rb rb' : X86Regs) : Prop :=
  rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64 ∧
  rb'.rflags.df = rb.rflags.df ∧
  ∀ loc ∈ cc.preservedLocs, x86LocEnv rb' loc = x86LocEnv rb loc

theorem SysvPreserved.rsp_eq {cc : CallConv X86Loc} {rb rb' : X86Regs}
    (h : SysvPreserved cc rb rb') :
    rb'.readReg64 .rsp = rb.readReg64 .rsp + 8#64 := h.1

theorem SysvPreserved.df_eq {cc : CallConv X86Loc} {rb rb' : X86Regs}
    (h : SysvPreserved cc rb rb') :
    rb'.rflags.df = rb.rflags.df := h.2.1

theorem SysvPreserved.loc_eq {cc : CallConv X86Loc} {rb rb' : X86Regs}
    (h : SysvPreserved cc rb rb') {loc : X86Loc} (hmem : loc ∈ cc.preservedLocs) :
    x86LocEnv rb' loc = x86LocEnv rb loc := h.2.2 loc hmem

/-- Unpack `SysvPreserved` into explicit preservation of all six System V callee-saved GPRs
    (`rbx, rbp, r12, r13, r14, r15`). -/
theorem SysvPreserved.sysv_gprs {id : CallConvId} {cc : CallConv X86Loc} {rb rb' : X86Regs}
    (hLookup : x86CallConvTable.lookup id = some cc) (hPres : SysvPreserved cc rb rb') :
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧ rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧ rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧ rb'.readReg64 .r15 = rb.readReg64 .r15 := by
  have hLocs := (sysvCallConv_invariants hLookup).2.2.2.1
  have hg : ∀ r : Reg64, X86Loc.gpr r ∈ x86PreservedLocs → rb'.readReg64 r = rb.readReg64 r :=
    fun r hr => by
      have heq := hPres.2.2 (.gpr r) (hLocs ▸ hr)
      simpa [x86LocEnv] using heq
  exact ⟨hg .rbx (by simp [x86PreservedLocs]), hg .rbp (by simp [x86PreservedLocs]),
         hg .r12 (by simp [x86PreservedLocs]), hg .r13 (by simp [x86PreservedLocs]),
         hg .r14 (by simp [x86PreservedLocs]), hg .r15 (by simp [x86PreservedLocs])⟩

/-- A trivial leaf `ret` immediately after entry satisfies `SysvPreserved` whenever
    `rsp ∉ cc.preservedLocs`. -/
theorem SysvPreserved.of_ret_only {cc : CallConv X86Loc} (rb : X86Regs)
    (hNoRsp : X86Loc.gpr .rsp ∉ cc.preservedLocs) :
    SysvPreserved cc rb (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) := by
  refine ⟨rfl, rfl, fun loc hmem => ?_⟩
  exact x86LocEnv_writeReg64_ne rb (fun h => hNoRsp (h ▸ hmem)) _

/-! ## 4. Uniform Optional `FS` TLS Resource (`tlsRes`, `mkCallCfg`) -/

/-- Uniform optional TLS resource: `emp` when `tls = none`, or persistent
    `X86.fsBaseOwnAt .discarded base` when `tls = some base`. -/
@[expose] def tlsRes : Option (BitVec 64) → X86.SepProp
  | none => X86.emp
  | some base => X86.fsBaseOwnAt .discarded base

@[simp] theorem tlsRes_none : tlsRes none = X86.emp := rfl
@[simp] theorem tlsRes_some (base : BitVec 64) : tlsRes (some base) = X86.fsBaseOwnAt .discarded base := rfl

instance sepPersistent_tlsRes (tls : Option (BitVec 64)) : X86.SepPersistent (tlsRes tls) := by
  cases tls with
  | none => exact X86.sepPersistent_emp
  | some base => exact X86.sepPersistent_fsBaseOwnAt_discarded base

/-- Build an `X86CallCfg` from an optional `FS` TLS base (`0#64` when absent). -/
@[expose] def mkCallCfg (tls : Option (BitVec 64)) : X86CallCfg :=
  { tlsBase := tls.getD 0#64 }

@[simp] theorem mkCallCfg_tlsBase (tls : Option (BitVec 64)) :
    (mkCallCfg tls).tlsBase = tls.getD 0#64 := rfl

end ProofLib.X86.ABI

end
