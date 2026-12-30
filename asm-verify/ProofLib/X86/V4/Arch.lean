/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L2.Base
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.X86.Logic.SepProp
public import X86.Trusted.Linux.Effects
public import X86.Trusted.Syscalls

/-!
# ProofLib V4 x86-64 Architecture Binding (`ProofLib.X86.V4.Arch`)

- **Layer / Role**: Untrusted x86-64 V4 architecture adapter (`prooflib-x86`, `Role::Proof`,
  zero `Arm64` and zero `prooflib-arm64` imports).
- **Purpose**: Instantiates the frozen ProofLib V4 (`4.0.0`) core contracts directly against
  real `X86.Trusted` (`X86.Instr`, `X86.State`, `X86.X86DivW`, `X86.execInstPure`,
  `X86.instEffects`, `X86.Trusted.Syscalls`) and sealed `X86.SepProp`:
  1. `x86IpmLogic : AtomSep.IPM.IpmLogic X86.SepProp`;
  2. `X86Flag`, `X86Loc`, `X86CallCfg`, `x86ReadLoc`, `x86WriteLocs`;
  3. `x86CallConvTable : CallConvTable X86Loc` (SysV AMD64 C ABI + `sysv_sret` + shape helpers);
  4. `x86IslandSpec : IsaIslandSpec X86.Instr X86.State X86CallCfg X86Loc X86.X86DivW` covering
     `.ditSafe` (`pxor`), `.leakInputs` (`bsf`), and `.varTime` (`addsd`);
  5. `x86SyscallContract : SyscallContract X86Loc` matching Linux x86-64 syscall numbers;
  6. `x86V4Arch : V4Arch X86.SepProp` supporting both `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open ProofLib.V4
open AtomSep
open AtomSep.IPM

/-- Frozen ProofLib V4 contract version assertion. -/
theorem x86_v4_contract_version : ProofLib.V4.v4ContractVersion = "4.0.0" := rfl

/-! ## 1. `IpmLogic` Instance for Sealed `X86.SepProp` -/

/-- Architecture-neutral `IpmLogic` instance directly over sealed `X86.SepProp`. -/
@[reducible, default_instance low] instance x86IpmLogic : AtomSep.IPM.IpmLogic X86.SepProp where
  Entails := X86.Entails
  emp := X86.emp
  pure := X86.pure
  sepConj := X86.sepConj
  sepImp := X86.sepImp
  sepAnd := X86.sepAnd
  sepOr := X86.sepOr
  pers := X86.pers
  bupd := X86.bupd
  sepExistsT := fun Φ => X86.sepExists Φ
  sepForallT := fun Φ => X86.sepForall Φ
  Persistent := X86.SepPersistent
  ptsTo := X86.ptsTo
  ptsToUninit := X86.ptsToUninit
  entails_refl := X86.Entails.refl
  entails_trans := X86.Entails.trans
  entails_antisymm := X86.Entails.antisymm
  sepConj_assoc := X86.sepConj_assoc
  sepConj_comm := X86.sepConj_comm
  emp_sepConj := X86.emp_sepConj
  sepConj_mono := X86.sepConj_mono
  sepConj_elim_left := X86.sepConj_elim_left
  pure_true := X86.pure_true
  pure_intro := X86.pure_intro
  pure_elim := X86.pure_elim
  pure_sepConj_elim_left := X86.pure_sepConj_elim_left
  pure_sepConj_intro_left := X86.pure_sepConj_intro_left
  assert_pure_left := X86.assert_pure_left
  sepImp_intro := X86.sepImp_intro
  sepImp_elim := X86.sepImp_elim
  sepAnd_intro := X86.sepAnd_intro
  sepAnd_elim_left := X86.sepAnd_elim_left
  sepAnd_elim_right := X86.sepAnd_elim_right
  sepOr_intro_left := X86.sepOr_intro_left
  sepOr_intro_right := X86.sepOr_intro_right
  sepOr_elim := X86.sepOr_elim
  sepOr_sepConj_left := X86.sepOr_sepConj_left
  sepOr_sepConj_right := X86.sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => X86.sepExists_intro Φ x
  sepExistsT_elim := fun h => X86.sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => X86.sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => X86.sepForall_intro h
  sepForallT_elim := fun Φ x => X86.sepForall_elim Φ x
  pers_elim := X86.pers_elim
  pers_mono := X86.pers_mono
  pers_idem := X86.pers_idem
  pers_emp := X86.pers_emp
  pers_pure := X86.pers_pure
  pers_sepConj := X86.pers_sepConj
  pers_dup_box := X86.pers_dup_box
  pers_eq_self := fun P h => @X86.pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨X86.Entails.of_eq h.symm⟩
  bupd_intro := X86.bupd_intro
  bupd_mono := X86.bupd_mono
  bupd_idemp := X86.bupd_idemp
  bupd_frame_r := X86.bupd_frame_r
  bupd_sepConj := X86.bupd_sepConj
  ptsTo_nil := X86.ptsTo_nil
  ptsTo_append := X86.ptsTo_append
  ptsTo_length_le := X86.ptsTo_length_le
  ptsToUninit_zero := X86.ptsToUninit_zero
  ptsToUninit_add := X86.ptsToUninit_add
  ptsToUninit_length_le := X86.ptsToUninit_length_le
  vaLimit := X86.X86_USER_VA_LIMIT.toNat
  vaLimit_lt := X86.X86_USER_VA_LIMIT.isLt
  ptsTo_va_bound := X86.ptsTo_va_bound
  ptsToUninit_va_bound := X86.ptsToUninit_va_bound
  ptsTo_uninit_of_full := X86.ptsTo_to_uninit
  ptsTo_persist := fun addr dq bs =>
    match dq with
    | .own q => X86.ptsTo_persist addr q bs
    | .discarded => X86.bupd_intro (X86.ptsTo addr .discarded bs)
  ptsTo_discarded_pers := X86.sepPersistent_ptsTo_discarded

/-! ## 2. Architectural Locations (`X86Flag`, `X86Loc`) & State Accessors -/

/-- Modeled x86-64 status and direction flags (`RFLAGS`). -/
inductive X86Flag where
  | cf | pf | af | zf | sf | of | df
  deriving DecidableEq, Repr, Inhabited

instance : BEq X86Flag where
  beq
    | .cf, .cf | .pf, .pf | .af, .af | .zf, .zf | .sf, .sf | .of, .of | .df, .df => true
    | _, _ => false

/-- Architectural state locations for x86-64 V4 calling conventions and pure islands. -/
inductive X86Loc where
  | gpr (r : X86.Reg64)
  | xmm (x : X86.XmmReg)
  | flag (f : X86Flag)
  | ymmHi (x : X86.XmmReg)
  deriving DecidableEq, Repr, Inhabited

instance : BEq X86Loc where
  beq
    | .gpr a, .gpr b => a.toNat == b.toNat
    | .xmm a, .xmm b => a.toNat == b.toNat
    | .flag a, .flag b => a == b
    | .ymmHi a, .ymmHi b => a.toNat == b.toNat
    | _, _ => false

/-- Per-call runtime configuration for x86-64 V4 execution (`FS` TLS base, MXCSR, optional CPU feature profile). -/
structure X86CallCfg where
  tlsBase : BitVec 64 := 0#64
  mxcsr : BitVec 32 := X86.mxcsrDefault
  cpu : Option X86.CpuProfile := none
  deriving DecidableEq, Repr, Inhabited

/-- Read one architectural location from real `X86.State` into a V4 `Val`. -/
@[expose] def x86ReadLoc (s : X86.State) : X86Loc → Val
  | .gpr r => .int .w64 (s.readReg64 r)
  | .xmm x => .v128 (s.readXmm x)
  | .flag .cf => .bool s.rflags.cf
  | .flag .pf => .bool s.rflags.pf
  | .flag .af => .bool s.rflags.af
  | .flag .zf => .bool s.rflags.zf
  | .flag .sf => .bool s.rflags.sf
  | .flag .of => .bool s.rflags.of
  | .flag .df => .bool s.rflags.df
  | .ymmHi x => .v128 ((s.vecHi.getHi16 x).extractLsb' 0 128)

/-- Write one `(loc, val)` update into real `X86.State`. -/
@[expose] def x86WriteOneLoc (s : X86.State) (loc : X86Loc) (v : Val) : X86.State :=
  match loc with
  | .gpr r => s.writeReg64 r v.as64
  | .xmm x => s.writeXmm x v.as128
  | .flag .cf => s.setRFlags { s.rflags with cf := v.asBool }
  | .flag .pf => s.setRFlags { s.rflags with pf := v.asBool }
  | .flag .af => s.setRFlags { s.rflags with af := v.asBool }
  | .flag .zf => s.setRFlags { s.rflags with zf := v.asBool }
  | .flag .sf => s.setRFlags { s.rflags with sf := v.asBool }
  | .flag .of => s.setRFlags { s.rflags with of := v.asBool }
  | .flag .df => s.setRFlags { s.rflags with df := v.asBool }
  | .ymmHi x => { s with vecHi := s.vecHi.setHi16 x (v.as128.zeroExtend 384) }

/-- Apply an ordered list of architectural location updates to real `X86.State`. -/
@[expose] def x86WriteLocs (s : X86.State) (updates : List (X86Loc × Val)) : X86.State :=
  updates.foldl (fun st (l, v) => x86WriteOneLoc st l v) s

/-! ## 3. System V AMD64 Calling Convention Table (`x86CallConvTable`) -/

/-- Callee-saved GPRs in the System V AMD64 ABI (`rbx, rbp, r12..r15`). -/
@[expose] def x86PreservedLocs : List X86Loc :=
  [.gpr .rbx, .gpr .rbp, .gpr .r12, .gpr .r13, .gpr .r14, .gpr .r15]

/-- Calling convention IDs registered in `x86CallConvTable`. -/
@[expose] def ccSysv6 : CallConvId := 0
@[expose] def ccSysvSret : CallConvId := 1
@[expose] def ccSysv2 : CallConvId := 2
@[expose] def ccSysvVec1 : CallConvId := 3
@[expose] def ccRmwFlags : CallConvId := 4
@[expose] def ccFlagTriState : CallConvId := 5
@[expose] def ccDiv128 : CallConvId := 6
@[expose] def ccRepMovsq : CallConvId := 7

/-- Helper constructing a 16-byte-aligned System V AMD64 `CallConv` with `callerReturnSlot := true`. -/
@[expose] def mkX86Cc (argLocs retLocs : List X86Loc) (argTys retTys : List Ty) :
    CallConv X86Loc :=
  { argLocs, retLocs, preservedLocs := x86PreservedLocs, argTys, retTys,
    stackAlign := 16, callerReturnSlot := true }

/-- Registered x86-64 calling conventions (System V AMD64 C ABI, `sysv_sret`, and shape helpers). -/
@[expose] def x86CallConvs : List (CallConv X86Loc) :=
  [ -- cc = 0: System V AMD64 C ABI (`rdi..r9` → `rax`)
    mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
      (List.replicate 6 (.int .w64)) [.int .w64],
    -- cc = 1: System V AMD64 `sysv_sret` (`rdi` sret ptr + `rsi..r9` → `rax` sret ptr)
    mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
      (List.replicate 6 (.int .w64)) [.int .w64],
    -- cc = 2: 2-arg SysV helper (`rdi, rsi` → `rax`)
    mkX86Cc [.gpr .rdi, .gpr .rsi] [.gpr .rax] [.int .w64, .int .w64] [.int .w64],
    -- cc = 3: 1-arg 128-bit vector return (`rdi` → `xmm0`)
    mkX86Cc [.gpr .rdi] [.xmm .xmm0] [.int .w64] [.v128],
    -- cc = 4: RMW + exploded status flags (`rdi, rax` → `eax, cf, of, zf, sf, pf`)
    mkX86Cc [.gpr .rdi, .gpr .rax]
      [.gpr .rax, .flag .cf, .flag .of, .flag .zf, .flag .sf, .flag .pf]
      [.int .w64, .int .w64] [.int .w32, .bool, .bool, .bool, .bool, .bool],
    -- cc = 5: Flag tri-state helper (`rdi, rcx, cf` → `cf, of, zf`)
    mkX86Cc [.gpr .rdi, .gpr .rcx, .flag .cf] [.flag .cf, .flag .of, .flag .zf]
      [.int .w64, .int .w64, .bool] [.bool, .bool, .bool],
    -- cc = 6: 128-by-64 division (`rdx, rax, rcx` → `rax, rdx`)
    mkX86Cc [.gpr .rdx, .gpr .rax, .gpr .rcx] [.gpr .rax, .gpr .rdx]
      [.int .w64, .int .w64, .int .w64] [.int .w64, .int .w64],
    -- cc = 7: String-loop helper (`rdi, rsi, rcx` → `rax`)
    mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rcx] [.gpr .rax]
      [.int .w64, .int .w64, .int .w64] [.int .w64] ]

/-- System V AMD64 calling-convention table over `X86Loc`. -/
@[expose] def x86CallConvTable : CallConvTable X86Loc :=
  ⟨fun id => x86CallConvs[id]?⟩

private instance {Loc : Type} (cc : CallConv Loc) : Decidable cc.wf := by
  unfold CallConv.wf
  infer_instance

theorem x86CallConvs_wf : ∀ cc ∈ x86CallConvs, cc.wf := by
  decide

/-- Whole-table well-formedness of `x86CallConvTable`. -/
theorem x86CallConvTable_wf : x86CallConvTable.wf := by
  intro id cc h
  exact x86CallConvs_wf cc (List.mem_of_getElem? h)

/-! ## 4. Pure Island Specification (`x86IslandSpec`) Bound to Real `X86.Trusted` -/

/-- Pure-island `RawId` for constant-time 128-bit `pxor xmm, xmm` (`.ditSafe`). -/
@[expose] def rawPxor : RawId := 0

/-- Pure-island `RawId` for variable-latency 64-bit `bsf reg, reg` (`.pureUndef`, `.leakInputs`). -/
@[expose] def rawBsf64 : RawId := 1

/-- Pure-island `RawId` for scalar floating-point `addsd xmm, xmm` (`.varTime`, fail-closed). -/
@[expose] def rawAddsd : RawId := 2

/-- Pure-island `RawId`s for constant-time SSE2/SSSE3 integer SIMD and lane conversions (aligned
    1-to-1 with the canonical x86-64 `X86RawId` table). -/
@[expose] def rawSsePshufb     : RawId := 11
@[expose] def rawSsePand       : RawId := 12
@[expose] def rawSsePor        : RawId := 13
@[expose] def rawZext64ToV128  : RawId := 22
@[expose] def rawTruncV128To64 : RawId := 23
@[expose] def rawSsePandn      : RawId := 24
@[expose] def rawSsePcmpeqb    : RawId := 25
@[expose] def rawSsePcmpeqw    : RawId := 26
@[expose] def rawSsePcmpeqd    : RawId := 27
@[expose] def rawSsePcmpgtb    : RawId := 28
@[expose] def rawSsePcmpgtw    : RawId := 29
@[expose] def rawSsePcmpgtd    : RawId := 30
@[expose] def rawSsePmovmskb   : RawId := 31
@[expose] def rawSsePaddb      : RawId := 32
@[expose] def rawSsePaddw      : RawId := 33
@[expose] def rawSsePaddd      : RawId := 34
@[expose] def rawSsePaddq      : RawId := 35
@[expose] def rawSsePsubb      : RawId := 36
@[expose] def rawSsePsubw      : RawId := 37
@[expose] def rawSsePsubd      : RawId := 38
@[expose] def rawSsePsubq      : RawId := 39
@[expose] def rawSsePminub     : RawId := 40
@[expose] def rawSsePmaxub     : RawId := 41
@[expose] def rawSsePavgb      : RawId := 42
@[expose] def rawSsePunpcklbw  : RawId := 45
@[expose] def rawSsePunpckhbw  : RawId := 46
@[expose] def rawSsePunpcklwd  : RawId := 47
@[expose] def rawSsePunpckhwd  : RawId := 48
@[expose] def rawSsePunpckldq  : RawId := 49
@[expose] def rawSsePunpckhdq  : RawId := 50
@[expose] def rawSsePunpcklqdq : RawId := 51
@[expose] def rawSsePunpckhqdq : RawId := 52
@[expose] def rawSsePshufd     : RawId := 53
@[expose] def rawSsePshufhw    : RawId := 54
@[expose] def rawSsePshuflw    : RawId := 55
@[expose] def rawSsePslldq     : RawId := 56
@[expose] def rawSsePsrldq     : RawId := 57
@[expose] def rawSsePsllw      : RawId := 58
@[expose] def rawSsePslld      : RawId := 59
@[expose] def rawSsePsllq      : RawId := 60
@[expose] def rawSsePsrlw      : RawId := 61
@[expose] def rawSsePsrld      : RawId := 62
@[expose] def rawSsePsrlq      : RawId := 63
@[expose] def rawSsePsraw      : RawId := 64
@[expose] def rawSsePsrad      : RawId := 65

/-- Pure-island `RawId`s for register/memory-count SSE2 packed shifts (`.leakInputs`, aligned
    1-to-1 with `X86RawId::PslldqReg..=PsradReg`). -/
@[expose] def rawSsePslldqReg  : RawId := 99
@[expose] def rawSsePsrldqReg  : RawId := 100
@[expose] def rawSsePsllwReg   : RawId := 101
@[expose] def rawSsePslldReg   : RawId := 102
@[expose] def rawSsePsllqReg   : RawId := 103
@[expose] def rawSsePsrlwReg   : RawId := 104
@[expose] def rawSsePsrldReg   : RawId := 105
@[expose] def rawSsePsrlqReg   : RawId := 106
@[expose] def rawSsePsrawReg   : RawId := 107
@[expose] def rawSsePsradReg   : RawId := 108

/-- Pure-island `RawId`s for rotate-through-carry `RCL`/`RCR` (`.varTime`, fail-closed). -/
@[expose] def rawRcl           : RawId := 109
@[expose] def rawRcr           : RawId := 110

/-- Pure-island `RawId`s for constant-time SSE2-ext/SSSE3/AVX2 packed integer, blend, broadcast,
    permute, and test operations (`.ditSafe`, aligned 1-to-1 with `X86RawId::Pmulhuw..=AvxVptest256`). -/
@[expose] def rawSsePmulhuw    : RawId := 111
@[expose] def rawSsePmullw     : RawId := 112
@[expose] def rawSsePsubusb    : RawId := 113
@[expose] def rawSsePmaddubsw  : RawId := 114
@[expose] def rawSsePmaddwd    : RawId := 115
@[expose] def rawSsePblendw    : RawId := 116
@[expose] def rawSsePblendd    : RawId := 117
@[expose] def rawBroadcastB    : RawId := 118
@[expose] def rawBroadcastW    : RawId := 119
@[expose] def rawBroadcastD    : RawId := 120
@[expose] def rawAvxVpermd     : RawId := 121
@[expose] def rawAvxVpermq     : RawId := 122
@[expose] def rawAvxVptest256  : RawId := 123

/-- Static `(RawEffect × RawTiming × List Ty)` metadata table covering all three `RawTiming` classes
    plus constant-time SSE2/SSSE3/AVX2 integer SIMD, `.leakInputs` register-count SSE shifts, and
    `.varTime` `RCL`/`RCR` islands. -/
@[expose] def x86RawTable : RawId → Option (RawEffect × RawTiming × List Ty)
  | 0 | 11 | 12 | 13 | 22 | 24
  | 25 | 26 | 27 | 28 | 29 | 30
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 40 | 41 | 42
  | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52
  | 53 | 54 | 55
  | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65
  | 111 | 112 | 113 | 114 | 115 | 116 | 117 | 118 | 119 | 120 =>
      some (.pureDet, .ditSafe, [.v128])
  | 23 | 31 => some (.pureDet, .ditSafe, [.int .w64])
  | 121 | 122 => some (.pureDet, .ditSafe, [.v128, .v128])
  | 123 => some (.pureDet, .ditSafe, [.bool, .bool])
  | 1 => some (.pureUndef, .leakInputs, [.int .w64, .bool, .bool, .bool, .bool, .bool, .bool])
  | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 =>
      some (.pureDet, .leakInputs, [.v128])
  | 2 => some (.pureDet, .varTime, [.v128])
  | 109 | 110 => some (.pureUndef, .varTime, [.int .w64, .bool, .bool])
  | _ => none

/-- Pure-island eligibility predicate excluding stack pointer (`rsp`) and direction flag (`df`). -/
@[expose] def x86EligibleLoc : X86Loc → Bool
  | .gpr .rsp => false
  | .gpr _ => true
  | .xmm _ => true
  | .flag .df => false
  | .flag _ => true
  | .ymmHi _ => true

/-- Pure-island eligibility check across a list of `X86Loc` locations. -/
@[expose] def x86EligibleLocs (locs : List X86Loc) : Bool :=
  locs.all x86EligibleLoc

/-- Pure-island classifier over real `X86.Instr`. -/
@[expose] def x86Classify : X86.Instr → Option (RawId × List X86Loc × List X86Loc)
  | .sseBitwise .pxor dst (.xmm src) =>
      some (rawPxor, [.xmm dst, .xmm src], [.xmm dst])
  | .bsf .Q64 dst (.reg src) =>
      if dst != .rsp && src != .rsp then
        some (rawBsf64, [.gpr dst, .gpr src],
          [.gpr dst, .flag .zf, .flag .cf, .flag .pf, .flag .af, .flag .sf, .flag .of])
      else none
  | .sseFpBin .add .f64 dst (.xmm src) =>
      some (rawAddsd, [.xmm dst, .xmm src], [.xmm dst])
  | _ => none

/-- Pure input-output relation matching real `X86.execInstPure` for all three island classes. -/
@[expose] def x86RawRel (cfg : X86CallCfg) (r : RawId) (ins outs : List Val) : Prop :=
  match r with
  | 0 =>
      outs = [.v128 ((argAt ins 0).as128 ^^^ (argAt ins 1).as128)]
  | 1 =>
      let oldDst := (argAt ins 0).as64
      let srcVal := (argAt ins 1).as64
      ∃ cf' pf' af' sf' of' : Bool,
        match X86.lowestSetBitAux srcVal 64 64 with
        | none =>
            outs = [.int .w64 oldDst, .bool true,
              .bool cf', .bool pf', .bool af', .bool sf', .bool of']
        | some idx =>
            outs = [.int .w64 (BitVec.ofNat 64 idx), .bool false,
              .bool cf', .bool pf', .bool af', .bool sf', .bool of']
  | 2 =>
      let old := (argAt ins 0).as128
      let a := old.extractLsb' 0 64
      let b := (argAt ins 1).as128.extractLsb' 0 64
      let (res, _) := X86.addsd a b (X86.FpRoundMode.ofMxcsr cfg.mxcsr)
      outs = [.v128 (X86.mergeLow64 old res)]
  | 11 => outs = [.v128 (X86.computePackedIntExt .pshufb (argAt ins 0).as128 (argAt ins 1).as128)]
  | 12 => outs = [.v128 ((argAt ins 0).as128 &&& (argAt ins 1).as128)]
  | 13 => outs = [.v128 ((argAt ins 0).as128 ||| (argAt ins 1).as128)]
  | 22 => outs = [.v128 ((argAt ins 0).as64.zeroExtend 128)]
  | 23 => outs = [.int .w64 ((argAt ins 0).as128.extractLsb' 0 64)]
  | 24 => outs = [.v128 ((~~~(argAt ins 0).as128) &&& (argAt ins 1).as128)]
  | 25 => outs = [.v128 (X86.computePackedInt (.pcmpeq .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 26 => outs = [.v128 (X86.computePackedInt (.pcmpeq .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 27 => outs = [.v128 (X86.computePackedInt (.pcmpeq .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 28 => outs = [.v128 (X86.computePackedInt (.pcmpgt .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 29 => outs = [.v128 (X86.computePackedInt (.pcmpgt .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 30 => outs = [.v128 (X86.computePackedInt (.pcmpgt .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 31 => outs = [.int .w64 (X86.computePmovmskbAux (argAt ins 0).as128 16 0#64)]
  | 32 => outs = [.v128 (X86.computePackedInt (.padd .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 33 => outs = [.v128 (X86.computePackedInt (.padd .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 34 => outs = [.v128 (X86.computePackedInt (.padd .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 35 => outs = [.v128 (X86.computePackedInt (.padd .q64) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 36 => outs = [.v128 (X86.computePackedInt (.psub .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 37 => outs = [.v128 (X86.computePackedInt (.psub .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 38 => outs = [.v128 (X86.computePackedInt (.psub .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 39 => outs = [.v128 (X86.computePackedInt (.psub .q64) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 40 => outs = [.v128 (X86.computePackedInt .pminub (argAt ins 0).as128 (argAt ins 1).as128)]
  | 41 => outs = [.v128 (X86.computePackedInt .pmaxub (argAt ins 0).as128 (argAt ins 1).as128)]
  | 42 => outs = [.v128 (X86.computePackedInt .pavgb (argAt ins 0).as128 (argAt ins 1).as128)]
  | 45 => outs = [.v128 (X86.computePackedInt (.punpckl .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 46 => outs = [.v128 (X86.computePackedInt (.punpckh .b8) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 47 => outs = [.v128 (X86.computePackedInt (.punpckl .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 48 => outs = [.v128 (X86.computePackedInt (.punpckh .w16) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 49 => outs = [.v128 (X86.computePackedInt (.punpckl .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 50 => outs = [.v128 (X86.computePackedInt (.punpckh .d32) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 51 => outs = [.v128 (X86.computePackedInt (.punpckl .q64) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 52 => outs = [.v128 (X86.computePackedInt (.punpckh .q64) (argAt ins 0).as128 (argAt ins 1).as128)]
  | 53 => outs = [.v128 (X86.computeSseShuffle .pshufd (argAt ins 0).as128 ((argAt ins 1).asInt .w8))]
  | 54 => outs = [.v128 (X86.computeSseShuffle .pshufhw (argAt ins 0).as128 ((argAt ins 1).asInt .w8))]
  | 55 => outs = [.v128 (X86.computeSseShuffle .pshuflw (argAt ins 0).as128 ((argAt ins 1).asInt .w8))]
  | 56 => outs = [.v128 (X86.computeSseShift .pslldq (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 57 => outs = [.v128 (X86.computeSseShift .psrldq (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 58 => outs = [.v128 (X86.computeSseShift (.psll .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 59 => outs = [.v128 (X86.computeSseShift (.psll .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 60 => outs = [.v128 (X86.computeSseShift (.psll .q64) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 61 => outs = [.v128 (X86.computeSseShift (.psrl .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 62 => outs = [.v128 (X86.computeSseShift (.psrl .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 63 => outs = [.v128 (X86.computeSseShift (.psrl .q64) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 64 => outs = [.v128 (X86.computeSseShift (.psra .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 65 => outs = [.v128 (X86.computeSseShift (.psra .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 99 => outs = [.v128 (X86.computeSseShift .pslldq (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 100 => outs = [.v128 (X86.computeSseShift .psrldq (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 101 => outs = [.v128 (X86.computeSseShift (.psll .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 102 => outs = [.v128 (X86.computeSseShift (.psll .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 103 => outs = [.v128 (X86.computeSseShift (.psll .q64) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 104 => outs = [.v128 (X86.computeSseShift (.psrl .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 105 => outs = [.v128 (X86.computeSseShift (.psrl .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 106 => outs = [.v128 (X86.computeSseShift (.psrl .q64) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 107 => outs = [.v128 (X86.computeSseShift (.psra .w16) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 108 => outs = [.v128 (X86.computeSseShift (.psra .d32) (argAt ins 0).as128 (argAt ins 1).as64.toNat)]
  | 109 =>
      let lhs := (argAt ins 0).as64
      let cnt := (argAt ins 1).as64.toNat
      let cf0 := (argAt ins 2).asBool
      let of0 := (argAt ins 3).asBool
      let w := ((argAt ins 4).asInt .w8).toNat
      let mask : BitVec 64 := if w == 64 then 0xffffffffffffffff#64 else (1#64 <<< w) - 1#64
      let eff := if w == 8 then cnt % 9 else if w == 16 then cnt % 17 else cnt
      let (res, cf') := X86.rclStep w mask eff (lhs &&& mask) cf0
      ∃ of' : Bool,
        (cnt == 0 → of' = of0) ∧
        (cnt == 1 → of' = (res.getLsbD (w - 1) != cf')) ∧
        outs = [.int .w64 res, .bool cf', .bool of']
  | 110 =>
      let lhs := (argAt ins 0).as64
      let cnt := (argAt ins 1).as64.toNat
      let cf0 := (argAt ins 2).asBool
      let of0 := (argAt ins 3).asBool
      let w := ((argAt ins 4).asInt .w8).toNat
      let mask : BitVec 64 := if w == 64 then 0xffffffffffffffff#64 else (1#64 <<< w) - 1#64
      let eff := if w == 8 then cnt % 9 else if w == 16 then cnt % 17 else cnt
      let (res, cf') := X86.rcrStep w mask eff (lhs &&& mask) cf0
      ∃ of' : Bool,
        (cnt == 0 → of' = of0) ∧
        (cnt == 1 → of' = (res.getLsbD (w - 1) != res.getLsbD (w - 2))) ∧
        outs = [.int .w64 res, .bool cf', .bool of']
  | 111 => outs = [.v128 (X86.computePackedIntExt .pmulhuw (argAt ins 0).as128 (argAt ins 1).as128)]
  | 112 => outs = [.v128 (X86.computePackedIntExt .pmullw (argAt ins 0).as128 (argAt ins 1).as128)]
  | 113 => outs = [.v128 (X86.computePackedIntExt .psubusb (argAt ins 0).as128 (argAt ins 1).as128)]
  | 114 => outs = [.v128 (X86.computePackedIntExt .pmaddubsw (argAt ins 0).as128 (argAt ins 1).as128)]
  | 115 => outs = [.v128 (X86.computePackedIntExt .pmaddwd (argAt ins 0).as128 (argAt ins 1).as128)]
  | 116 => outs = [.v128 (X86.computeBlendImm128 .pblendw (argAt ins 0).as128 (argAt ins 1).as128 ((argAt ins 2).as64.truncate 8))]
  | 117 => outs = [.v128 (X86.computeBlendImm128 .blendps (argAt ins 0).as128 (argAt ins 1).as128 ((argAt ins 2).as64.truncate 8))]
  | 118 => outs = [.v128 (X86.packLanes 8 (fun _ => (argAt ins 0).as64.truncate 8) 16 0#128)]
  | 119 => outs = [.v128 (X86.packLanes 16 (fun _ => (argAt ins 0).as64.truncate 16) 8 0#128)]
  | 120 => outs = [.v128 (X86.packLanes 32 (fun _ => (argAt ins 0).as64.truncate 32) 4 0#128)]
  | 121 =>
      let a : BitVec 256 := (argAt ins 1).as128 ++ (argAt ins 0).as128
      let b : BitVec 256 := (argAt ins 3).as128 ++ (argAt ins 2).as128
      let res : BitVec 256 := X86.packLanes256 32 (fun i =>
        let idx := (X86.ymmLane a 32 i &&& 7#32).toNat
        X86.ymmLane b 32 idx) 8 0#256
      outs = [.v128 (res.extractLsb' 0 128), .v128 (res.extractLsb' 128 128)]
  | 122 =>
      let b : BitVec 256 := (argAt ins 1).as128 ++ (argAt ins 0).as128
      let imm : BitVec 8 := (argAt ins 2).as64.truncate 8
      let res : BitVec 256 := X86.packLanes256 64 (fun i =>
        let idx := ((imm >>> (2 * i)) &&& 3#8).toNat
        X86.ymmLane b 64 idx) 4 0#256
      outs = [.v128 (res.extractLsb' 0 128), .v128 (res.extractLsb' 128 128)]
  | 123 =>
      let a : BitVec 256 := (argAt ins 1).as128 ++ (argAt ins 0).as128
      let b : BitVec 256 := (argAt ins 3).as128 ++ (argAt ins 2).as128
      outs = [.bool ((a &&& b) == 0#256), .bool (((~~~a) &&& b) == 0#256)]
  | _ => False

/-- Typing soundness of `x86RawRel` against `x86RawTable` for every registered `RawId`. -/
theorem x86RawRel_tys_of_table (cfg : X86CallCfg) (r : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (hTbl : x86RawTable r = some (eff, timing, retTys))
    (hRel : x86RawRel cfg r ins outs) :
    outs.map Val.ty = retTys := by
  unfold x86RawTable at hTbl
  split at hTbl <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hTbl
  all_goals
    rcases hTbl with ⟨_, _, rfl⟩
    simp only [x86RawRel] at hRel
    first
      | (subst hRel; rfl)
      | (rcases hRel with ⟨cf', pf', af', sf', of', hOut⟩;
         cases h : X86.lowestSetBitAux (argAt ins 1).as64 64 64 <;>
           (simp only [h] at hOut; subst hOut; rfl))
      | (rcases hRel with ⟨_, _, _, hOut⟩; subst hOut; rfl)

/-- Data-plane single-instruction step relation bound directly to real `X86.execInstPure` and
    `X86.instEffects` under `.classicCt` timing and preserved `mxcsr`. -/
@[expose] def x86Step (cfg : X86CallCfg) (insn : X86.Instr) (s s' : X86.State)
    (effs : List (AsmCore.Effect X86.X86DivW)) : Prop :=
  s.mxcsr = cfg.mxcsr ∧
  X86.mxcsrModeSupported s.mxcsr = true ∧
  s'.mxcsr = s.mxcsr ∧
  (X86.execInstPure insn 0 s).Agrees s' ∧
  effs = .pc s.rip :: X86.instEffects s s' insn 0

private theorem regFile_eq_of_agreeExceptMask_zero {rf1 rf2 : X86.RegFile}
    (h : X86.RegFile.agreeExceptMask 0#16 0#16 rf1 rf2) : rf2 = rf1 := by
  have h' := X86.RegFile.agreeExcept_of_agreeExceptMask_zero h
  have h0 : ∀ r : X86.Reg64, rf2.get r = rf1.get r := fun r => (h' r (by simp)).symm
  exact X86.RegFile.ext (h0 .rax) (h0 .rcx) (h0 .rdx) (h0 .rbx) (h0 .rsp) (h0 .rbp) (h0 .rsi)
    (h0 .rdi) (h0 .r8) (h0 .r9) (h0 .r10) (h0 .r11) (h0 .r12) (h0 .r13) (h0 .r14) (h0 .r15)

private theorem rflags_eq_of_agreeExcept_none {f1 f2 : X86.RFlags}
    (h : X86.RFlags.agreeExcept X86.RFlagsMask.none f1 f2) : f2 = f1 := by
  rcases h with ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩
  exact X86.RFlags.ext (hcf rfl).symm (hpf rfl).symm (haf rfl).symm
    (hzf rfl).symm (hsf rfl).symm (hof rfl).symm hdf.symm

private theorem regFile_set_get_self (rf : X86.RegFile) (r : X86.Reg64) :
    rf.set r (rf.get r) = rf := by
  cases r <;> rfl

private theorem x86WriteLocs_bsf_eq {s s' : X86.State} {dst : X86.Reg64} {v : BitVec 64} {zfVal : Bool}
    (hRegs : s'.regs = s.regs.set dst v) (hXmms : s'.xmms = s.xmms)
    (hVecHi : s'.vecHi = s.vecHi) (hKmasks : s'.kmasks = s.kmasks) (hRip : s'.rip = s.rip)
    (hZf : s'.rflags.zf = zfVal) (hDf : s'.rflags.df = s.rflags.df)
    (hMx : s'.mxcsr = s.mxcsr) (hFs : s'.fsBase = s.fsBase) (hGs : s'.gsBase = s.gsBase)
    (hMem : s'.mem = s.mem) (hSt : s'.status = s.status) (hCpu : s'.cpu = s.cpu)
    (hOs : s'.os = s.os) :
    s' = x86WriteLocs s
      ([.gpr dst, .flag .zf, .flag .cf, .flag .pf, .flag .af, .flag .sf, .flag .of].zip
        [.int .w64 v, .bool zfVal, .bool s'.rflags.cf, .bool s'.rflags.pf,
         .bool s'.rflags.af, .bool s'.rflags.sf, .bool s'.rflags.of]) := by
  apply X86.CpuState.ext <;> first
    | assumption
    | (apply X86.RFlags.ext <;>
        simp [x86WriteLocs, x86WriteOneLoc, X86.CpuState.setRFlags, X86.CpuState.writeReg64, hZf, hDf])

/-- Complete zero-`sorry` `IsaIslandSpec` over real `X86.Instr`, `X86.State`, and `X86.X86DivW`. -/
@[expose] def x86IslandSpec :
    IsaIslandSpec X86.Instr X86.State X86CallCfg X86Loc X86.X86DivW where
  table := x86RawTable
  classify := x86Classify
  rawRel := x86RawRel
  rawRel_len := by
    intro cfg r ins outs hRel
    unfold x86RawRel at hRel
    split at hRel
    · subst hRel; rfl
    · rcases hRel with ⟨cf', pf', af', sf', of', hOut⟩
      cases h : X86.lowestSetBitAux (argAt ins 1).as64 64 64 <;>
        (simp only [h] at hOut; subst hOut; rfl)
    all_goals first
      | (subst hRel; rfl)
      | (rcases hRel with ⟨_, _, _, hOut⟩; subst hOut; rfl)
      | exact False.elim hRel
  eligibleLocs := x86EligibleLocs
  readLoc := x86ReadLoc
  writeLocs := x86WriteLocs
  step := x86Step
  classify_eligible := by
    intro insn r inLocs outLocs hCls
    unfold x86Classify at hCls
    split at hCls
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rename_i dst src
      split at hCls
      · rename_i hCond
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        cases dst <;> cases src <;> revert hCond <;> decide
      · cases hCls
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · cases hCls
  classify_table := by
    intro insn r inLocs outLocs hCls
    unfold x86Classify at hCls
    split at hCls
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩; exact ⟨.pureDet, .ditSafe, [.v128], rfl, rfl⟩
    · split at hCls
      · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        exact ⟨.pureUndef, .leakInputs,
          [.int .w64, .bool, .bool, .bool, .bool, .bool, .bool], rfl, rfl⟩
      · cases hCls
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩; exact ⟨.pureDet, .varTime, [.v128], rfl, rfl⟩
    · cases hCls
  classify_sound := by
    intro cfg insn r inLocs outLocs s s' effs hCls hStep
    rcases hStep with ⟨hMxCfg, hMxSup, hMxPres, hAgree, hEffs⟩
    unfold x86Classify at hCls
    split at hCls
    · rename_i dst srcXmm
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      dsimp only [X86.execInstPure, X86.execInstWithSvc] at hAgree
      simp only [X86.evalSseBitwise,
        X86.readXmmRm128, X86.EvalResult.pure, X86.EvalResult.Agrees,
        X86.CpuState.writeXmm, X86.CpuState.setRip, BitVec.add_zero] at hAgree
      rcases hAgree with ⟨hRegs, hXmms, hVecHi, hKmasks, hRip, hFlags, hMx, hFs, hGs, hMem, hSt, hCpu, hOs⟩
      refine ⟨[.v128 (s.readXmm dst ^^^ s.readXmm srcXmm)], ?_, ?_, ?_⟩
      · simp [rawPxor, x86RawRel, x86ReadLoc, argAt, Val.as128]
      · apply X86.CpuState.ext <;> first
          | exact regFile_eq_of_agreeExceptMask_zero hRegs
          | exact rflags_eq_of_agreeExcept_none hFlags
          | assumption
      · intro _ e he
        rw [hEffs] at he
        unfold X86.instEffects X86.instEffectsBase X86.xmmReadEff X86.classicCtLeakVals at he
        dsimp only [] at he
        rw [List.mem_singleton] at he
        subst he; trivial
    · rename_i dst srcReg
      split at hCls
      · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl⟩
        dsimp only [X86.execInstPure, X86.execInstWithSvc] at hAgree
        simp only [X86.evalBitScan,
          X86.readRmOperand, X86.OpSize.bits, Bool.false_eq_true, ↓reduceIte,
          X86.CpuState.readRegSize] at hAgree
        cases hScan : X86.lowestSetBitAux (s.readReg64 srcReg) 64 64 with
        | none =>
            rw [hScan] at hAgree
            simp only [X86.EvalResult.Agrees, X86.CpuState.setRFlags, X86.CpuState.setRip,
              BitVec.add_zero] at hAgree
            rcases hAgree with ⟨hRegs, hXmms, hVecHi, hKmasks, hRip, hFlags, hMx, hFs, hGs, hMem, hSt, hCpu, hOs⟩
            refine ⟨[.int .w64 (s.readReg64 dst), .bool true,
                .bool s'.rflags.cf, .bool s'.rflags.pf, .bool s'.rflags.af,
                .bool s'.rflags.sf, .bool s'.rflags.of], ?_, ?_, ?_⟩
            · refine ⟨s'.rflags.cf, s'.rflags.pf, s'.rflags.af, s'.rflags.sf, s'.rflags.of, ?_⟩
              simp [x86ReadLoc, argAt, Val.as64, hScan]
            · exact x86WriteLocs_bsf_eq
                ((regFile_eq_of_agreeExceptMask_zero hRegs).trans (regFile_set_get_self s.regs dst).symm)
                hXmms hVecHi hKmasks hRip (hFlags.2.2.2.1 rfl).symm hFlags.2.2.2.2.2.2.symm
                hMx hFs hGs hMem hSt hCpu hOs
            · intro hDitTiming; simp [rawTiming?, x86RawTable, rawBsf64] at hDitTiming
        | some idx =>
            rw [hScan] at hAgree
            simp only [X86.EvalResult.Agrees, X86.CpuState.writeRegSize, X86.CpuState.writeReg64,
              X86.CpuState.setRFlags, X86.CpuState.setRip, BitVec.add_zero] at hAgree
            rcases hAgree with ⟨hRegs, hXmms, hVecHi, hKmasks, hRip, hFlags, hMx, hFs, hGs, hMem, hSt, hCpu, hOs⟩
            refine ⟨[.int .w64 (BitVec.ofNat 64 idx), .bool false,
                .bool s'.rflags.cf, .bool s'.rflags.pf, .bool s'.rflags.af,
                .bool s'.rflags.sf, .bool s'.rflags.of], ?_, ?_, ?_⟩
            · refine ⟨s'.rflags.cf, s'.rflags.pf, s'.rflags.af, s'.rflags.sf, s'.rflags.of, ?_⟩
              simp [x86ReadLoc, argAt, Val.as64, hScan]
            · exact x86WriteLocs_bsf_eq (regFile_eq_of_agreeExceptMask_zero hRegs)
                hXmms hVecHi hKmasks hRip (hFlags.2.2.2.1 rfl).symm hFlags.2.2.2.2.2.2.symm
                hMx hFs hGs hMem hSt hCpu hOs
            · intro hDitTiming; simp [rawTiming?, x86RawTable, rawBsf64] at hDitTiming
      · cases hCls
    · rename_i dst srcXmm
      simp only [Option.some.injEq, Prod.mk.injEq] at hCls
      rcases hCls with ⟨rfl, rfl, rfl⟩
      dsimp only [X86.execInstPure, X86.execInstWithSvc] at hAgree
      simp only [X86.evalSseFpBin, hMxSup, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        X86.readXmmRm64, X86.EvalResult.pure, X86.EvalResult.Agrees,
        X86.CpuState.writeXmm, X86.CpuState.setMxcsr, X86.CpuState.setRip,
        BitVec.add_zero] at hAgree
      rcases hAgree with ⟨hRegs, hXmms, hVecHi, hKmasks, hRip, hFlags, _hMx, hFs, hGs, hMem, hSt, hCpu, hOs⟩
      let a := (s.readXmm dst).extractLsb' 0 64
      let b := (s.readXmm srcXmm).extractLsb' 0 64
      let res := (X86.addsd a b (X86.FpRoundMode.ofMxcsr cfg.mxcsr)).1
      refine ⟨[.v128 (X86.mergeLow64 (s.readXmm dst) res)], ?_, ?_, ?_⟩
      · simp [rawAddsd, x86RawRel, x86ReadLoc, argAt, Val.as128, a, b, res]
      · apply X86.CpuState.ext <;> first
          | exact regFile_eq_of_agreeExceptMask_zero hRegs
          | (change s'.xmms = s.xmms.set dst (X86.mergeLow64 (s.readXmm dst) res);
             simpa only [hMxCfg, a, b, res] using hXmms)
          | exact rflags_eq_of_agreeExcept_none hFlags
          | exact hMxPres
          | assumption
      · intro hDitTiming; simp [rawTiming?, x86RawTable, rawAddsd] at hDitTiming
    · cases hCls

/-- A `.ditSafe` `pxor xmm, xmm` step produces a constant-time-safe trace via `ditSafe_ctTrace?`. -/
theorem x86Pxor_ditSafe_ctTrace?
    (cfg : X86CallCfg) (dst src : X86.XmmReg) (s s' : X86.State)
    (effs : List (AsmCore.Effect X86.X86DivW))
    (hStep : x86IslandSpec.step cfg (.sseBitwise .pxor dst (.xmm src)) s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  x86IslandSpec.ditSafe_ctTrace?
    (r := rawPxor) (inLocs := [.xmm dst, .xmm src]) (outLocs := [.xmm dst])
    rfl hStep rfl

/-! ## 5. Whitelisted Linux x86-64 Syscall Contract (`x86SyscallContract`) -/

/-- Linux x86-64 syscall whitelist mapping `X86/Trusted/Syscalls/Include/Uapi.lean` numbers to
    the 28 allowed `SyscallId`s (excluding `clone=56`, `vfork=58`, `execve=59`, `rt_sigreturn=15`,
    and `arch_prctl=158`). -/
@[expose] def x86SyscallWhitelist (nr : BitVec 64) : Option SyscallId :=
  match nr.toNat with
  | 0 => some .read        | 1 => some .write       | 3 => some .close
  | 5 => some .fstat       | 8 => some .lseek       | 9 => some .mmap
  | 10 => some .mprotect   | 11 => some .munmap     | 12 => some .brk
  | 13 => some .rtSigaction | 14 => some .rtSigprocmask | 17 => some .pread64
  | 19 => some .readv      | 20 => some .writev     | 25 => some .mremap
  | 28 => some .madvise    | 39 => some .getpid     | 60 => some .exit
  | 131 => some .sigaltstack | 186 => some .gettid  | 202 => some .futex
  | 204 => some .schedGetaffinity | 218 => some .setTidAddress | 228 => some .clockGettime
  | 231 => some .exitGroup | 257 => some .openat    | 271 => some .ppoll
  | 318 => some .getrandom | _ => none

/-- Five-part Linux x86-64 syscall contract (`rdi,rsi,rdx,r10,r8,r9` → `rax`, killing `rcx,r11`). -/
@[expose] def x86SyscallContract : SyscallContract X86Loc where
  whitelist := x86SyscallWhitelist
  argLocs := [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .r10, .gpr .r8, .gpr .r9]
  retLoc := .gpr .rax
  killedLocs := [.gpr .rcx, .gpr .r11]
  preservesTlsBase := true

theorem x86Syscall_rejects_clone : x86SyscallContract.whitelist 56#64 = none := rfl
theorem x86Syscall_rejects_vfork : x86SyscallContract.whitelist 58#64 = none := rfl
theorem x86Syscall_rejects_execve : x86SyscallContract.whitelist 59#64 = none := rfl
theorem x86Syscall_rejects_rtSigreturn : x86SyscallContract.whitelist 15#64 = none := rfl
theorem x86Syscall_rejects_archPrctl : x86SyscallContract.whitelist X86.__NR_arch_prctl = none := rfl

/-! ## 5b. CPS Trace-Advancing CT Leakage (`x86EmitLeakTraced`, `x86EmitLeak`) -/

/-- Map V4 scalar division width `W` to real `X86.X86DivW`. -/
@[expose] def x86DivWOf : W → X86.X86DivW
  | .w8 => .b8
  | .w16 => .w16
  | .w32 => .d32
  | .w64 => .q64 0#64

/-- Flatten a V4 `Val` into its 64-bit word representation for `.nonDit` leakage recording. -/
@[expose] def x86ValToWord64s : Val → List (BitVec 64)
  | .int _ v => [v.zeroExtend 64]
  | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
  | .bool b => [if b then 1#64 else 0#64]

/-- Dynamic concrete effects for `.leakInputs` x86-64 islands (shared between CPS
    `x86LeakToEffects?` and `x86L0Machine.translateLeak`):
    - `rawBsf64` emits `.nonDit [srcVal]` matching `X86.instEffects` for `.bsf .Q64 dst (.reg src)`
      (never leaking secret `oldDst`).
    - `rawSsePslldqReg..rawSsePsradReg` (`99..=108`) emit `.nonDit [cnt64]` matching
      `X86.instEffects` for `.sseShiftReg` (where `ins[1]` is the low 64-bit shift count, never
      leaking secret 128-bit shifted lanes).
    - Conservative fallback for any other `RawId`: `.nonDit (ins.flatMap x86ValToWord64s)`
      (never silently drops effects to `[]`). -/
@[expose] def x86RawInputsEffs (id : RawId) (ins : List Val) : List X86.Effect :=
  if id == rawBsf64 || (rawSsePslldqReg ≤ id && id ≤ rawSsePsradReg) then
    [.nonDit [(argAt ins 1).as64]]
  else
    [.nonDit (ins.flatMap x86ValToWord64s)]

/-- Map every CT-trackable V4 `LeakEvent` to its x86-64 `X86.Effect` list (`none` for
    fail-closed `.rawVarTime _`). -/
@[expose] def x86LeakToEffects? : LeakEvent → Option (List X86.Effect)
  | .blockEntry blk => some [.pc (BitVec.ofNat 64 blk)]
  | .branch blk taken => some [.pc (BitVec.ofNat 64 blk), .pc (if taken then 1#64 else 0#64)]
  | .switchArm blk idx => some [.pc (BitVec.ofNat 64 blk), .pc (BitVec.ofNat 64 idx)]
  | .memRead addr w => some [.memRead addr w.bytes]
  | .memWrite addr w => some [.memWrite addr w.bytes]
  | .divOp w signed lhs rhs => some [.divOp (x86DivWOf w) signed lhs rhs]
  | .indTarget addr => some [.pc addr]
  | .rawInputs id ins => some (x86RawInputsEffs id ins)
  | .rawVarTime _ => none
  | .syscallObs nr args => some [.svcObs nr args]

/-- `x86LeakToEffects? ev` succeeds iff `ev` is CT-trackable (`ev.preservesCT`). -/
theorem x86LeakToEffects?_isSome_iff_preservesCT (ev : LeakEvent) :
    (x86LeakToEffects? ev).isSome ↔ ev.preservesCT := by
  cases ev <;> simp [x86LeakToEffects?, LeakEvent.preservesCT, LeakEvent.isVarTime]

/-- Number of memory-access bytes charged by a V4 `LeakEvent`. -/
@[expose] def x86LeakMemBytes : LeakEvent → Nat
  | .memRead _ w => w.bytes
  | .memWrite _ w => w.bytes
  | _ => 0

/-- CPS trace-advancing constant-time leakage transformer for x86-64 in `LeakModel.traced` mode
    (under `.classicCt`, with no hardware `DIT` bit):
    - `.rawVarTime _` fails closed (`X86.pure False`).
    - Every CT-trackable event `ev` projects via `x86LeakToEffects? ev = some effs`, consumes
      `X86.memCredits (x86LeakMemBytes ev)`, and atomically advances exclusive `X86.ctTraceOwn ct`
      to `X86.ctTraceOwn (ct ++ effs)` before entering continuation `k`. -/
@[expose] def x86EmitLeakTraced (ev : LeakEvent) (k : X86.SepProp) : X86.SepProp :=
  match x86LeakToEffects? ev with
  | none => X86.pure False
  | some effs =>
      X86.sepConj (X86.memCredits (x86LeakMemBytes ev))
        (X86.sepExists fun ct : List X86.Effect =>
          X86.sepConj (X86.ctTraceOwn ct) (X86.sepImp (X86.ctTraceOwn (ct ++ effs)) k))

/-- Monotonicity of `x86EmitLeakTraced` in continuation `k`. -/
theorem x86EmitLeakTraced_mono (ev : LeakEvent) (k1 k2 : X86.SepProp)
    (hk : X86.Entails k1 k2) :
    X86.Entails (x86EmitLeakTraced ev k1) (x86EmitLeakTraced ev k2) := by
  unfold x86EmitLeakTraced
  cases hEff : x86LeakToEffects? ev with
  | none => exact X86.Entails.refl _
  | some effs =>
      refine X86.sepConj_mono_right _ (X86.sepExists_elim fun ct => ?_)
      refine X86.Entails.trans ?_
        (X86.sepExists_intro
          (fun ct' => X86.sepConj (X86.ctTraceOwn ct') (X86.sepImp (X86.ctTraceOwn (ct' ++ effs)) k2)) ct)
      exact X86.sepConj_mono_right _ (X86.sepImp_mono (X86.Entails.refl _) hk)

/-- Left separation-logic framing of `x86EmitLeakTraced`. -/
theorem x86EmitLeakTraced_frame (ev : LeakEvent) (R k : X86.SepProp) :
    X86.Entails (X86.sepConj R (x86EmitLeakTraced ev k))
      (x86EmitLeakTraced ev (X86.sepConj R k)) := by
  unfold x86EmitLeakTraced
  cases hEff : x86LeakToEffects? ev with
  | none => exact X86.sepConj_elim_right R _
  | some effs =>
      rw [X86.sepConj_left_comm R (X86.memCredits (x86LeakMemBytes ev))]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepConj_comm R, X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun ct => ?_
      refine X86.Entails.trans ?_
        (X86.sepExists_intro
          (fun ct' => X86.sepConj (X86.ctTraceOwn ct')
            (X86.sepImp (X86.ctTraceOwn (ct' ++ effs)) (X86.sepConj R k))) ct)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
      rw [X86.sepConj_comm (X86.sepImp (X86.ctTraceOwn (ct ++ effs)) k) R, X86.sepConj_assoc R]
      exact X86.sepConj_mono_right R (X86.sepImp_elim (X86.Entails.refl _))

@[simp] theorem x86EmitLeakTraced_rawVarTime (id : RawId) (k : X86.SepProp) :
    x86EmitLeakTraced (.rawVarTime id) k = X86.pure False := rfl

/-- Introduce `x86EmitLeakTraced ev k` by supplying `X86.memCredits (x86LeakMemBytes ev)` and
    exclusive `X86.ctTraceOwn ct`, continuing with `X86.ctTraceOwn (ct ++ effs) ∗ P`. -/
theorem x86EmitLeakTraced_intro {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs)
    (hCont : X86.Entails (X86.sepConj (X86.ctTraceOwn (ct ++ effs)) P) k) :
    X86.Entails
      (X86.sepConj (X86.memCredits (x86LeakMemBytes ev)) (X86.sepConj (X86.ctTraceOwn ct) P))
      (x86EmitLeakTraced ev k) := by
  unfold x86EmitLeakTraced
  rw [hEff]
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_
    (X86.sepExists_intro
      (fun ct' => X86.sepConj (X86.ctTraceOwn ct') (X86.sepImp (X86.ctTraceOwn (ct' ++ effs)) k)) ct)
  refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
  rw [X86.sepConj_comm P]
  exact hCont

/-- Introduce `x86EmitLeakTraced ev k` for any zero-memory-byte CT event (`x86LeakMemBytes ev = 0`),
    requiring no `memCredits`. -/
theorem x86EmitLeakTraced_intro_zero {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs)
    (hZero : x86LeakMemBytes ev = 0)
    (hCont : X86.Entails (X86.sepConj (X86.ctTraceOwn (ct ++ effs)) P) k) :
    X86.Entails (X86.sepConj (X86.ctTraceOwn ct) P) (x86EmitLeakTraced ev k) := by
  have h0 := x86EmitLeakTraced_intro (P := P) (k := k) hEff hCont
  rw [hZero, X86.memCredits_zero, X86.emp_sepConj] at h0
  exact h0

/-- Introduce `x86EmitLeakTraced ev k` by splitting `x86LeakMemBytes ev` credits from
    `X86.memCredits (x86LeakMemBytes ev + rest)`, returning `X86.memCredits rest` to `k`. -/
theorem x86EmitLeakTraced_intro_credits {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {rest : Nat} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs)
    (hCont : X86.Entails
      (X86.sepConj (X86.memCredits rest) (X86.sepConj (X86.ctTraceOwn (ct ++ effs)) P)) k) :
    X86.Entails
      (X86.sepConj (X86.memCredits (x86LeakMemBytes ev + rest)) (X86.sepConj (X86.ctTraceOwn ct) P))
      (x86EmitLeakTraced ev k) := by
  rw [X86.memCredits_add, X86.sepConj_assoc,
      X86.sepConj_left_comm (X86.memCredits rest) (X86.ctTraceOwn ct)]
  refine x86EmitLeakTraced_intro hEff ?_
  rw [X86.sepConj_left_comm (X86.ctTraceOwn (ct ++ effs)) (X86.memCredits rest)]
  exact hCont

/-- Introduce `x86EmitLeakTraced ev k` using persistent `X86.ctUnboundedCtx` (minting
    `x86LeakMemBytes ev` credits on demand). -/
theorem x86EmitLeakTraced_intro_unbounded {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs)
    (hCont : X86.Entails
      (X86.sepConj X86.ctUnboundedCtx (X86.sepConj (X86.ctTraceOwn (ct ++ effs)) P)) k) :
    X86.Entails
      (X86.sepConj X86.ctUnboundedCtx (X86.sepConj (X86.ctTraceOwn ct) P))
      (x86EmitLeakTraced ev k) := by
  have hMint : X86.Entails X86.ctUnboundedCtx
      (X86.sepConj X86.ctUnboundedCtx (X86.memCredits (x86LeakMemBytes ev))) := by
    have hDup : X86.Entails X86.ctUnboundedCtx (X86.sepConj X86.ctUnboundedCtx X86.ctUnboundedCtx) := by
      haveI : X86.SepPersistent X86.ctUnboundedCtx := by unfold X86.ctUnboundedCtx; infer_instance
      rw [← X86.pers_dup X86.ctUnboundedCtx]
      exact X86.Entails.refl _
    refine X86.Entails.trans hDup (X86.sepConj_mono_right _ ?_)
    unfold X86.ctUnboundedCtx
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)
    rw [X86.memCreditsUnbounded_mint (x86LeakMemBytes ev)]
    exact X86.sepConj_elim_left _ _
  refine X86.Entails.trans (X86.sepConj_mono_left _ hMint) ?_
  rw [X86.sepConj_assoc,
      X86.sepConj_left_comm X86.ctUnboundedCtx (X86.memCredits (x86LeakMemBytes ev)),
      X86.sepConj_left_comm X86.ctUnboundedCtx (X86.ctTraceOwn ct)]
  refine x86EmitLeakTraced_intro hEff ?_
  rw [X86.sepConj_left_comm (X86.ctTraceOwn (ct ++ effs)) X86.ctUnboundedCtx]
  exact hCont

/-- Separation-logic resource obligation emitted for one V4 leakage event `ev` under `lm`.
    Collapses definitionally to `X86.emp` in `.erased` mode, fails closed (`X86.pure False`) on
    `.rawVarTime _` in `.traced` mode, and charges `X86.memCredits w.bytes` on memory accesses. -/
@[expose] def x86EmitLeak (lm : LeakModel) (ev : LeakEvent) : X86.SepProp :=
  match lm, ev with
  | .erased, _ => X86.emp
  | .traced, .rawVarTime _ => X86.pure False
  | .traced, .memRead _ w => X86.memCredits w.bytes
  | .traced, .memWrite _ w => X86.memCredits w.bytes
  | .traced, _ => X86.emp

/-! ## 6. Concrete `V4Arch X86.SepProp` (`x86V4Arch`) -/

/-- Symbol and call-specification environment context for `x86V4Arch`. -/
structure X86EnvCtx where
  symAddr : SymId → BitVec 64
  calls : SymId → CallConvId → V4CallSpec X86.SepProp → Prop
  callsInd : BitVec 64 → CallConvId → V4CallSpec X86.SepProp → Prop

/-- Parameterized x86-64 `V4Arch` constructor allowing custom traced leakage predicates. -/
@[expose] def x86V4ArchWith (emitLeakTraced : LeakEvent → X86.SepProp) : V4Arch X86.SepProp where
  logic := x86IpmLogic
  DivW := X86.X86DivW
  EnvCtx := X86EnvCtx
  CallCfg := X86CallCfg
  Loc := X86Loc
  tlsBase := fun cfg => cfg.tlsBase
  symAddr := fun env sym => env.symAddr sym
  hasCall := fun env sym cc spec => env.calls sym cc spec
  hasCallInd := fun env addr cc spec => env.callsInd addr cc spec
  rawTable := x86IslandSpec.table
  rawRel := x86IslandSpec.rawRel
  emitLeak := fun lm ev =>
    match lm with
    | .erased => X86.emp
    | .traced => emitLeakTraced ev
  emitLeak_erased := fun _ => rfl
  emitLeakTraced := fun ev k => X86.sepConj (emitLeakTraced ev) k
  emitLeakTraced_mono := fun _ev _k1 _k2 hk => X86.sepConj_mono_right _ hk
  emitLeakTraced_frame := fun _ev R k => by
    change X86.Entails (X86.sepConj R (X86.sepConj (emitLeakTraced _ev) k))
      (X86.sepConj (emitLeakTraced _ev) (X86.sepConj R k))
    rw [← X86.sepConj_assoc, X86.sepConj_comm R, X86.sepConj_assoc]
    exact X86.Entails.refl _
  ditInv := fun lm =>
    match lm with
    | .erased => X86.emp
    | .traced => X86.pure True
  ditInv_erased := rfl
  ditInv_pers := fun lm =>
    match lm with
    | .erased => X86.sepPersistent_emp
    | .traced => X86.sepPersistent_pure True
  exclFuel := fun _ => X86.emp
  wpSyscall := fun lm _cfg onExit nr _args k =>
    match lm with
    | .traced => X86.pure False
    | .erased =>
        match x86SyscallContract.whitelist nr with
        | none => X86.pure False
        | some sc =>
            if sc.isExiting then
              X86.pure (∀ out : AsmCore.Process.ProcessOutcome, onExit out [])
            else
              X86.sepForall fun r : BitVec 64 => k (.int .w64 r)
  wpSyscall_mono := by
    intro lm cfg onExit1 onExit2 nr args k1 k2 hExit hk
    cases lm with
    | traced => exact X86.Entails.refl _
    | erased =>
        cases hWl : x86SyscallContract.whitelist nr with
        | none => exact X86.Entails.refl _
        | some sc =>
            simp only
            split
            · exact X86.pure_elim fun h => X86.pure_intro (fun out => hExit _ _ (h out))
            · exact X86.sepForall_intro fun r =>
                X86.Entails.trans (X86.sepForall_elim _ r) (hk (.int .w64 r))

/-- Concrete x86-64 `V4Arch X86.SepProp`: `.erased` collapses leakage to `X86.emp`; `.traced`
    uses real CPS `x86EmitLeakTraced` (consuming `X86.memCredits` and atomically advancing
    `X86.ctTraceOwn`, failing closed to `X86.pure False` on `.rawVarTime`). -/
@[expose] def x86V4Arch : V4Arch X86.SepProp :=
  { x86V4ArchWith (x86EmitLeak .traced) with
    emitLeak := x86EmitLeak
    emitLeak_erased := fun _ => rfl
    emitLeakTraced := x86EmitLeakTraced
    emitLeakTraced_mono := x86EmitLeakTraced_mono
    emitLeakTraced_frame := x86EmitLeakTraced_frame }

/-- Syscall framing for `x86V4ArchWith` (uniform across `cfg`, `onExit`, and `lm`). -/
theorem x86V4ArchWith_syscallFrame (emitLeakTraced : LeakEvent → X86.SepProp) (lm : LeakModel)
    (cfg : X86CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop) :
    ProofLib.Core.V5.SyscallFrameHyp (x86V4ArchWith emitLeakTraced) lm cfg onExit := by
  intro R nr args k
  change X86.Entails (X86.sepConj R ((x86V4ArchWith emitLeakTraced).wpSyscall lm cfg onExit nr args k))
    ((x86V4ArchWith emitLeakTraced).wpSyscall lm cfg onExit nr args (fun r => X86.sepConj R (k r)))
  dsimp only [x86V4ArchWith]
  cases lm with
  | traced =>
      rw [X86.sepConj_comm]
      exact X86.pure_sepConj_elim_left False.elim
  | erased =>
      cases hWl : x86SyscallContract.whitelist nr with
      | none =>
          rw [X86.sepConj_comm]
          exact X86.pure_sepConj_elim_left False.elim
      | some sc =>
          simp only
          split
          · exact X86.sepConj_elim_right R _
          · exact X86.sepForall_intro fun r =>
              X86.sepConj_mono_right R (X86.sepForall_elim _ r)

/-- `HasSyscallFrame` instance for `x86V4ArchWith` (enabling `ProofLib.Core.V5.MidProg`). -/
instance instHasSyscallFrameX86With (emitLeakTraced : LeakEvent → X86.SepProp) (lm : LeakModel) :
    ProofLib.Core.V5.HasSyscallFrame (x86V4ArchWith emitLeakTraced) lm where
  frame_l := fun cfg onExit => x86V4ArchWith_syscallFrame emitLeakTraced lm cfg onExit

/-- `HasSyscallFrame` instance for `x86V4Arch` (enabling `ProofLib.Core.V5.MidProg`). -/
instance instHasSyscallFrameX86 (lm : LeakModel) :
    ProofLib.Core.V5.HasSyscallFrame x86V4Arch lm where
  frame_l := fun cfg onExit => x86V4ArchWith_syscallFrame (x86EmitLeak .traced) lm cfg onExit

/-- `StaticLeakModel` instance for `x86V4ArchWith` (static separation-logic leakage in both modes). -/
instance instStaticLeakModelX86With (emitLeakTraced : LeakEvent → X86.SepProp) (lm : LeakModel) :
    StaticLeakModel (x86V4ArchWith emitLeakTraced) lm where
  stepLeak_eq _ev _k := by cases lm <;> rfl

/-- Computable raw-island metadata table matching `x86IslandSpec.table` (`x86RawTable`). -/
@[expose] def x86RawEntries : List ProofLib.V4.L2.RawTableEntry :=
  [ { id := rawPxor,  eff := .pureDet,   timing := .ditSafe,    retTys := [.v128] },
    { id := rawBsf64, eff := .pureUndef, timing := .leakInputs,
      retTys := [.int .w64, .bool, .bool, .bool, .bool, .bool, .bool] },
    { id := rawAddsd, eff := .pureDet,   timing := .varTime,    retTys := [.v128] } ]

/-- Consistency between `rawTableLookup x86RawEntries` and `x86V4Arch.rawTable`. -/
theorem x86RawEntries_consistent :
    ProofLib.V4.L2.RawTableConsistent x86V4Arch (ProofLib.V4.L2.rawTableLookup x86RawEntries) := by
  intro id entry h
  unfold ProofLib.V4.L2.rawTableLookup x86RawEntries at h
  simp only [List.find?_cons, rawPxor, rawBsf64, rawAddsd] at h
  cases h0 : (0 == id)
  · simp only [h0] at h
    cases h1 : (1 == id)
    · simp only [h1] at h
      cases h2 : (2 == id)
      · simp [h2] at h
      · simp only [h2, Option.some.injEq] at h
        have hid : id = 2 := by simpa using (beq_iff_eq.mp h2).symm
        subst hid; subst h; rfl
    · simp only [h1, Option.some.injEq] at h
      have hid : id = 1 := by simpa using (beq_iff_eq.mp h1).symm
      subst hid; subst h; rfl
  · simp only [h0, Option.some.injEq] at h
    have hid : id = 0 := by simpa using (beq_iff_eq.mp h0).symm
    subst hid; subst h; rfl

end ProofLib.X86.V4
