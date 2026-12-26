# ProofLib V4 x86-64 Cookbook (`ProofLib/X86/V4/`, Experimental)

> [!WARNING]
> **Experimental:** x86-64 support ([`X86/`](../../../X86/README.md), [`ProofLib/X86/`](../README.md)) is **experimental**, under active review/hardening, and excluded from external release exports. AArch64 remains the primary supported target.

Worked Lean 4 and Rust recipes using the concrete exports of `ProofLib/X86/V4/`, `ProofLib/Core/V4/`, and `tools/vdec/vdec-x86/`. Every Lean recipe is zero-TCB (`Role::Proof`, standard axioms `[propext, Quot.sound, Classical.choice]`). See `AGENT_MEMORY.md` for invariants and gotchas.

---

## Recipe 1: Lifting x86-64 Bytes & Emitting Cert 1/2 with `tools/vdec/vdec-x86`

Use `lift_x86_v4` and `emit_x86_v4_certs` (re-exported from `vdec_x86` in [`tools/vdec/vdec-x86/src/lib.rs`](../../../tools/vdec/vdec-x86/src/lib.rs)) to decode raw x86-64 bytes, build the L0 CFG + L1 SSA IR + L2 raised IR, run leakage analysis, and emit sharded Cert 1 and Cert 2 Lean modules in either `LeakModel::Erased` or `LeakModel::Traced`:

```rust
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::emit_v4::V4EmitConfig;
use vdec_core::isa::V4LiftConfig;
use vdec_core::leak::{LeakModel, analyze_leak_events};
use vdec_x86::{emit_x86_v4_certs, lift_x86_v4, sysv_c_abi};

let cc_reg = CallConvRegistry::new();
let out = lift_x86_v4(
    "my_fn",
    bytes,
    0,                                         // entry_off
    &[],                                       // relocs
    Some(sysv_c_abi("my_fn_cc", 2, 0, 0, 0)),  // rdi, rsi -> rax
    &cc_reg,
    None,                                      // optional &dyn RodataLookup
    &V4LiftConfig {
        leak_model: LeakModel::Traced,
        param_names: vec![Some("buf".into()), Some("len".into())],
        ..V4LiftConfig::default()
    },
)?;

let leaks = analyze_leak_events(&out.l2_fn);
assert!(leaks.ct_admissible());                // fails if any RawTiming::VarTime is present

let certs = emit_x86_v4_certs(
    &out,
    &V4EmitConfig {
        leak_model: LeakModel::Traced,
        cert1_module_prefix: "MyPkg.MyFnCert1".into(),
        max_blocks_per_shard: 2,               // sharded Cert 1 when CFG is large/cyclic
        ..V4EmitConfig::default()
    },
);
```

Run the crate's built-in stress suite with `cargo test --locked --manifest-path tools/vdec/vdec-x86/Cargo.toml`.

---

## Recipe 2: Acyclic & Sharded Cyclic Cert 1 (`V4Cert1Check.lean`)

Build a decoded `MachCFG X86.Instr` via `mkX86MachBlock` (or `mkX86MachBlockFromSpec`) and discharge Cert 1 in both `.erased` and `.traced` modes using the computable checker `x86CheckData` ([`V4Cert1Check.lean`](../Testing/V4Cert1Check.lean)):

```lean
-- Case A: Forward-acyclic function (single-file `checkL0L1` -> `l0ToL1_sound_of_check_acyclic`)
theorem myAcyclic_cert1_ok (lm : LeakModel) :
    checkL0L1 (x86CheckData lm) x86DivModSyscallMachCfg x86DivModSyscallFn = true := by
  cases lm <;> decide +kernel

theorem myAcyclic_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86DivModSyscallFn
      (x86CallConvs[ccSysv6]'(by decide)) 0x430000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86DivModSyscallMachCfg x86DivModSyscallFn
    (x86CallConvs[ccSysv6]'(by decide)) (x86DivModSyscallMachCfg.blocks[0]'(by decide))
    (by decide) (myAcyclic_cert1_ok lm) rfl rfl

-- Case B: Cyclic function (loops / `rep movsq`) via sharded `checkL0L1Slice` +
-- `ListForall2.append_zipIdx` + `l0ToL1_sound_of_blocks_fuel` (`x86Sharded2_cert1_sound`):
theorem myCyclic_sharded_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86FuelSound cfg lm ctx x86CtUpperLoopMachCfg x86CtUpperLoopL1 x86CtUpperLoopL1
      (x86CallConvs[ccSysv2]'(by decide)) 0x410000#64 :=
  x86Sharded2_cert1_sound cfg lm ctx hBlockSim x86CtUpperLoopMachCfg x86CtUpperLoopL1 _ _ 2 2
    (by cases lm <;> decide +kernel)   -- `checkEntry`
    (by cases lm <;> decide +kernel)   -- `checkL0L1Slice ... 0 2`
    (by cases lm <;> decide +kernel)   -- `checkL0L1Slice ... 2 2`
    rfl rfl rfl rfl rfl
```

For `k > 2` shards, combine `l0L1Slice_ok` witnesses in a balanced binary tree with `ListForall2.append_zipIdx` and pass the result to `l0ToL1_sound_of_blocks_fuel (mkX86Cert1Checker cfg lm ctx hBlockSim)`.

---

## Recipe 3: 1-Line Cert 2 L2 Raising & Chaining `L0 → L1 → L2`

Use `checkRaise` + `checkRaise_sound` (or `raise_sound_pure` / `raise_sound_rodata`) from `ProofLib.Core.V4.L2.Raise` to certify L1 → L2 raising in one `decide +kernel` step ([`V4L2AndTacticsCheck.lean`](../Testing/V4L2AndTacticsCheck.lean)):

```lean
-- 1. Pure L2 raising (no `.rodata`, no custom `rawTable`), valid in BOTH `.erased` and `.traced`:
theorem myFn_l2_refines (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86CtUpperLoopL2 x86CtUpperLoopL1 :=
  checkRaise_sound x86V4Arch lm ctx hPers _ _ L2Hints.default
    (rodataCtxOk_nil _ _) (rawTableConsistent_empty _) (by cases lm <;> decide +kernel)

-- 2. With `.rodata` constant inlining (`.erased` inlines; `.traced` is a no-op via `runL2Pass_traced_rodata`):
theorem myFn_rodata_refines :
    FnRefines x86V4Arch .erased (rodataCtx x86V4Arch x86SampleRodata)
      (rodataCtx_persistent x86V4Arch x86SampleRodata)
      x86FnStoreAndRodataErased x86FnStoreAndRodata :=
  raise_sound_rodata x86V4Arch .erased x86FnStoreAndRodata x86FnStoreAndRodataErased x86RodataHints
    (rawTableConsistent_empty _) rfl

-- 3. With CT-safe `isaRaw` DCE (pass `x86RawEntries_consistent`):
theorem myFn_dce_traced_refines :
    FnRefines x86V4Arch .traced X86.emp X86.sepPersistent_emp
      x86FnDceMatrixTraced x86FnDceMatrix :=
  checkRaise_sound x86V4Arch .traced X86.emp X86.sepPersistent_emp _ _ x86DceHints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent (by decide +kernel)
```

To chain **Cert 1 (`L0 → L1`)** with **Cert 2 (`L1 → L2`)** into a single end-to-end `X86FuelSound` theorem, compose `hL2ToL1 : wpFn ... fnL2 ⊢ wpFn ... fnL1` on the right of `X86.sepConj_mono_right` before applying `myCyclic_sharded_cert1_sound` (see `x86CtUpperLoop_endToEnd_l0_l1_l2` in [`V4Cert1Check.lean`](../Testing/V4Cert1Check.lean)).

---

## Recipe 4: Multi-SP Prologues, Frame Carving, & Implicit `[rsp]` Return Slot

For functions with multi-instruction prologues (e.g., `push rbx; sub rsp, 16`), verify the `PrologueShape`, carve local `allocas` from the frame, demote `[rsp + disp]` spills to `allocaAddr`, and bind the implicit stack return address slot ([`V4Cert1Check.lean`](../Testing/V4Cert1Check.lean)):

```lean
-- 1. Validate prologue & prove settled SP / epilogue restoration (`sp0 - 24` -> `sp0`):
theorem myPrologue_wf : prologueShapeWf x86MemRmwRepPrologue = true := by decide

theorem myPrologue_sp (sp0 : BitVec 64) :
    applySpAdjusts sp0 x86MemRmwRepPrologue.spAdjusts = sp0 - 24#64 ∧
    applySpAdjusts sp0 x86MemRmwRepPrologue.spAdjusts + 24#64 = sp0 :=
  ⟨applySpAdjusts_of_wf sp0 x86MemRmwRepPrologue myPrologue_wf,
   epilogue_restores_sp sp0 x86MemRmwRepPrologue myPrologue_wf⟩

-- 2. Carve a 16B local alloca + 8B callee-saved spill slack from the 24B frame and reclaim it:
theorem myPrologue_carve_reclaim (frameBase : BitVec 64) :
    let locals : List AllocaSlot := [{ size := 16, align := 16 }]
    let ab := packedAllocaBase frameBase locals
    X86.ptsToUninit frameBase 24 =
      (allocasUninit x86IpmLogic ab locals 0 ∗ X86.ptsToUninit (frameBase + BitVec.ofNat 64 16) 8) ∧
    (allocasUninit x86IpmLogic ab locals 0 ∗ X86.ptsToUninit (frameBase + BitVec.ofNat 64 16) 8) ⊢
      X86.ptsToUninit frameBase 24 :=
  ⟨carve_allocas_from_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase [{ size := 16, align := 16 }]) [{ size := 16, align := 16 }]
      24 8 rfl (by decide) (packedAllocaBase_layout frameBase _),
   reclaim_allocas_to_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase [{ size := 16, align := 16 }]) [{ size := 16, align := 16 }]
      24 8 rfl (by decide) (packedAllocaBase_layout frameBase _)⟩

-- 3. Demote `[rsp + 16]` at settled `spOffset = -24` to `.allocaAddr 0 16` + implicit return slot:
--    `evalCorePureOp_allocaAddr_eq_sp_disp (x86L0Machine cfg) envCtx v4Cfg fs s x86MemRmwRepFrameSlot 16 16 .w64 hSp hAb (by rw [hOff]; decide)`
--    `retSlotRes_implicitStack x86IpmLogic (x86CallConvs[ccSysv6]'(by decide)) entrySp retAddr .full rfl`
```

---

## Recipe 5: Shallow `Origins`, `ShallowState`, `FlatFallback`, & Single-Pass Tactics

Import `ProofLib.Core.V4.Tactics` privately and write separation goals with head `x86IpmLogic.Entails` so `v4_call_with`, `v4_frame`, and `v4_origin_rw` dispatch in `O(1)` ([`V4L2AndTacticsCheck.lean`](../Testing/V4L2AndTacticsCheck.lean)):

```lean
-- 1. WP direct/indirect call framing over `x86V4Arch` (both `.erased` and `.traced`):
--    Goal: `x86IpmLogic.Entails (x86IpmLogic.sepConj (spec.pre args) F) (wpOps x86V4Arch lm ... (.call sym cc _ :: rest) ...)`
  v4_call_with hCall with F
  case pre => exact x86IpmLogic.entails_refl _
  case cont => exact hAfterCall

-- 2. Shallow `InstOk`, untouched-origin framing, and post-call readback:
  -- `InstOk st (x86CtUpperSummary bufAddr len) [sBuf]`          -> `by v4_call_with`
  -- `st1.readOrigin 1 = st.readOrigin 1` / `Writable` / `Resolves` / `WellSized` -> `by v4_frame`
  -- `st1.readOrigin 0 = expectedBytes`                          -> `dsimp only [st1]; v4_origin_rw [hEq]`

-- 3. Composable `ShallowState` (`WorldState FdTable`) & raw-pointer `FlatFallback`:
  -- Frame `interpWorld (L := x86IpmLogic) specFd w` across `withMem` / `withUser`: `by v4_frame [hm]`
  -- Untouched FD across `openFd`/`writeFd`/`seekFd`/`readFd`/`closeFd`: `by v4_frame`
  -- Carve fresh `.mut` `Origin` from a `FlatSlab`: `interp_malloc_carve (L := x86IpmLogic) w.mem s off n hCarve`
  -- Temporarily view a `.mut` `Origin` as a `FlatSlab` and restore via wand:
  --   `interp_origin_to_flat (L := x86IpmLogic) ho hmut hnwO` + `interp_flat_to_origin_wand (L := x86IpmLogic) s' hBase hLen`
```

---

## Recipe 6: Constant-Time Noninterference (`CtCallSummary`, `v4_ct_call`, & `.classicCt`)

Combine instruction-level `.classicCt` cleanliness (`X86.classicCtLeakVals`) with compositional `CtCallSummary` proofs discharged by `v4_ct_call` ([`V4StressCtUpper.lean`](../Testing/V4StressCtUpper.lean), [`V4L2AndTacticsCheck.lean`](../Testing/V4L2AndTacticsCheck.lean)):

```lean
-- 1. Verify every instruction in the decoded table emits zero `.classicCt` operand leaks:
theorem myFn_classicCt_clean (s : X86.State) (len : Nat) :
    ∀ inst ∈ x86CtUpperLoopInstrs, X86.classicCtLeakVals s inst len = [] := ...

-- 2. Compose `CtCallSummary` (`seq`, `loop`, `cond`) & discharge `AsmCore.ctTraceEquiv` +
--    `PublicLayout` + public-address `x86V4Arch.emitLeak` equalities in one pass:
  -- On `∀ p, ∃ δ, AsmCore.ctTraceEquiv δ δ ∧ ∀ s, ((S1.seq S2).summary p s).ctDelta = some δ`:
  v4_ct_call
  -- On `CtCallStep`:
  exact ct_call_site_step x86CtUpperCtSummary pub sec₁ sec₂ hlay hlen [sBuf]
    (by v4_call_with) (by v4_call_with) [b₁] [b₂] [] [] rfl hpref h₁ h₂
  -- On `addr₁ = addr₂`, `AsmCore.ctEffectEquiv (.memRead addr₁ 8) (.memRead addr₂ 8)`,
  -- and `x86V4Arch.emitLeak lm (.memRead addr₁ .w64) = x86V4Arch.emitLeak lm (.memRead addr₂ .w64)`:
  v4_ct_call

-- 3. Negative fail-closed checks (rejecting `.varTime` in `.traced` mode):
--    - Island check: `x86IslandCheck_addsd_traced_rejected` (`checkIsaIslandOp_rejects_varTime_traced`)
--    - Cert 1 check: `checkL0L1 (x86CheckData .traced) x86AddsdVarTimeMachCfg x86AddsdVarTimeFn = false`
--    - CT tactic:    `fail_if_success v4_ct_call` on `AsmCore.ctTraceEquiv [.varTime] [.varTime]`
```

---

## Recipe 7: Composing L0 → L1 Step Rules (`L1Rules` + `l1Step_cons` + `l1StepSimG_to_wpAtEff`)

When proving a custom block simulation witness `BlockSimOk` directly from concrete machine bytes, compose single-instruction rules from [`L1Rules.lean`](L1Rules.lean) with `l1Step_cons` ([`L1StateRel.lean`](L1StateRel.lean)) and lift the resulting `X86L1StepSimG` into `(x86L0Machine cfg).wpAtEff` via `l1StepSimG_to_wpAtEff` ([`L0Machine.lean`](L0Machine.lean)):

```lean
-- 1. Slice per-instruction bytes out of `X86.codeAt pc fnBytes`, apply `l1_rule_*`, and chain with `l1Step_cons`:
--    (See `x86DivModSyscall_div_inc_shl_sim` and `x86DivModSyscall_syscall_ret_sim` in `V4StressMemDivSys.lean`.)
  have hDiv := l1_rule_div_reg64 ctx (pc := pc + 0x05#64) (bs := x86DivRcxBytes) hext05 ...
  have hInc := (l1_rule_inc_reg64 ctx (pc := pc + 0x08#64) (bs := x86IncRaxBytes) hext08 ...).2
  have hSeq : X86L1StepSim ctx (X86.codeAt pc x86DivModSyscallBytes) (pc + 0x05#64) ... :=
    l1Step_cons hDiv' hInc'

-- 2. Lift any `X86L1StepSimG` (or `X86L1StepSim`) into `ProofLib.V4.L1.L0Machine.wpAtEff`:
  have hWp := l1StepSimG_to_wpAtEff cfg ctx hCfg hSeq s env k trivial
  -- Or, when threading `ProofLib.V4.L1.LocMap X86Loc` & `LocMap.EnvMatches` directly:
  have hWpLoc := l1StepSimG_to_wpAtEff_locMap cfg ctx hCfg hSeqLoc s env k trivial
```

To lift a pure island instruction (`.ditSafe` `pxor`, `.leakInputs` `bsf`) without writing a custom `L1Rules` proof, use `checkIsaIslandOp_sound` via `x86IslandMachine` (`x86IslandSound_pxor_ditSafe` in [`L0Machine.lean`](L0Machine.lean)).
