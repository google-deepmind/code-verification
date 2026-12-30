# ProofLib V5 x86-64 Verification Cookbook (`ProofLib/X86/`, Experimental)

> [!WARNING]
> **Experimental:** x86-64 support ([`X86/`](../../X86/README.md), [`ProofLib/X86/`](README.md)) is **experimental**, under active review/hardening, and excluded from external release exports. AArch64 remains the primary supported target.

Practical API and tactic recipes for proving compiled Linux x86-64 (`EM_X86_64`) functions and whole static binaries with ProofLib V5's three-tier IR (`MidProg`, `Mem2Reg` + `BufReaches`, and `AbsMem`) directly over `ProofLib.X86` (`Role::Proof`, `0 TCB`). Import [`ProofLib.X86.Program.Tiers`](Program/Tiers.lean) (and [`ProofLib.X86.ABI.ConstantTime`](ABI/ConstantTime.lean) or [`ProofLib.X86.Process.StaticCarve`](Process/StaticCarve.lean) as needed) **privately** inside untrusted proof files; see [`README.md`](README.md) for the full module map.

---

## Tier Selection Decision Tree

| Function / Call-Graph Shape | Recommended Tier | Key Mechanism |
| :--- | :--- | :--- |
| Multi-function cluster, arbitrary SL invariants, whitelisted syscalls, `Op.isaRaw`, or raw pointer arithmetic | **Tier 0 (`MidProg`)** | `X86ProgLinked`, `prog_steps`, `prog_inline`, `prog_call!`, `x86_fnSpec_of_midProg` |
| Leaf or multi-call function with fixed disjoint buffers/structs, scalar stack spills, or pointer-out-param calls | **Tier 1 (`Mem2Reg` + `BufReaches` + `FuncM`)** | `checkMem2Reg`, `BufReaches`, `buf_steps`, `funcm_steps`, `x86_fnSpec_of_{mem2reg,bufReaches,pureReaches}` |
| Pointer-rich C/Rust parser or struct graph passing typed/cursor pointers (`T **` / `.rodata` / stack structs) across calls | **Tier 2 (`AbsMem` inside `MidProg`)** | `AbsProg`, `AbsMem`, `abs_*`, `memRel_alloc_*_in`, `x86_fnSpec_of_absProg[_from]` |
| Constant-time noninterference & memory-access bounds (`.traced`, `.classicCt`, 9-constructor `Effect.branch`) | **`.traced` `CtFnSpec`** | `X86ProgLinked ... .traced`, `CtFnSpec`, `CtFnSpec.{noninterference,no_varTime,memAccessBytes_le}` |
| Entrypoint `_start`, CRT startup/teardown, or non-whitelisted syscalls (`arch_prctl`, `exit_group`) | **Minimal Retained Stepper** | `ProofLib.X86.SymExec.StepShapes`, `FnSpecAt.call_rel`, `elab_x86_static_carve` |

**Mix tiers freely in one `MidProg`:** Prove pure or buffer-indexed leaves in Tier 1 (`BufReaches`), plug them into `MidProg` via `wpProgCall_of_bufReaches[_noKept]` or `wpProgCall_of_mem2reg[_noKept]`, and verify callers in Tier 0 (`MidProg`) or Tier 2 (`AbsMem`), exiting uniformly to `ProofLib.X86.ABI.FnSpecAt`.

---

## Recipe 1: Compiling, Extracting `EM_X86_64` Static ELFs, & Running `x86-decompile --v4-census`

Build a static non-PIE x86-64 musl executable with `snapshot-link --stock --arch x86_64`, extract fine-grained `CodeAtom` / `ObjDataAtom` / `StaticElfConfig` Lean modules with `rust-obj2lean --arch x86_64`, and measure liftability (and `.traced` CT admissibility) upfront with `x86-decompile --v4-census`:

```bash
# 1. Stock-link a static EM_X86_64 binary + stock-link.json + relocation census.json
cargo run --release --locked --manifest-path tools/Cargo.toml -p snapshot-link -- \
  --stock --arch x86_64 \
  --config my_lib/translation.toml \
  --main-c my_lib/main.c \
  --out-dir my_lib/out --name my_bin

# 2. Extract relocatable x86-64 object atoms and static ELF config into Generated/
cargo run --release --locked --manifest-path tools/Cargo.toml -p rust-obj2lean -- \
  --arch x86_64 \
  --config my_lib/translation.toml \
  --out-dir my_lib/Generated

# 3. Inspect liftability and top unlifted/VarTime blocker opcodes before proving
cargo run --release --locked --manifest-path tools/Cargo.toml -p vdec-x86 --bin x86-decompile -- \
  --v4-census my_lib/out/my_bin --top 20

# 4. Check constant-time (.traced) admissibility (flags any VarTime scalar FP islands)
cargo run --release --locked --manifest-path tools/Cargo.toml -p vdec-x86 --bin x86-decompile -- \
  --v4-census my_lib/out/my_bin --leak-model traced --filter my_fn --json
```

> **Note:** In `translation.toml`, set `arch = "x86_64"` and `target = "x86_64-unknown-linux-musl"` (or omit `target` for the default `x86_64-unknown-linux-gnu`). Never commit generated IR or Cert 1/2 Lean shards under `Proofs/`; emit them into `.gitignore`d `Generated/`.

---

## Recipe 2: Tier 0 (`MidProg`) via `X86ProgLinked` → `ABI.FnSpec`

Register internal `V4Fn`s in a `MidProg`, link the cluster once with `X86ProgLinked` (uniformly parameterized by `lm : LeakModel` and optional `env.tls : Option (BitVec 64)`), step with `ProofLib.Core.V5.MidProg.Tactics` (`prog_enter`, `prog_steps`, `prog_steps_block`, `prog_inline`, `prog_call!`, `prog_alloca_split`, `prog_reclaim`), and export directly to `ProofLib.X86.ABI.FnSpecAt` via `x86_fnSpec_of_midProg` (or `x86_fnSpec_of_midProg_ctx` when the body relies on persistent `env.ctx`):

```lean
import ProofLib.X86.Program.Tiers

open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

private def myProg : MidProg :=
  (MidProg.empty.add 0 { fn := helperFn, cc := ccSysv2 })
    |>.add 1 { fn := topFn, cc := ccSysv2 }

theorem my_top_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased myProg env) :
    FnSpecAt runCfg (env.symAddr 1) env.ctx
      (env.mkFnSpec .erased 1 sysv2Cc (myTopSpec a b)) := by
  refine x86_fnSpec_of_midProg hLinked hConv fun args => ?_
  -- Functions with allocas: `prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 8]`
  -- Zero-alloca functions:  `wpProgCall_enter_noAllocas (A := x86V4Arch) ...`
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 8]
  prog_steps_block
  prog_call! my_helper_wpProg
  intro rets
  prog_steps
  prog_reclaim
```

- **External callees:** Chain external contracts onto `env` via `env.withCall sym ccId extV4Spec` and call them with `prog_ext_call! hExt` (discharged via `X86EnvCtx.withCall_self` / `withCall_prev`).
- **Loops:** Use `wpBlockTerm_loop_gen` or `wpBlockTerm_wf_loop_gen` under `progArch x86V4Arch .erased myProg env.toV4 env.callCfg (fun o _ => runCfg.onExit o)`.
- **Single-function shortcut:** Construct `X86ProgLinked` for a 1-function program directly with `x86ProgLinked_single`.

---

## Recipe 3: Tier 1 (`Mem2Reg` + `BufReaches` + `FuncM`) via `x86_fnSpec_of_*`

Promote scalar stack allocas into `RegEnv` via a kernel-checked `Mem2RegPlan` (`checkMem2Reg fn plan = true := by decide`), then run buffer-only code in pure `Prop` (`BufReaches` with `buf_steps` / `buf_load` / `buf_store` / `BufReaches.loop_nat`) or promoted calls in `x86WpPromotedBlock` (`funcm_steps` / `funcm_call` / `x86WpPromotedBlock_loop_nat`), exiting directly to `ABI.FnSpecAt`:

```lean
import ProofLib.X86.Program.Tiers

open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

private def myPlan : Mem2RegPlan where
  fields   := [{ slot := 0, off := 0, w := .w64 }]
  kept     := []
  entryAbs := inferEntryAbs myBufFn [(0, 1)]

private theorem myPlan_valid : checkMem2Reg myBufFn myPlan = true := by decide

-- Option A: Pure buffer-indexed leaf (`BufReaches` + `x86BufWitness_intro` → `ABI.FnSpecAt`)
theorem my_buf_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (ptr mask : BitVec 64) (b0 : BitVec 8)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased myBufProg env) :
    FnSpecAt runCfg (env.symAddr 0) env.ctx
      (env.mkFnSpec .erased 0 sysv2Cc (myBufSpec ptr mask b0)) := by
  refine x86_fnSpec_of_bufReaches hLinked (MidProg.lookup_add_eq _ _ _) rfl hConv
    myPlan_valid rfl fun args ab _ => ?_
  refine X86.pure_sepConj_elim_left fun hArgs => ?_; subst hArgs
  refine x86BufWitness_intro
    (m₀ := [.init ptr .full [b0]]) (m₁ := [.init ptr .full [b0 ^^^ mask.truncate 8]])
    (F := X86.emp) (rets := [.int .w64 ((b0 ^^^ mask.truncate 8).zeroExtend 64)]) ?_ ?_ ?_
  · buf_steps
    buf_load 0
    · exact BufCell.read_init_zero ptr .full [b0] .w8 (by simp) (by simp [MemW.bytes])
    buf_steps
    buf_store 0
    · exact BufCell.write_init_zero ptr [b0] .w8 _ (by simp) (by simp [MemW.bytes])
    buf_steps; exact ⟨⟨_, rfl⟩, by simp [BufMem.replaceAt]⟩
  · simp [interpBufMem_x86_init, interpBufMem_x86_nil]; exact X86.Entails.rfl
  · simp [interpBufMem_x86_init, interpBufMem_x86_nil]
    exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl

-- Option B: Promoted calls / `FuncM` (`x86_fnSpec_of_mem2reg_noKept` or `x86_fnSpec_of_mem2reg`)
theorem my_funcm_fnSpecAt
    {runCfg : X86.RunCfg} {env : X86EnvCtx} (a b : BitVec 64)
    (hConv : env.callConvs.lookup ccSysv2 = some sysv2Cc)
    (hLinked : X86ProgLinked runCfg .erased myPromotedProg env) :
    FnSpecAt runCfg (env.symAddr 0) env.ctx
      (env.mkFnSpec .erased 0 sysv2Cc (mySpec a b)) := by
  refine x86_fnSpec_of_mem2reg_noKept hLinked (MidProg.lookup_add_eq _ _ _) rfl hConv
    myPlan_valid rfl fun args ab _ _ => ?_
  dsimp only [mySpec, x86WpPromotedBlock]
  refine X86.pure_elim fun hArgs => ?_; subst hArgs
  funcm_steps
  · exact X86.Entails.trans (X86.pure_intro rfl) (X86.bupd_intro _)
  · exact x86ProgSyscallFrame runCfg myPromotedProg env
```

- **Register-only pure leaves:** Use `x86_fnSpec_of_pureReaches` when the function touches no non-promoted memory.
- **Mixed loops:** Inside `x86WpPromotedBlock`, drop into `BufReaches` for any call-free loop via `x86WpPromotedBlock_of_bufReaches`.

---

## Recipe 4: Tier 2 (`AbsMem` `AbsProg` + 4 CPS Allocators) via `x86_fnSpec_of_absProg`

For pointer-rich clusters (mutating cursors `uint8_t **p`, `.rodata` tables, struct pointers), prove functional correctness purely in `AbsMem` (`absWpFn` with `abs_enter_fn`, `abs_enter`, `abs_steps`, `abs_load`, `abs_store`, `abs_store_mut`, `abs_inline_with`, `abs_loop`), lift concrete outer-boundary separation-logic inputs via the 4 CPS allocators (`memRel_alloc_bytes_in`, `memRel_alloc_uninit_in`, `memRel_alloc_rodata_in`, `memRel_alloc_ptr64_in` starting from `x86_memRel_empty`), and export directly to `ABI.FnSpecAt` via `x86_fnSpec_of_absProg` (or `x86_fnSpec_of_absProg_from` when fixing a base injection `inj0` and call-level cap `maxLvl`):

```lean
import ProofLib.X86.Program.Tiers

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Core.V5.AbsMem
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

-- 1. Pure AbsMem proof inside `AbsProg`
theorem my_parse_abs_ok (m : AbsMem) (bid : AbsBlockId) (hGet : m.getBlock bid = some ...) :
    absWpFn myAbsProg 1 myParseAbsFn [.ptr bid 0, .int .w64 len] m () myPost := by
  abs_enter_fn
  abs_enter
  abs_load hByte
  abs_steps
  abs_store_mut hMut as m' hSt
  abs_steps; exact ⟨rfl, hPost⟩

-- 2. Outer-boundary concrete SL → `memRel` lifting using all 4 CPS allocators:
--    Start from `x86_memRel_empty : X86.emp ⊢ memRel x86V4Arch.logic MemInj.empty AbsMem.empty`
--    then chain:
--      memRel_alloc_bytes_in  inj m .mut aBytes bs false hAlign fun eB hb hExt hM => ...
--      memRel_alloc_uninit_in inj m aUninit 16 fun eU hu hExt hM => ...
--      memRel_alloc_rodata_in inj m atom pl slice hReal hNoRel hLen fun eR hr hExt hM => ...
--      memRel_alloc_ptr64_in  inj m aPtr targetBid eB 0 hTarget fun eP hp hExt hM => ...

-- 3. Wrap external callees with `x86_externCallSoundFrom_of_framed` / `*_of_exists_framed`
--    and discharge directly to `ABI.FnSpecAt`:
--    exact x86_fnSpec_of_absProg toMidSym hLinked hTls hRaw hRawRel hMidFn hIntSym hSym
--      hExtSound hInt hConv my_parse_abs_ok
```

---

## Recipe 5: Constant-Time `.traced` Subroutine Proofs (`CtFnSpec`)

Verify constant-time code under `LeakModel.traced` (with optional `env.tls = some tlsBase`, `.classicCt` `.ditSafe` islands, fail-closed `.varTime` rejection, and the full 9-constructor `AsmCore.Effect X86.X86DivW` trace model including `Effect.branch`):

```lean
import ProofLib.X86.Program.Tiers
import ProofLib.X86.ABI.ConstantTime

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program

-- 9-constructor `Effect.branch` algebraic lemmas (in `ProofLib.X86.ABI.ConstantTime`):
--   ctEffect_branch       : AsmCore.ctEffect? (X86.Effect.branch taken) = some (.branch taken)
--   memAccessBytes_branch : X86.memAccessBytes [X86.Effect.branch taken] = 0
--   syscallTrace_branch   : X86.syscallTrace [X86.Effect.branch taken] = []

-- 1. Link & prove the `.traced` subroutine under `X86ProgLinked runCfg .traced myProg env`
--    and export `FnSpecAt` via `x86_fnSpec_of_midProg`.
-- 2. Package the `.traced` `FnSpec` family with a public-only `CtTrace` / `CtCallSummary`:
def myCtSpec (env : X86EnvCtx) : CtFnSpec (BitVec 64 × Nat) (List (BitVec 8)) where
  fnSpec := fun (buf, _) sec => env.mkFnSpec .traced 0 sysv2Cc (myTracedV4Spec buf sec)
  fnSpec_traced := fun _ _ => rfl
  trace :=
    { summary := myCtSummary
      tr := fun pub _ => myCtSummary.ctDelta pub
      tr_eq_ctDelta := fun _ _ => rfl
      memBound := fun (_, len) => 2 * len
      memBound_ok := fun pub => my_memAccessBytes_le pub }

-- 3. Extract noninterference, zero `.varTime`, and `X86.memAccessBytes` bounds from `CtFnSpec`:
--   (myCtSpec env).noninterference pub sec₁ sec₂
--   (myCtSpec env).no_varTime pub sec
--   (myCtSpec env).memAccessBytes_le pub sec
```

Use `CtTrace.empty`, `CtTrace.seq`, `CtTrace.cond`, and `CtTrace.loop` to compose per-phase public-only trace witnesses across multi-stage pipelines.

---

## Recipe 6: Whole-Binary Static ELF Linking (`elab_x86_static_carve` → `X86.Process.ElfRunsTo`)

In `Proofs/Link.lean`, invoke `elab_x86_static_carve` on the `file_bytes%` static `EM_X86_64` ELF and its generated `StaticElfConfig`, extract persistent code/rodata and linear RW/BSS atoms with `extract_x86_loaded_ctx` / `extract_x86_writable_init`, and close trusted `X86.Process.ElfRunsTo` via `X86.Process.elfRunsTo_of_carve_static`:

```lean
import ProofLib.X86.Process.StaticCarve

open X86.Process
open scoped X86.SepNotation

-- Synthesizes:
--   myBin_parse_ok, myBinLoadedCtx (+ SepPersistent), myBinWritableInit,
--   myBin_carve_static, myBin_world_init,
--   myBinLoadedCtx_extract, myBinWritableInit_extract
elab_x86_static_carve myBin from myBinElfBytes using myBinStaticCfg

theorem myBin_elfRunsTo :
    X86.Process.ElfRunsTo myBinElfBytes myPre myPost (fun _ _ => False) X86.Program.pureMem := by
  obtain ⟨img, hParse, _, hEntry, hPhdr, hPhent, hPhnum, hBrk⟩ := myBin_parse_ok
  refine elfRunsTo_of_carve_static hParse hEntry hPhdr hPhent hPhnum hBrk
    myPre_valid (fun _ _ hp hl => myBin_carve_static hp hl) fun inputs s0 hPre hLoad => ?_
  -- Extract any required CodeAtomLoaded / RODataAtomLoaded from `myBinLoadedCtx`:
  have hCode : myBinLoadedCtx ⊢ X86.ObjLink.CodeAtomLoaded myPl myMainAtom :=
    myBinLoadedCtx_extract _
  -- Step `_start` (Recipe 7) into verified V5 `FnSpecAt` contracts and exit via `exit_group`:
  exact my_start_reaches hCode inputs s0 hPre hLoad
```

When dead symbols exist in the binary, pass `masking [sym1, sym2]` to `elab_x86_static_carve` so masked intervals stay cleanly separated without touching unreached atoms.

---

## Recipe 7: Minimal Retained Stepper (`StepShapes`) for `_start`, CRT, & Raw Syscalls

For the tiny hand-written `_start` prologue, CRT glue, `call rel32` into a V5 `FnSpecAt`, or non-whitelisted Linux syscalls (`arch_prctl`, `exit_group`), step directly over `X86.Reaches` with [`ProofLib.X86.SymExec.StepShapes`](SymExec/StepShapes.lean) and [`ProofLib.X86.ABI.Contract`](ABI/Contract.lean):

```lean
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.ABI.Contract

open X86 ProofLib.X86.ABI
open scoped X86.SepNotation

-- 1. Invoke any V5-verified `FnSpecAt` directly from a `call rel32` instruction:
--    `FnSpecAt.call_rel` checks `rspAligned16`, pushes `retAddr`, runs `fnSpec`, and returns
--    with `SysvPreserved fnSpec.cc rb rb'` and restored `retSlot` / `stackBytes`.
-- 2. Step raw stack & control flow:
--    `step_push_reg64`, `step_pop_reg64`, `step_call_rel`, `step_ret`.
-- 3. Step raw Linux x86-64 `syscall` (`0F 05`):
--    `step_syscall_6arg_ret` handles 6-arg ABI (`rdi, rsi, rdx, r10, r8, r9`), hardware
--    clobbers `rcx := pc + 2` and `r11 := rflags.toBitVec64`, and return value `rax := ret`.
-- 4. Step architectural CISC corner cases directly when needed:
--    `step_add_mem32_reg32`, `step_mov_reg8_reg8`, `step_rep_movsq_{zero,step}`,
--    `step_div_reg64_{ok,zero_fault,overflow_fault}`, `step_sse_{load,store}128_*`.
```

---

## Common Pitfalls & Performance Tips

- **Private imports & fast `.olean` cones:** Start every proof file with `module`; import `ProofLib.X86.Program.Tiers`, `ProofLib.X86.Sep.Tactics`, and generated `*Atoms`/`*Decomp` modules **privately**, keeping `public import` strictly for signature types.
- **Chunk large pure blocks:** On 50+-op straight-line pure blocks, use `buf_pure 8`, `funcm_pure 8`, or `prog_steps_block` + `prog_pure_n N` to keep elaboration fast and RSS bounded.
- **Keep `lean-ide` pointed at `prooflib-x86`:** Always pass `--no-lake --lean-path "$(lake -d ProofLib/X86 env printenv LEAN_PATH)"` when invoking `lean-ide check` or `lean-ide outline` on `ProofLib/X86/` files.

| Symptom / Failure | Fix |
| :--- | :--- |
| `checkMem2Reg fn plan = true := by decide` returns `false` | Ensure `retArities` covers every `CallConvId` called in `fn`, `fields` and `kept` are disjoint/in-bounds, and `entryAbs := inferEntryAbs fn retArities`. |
| `FnSpecAt.call_rel` fails on stack alignment | SysV AMD64 requires `rspAligned16` (`rsp % 16 = 0`) *before* `call` and `rspAlignedEntry` (`rsp % 16 = 8`) at callee entry after `call` pushes the 8-byte return slot. |
| `.traced` build rejects a scalar FP instruction (`addsd`, etc.) | Scalar FP is fail-closed `RawTiming.varTime` under `.traced` (`ctEffect_varTime : ctEffect? .varTime = none`); use `.erased` for non-CT floating-point code or integer/SSE2 `.ditSafe` ops for CT code. |
| `x86_fnSpec_of_absProg` fails on raw-op consistency | Set `rawTable := x86V4Arch.rawTable` and `rawRel := fun id ins outs => ∃ cfg : X86CallCfg, x86V4Arch.rawRel cfg id ins outs` on your `AbsProg`. |
| `buf_load idx` / `buf_store idx` fails on offset arithmetic | Normalize `base + off` with `BufCell.read_init_zero`, `BufCell.read_init_at`, `BufCell.write_init_zero`, or `BufCell.write_init_at`. |
| `elab_x86_static_carve` fails on dead symbol intervals | Pass `masking [deadSym1, deadSym2]` to `elab_x86_static_carve` so dead atoms are masked cleanly. |
