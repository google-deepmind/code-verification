# Go Stack-Map & Async-Preemption Translation Validator (`ProofLib.Arm64.Go`, Experimental)

> [!WARNING]
> **Experimental:** `ProofLib/Arm64/Go/` (`ProofLib.Arm64.Go.*`) and Go `ABIInternal` V5 verification (`ProofLib.Arm64.V5.Arm64GoBridge`) are **experimental** — not yet audited or ready for general public use, and interfaces may change without notice.

Untrusted, zero-TCB Lean 4 reflective validator for Go 1.28 (`go1.28rc1`, `linux/arm64`,
`CGO_ENABLED=0`) `gopclntab` metadata, frame-depth (`pcsp`) tables, async-preemption
`PCDATA_UnsafePoint` annotations, `morestack` prologues, and GC call-site pointer bitmaps.

All modules live in `ProofLib` (`Role::Proof`, `0` TCB) and are exported from
`ProofLib.Arm64.Pkg` without modifying `ProofLib/Arm64.lean`, so existing import cones stay unchanged.
Import `ProofLib.Arm64.Go.StackMapTV` directly to use the validator.

## Module Map

| Module | Purpose |
| --- | --- |
| [`Pcln.lean`](Pcln.lean) | Go 1.28 `internal/abi` constants, shared metadata schema (`PcRange`, `StackMap`, `StackObjectRecord`, `DecodedGoFuncMeta`, `RawGoFuncBytes`), kernel-reducible decoders (`decodePctab`, `decodeStackMap`, `decodeStackObjects`, `checkPclnBytes`), PC-range lookups, and decoder soundness theorems. |
| [`IsaFacts.lean`](IsaFacts.lean) | Fail-closed AArch64 instruction classifiers (`spDelta`, `succs`, `cfgSuccs`, `readsR27`, `writesR27`, `isRestartPrefixSafe`, `isLlSc`, `isMovX3X30`, `isCmpSpX16`, `isBlsTarget`), fast decode checking (`checkWordDecode`, `checkWordsDecode`), and soundness proofs against `Arm64.decode` and `Arm64.execInstPure`. |
| [`StackMapCheck.lean`](StackMapCheck.lean) | Abstract pointer-typing schema and lattice (`GoWordTy`, `CalleeKind`, `CalleeAbi`, `WbRegion`, `AbsState`, `BlockInv`, `GoVerifyHint`), ARM64 frame-geometry helpers, reflective checkers (`checkPcSp`, `checkUnsafePoints`, `checkMorestack`, `checkCallSiteBitmapBounds`, `checkCallSiteBitmaps`, `checkAsyncConservativeSafe`, `checkAbstractTyping`), and untrusted forward inference (`inferBlockInvs`). |
| [`StackMapTV.lean`](StackMapTV.lean) | Top-level entry points (`checkGoFuncBinaryOnly`, `checkGoFuncStackMaps`, `checkGoFuncWords`, `checkGoFuncWordsBinaryOnly`, `checkGoFuncWordsWithRaw`, `checkGoFuncCodeAtom`) and end-to-end soundness theorems, including `IntraFnReach` and `AbsReach`. |

## Target Scope & Frame Geometry

- **Toolchain & ABI**: Go 1.28rc1 `linux/arm64`, `CGO_ENABLED=0`, `Go120PCLnTabMagic = 0xfffffff1`,
  `PCQuantum = 4`, `ptrSize = 8`, `minLC = 4`, `sys.StackAlign = 16`, `sys.MinFrameSize = 8`.
- **Frame layout** (with `fp` equal to entry `SP` and `sp = fp - pcsp`):
  - `argp = fp + 8`; `args` bitmap bit `i` covers `fp + 8 + 8 * i`.
  - `varp = fp - 8` when `pcsp > 0` (else `fp`), matching `runtime/traceback.go` on ARM64 with
    frame pointers enabled; `locals` bitmap bit `i` covers `fp - 8 - 8 * nbit + 8 * i`.
  - `stkframe.getStackMap` uses `targetpc = continpc - 1 = pcOff + 3` for a call at `pcOff`,
    mapping `PCDATA_StackMapIndex = -1` (or an absent table `[]`) to row `0`.
  - `locals` is active when `varp - sp > 16` (`pcsp > 24`). `args` is checked when `argsSize > 0`,
    and negative `argsSize` (including `ArgsSizeUnknown`) fails closed.
  - Each `StackObjectRecord` has base `varp` when `off < 0` and `argp` when `off >= 0`, and is
    treated as allocated when `base + off >= -pcsp`.

## Key Invariants & Soundness Boundaries

- **Raw metadata (`checkPclnBytes_sound`)**: `decodePctab` returns `some []` for an empty slice
  (absent `pcdata` offset `0`) and stops on the first non-initial `0` byte, matching
  `runtime.step`. `decodeStackMap` and `decodeStackObjects` enforce exact slice lengths and
  `StackMap.wf` / `StackObjectRecord.wf`.
- **Frame depth (`checkPcSp_sound`, `checkPcSp_intraFnReach`)**: rejects `FuncFlagSPWrite`, checks
  4-byte alignment and CFG closure starting from offset `0`, requires `pcsp = 0` at entry and at
  every `RET`, and proves `s.sp = s0.sp - BitVec.ofInt 64 spVal` at every `IntraFnReach` state
  using `spDelta_sound` and `succs_sound`.
- **Async preemption (`checkUnsafePoints_sound`, `checkUnsafePoints_restartPrefix_exec`)**:
  - At `UnsafePointSafe` (`-1`), rejects instructions that read or write `X27` (`REGTMP`) or are
    LL/SC exclusives.
  - At `UnsafePointRestart1` / `UnsafePointRestart2` (`-3` / `-4`), requires `entryAddr > 0`,
    `startOff <= pc`, `pc - startOff <= 20`, 4-byte-aligned reachable `startOff`, no `X27` read at
    `startOff`, `isRestartPrefixSafe` on every strictly preceding instruction in `[startOff, pc)`,
    no LL/SC, and no interior jump or call-return into `(startOff, endOff)`.
  - `restart_prefix_list_sound` and `restart_prefix_idempotent` prove that rewinding `PC` and
    clobbering `X27` after a safe prefix preserves all other architectural state and replays to the
    exact same `CpuState` when the first instruction writes `X27` without reading it.
  - `UnsafePointRestartAtEntry` (`-5`) and unknown values fail closed.
  - Every reachable PC in a declared `WbRegion` `[unsafeStart, unsafeEnd)` must be `-2`;
    `unsafeStart` may precede `loadOff` for non-contiguous join blocks.
- **Stack-growth prologue (`checkMorestack_sound`)**: every `morestackStarts` entry and every
  reachable `CMP SP, X16; BLS target` pair has both guard instructions marked `-2` and walks
  straight-line with `pcsp = 0` and `unsafePoint = -2` to a call preceded by `MOV X3, X30` with
  `stackMapIdx` in `{-1, 0}`.
- **Abstract pointer typing (`checkAbstractTyping_sound`, `postGcCallState_slot_spec`)**:
  - `GoWordTy` forms a finite-height lattice with `uninit` as top and `zero` (`nil`) below
    `scalar`, `globalPtr`, and `ptr`; `globalPtr` and `stackPtr off` weaken to `ptr`.
  - Non-stack 64-bit loads default to `uninit` unless supplied in `hint.memLoads`, which is
    explicitly surfaced via the `HeapLoadTyping` hypothesis in `checkAbstractTyping_reach`.
  - Non-stack stores are modeled as disjoint from the current frame's `fp`-relative slots.
  - At `normal` and `morestack` calls, every `1`-bit in active `locals[k]`, active `args[k]`, and
    every allocated `StackObjectRecord` must hold `isValidPtr`, and uncovered `ptr`, `stackPtr`,
    and `derivedPtr` slots transition to `dead`.
  - Non-GC calls inside `UnsafePointUnsafe` (`-2`) regions distinguish `CalleeKind.gcWriteBarrier`
    (`runtime.gcWriteBarrier1..8`, preserving `R0..R15, R19..R24, R26, R28, R29` and clobbering
    `R16..R18, R25, R27, R30`) from general `CalleeKind.noGc` (preserving only `R28`, `R29`, and
    stack slots, and resetting `R0..R27, R30` to `uninit`).
  - Checking every allocated `StackObjectRecord` is conservative relative to Go's runtime: a
    function with a second stack object initialized only after an earlier call passes
    `checkGoFuncBinaryOnly`, while full typing rejects the uninitialized slot until initialized.
  - At every non-`-2` PC, `checkAsyncConservativeSafe` requires every `derivedPtr base` present in
    the invariant to have `base <= 26` (spilled by `asyncPreempt`, excluding `R27`) and a live
    `isBasePtr` in register `base`.
  - Indirect branches (`BR`), `SVC`, multi-instruction `frameSize > 256` prologues
    (`SUB X20, SP, #N; STP (X29, X30), [X20, #-8]; MOV SP, X20`), non-returning call fallthroughs
    (such as `BL runtime.panicBounds` followed by a padding `NOP` before `morestack`), and
    unmodeled FP/AdvSIMD/SVE constructors fail closed.

## Phase 1: Per-Function Reflective Validator (Go 1.28rc1 ARM64)

Deliver the `Pcln`, `IsaFacts`, `StackMapCheck`, and `StackMapTV` modules with `0` TCB, fast
`AtomSep.FastDecode`-backed word verification, binary-only and hint-checked entry points,
`Arm64.execInstPure` soundness for `spDelta`, `succs`, and restart prefixes, and regression tests
in `ProofLib/Arm64/Testing/Go/StackMapTVTests.lean`.

## Phase 2: Concrete Machine-State Typing & Reachable Stack Objects

Connect `stepAbsInstr` and `stepAbsCall` directly to a concrete `CpuState` pointer-valuation
relation (including `not_readsR27_sound` across all supported instructions, `R27` live-range
tracking across `-2`/`-1` boundaries, `UnsafePointRestartAtEntry`, `frameSize > 256` `X20`-staged
prologues and medium-frame `CMP X17, X16` stack guards, `noReturn` callee annotations, interface
type-word `globalPtr`-to-non-GC-word subtyping, and scalar FP/AdvSIMD coverage), and refine
`StackObjectRecord` checking to distinguish `uninit` unreachable objects (safe under
`runtime.adjustpointer`) from live reachable objects scanned by `mgcmark`.

## Phase 3: Whole-Binary `moduledata` & Runtime Integration

Link `RawGoFuncBytes` and `CodeAtom` slices directly to verified ELF `PT_LOAD` and
`runtime.firstmoduledata` layouts, support jump-table `BR` targets and `deferreturn` /
`PCDATA_ArgLiveIndex` / `FUNCDATA_OpenCodedDeferInfo`, and validate full-package Go binaries
end-to-end with verified callee-ABI discharge across the call graph.
