# ProofLib V5 AArch64 Verification Cookbook (`ProofLib/Arm64/V5/`)

Practical API and tactic reference for proving compiled AArch64 functions with **ProofLib V5**'s two-tier IR (`ProofLib.Arm64.V5` over `ProofLib.Core.V5` and `arm64-decompile --v4-atom-bridge` `Arm64AbiLowerSoundTerm*` certificates; `Role::Proof`, `0 TCB`). Import [`ProofLib.Arm64.V5`](../V5.lean) or [`Arm64Bridge.lean`](Arm64Bridge.lean) privately in proof files (`import ProofLib.Arm64.V5`); it transitively imports `ProofLib.Core.V5` (including [`CorePureEval.lean`](../../Core/V5/CorePureEval.lean) for fast pure-op and two's-complement negative-offset normalization) and the shared AArch64 ABI/atom/erased bridges (`Arm64Abi`, `Arm64AtomBridge`, `Arm64ErasedBridges`, without deprecated `Arm64ShallowBridges`).

> [!NOTE]
> **Status & Active Tiers:**
> - **ProofLib V5** is the **sole forward-looking IR** (active for `.erased` AArch64 scalar FP raw islands, scalar loops, and NEON SIMD, with `.traced` CT bridge [`Arm64CtBridge.lean`](Arm64CtBridge.lean) / [`Core/V5/MidProg/TracedRules.lean`](../../Core/V5/MidProg/TracedRules.lean) [`wpTracedFn`, `Arm64ProgLinkedTraced`, `fnSpecEffAt_of_wpTracedFn`, `ctFnSpecAt_of_wpTracedFn`] and experimental x86-64 [`ProofLib/X86/COOKBOOK.md`](../../X86/COOKBOOK.md)), while **ProofLib V2** ([`ProofLib/Arm64/VDec/V2/COOKBOOK.md`](../VDec/V2/COOKBOOK.md)) remains the **ARM64 production default** through V5 Iter-3 and **Shallow V4** ([`ProofLib/Arm64/V4/COOKBOOK.md`](../V4/COOKBOOK.md)) is deprecated (legacy maintenance only). For `.traced` CT proofs, use [`Arm64CtBridge.lean`](Arm64CtBridge.lean), [`ProofLib/Arm64/Effects/README.md`](../Effects/README.md) (`CtFnSpecAt` / `WpAtEff` / `SubroutineCt`), or legacy [`ProofLib/Arm64/V4/Arm64CtBridge.lean`](../V4/Arm64CtBridge.lean) (`CtCallSummary` / `v4_ct_call`).
> - **V5 Tiers:** Use **Tier 0 (`MidProg`)** and **Tier 1 (`Mem2Reg` + `BufReaches`)**.
> - **Opt-In V5 & SL Automation (`ProofLib.Arm64.Auto`):** For Diaframe-style bi-abduction (`sl_unpack`/`sl_frame`/`sl_auto`/`sl_auto!`/`sl_apply`/`sl_have`/`sl_pack`, `@[local sl_unfold]`), native-IPM V5 stepping (`v5_steps`/`v5_steps_block`/`v5_auto`/`v5_call!`/`v5_tailcall!`/`v5_branch*`/`v5_jump!`), and tiered pure solvers (`bv_nat`/`v5_bv_solve`/`byte_slice_solve`/`auto_pure`), privately `import ProofLib.Arm64.Auto` ([`ProofLib/Core/Auto/README.md`](../../Core/Auto/README.md)).

---

## 1. Tier Selection Decision Tree

| Function / Call-Graph Shape | Recommended Tier | Key Mechanism |
|---|---|---|
| Raw-pointer multi-function C/Rust clusters (`ptsToSlice` / `AbiCallOk` external calls), `sret`, self-recursion with `frameSize > 0`, arbitrary SL invariants, syscalls, or uninit page scans | **Tier 0 (`MidProg`)** | `wpProgCall` / `wpProgCallN`, `MidBlockCtx`, `prog_steps_block`, `prog_isa_raw`, `prog_inline`, `prog_call!`, `prog_ext_call!` |
| Leaf or multi-call function with fixed disjoint buffers/structs, scalar stack spills, 0-alloca leaves (`Mem2RegPlan.empty`), pure NEON/SIMD/crypto leaves (`arm64BufRawSem`), or pointer-out-param calls (`&out`) | **Tier 1 (`Mem2Reg` + `BufReaches`)** | `Mem2RegPlan.empty` / `inferEntryAbs`, `BufReaches` (+ `arm64BufRawSem`), `buf_isa_raw`, `liftedCall`, `wpProgCall_of_*` |
| Calling legacy V1/V2/V4 leaves (e.g. `my_calloc`, `my_memset`, `SVC #0` wrappers) from either tier | **Uniform `AbiCallOk` Seam** | `Arm64ExtSound`, `V4CallSpec.ofCallSpec{Exact,Sret}`, `fnSpecAt_of_abiCallOk_{seam,gpr}` |

**Mix Tier 0 and Tier 1 freely in one `MidProg`:** Prove pure/buffer-indexed leaves in Tier 1 (`BufReaches`), plug them into `MidProg` via `wpProgCall_of_bufReaches[_noKept]` or `wpProgCall_of_mem2reg[_noKept]`, and verify callers in Tier 0 (`MidProg`).

---

## 2. Tier 0 (`MidProg`) Quick Reference

Register internal `V4Fn`s in a `MidProg` (`MidProg.empty`, `MidProg.add`, `MidProg.ofList`), link them incrementally via `Arm64ProgLinked` (`arm64ProgLinked_{empty,add}`) or `Arm64ProgLinkedTpidr` (`arm64ProgLinkedTpidr_{empty,add}`, lifting `*NoTpidr*` certs via `arm64NoTpidr_to_tpidr` / `arm64NoTpidrWith_to_tpidrWith`), and export closed machine theorems with `{abiCallOk,fnSpecAt}_of_wpProgCall[_noTpidr|_ctx|_tpidr|_tpidr_ctx|_withTpidr|_gpr]` (or `{abiCallOk,fnSpecAt}_of_singleMidFn_*` / `fnSpecAt_of_callSpec_singleMidFn_*`).

- **Stepping, L2 Blocks, Switch, Slice Loads, & `Op.isaRaw`** ([`MidProg/Tactics.lean`](../../Core/V5/MidProg/Tactics.lean), [`Arm64RawStep.lean`](Arm64RawStep.lean)):
  - `prog_enter` — enter a `wpBlockTerm` / `wpFnTerm` block (reducing `L2.raiseFn` linearly once on entry and normalizing `remapV4Fn`).
  - `prog_steps` / `prog_steps N` — step straight-line pure ops (including FP-relative two's-complement negative offsets `(ab 0 + N) + 0xffff...`), registered deterministic `Op.isaRaw` NEON/FP ops (`prog_isa_raw`), byte-0 `ldrb` from `ptsToU64`/`ptsToU32`/`ptsToU16`, `.w32` sub-word loads from `ptsToU64` (offset 0 and offset 4), general-width slice loads (`.w8`/`.w16`/`.w32`/`.w64`), fast native exact scalar loads (`runProgLoadExact` for `.w8`/`.w16`/`.w32`/`.w64`/`.w128` against `ptsToU*`/`ptsToV128`), exact stores (`runProgStoreExact`), `Term.switch`, and non-cyclic `Term.br` jumps with a hard fuel cap (`maxSteps := 128`) and visited-block cycle guard. Unfolds local `abbrev`s wrapping `wpBlockTerm` (e.g. `MidBlockCtx.wpBlk`) automatically.
  - `prog_steps_block` / `prog_steps_block N` — same, crossing a leading/trailing `Term.br` when entering a block and stopping at the first branch/jump out of that block (both from `wpBlockTerm`/`wpFnTerm` and when already inside `wpOps`; ideal inside loops and large CFGs).
  - `MidBlockCtx` — bundle `(prog, ext, cfg, onExit, fn, ab, post)` once and write `ctx.wpBlk blkId args` / `ctx.wpFn args` instead of repeating 9-argument `wpBlockTerm` signatures across block helpers.
  - `prog_isa_raw`, `prog_pure`, `prog_pure_n N`, `prog_load`, `prog_load_uninit`, `prog_store`, `prog_branch[_true|_false]`, `prog_materialize [addr]` (materializes `ptsToUninit addr len` into `∀ bs, bs.length = len → ptsTo addr .full bs` at call boundaries).
- **Internal & External Calls**:
  - `prog_inline` — unfold an internal `wpProgCall` / `wpProgCallN` or `Op.call` / `Term.tailCall` to its `MidFn` body.
  - `prog_call! hLemma [=> _ | => r0 | => (r0, r1)]` (or `prog_call hLemma [with F]`) — apply a proven internal `wpProgCall` / `wpProgCallN` lemma with automatic framing and optional return unpacking.
  - `prog_ext_call! [hExt] [=> _ | => r0 | => (r0, r1)]` (or `prog_ext_call hExt [with F]`, concrete-`AtomSep` `wpProgOps_call_ext_{gpr0,gpr1,gpr2,sret}[_bupd]`, `wpProgTerm_tailCall_ext_gpr{0,1,2}[_bupd]`) — step an external call (`P.fns sym = none`): omit `hExt` to auto-resolve `Arm64EnvCtx.withCall` / `Arm64ExtCallee.envCtxOf` chains (through user `def` wrappers), keep `IsPersistent` atoms (e.g. `ptsTo ro .discarded bs`) in the frame across consecutive calls, instantiate `AtomSep.sepExists` / `IpmLogic.sepExistsT` existentials in callee preconditions (deferring pure guards with existential metavariables until spatial `ptsTo` atoms pin the witness), split leading `⌜...⌝` pure guards into subgoals, handle `bupd` / `ptsTo → |==> ptsToUninit` reclamation, and unpack `rets` (`=> _` for void/`sret`, `=> r0` for 1 GPR, `=> (r0, r1)` for 2 GPRs).
  - `prog_ind_call! [hInd] [=> _ | => r0 | => (r0, r1)]` (or `prog_ind_call hInd [with F]`, `wpOps_callInd_mid[_bupd]`, `wpTerm_tailCallInd_mid[_bupd]`) — step an indirect `Op.callInd` or `Term.tailCallInd` (`BLR` / `BR`) under `progArch`, `progArchN`, or raw `arm64V4Arch`: omit `hInd` to auto-resolve `Arm64EnvCtx.withCallInd` chains (peeling `withCall`/`withCallFam` layers and wrapper `def`s), normalize `(envGet env target).as64` and `envGetList`, frame automatically (preserving persistent atoms, splitting leading pure guards, and absorbing `bupd` / `ptsTo → |==> ptsToUninit` via native `ElimBupd`), and unpack `rets` (`=> _` for void/`sret`, `=> r0`, `=> (r0, r1)`).
- **Stack Allocas, Loops, & Self-Recursion (`frameSize > 0`)**:
  - `prog_alloca_split (ab 0) into [8, 8, 16]` — split `ptsToUninit` (unfolding `midAllocaRes`/`allocaRes`) into flat contiguous slices.
  - `prog_reclaim` (`prog_alloca_reclaim`) — step `.ret` if present, normalize `AllocaSlot.size`, expand stack-targeted `ptsToU*`, cancel `midAllocaRes` pure bounds, and pack stack pieces into `|==> midAllocaRes` in 1 line.
  - `wpBlockTerm_loop_gen` / `wpBlockTerm_wf_loop_gen` — strong `Nat` or well-founded induction over `wpBlockTerm` (works under `progArch` / `progArchN`).
  - **Self-recursion with `frameSize > 0`**: prove depth-indexed `wpProgCallN` via `arm64_wpProgCallN_rec_gen` (stepping recursive calls with `prog_call! (ih ...)`), link with `Arm64ProgLinkedDepth[Tpidr]` (`arm64ProgLinkedDepth[Tpidr]_single`), and export via `{abiCallOk,fnSpecAt}_of_wpProgCallN_{noTpidr,ctx,tpidr}`.

- **Flat CFG Cutpoint Tables, `Sym.Grind` VCGen, & Tier-0 `ProofLib.Arm64.IPM` Bridge** ([`CfgCases.lean`](../../Core/V5/CfgCases.lean), [`MidProg/VCGen.lean`](../../Core/V5/MidProg/VCGen.lean), [`MidProg/IpmBridge.lean`](../../Core/V5/MidProg/IpmBridge.lean)):
  - `wpBlockTerm_of_cfgTable[_blocks|_wf]` / `wpFnTerm_of_cfgTable[_blocks]` / `MidBlockCtx.of_cfgTable_blocks` / `MidBlockCtx.wpFn_of_cfgTable_blocks` + **`v5_cfg_cases` (`v5_cfg_cases [b₀, b₁, ...]`)** — turns a multi-block CFG into one compact cutpoint table with cleanly tagged `case block_<id>` subgoals (`args, m, hJump`) and automatic closure of unreachable / `⌜False⌝`-invariant blocks.
  - **`v5_vcgen` / `v5_vcgen [h₁, ...]` / `v5_vcgen_block`** — persistent `Lean.Meta.Sym.Grind` E-graph VC generator over Tier-0 `MidProg` (and `EnvsEntails` IPM goals): unpacks `∃ₛ`/`⌜φ⌝` preconditions into the live E-graph, runs `CorePureEval` straight-line steps, prunes infeasible `Term.condBr` branches silently and splits live branches with `hCond` internalized, resolves non-syntactic pointer offsets (`base + (pos &&& mask)`, aliases) in `Op.load` / `Op.store` (including `.w8` slice stores), dispatches CFG-table `hJump` transitions, and closes finished `Term.ret` goals via `prog_reclaim` + `v5_ipm_frame`.
  - **`prog_branch` / `prog_branch_grind`** — resolves branch conditions via `omega`/`grind`/`Sym.Grind` before falling back to a split.
  - **Tier-0 `ProofLib.Arm64.IPM` bridge (`ProofLib.Core.IPM.Dsl` re-exported automatically)**: use `ipm enter [as <pat>]`, `ipm have`, `ipm update` (with structural `ElimBupd`/`ElimUninit` instances on `wpProgCall`/`wpProgCallN`/`wpOps`/`wpTerm` plus automatic `wpBlockTerm` `ElimBupd` synthesis via `blockAbsorbsBupd` whenever a block reaches `.store`/`.call`/`.tailCall`/`.ret` into a `|==>` post), `ipm goal`, `ipm frame!`, and `ipm exit` directly on Tier-0 goals. Bridge seamlessly between `EnvsEntails` and `prog_*` tactics with `v5_ipm_do <tac>`, `v5_ipm_unpack`, `v5_ipm_frame`, `v5_ipm_apply <lem>`, and `v5_ipm_reclaim`.
  - **Common pure & SL helpers ([`Core/V5/Helpers.lean`](../../Core/V5/Helpers.lean) & [`Arm64Bridge.lean`](Arm64Bridge.lean))**: re-exported automatically via `ProofLib.Core.V5` / `ProofLib.Arm64.V5`: `trunc32_zext64` (`simp`-handled in V5 via `bv32_trunc_zext64`; kept non-`@[simp]` in `AtomSep.Pure`), `trunc32_ofNat64`, `bv64_add_ofNat` (non-`@[simp]`), `ProofLib.Core.V5.bv64_add_ofNat_add` (split direction), `bv64_sub_ofNat` (non-`@[simp]`), `leBytes64_len`, `leBytes32_len`, `leBytes128_append64`, concrete `SepProp` `∗`/`⊢`/`|==>` helpers (`AtomSep.*` / `ProofLib.Arm64.V5.*`, zero `IpmLogic.sepConj` leakage) `ptsToU64_to_uninit`, `ptsToU32_to_uninit`, `bupd_pair`, `bupd_sep_pair` (prefer bare `bupd_pair` or `ProofLib.Arm64.V5.bupd_pair` over carrier-polymorphic `ProofLib.Core.V5.bupd_pair` on AArch64 `SepProp` goals), `ptsTo_split_prefix`, `ptsTo_split_at`, `ptsTo_pair64_split`, `ptsTo_split_byte`, `@[simp]` `LinkPlacement.resolveTarget_{atom,sym}_zero`, and `ProofLib.Core.V5.{ptsTo_u64_pair_eq, ptsTo_cons_eq, ptsTo_split3, ptsToUninit_split_at}` (with concrete `AtomSep.IPM.EnvsEntails.ptsTo_cons_eq` and distinct-signature `AtomSep.{ptsTo_u64_pair_eq, ptsTo_split3, ptsToUninit_split_at}`).
  - **Crypto, 16B NEON, `CMGE`, `FCVTAS`/`FCVTAU`, `preserveLow64`, & `DMB` barriers ([`Arm64RawStep.lean`](Arm64RawStep.lean))**: `@[prog_isa_raw]` and Tier-1 `@[buf_isa_raw]` steppers cover all legacy `RawId 0..11` crypto/SIMD/FP ops (`aese`, `aesd`, `aesmc`, `aesimc`, `pmull64`, `sha256h`, `cnt.16b`, `fdiv`/`fsqrt`, `smulh`/`umulh`, `sqadd.16b`), non-deterministic `preserveLow64` (`0x118`, auto-introducing `v'` and `v'.truncate 64 = v.truncate 64` in `prog_isa_raw`/`prog_steps` and `buf_isa_raw`/`buf_steps`), common 16B NEON ops (`ADD`/`SUB 16B` `0x310`/`0x390`, `CMHI`/`CMHS 16B` `0x386`/`0x387`, `BIC`/`BSL`/`BIT`/`BIF 16B` `0x323`/`0x3a3`/`0x3c3`/`0x3e3`, `UZP1`/`UZP2`/`ZIP1`/`ZIP2` across `8B`/`16B`/`8H`/`4S`/`2D`, `SHL 16B` `0x610a..0x61ea`, `UMAXV 8B`/`16B` `0x68a`/`0x78a`, `USHLL`/`USHLL2 8H` `0x5114..0x51f4` / `0x7114..0x71f4`, and `BIC 8H` `0xb900..0xb9ff` / `0xbb00..0xbbff`), `CMGE #0` (`8B`/`16B`/`4S`/`2D`), 3-register `CMGE`, and `FCVTAS`/`FCVTAU` (`0x188..0x18f`). Both `runProgIsaRaw` and `runBufIsaRaw` definitionally normalize ground raw-ID decode arithmetic (`normGroundRawExpr`) on the universal `arm64RawSimdEval` fallback so no unreduced `(id - 512) / ...` or stuck inner `if` survives to interfere with `prog_branch` / `buf_branch`. AArch64 `DMB`/`DSB`/`ISB` barriers (`Arm64.Instr.barrier`) lower to `[]` ops (`execInstPure_dmb`).

### Worked Recipe: Multi-Block CFG Table (`v5_cfg_cases` + `v5_vcgen` + Tier-0 IPM)

```lean
-- 1. Define one flat cutpoint table `T : BlockId → List Val → Nat → SepProp`:
refine ctx.wpFn_of_cfgTable_blocks [0, 1, 2, 3] T (by decide) ?_ args m
v5_cfg_cases                    -- emits `case block_0`, `block_1`, ...; auto-closes `⌜False⌝` blocks
· v5_vcgen                      -- unpacks `⌜...⌝`/`∃ₛ`, resolves `base + (pos &&& mask)`, prunes dead branches
· ipm enter as [hRec, hWand]    -- unpack struct predicates & cancel wands in IPM without manual `sep_perm`
  ipm have [hVal, hBuf] consuming hRec by unfold_record
  v5_ipm_do prog_steps_block    -- step `MidProg` inside IPM mode and stay in IPM mode
  v5_ipm_reclaim                -- reclaim allocas + frame postcondition + close pure VCs via `Sym.Grind`
```

### Worked Recipe: Multi-Call Cluster (`withCall`, `=>`, `sret`, Persistent `.rodata`, `MidBlockCtx`, & Recursion)

```lean
-- 1. Build `ext` and prove `Arm64ExtSound` incrementally (no custom `calls` lambdas):
private def myExt := ((Arm64EnvCtx.empty.withCall symA 1 specA).withCall symB 2 (V4CallSpec.ofCallSpecSret 2 1 sretSpec))
private theorem myExtSound : Arm64ExtSound onExit ctx myExt stackOf .sysv :=
  arm64ExtSound_withCall_sret (arm64ExtSound_withCall_callSpec arm64ExtSound_empty rfl rfl (by omega) hSpecA) rfl rfl (by omega) hSretSpec
-- 2. Link internal functions with `Arm64ProgLinked.add` / `arm64ProgLinked_add` (or `Arm64ProgLinkedTpidr.add` / `arm64ProgLinkedTpidr_add`):
private theorem myLinked : Arm64ProgLinked onExit ctx myProg myExt stackOf .sysv :=
  (arm64ProgLinked_empty myExtSound).add rfl hLowerA
-- 3. Step calls with auto-`withCall`, persistent `.rodata` framing, `=>` unpacking, and 1-line `prog_reclaim`:
theorem my_caller_wp : ptsTo ro .discarded bs ⊢ wpProgCall arm64V4Arch .erased myProg myExt cfg onExit sym 1 args post := by
  prog_inline; intro ab _; prog_alloca_split (ab 0) into [8]; prog_steps_block
  prog_ext_call! => r1                       -- auto-resolves `withCall`, keeps `ptsTo ro .discarded`, unpacks `r1`
  prog_ext_call! => _                        -- `sret` call (`aapcs64Sret`) unpacked via `=> _`
  prog_steps_block; prog_reclaim; sep_perm
-- 4. Self-recursive `frameSize > 0`: `arm64_wpProgCallN_rec_gen` + `Arm64ProgLinkedDepth`:
--    `refine arm64_wpProgCallN_rec_gen (inv := ...) (post := ...) fun d args ih => by ...; prog_call! (ih ...); ...`
--    Export: `abiCallOk_of_wpProgCallN_noTpidr (arm64ProgLinkedDepth_single hExt hLower) ...`
```

---

## 3. Tier 1 (`Mem2Reg` + `liftedCall` + `BufReaches`) Quick Reference

Promote scalar stack allocas into pure local registers (`RegEnv`) and run buffer-only loops in pure `Prop` (`BufReaches` over `BufMem := List BufCell`, with `BufCell.init` / `BufCell.uninit`) with zero separation logic inside the body.

1. **Plan & Decide-Check** ([`Mem2RegAllocas.lean`](../../Core/V5/Tier1/Mem2RegAllocas.lean)):
   - For 0-alloca or unpromoted functions, use `Mem2RegPlan.empty` with `checkMem2Reg_empty fn` (O(1), avoiding `inferEntryAbs` and `decide` on L2 functions; block entry also hits the `promoteOps_empty` fast path).
   - Otherwise define `Mem2RegPlan` with `fields : List PromotedField`, `kept : List KeptRange` (prefer `kept := []` whenever every stack slot is promoted or passed as a scalar out-param via `liftedCall`), `retArities`, and `entryAbs := inferEntryAbs fn retArities`, validated once via `checkMem2Reg myFn myPlan = true := by decide`.
2. **Pure Buffer Execution (`BufReaches`)** ([`Tier1/Tactics.lean`](../../Core/V5/Tier1/Tactics.lean), [`Tier1/VCGen.lean`](../../Core/V5/Tier1/VCGen.lean)):
   - `buf_enter` / `buf_steps` / `buf_pure` / `buf_pure N` (bounded `N`-op batching) / `buf_isa_raw` / `buf_branch` / `buf_br` / `buf_ret`.
   - **Pure NEON / SIMD / Crypto Leaves in Tier 1 (`arm64BufRawSem`)**: pass trailing `arm64BufRawSem` to `BufReaches` / `BufFuncMReaches` (defaults to `BufRawSem.empty` for pure scalar leaves; `BufWitness` uses `arm64BufRawSem` directly and lifts `.empty` derivations automatically via `bufWitness_intro`). `buf_isa_raw`, `buf_step`, `buf_steps`, and `v5_vcgen` all dispatch `@[buf_isa_raw]` steppers + the ground-normalized `arm64RawSimdEval` fallback.
   - **Automated `Sym.Grind` VCGen & auto-indexed memory**: `v5_vcgen` / `v5_vcgen_block` (and standalone `buf_load_auto` / `buf_store_auto`) automatically infer which `BufMem` cell owns `addr`, discharge `BufCell.read`/`write` bounds & alignment obligations via the persistent `Sym.Grind` E-graph, prune dead `condBr` branches, dispatch `hJump`, and close pure `Term.ret` VCs.
   - Explicit O(1) indexed memory access when manual control is preferred: `buf_load idx`, `buf_load_uninit idx`, `buf_store idx` (auto-reducing literal-index `BufMem.replaceAt`; pair with `BufCell.read_*` / `BufCell.write_*`, including `BufCell.read_init_w{8,16,32,64,128}`, `BufCell.write_init_w8`, `BufCell.write_uninit_{zero_eq,zero_gt,at_tail}`, and `BufCell.write_uninit_w{64,32}_zero_{eq,gt}`). `buf_load_auto` / `v5_vcgen` automatically unwrap `.w16`/`.w32`/`.w64`/`.w128` loads via `BufCell.read_init_w*` so `CorePureEval` reduces downstream pure arithmetic without `Val.decodeLE` wrappers.
   - Loops & flat CFG tables: `BufReaches.loop_nat` (single loop) or `BufReaches.of_cfgTable[_blocks|_blocks_wf]` + `v5_cfg_cases` (multi-block cutpoint tables).
3. **Promoted Calls & `liftedCall` (`arm64WpPromotedBlock` / `arm64WpFuncM`)**:
   - Step promoted blocks with `funcm_enter`, `funcm_steps`, `funcm_pure N`, `funcm_load` (exact `ptsTo`/`ptsToU*`, byte-0 `ldrb` from `ptsToU64`/`ptsToU32`/`ptsToU16`, and `.w8`/`.w16`/`.w32`/`.w64` slice loads), `funcm_store`, `funcm_branch`, `funcm_call h` (supporting `wpFuncM_call_bupd` / `wpFuncM_progCall_bupd`), and `funcm_lifted_call h` (supporting `bupd` preconditions via `wpFuncM_liftedCall[_1]_bupd_intro`, or `arm64WpFuncM_liftedCall_1[_some]`).
   - Drop into pure `BufReaches` for any call-free loop via `arm64WpPromotedBlock_of_bufReaches` (or pack existential witnesses with `BufWitness` / `wpFnTerm_of_bufWitness`).
4. **Bridging to `MidProg` or Standalone `AbiCallOk` / `FnSpecAt`**:
   - Plug into `MidProg`: `wpProgCall_of_mem2reg[_noKept]`, `wpProgCall_of_wpPromotedBlock[_noKept]`, `wpProgCall_of_bufReaches[_noKept]`, or `wpProgCall_of_pureReaches`.
   - Standalone export: `{abiCallOk,fnSpecAt}_of_funcIR_buf_{noTpidr,tpidr}`, `abiCallOk_of_funcIR_buf_noTpidr_{conseq,gpr,gpr_cc}` (`*_gpr_cc` infers `nArgs`/`nRets` directly from generated `*_cc`; `*_gpr` takes explicit `(nArgs := k) (nRets := r)` when `*_cc` is a record `def`), `fnSpecAt_of_callSpec_funcIR_buf_noTpidr`, `{abiCallOk,fnSpecAt}_of_funcIR_promoted[_noKept]_{noTpidr,tpidr}` (plus `*_tpidrWith_withTpidr`). `matchGprList` is re-exported directly from `ProofLib.Arm64.V5`.

```lean
private def myPlan : Mem2RegPlan :=
  { fields := [⟨0, 0, .w64⟩], kept := [], retArities := [(0, 1)], entryAbs := inferEntryAbs myFn [(0, 1)] }
private theorem myPlan_ok : checkMem2Reg myFn myPlan = true := by decide
-- Inside `BufReaches`: `buf_enter; buf_pure 4; buf_load 0; · exact BufCell.read_init_zero ...; buf_store 1; · exact BufCell.write_uninit_w64_zero_eq ...`
-- Plug into `MidProg`: `refine wpProgCall_of_bufReaches_noKept myPlan hLookup rfl myPlan_ok rfl hReach hPost`
```

---

## 4. Uniform `AbiCallOk` / `sret` Escape-Hatch Seam & Multi-Entrypoint Exports

Legacy V1/V2/V4 leaves (such as `my_calloc`, `my_memcpy`, or raw syscall wrappers) plug straight into both ProofLib V5 tiers without re-decompiling or re-lifting:

- **`AbiCallOk` / V2 `CallSpec` / `sret` → `Arm64ExtSound` (`Arm64EnvCtx.withCall`) & One-Shot Wrapper Combinator**:
  - **One-shot single-fn wrapper linking (`abiCallOk_of_midFn_ext[_tpidr|_sret|_sret_first|_sret_first_tpidr|_raw]` / `fnSpecAt_of_midFn_ext` + `Arm64ExtCallee.of{AbiCallOk,AbiCallOkSret,AbiCallOkSretFirst,CallSpec,CallSpecSret}` + `Arm64ExtCallee.lowerCallsBridge`)**: eliminates per-wrapper `*SymAddr`, `*StackOf`, `*V4Spec`, `*Ext`, `*Prog`, `Arm64ExtSound`, `Arm64ProgLinked`, and `AbiCallOk.conseq` boilerplate for 1–3-callee wrappers (~8–12 LOC total!).
  - `FnSpecAt.ofAbiCallOk` / `FnSpecAt.ofAbiCallOk_sret` / `FnSpecAt.ofAbiCallOk_sret_first` — dot-notation `AbiCallOk` → `FnSpecAt` bridges (`mkV4GprSpec` / `mkV4SretSpec` / `mkV4SretFirstSpec`).
  - `V4CallSpec.ofCallSpecExact ccId nArgs nRets cs` (with `fnSpecAt_ofCallSpecExact`, `v4SpecExact`) — exact-GPR V2 `CallSpec` adapter.
  - `V4CallSpec.ofCallSpecSret ccId nArgs cs` / `mkV4SretSpec ccId nArgs pre post` (with `fnSpecAt_ofCallSpecSret`, `fnSpecAt_of_abiCallOk_ofCallSpecSret`) — exact `sret` (`x8`) adapter handling `CallSig.sret` (`x8` first) ↔ `aapcs64Sret` (`x8` last) rotation automatically.
  - `abiCallOk_of_wpProgCall_sret_first[_tpidr]` / `fnSpecAt_of_wpProgCall_sret_first` / `mkV4SretFirstSpec` / `arm64ExtSound_withCall_sret_first` — 1-line `x8`-first `[x8, x0, ...]` `CallSig.sret` entrypoint & callee adapters matching `arm64-decompile`-emitted `*_cc` descriptors directly (`callConvToCallSig? cc ... = some (CallSig.sret ...)` by `rfl`).
  - `wpBlockTerm_frame[_r]` / `wpBlockTerm_mono_sep` / `wpProgCall_frame[_r]` / `wpProgCall_mono_sep` — concrete `SepProp` framing and monotonicity lemmas inferring `A` automatically with zero `IpmLogic.{Entails,sepConj}` leakage.
  - `arm64ExtSound_{empty,withCall,withCall_callSpec,withCall_sret,withCall_abiCallOk_gpr}` — composable external-environment soundness proofs with zero manual `Or.inl`/`Or.inr` case splits (with `env.withCall` unified with `Arm64EnvCtx.withCall`, zero V4/V5 dot-notation shadowing).
  - **Outgoing & incoming stack arguments at caller/entry `sp`**: use `CallSig.withSp`, `V4CallSpec.{ofCallSpecWithSp,toCallSpecAtSp,toCallSpecWithSp,ofCallSpecExactWithSp,ofCallSpecSretWithSp,ofCallSpecSretFirstWithSp}`, `FnSpecAt.ofAbiCallOk_{withSp,sret_withSp}`, and `Arm64ExtSoundAtSp` (`arm64ExtSoundAtSp_{empty,of_extSound,withCall,withCall_regular,withCall_withSp,withCall_exactWithSp,withCall_sretWithSp,withCall_sretFirstWithSp}`) when callees or entrypoints pass/receive stack arguments at caller/entry `sp`.
  - **Tail-alloca & `NoTpidr` atom-bridge certs**: use `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` (`arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca[_liveVeneers]`, `.to_tpidr`, `{abiCallOk,fnSpecAt}_of_abiLowerSoundTermNoTpidrWithTailAlloca`) for atoms with trailing allocas and live veneers.
  - `fnSpecAt_of_abiCallOk_{seam,gpr}` / `abiCallOk_seam_fnSpecAt` — direct `AbiCallOk` ↔ `FnSpecAt` adapters.

### One-Shot Wrapper Recipe (`abiCallOk_of_midFn_ext`, ~10 LOC)

```lean
theorem myWrapper_ok ... : AbiCallOk onExit entry ctx myAbiSpec .sysv :=
  abiCallOk_of_midFn_ext 2 0 1 1 myWrapper_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 calleeA_addr preA postA hPreA hPostA hCalleeA,
      Arm64ExtCallee.ofAbiCallOk 1 1 1 1 calleeB_addr preB postB hPreB hPostB hCalleeB ]
    myStack myPre myPost hPre hPost
    (fun envCtx _ _ _ hEnvCalls =>
      myWrapper_lowerSoundWith onExit pl ctx envCtx maxCalleeStack _ hCode hVen hStackLe
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by intro d hd; ...)))
    (fun xs hLen => by
      match xs with
      | [x0] =>
          prog_inline; intro ab _; prog_steps
          prog_ext_call! => r0; prog_steps; prog_ext_call! => r1
          prog_reclaim; sep_perm)
```

### Multi-Entrypoint Recipe (Separate Public `FnSpecAt` + `AbiCallOk` Exports)

```lean
-- 1. Chain external callees onto `Arm64EnvCtx.empty` (or `baseEnv`) and prove `Arm64ExtSound`:
let ext := (Arm64EnvCtx.empty.withCall symA 1 (V4CallSpec.ofCallSpecExact 1 2 1 specA)).withCall symB 2 (V4CallSpec.ofCallSpecSret 2 1 sretSpec)
-- 2. Export a target V2 `CallSpec` in 1 line (Tier 0 single-fn `MidProg` or Tier 1 `BufReaches`/`Mem2Reg`):
theorem my_leaf_fnSpecAt : ctx ⊢ FnSpecAt onExit entry myCallSpec :=
  fnSpecAt_of_callSpec_singleMidFn_noTpidr hExtSound rfl hLower fun args => ...
--    (or Tier 1: `fnSpecAt_of_callSpec_funcIR_buf_noTpidr` / `fnSpecAt_of_callSpec_funcIR_promoted_noKept_tpidr`)
-- 3. Derive the paired public `AbiCallOk` in 1 line:
theorem my_leaf_abiCallOk : AbiCallOk onExit entry ctx myCallSpec.toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl my_leaf_fnSpecAt
```

---

## 5. Go `ABIInternal` AArch64 Verification (`Arm64GoBridge` & `GoRepr`)

[`ProofLib.Arm64.V5`](../V5.lean) re-exports [`Arm64GoBridge.lean`](Arm64GoBridge.lean) and [`GoRepr.lean`](GoRepr.lean) for Go AArch64 `ABIInternal` binaries (`go build` / `go tool compile`):

- **`arm64-decompile` configuration (`Proofs/Build/decompile.toml`):** Set `v4_atom_bridge = true`, `v4_abi = "go"`, `v4_no_tpidr = true`, `v4_emit_with = true`, and `v4_l2 = true`. Optional `v4_go_wb_cold = true` (default `true` when `v4_abi = "go"`) auto-prunes `runtime.morestack*`, `runtime.panic*`, and `runtime.gcWriteBarrier*` cold blocks as `Term.unreachable`.
- **Calling convention & `-8(sp)` red-zone model:**
  - `AbiFlavor.goInternal` passes up to 16 GPRs (`x0..x15`) + 16 SIMD registers (`v0..v15`), uses `x28 = g` (goroutine pointer) and `x26 = ctxt` (closure context), preserves only `{x28, x29, sp}`, and clobbers `x19..x27` and `v8..v15`.
  - `GoAbiCallOk` models Go's `-8(sp)` caller-FP red zone via `StackBelow (rb.sp - 8#64) cap` (covering small, medium, and large frames while keeping `[rb.sp - 8, rb.sp)` framed across calls). Bridge to top-level `AbiCallOk ... (stackNeed + 8) .goInternal` via `abiCallOk_of_goAbiCallOk`.
- **V5 linking combinators ([`Arm64GoBridge.lean`](Arm64GoBridge.lean)):**
  - **Frameless leaves (`goFpRedZone = false`):** `abiCallOk_of_singleMidFn_goInternal[_atSp]` and `goAbiCallOk_of_singleMidFn_frameless[_atSp]`.
  - **Multi-function & indirect calls:** `Arm64ProgLinkedGo` (`empty`/`add`/`single`), `Arm64ExtSoundGo[AtSp]` (`withCall`, `withCallInd` for closures/interfaces), `goAbiCallOk_of_wpProgCall`, and `abiCallOk_of_goWpProgCall`.
  - **Self-recursion with `[sp + 8..]` spill slots:** `goAbiCallOk_of_selfRec_atSp` (strong induction over `wpFnTerm` with caller-`sp`-relative `GoAbiSpill` and `go_ab0_eq_*` / `go_callerSp_toNat_sub` layout helpers; also `goAbiCallOk_of_selfRec` / `abiCallOk_of_selfRec_atSp`).
  - **One-shot wrapper combinator:** `goAbiCallOk_of_midFn_ext[_atSp]` + `Arm64ExtCalleeGo` (`.ofGoAbiCallOk`, `.ofAbiCallOk_frameless`, `.lowerCallsBridge[_atSp]`).
  - **Multi-return tuple unpacking:** `prog_call!`, `prog_ext_call!`, and `prog_ind_call!` support 3- and 4-tuple unpacking (`=> (r0, r1, r2)` / `=> (r0, r1, r2, r3)`) for multi-word Go returns (such as slice triples `(ptr, len, cap)` or `(val, ok)` tuples).
- **Go representation & runtime predicates ([`GoRepr.lean`](GoRepr.lean)):**
  - `GoStackGuard` / `GoStackGuardRO` (`*(uint64*)(g + 0x10)` + `goStackGuard_{small,med,large}_*` prologue branch lemmas) and `GoWriteBarrierOff` / `GoWriteBarrierOffRO`.
  - `GoAbiSpill` (caller `[sp + 8 .. sp + 8 + bytes)` spill area with `split_at`, `split_slot`, `merge_at`, `merge_slot`, `ptsToU64_to_goAbiSpill8`).
  - `GoStringOwn` / `GoStringRO`, `GoSliceOwn` / `GoByteSliceOwn` / `GoSlice64Own`, `GoClosureOwn` / `GoClosure1Own` / `GoClosure1RO`, and `GoIfaceMethod0RO` / `GoIfaceMethodRO`.

### Worked Recipe: Go `ABIInternal` Wrapper (`goAbiCallOk_of_midFn_ext`, ~10 LOC)

```lean
theorem my_go_fn_ok ... : GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec my_go_fn_cc myStack mySpec) :=
  goAbiCallOk_of_midFn_ext 1 0 my_go_fn_l2
    [ Arm64ExtCalleeGo.ofGoAbiCallOk 0 1 helper_addr helperStack helperSpec helper_ok ]
    myStack mySpec
    (fun envCtx _ _ _ hEnvCalls =>
      my_go_fn_lowerSoundWith onExit pl ctx envCtx maxCalleeStack _ hCode hVen hStackLe
        (Arm64ExtCalleeGo.lowerCallsBridge hEnvCalls (by intro d hd; ...)))
    (fun args => by
      prog_inline; intro ab _; prog_steps_block          -- discharges `GoStackGuardRO` via `goStackGuard_small_*`
      prog_ext_call! => (ptr, len, cap)                  -- 3-tuple slice return unpack + persistent `GoStackGuardRO` framing
      prog_steps_block; prog_reclaim; sep_perm)
-- Lift to top-level `AbiCallOk ... (myStack + 8) .goInternal`: `abiCallOk_of_goAbiCallOk my_go_fn_ok`
```

---

## 6. Certified Block & Counted-Loop Functionalization (`ProofLib.Arm64.V5.Functionalize`)

Re-exported automatically by [`ProofLib.Arm64.V5`](../V5.lean) (`Role::Proof`, `0 TCB`). Collapses straight-line pure/SIMD/crypto blocks, static-offset memory blocks (including uninitialized output buffers and out-of-order byte stores), multi-block DAGs, and symbolic-`n` affine counted loops into pure executable Lean functions checked by `decide +kernel` + `rfl`, replacing per-instruction `wpOps` separation-logic proof terms with one-time ISA-level soundness metatheorems:

- **Pure + SIMD/Crypto Straight-Line Blocks ([`FunctionalizeBlock.lean`](FunctionalizeBlock.lean)):**
  - `checkPureTypedOps` + total `evalPureTypedOps` (`wpOps_of_pureTypedOps`, `wpBlockTerm_of_pureTypedBlock`, and `.traced` zero-leakage `wpTracedOps_of_ditSafePureTypedOps` / `wpTracedBlock_of_ditSafePureTypedBlock`).
  - General `FuncMem` blocks with deterministic AArch64 NEON/crypto/FP `Op.isaRaw` (`checkFuncOps`, `evalFuncOps`, `wpOps_of_evalFuncOps`, `wpBlockTerm_of_evalFuncBlock`, and `.traced` `wpTracedBlock_of_evalCtFuncBlock`).
- **Static-Offset Memory Blocks & Read-Only Oracles ([`FunctionalizeStatic.lean`](FunctionalizeStatic.lean)):**
  - `checkStaticOps` statically tracks pointer-offset provenance (`AbsStaticVal.ptr slot off`) and per-byte initialization masks (`StaticSlotSpec.rwUninit` / `.ro`), discharging out-of-order loads/stores into uninitialized buffers without runtime `(addr - base).toNat` subtraction (`wpOps_of_evalStaticOps`, `wpTracedOps_of_evalStaticOps`, with secret-independent `staticOpsTrace`).
  - Use `evalStaticOpsWithRo` (`wp{,Traced}Ops_of_evalStaticOpsWithRo`, `roReadU64s` + `roReadU64s_sound_two_uninit_ro`, `interpFuncMem_two_{uninit_ro,init_ro,uninit_ro_out}`, `interpFuncMem_one_{uninit,init}`) so reads from symbolic `List (BitVec 8)` read-only buffers reduce by `rfl`.
  - Split large blocks at DAG checkpoints with `evalStaticOpsWithRo_append` or `evalPureTypedOps_append` when needed.
- **Symbolic-`n` Counted Loops & Multi-Block CFGs ([`FunctionalizeLoop.lean`](FunctionalizeLoop.lean)):**
  - `checkPureCountedLoop fn blkId = some info` certifies pure + crypto/`UMULH` self-looping blocks (`wpBlockTerm_of_pureCountedLoop` for `.erased`, `wpTracedBlock_of_ditSafePureCountedLoop` for `.traced` CT with exact trip-count-only trace `PureLoopInfo.ditSafeLoopTrace`), paired with `affineCountdown{32,64}_{step,done}`.
  - Memory-mutating & early-exit counted loops: `wpBlockTerm_of_funcCountedLoop`, `wpTracedBlock_of_ctFuncCountedLoop`.
  - Multi-block DAGs & concrete-count loops: `checkFuncFn` / `evalFuncCfg` (`wp{Block,Fn}Term_of_evalFuncCfg`, `wpTraced{Block,Fn}_of_evalCtFuncCfg`).

```lean
-- Pure counted loop (e.g. `.traced` CT symbolic-n squaring loop):
private def myLoop := (checkPureCountedLoop myFn 1).get (by decide +kernel)
private theorem myLoop_chk : checkPureCountedLoop myFn 1 = some myLoop :=
  (Option.some_get (h := (by decide +kernel : (checkPureCountedLoop myFn 1).isSome))).symm
-- Discharge all `n + 1` iterations in 1 step using a pure `Inv : Nat → List Val → Prop`:
refine wpTracedBlock_of_ditSafePureCountedLoop hCallMono myLoop_chk (by decide +kernel) Inv
  hStep hDone n initArgs tr (by simp [valsHaveTys, myFn, Val.ty]) hInit hExit
```

---

## 7. Certified V5 Constant-Time & Write-Origin Lifting (`CtLift` & `OriginLift`)

Re-exported automatically by [`ProofLib.Arm64.V5`](../V5.lean) (`Role::Proof`, `0 TCB`):

- **Certified Functional-to-Constant-Time Lifting ([`CtLift.lean`](CtLift.lean)):** Lifts an existing `.erased` Tier-0 (`wpFnTerm`) or Tier-1 (`BufReaches`) functional proof into a `.traced` constant-time judgment with zero manual trace re-stepping once `checkV4FnCt fn entryPub allowLoad = true := by decide` passes:
  - Tier 0: `wpFnTerm_to_wpTracedFn_ct` and `ctFnSpecAt_of_wpFnTerm_ct`.
  - Tier 1: `bufReaches_to_wpTracedFn_ct` and `ctFnSpecAt_of_bufReaches_ct`.
  - *(For ISA-level byte-slice lifting directly from `subroutine_ok_with` / `AbiCallOk` to `Specs.Dsl.ComputesCT`, see [`ProofLib/Arm64/CT.lean`](../CT.lean).)*
- **SSA-Level Certified Read-Only & Write-Origin Lifting ([`OriginLift.lean`](OriginLift.lean)):** Certifies by `decide` which base origins (`V4Origin`: `.alloca`, `.param`, `.paramDyn`, `.sym`, `.constInt`) a `V4Fn` may write under a `V4WritePolicy` (`checkV4FnWriteOrigins fn policy = true`, `checkV4FnReadOnly fn = true`, backed by `checkV4FnWriteOrigins_sound` and `v4Origin_evalCorePureOp_sound`). *(For ISA-level byte-slice read-only base-origin lifting into `Specs.Dsl`, see [`ProofLib/Arm64/Origin.lean`](../Origin.lean).)*

---

## 8. Common Pitfalls & Performance Tips

- **Module hygiene & `.olean` cones:** Start every proof file with `module`, keep `Arm64Bridge`, `Sep.Tactics`, and generated `*V4`/`*Decomp` files as **private** `import`s, and use `public import` only for types appearing in exported theorem signatures.
- **RSS budgeting via semantic 2-file splits:** Never pack a 4–6 function cluster's helpers and top-level caller into one monolith. Put leaf helpers + shared `MidProg` definitions in `*Helpers.lean` and the top-level caller + machine linking in the main file so each module builds fast with low peak RSS.
- **Large pure DAGs (`buf_pure N` / `funcm_pure N` / `prog_pure_n N`):** Unbounded `buf_steps` / `prog_steps` on 50+-op straight-line pure blocks builds huge intermediate terms; chunk with `buf_pure 8`, `funcm_pure 8`, or `prog_steps_block` + `prog_pure_n N` and `have`/`generalize` intermediate bitvector expressions.

| Symptom / Failure | Fix |
|---|---|
| `checkMem2Reg fn plan = true := by decide` returns `false` | Check `retArities` covers every `CallConvId` called in `fn`, verify `fields`/`kept` are disjoint and in-bounds, and set `entryAbs := inferEntryAbs fn retArities`. |
| `prog_steps` crosses into a loop header or stalls on big blocks | Use `prog_steps_block` (stops at first branch/jump out of the block) and chunk pure runs with `prog_pure_n N`. |
| `prog_ext_call!` cannot auto-resolve `withCall` or drops `.rodata` | Build `ext` with `Arm64EnvCtx.withCall` (or pass `hExt` explicitly); mark read-only memory `ptsTo addr .discarded bs` so `IsPersistent` framing keeps it automatically. |
| `prog_alloca_split` / `prog_reclaim` cannot match stack slots | Ensure split sizes sum to the slot size; `prog_reclaim` handles `AllocaSlot.size`, `midAllocaRes` pure bounds, and stack-targeted `ptsToU*` automatically. |
| `Arm64ProgLinked[Tpidr]` certificate flavor / stack mismatch | Lift `*NoTpidr` certs via `arm64NoTpidr_to_with` / `arm64NoTpidr_to_tpidr` and weaken stack bounds via `arm64NoTpidrWith_mono_stackNeed` / `arm64TpidrWith_mono_stackNeed`. |
| `buf_load idx` / `buf_store idx` fails on offset arithmetic | Normalize `base + off` with `BufCell.read_*` / `BufCell.write_*` (e.g., `BufCell.read_init_at`, `BufCell.read_init_zero`, `BufCell.read_init_w8`, `BufCell.write_init_w8`, `BufCell.write_uninit_w64_zero_eq`) or `BufFuncMReaches.load_uninit_exact_at`. |
