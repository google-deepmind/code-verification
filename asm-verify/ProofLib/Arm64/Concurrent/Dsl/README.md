# Concurrent AArch64 Specification DSL (`ProofLib.Arm64.Concurrent.Dsl`)

Zero-TCB (`Role::Proof`) specification DSL porting the readable `Specs.Dsl` (`c_spec` / `rust_spec`) surface onto the unified higher-order Iris-ARM64 concurrency program logic (`ProofLib.Core.MtWpUnified.wpModeStop`).

## Module Map

| Module | Purpose |
| --- | --- |
| [`Core.lean`](Core.lean) | Named configuration inductives (`ExclMonMode`, `CalleeMode`, `TraceMode`, `StackMode`), stack/points-to helpers (`mtStackUninit`, `mtStackBytes`, `mtPtsTo8`, `mtPtsTo16`, `mtPtsTo128`), opt-in `MtSemType`, `MtFnSpec`, definitional lowering (`mtFnPre`, `mtFnCont`), propositional `MtFnTriple` / `MtFnTripleWith`, and first-class persistent `FnSpecAtMt` with exact bijections (`fnSpecAtMt_iff_mtFnTriple`, `fnSpecAtMt_iff_mtFnTripleWith`), `wpStop`/`twpStop` bridges, and rule-of-consequence `MtFnTriple.conseq`. |
| [`Macro.lean`](Macro.lean) | `mt_c_spec` / `mt_rust_spec` top-level commands (supporting doc comments, `@[expose]`, `public`/`private`, `abbrev`) and inline `mt_fn_spec%` term macro for interface `structure` fields, theorems, and higher-order callback contracts. |
| [`Tactics.lean`](Tactics.lean) | `MT-IPM` integration tactics: `mt_spec_unfold`, `mt_spec_start`, `mt_call`, and `mt_spec_ret` (plus `mt_wand_uncurry`). |
| [`../Dsl.lean`](../Dsl.lean) | Public umbrella re-exporting `Core`, `Macro`, and `Tactics`. |

## Quick Usage

### Top-Level Specification (`mt_c_spec`) & Persistent `FnSpecAtMt`

```lean
import ProofLib.Arm64.Concurrent.Dsl

open ProofLib.Arm64.Concurrent.Dsl

public mt_c_spec mutex_lock_spec {Extra : Nat → Iris.GFunctor}
    (RuntimeCode : MtIPropFor Extra)
    (Mutex : Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra)
    (N : Namespace) (R : MtIPropFor Extra)
    fn% (m : ptr) : void
  where
    mask_contains N.mask
    excl_mon clobber
    requires RuntimeCode ∗ Mutex N m R
    ensures R
```

### Inline Interface Fields (`mt_fn_spec%`)

```lean
structure MyAllocApi (Extra : Nat → Iris.GFunctor)
    (stop : MtState → List Arm64.Effect → Prop) (mallocPc : BitVec 64) where
  IsAllocator : MtIPropFor Extra
  ThreadSlotOwn : BitVec 64 → MtIPropFor Extra
  AllocCredit : Nat → MtIPropFor Extra
  BlockOwn : BitVec 64 → Nat → List (BitVec 8) → MtIPropFor Extra
  stackNeed : Nat
  malloc_wp :
    MtFnTriple stop mallocPc (mt_fn_spec%
      fn% (size : usize) : (ret : ptr)
      ∀ (tpVal : BitVec 64)
      where
        mask ⊤
        excl_mon arbitrary
        stack stackNeed
        requires_cond size.toNat ≤ 65536
        requires IsAllocator
        tpidr tpVal
        preserves ThreadSlotOwn tpVal
        requires AllocCredit size.toNat
        exists (bs : List (BitVec 8))
        ensures BlockOwn ret size.toNat bs)
```

### Proving & Calling Inside `MT-IPM`

- **Callee proof**: `mt_spec_start as ...` enters `MT-IPM` with `(x, tid, E, rb, r, hMask, hStk, hPre)` in scope; finish with `mt_spec_ret hCont`.
- **Caller proof**: `mt_call hSpec with wit` invokes any `FnSpecAtMt` hypothesis (persistent or spatial), `MtFnTriple`, `MtFnTripleWith`, or `_ ⊢ FnSpecAtMt` theorem, automatically bridging `wpModeStop` ↔ `wpStop`/`twpStop`, discharging trivial pure obligations (`True`, `rfl`, `assumption`), and framing matching resources.

## Building & Testing

```bash
timeout 600 lake -d ProofLib/Arm64 build --no-ansi --wfail \
  ProofLib.Arm64.Concurrent.Dsl ProofLib.Arm64.Testing.Concurrency.ConcurrentSpecDslTests
```
