# `CaseStudies.MiniThreadRT` Proof Architecture (`Proofs/`)

Untrusted proof suite (`Role::Proof`, zero TCB cost) verifying the shared `MiniThreadRT` C concurrency runtime (`34` functions / `444` instructions) once behind a sealed interface and proving whole-binary multi-threaded panic-freedom for all 10 concurrent C programs parametrically against that interface.

## Module Map

| Directory / File | Scope | Role & Key Exports |
|---|---|---|
| [`Pure/Models.lean`](Pure/Models.lean) | Shared pure specs (595 LOC) | Functional models and algebraic lemmas for all 10 programs (`crc32TableUpdate_eq`, `kvInsertAll_spec`, `stencilStep_range_eq`, `tsIdx_tsPack`, merge-sort and byte-summary lemmas). |
| [`Runtime/Interface.lean`](Runtime/Interface.lean) | Sealed runtime API (534 LOC) | `MtRuntimeAddrs` (sparse `Option (BitVec 64)` map for `--gc-sections` binaries) and sealed `MiniThreadRTIface Extra addrs` with opaque predicates (`RuntimeCode`, `Mutex`, `AtomicI64`, `AtomicU64`, `WaitGroup`, `Chan`, `Cond`, `Barrier`, `OnceCell`) and all runtime Hoare triples. |
| [`Runtime/StartAndStdin.lean`](Runtime/StartAndStdin.lean) | `_start`, `mt_exit_group`, `mt_panic`, `mt_read_stdin_limit`, `mt_memeq` | Process entry, `SYS_read` bounded stdin loop, byte comparison, and `SYS_exit_group(0)` exit. |
| [`Runtime/Sync.lean`](Runtime/Sync.lean) | `mt_mutex_*`, `mt_atomic_i64_*`, `mt_wg_*` | LSE spin-futex mutex (`CompiledSpinLockInv`), atomic `i64` (`ldaddal`/`ldar`), and WaitGroup (`GhostVarUR Nat`, `AuthSetUR Nat`, `ExclTokUR`). |
| [`Runtime/Chan.lean`](Runtime/Chan.lean) | `mt_chan_{init,send,recv,close}` | Bounded MPMC ring-buffer channel with ghost queue/close view-shifts and futex waiting. |
| [`Runtime/Spawn.lean`](Runtime/Spawn.lean) | `mt_spawn` | `SYS_clone(0x50f00)` retry loop (`-EAGAIN`-resilient) + child `SYS_exit(0)` epilogue. |
| [`Runtime/PureHelpers.lean`](Runtime/PureHelpers.lean), [`Runtime/Crc32.lean`](Runtime/Crc32.lean), [`Runtime/SortU64.lean`](Runtime/SortU64.lean) | `mt_crc32_update`, `mt_merge_u64`, `mt_sort_u64` | Shared sequential runtime helpers lifted to `wpStop` (`sortStackNeed n := 64 * sortStackDepth n`). |
| [`Runtime/AtomicU64AndCond.lean`](Runtime/AtomicU64AndCond.lean) | `mt_atomic_u64_{init,load,cas}`, `mt_cond_{init,wait,signal,broadcast}` | LSE 64-bit `casal`/`ldar` atomic specs and futex condvar parameterized over abstract `MutexPred`. |
| [`Runtime/Barrier.lean`](Runtime/Barrier.lean) | `mt_barrier_{init,wait}` | Reusable `N`-thread generation barrier using built-in Slot-7 `ExclAuth Nat` (zero extra `GFunctor`s, zero 32-bit generation wraparound side condition). |
| [`Runtime/Once.lean`](Runtime/Once.lean) | `mt_once_{init,call}` | Lazy 3-state blocking `OnceCell` using fractional `ptsTo32` (`halfFrac` ownership held by the winning initializer across `blr x1` — zero ghost state required). |
| [`Runtime/Impl.lean`](Runtime/Impl.lean) | Sealed concrete instantiation (1,666 LOC) | `MtStdExtra` (`MtDefaultExtra`), sealed `miniThreadRTImpl : MiniThreadRTIface Extra addrs`, and sparse `mtRuntimeCodeFromAtoms` + `runtimeCode_of_atoms` bridges turning carved ELF `CodeAtom`s into `(miniThreadRTImpl addrs).RuntimeCode`. |
| [`Programs/<Prog>*.lean`](Programs/) | 10 concurrent program proofs (59 modules) | Every worker/helper/`c_main` spec is proved strictly parametrically over an abstract `rt : MiniThreadRTIface Extra addrs` (importing only `Runtime.Interface`, never internal `Runtime.*` modules). Only `<Prog>.lean` privately imports `Runtime.Impl` at the final `ElfBridge` link step. |

## Key Invariants & Modularity Conventions

1. **Strict Sealed-Runtime Abstraction**:
   - No file in `Programs/` may import `Runtime.{StartAndStdin,Sync,Chan,Spawn,PureHelpers,Crc32,SortU64,AtomicU64AndCond,Barrier,Once}`.
   - Program proofs depend only on `Runtime.Interface` (`MiniThreadRTIface`) and `Proofs/Pure/Models.lean`, and instantiate `rt := miniThreadRTImpl addrs` solely in the top-level `<Prog>.lean` ELF-linking theorem.
   - Programs needing custom ghost cameras prepend them onto `MtStdExtra` (`consExtra MyCam MtStdExtra`) so all three WaitGroup `InConstG` instances synthesize automatically.

2. **Verified Runtime Ghost Protocols**:
   - **`OnceCell` (`Runtime/Once.lean`)**: Zero ghost state; `onceBody o Pre Post` splits `ptsTo32 o (.own 1) 1#32` into `halfFrac ∗ halfFrac` so the unique `casal 0 → 1` winner keeps one half across `blr x1` and recombines it to write `stlr #2`.
   - **`Barrier` (`Runtime/Barrier.lean`)**: Uses built-in Slot-7 `ExclAuth Nat` parity tokens (`2 * r` ready vs `2 * r + 1` arrived-waiting); because round `r + 2` cannot complete while thread `i` has not left round `r`, waiting threads only observe `curGen ∈ {r, r + 1}`, where `BitVec.ofNat 32 (r + 1) ≠ BitVec.ofNat 32 r` unconditionally for all `r : Nat`.
   - **2-Phase Lock-Free Treiber Stack (`Programs/CasTreiberStack*.lean`)**: Pushers exclusively own disjoint pre-allocated nodes in Phase 1; after `g_wg_push`, `main` freezes node values/next pointers persistently (`DFrac.discard`), making Phase 2 concurrent pops ABA-free without opening `g_head`'s invariant for node reads.
   - **4-Round Ping-Pong Stencil (`Programs/BarrierStencil*.lean`)**: Each barrier round shift `hshift r` reassembles `W` write slices of the newly computed buffer into full ownership and splits it into `W` read fractions for round `r + 1`, while recombining the previous read buffer into `W` disjoint write slices.

3. **Tactic & Build Hygiene Lessons**:
   - **Avoid `∗` / `|={⊤, ⊤}=>` notation clashes**: Never import `ProofLib.Process.ElfInit` or `ProofLib.Process.StaticCarveCore` alongside `Iris.BI` in the same module without scoping (`ProofLib.Process.FastElfCore` + `ProofLib.Process.ElfInitCore` or `local infixr:65 " ∗ᵢ " => Iris.BI.BIBase.sep`).
   - **Fast ELF slice verification**: Never run `rfl` or `decide +kernel` directly on `file_bytes%` `noncomputable def` byte lists; use `FastElfCore.parseFor_ok_of_fastCheckElfDesc` and `SliceTree` / `checkSliceTree_sound` over the pre-generated `*Placement.lean` slice constants.
   - **Module isolation**: Every `.lean` file begins with `module`; `Generated.*` and proof-only dependencies are strictly private `import`s; zero `import all`, zero `ProofLib.Core.Model`, zero `bv_decide`, and zero `noncomputable def` on `Prop`s.
