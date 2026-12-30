/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Meta.Compat
public import ProofLib.Core.Pure
public import ProofLib.Arm64.Solvers
public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Core.Object.ReifyAtom
public meta import ProofLib.Core.Object.ReifyAtom
public import ProofLib.Arm64.Object.PlacementTransport
public import ProofLib.Arm64.Specs.Allocator
public import ProofLib.Arm64.BV.SimdEval
public import ProofLib.Core.BV.BitOpsEval
public import ProofLib.Arm64.BV.MemEval
public import ProofLib.Arm64.BV.Atomics
public import ProofLib.Core.BV.AC
public import ProofLib.Core.BV.Solve
public import ProofLib.Core.BV.SliceSmt
public import ProofLib.Core.BV.LimbSmt
public import ProofLib.Core.BV.SmtOracle
public import ProofLib.Core.Sep.Tree
public import ProofLib.Arm64.Sep.Tactics
public import ProofLib.Arm64.Sep.Focus
public import ProofLib.Arm64.Sep.Array
public import ProofLib.Arm64.Sep.StackFrame
public import ProofLib.Arm64.ABI.Sret
public import ProofLib.Core.ABI.StructPack
public import ProofLib.Arm64.ABI.RodataReloc
public import ProofLib.Arm64.ABI.RustRepr
public import ProofLib.Arm64.Codec
public import ProofLib.Arm64.SymExec.FnRegistry
public import ProofLib.Arm64.SymExec.Stepper
public import ProofLib.Arm64.SymExec.BlockChunk
public import ProofLib.Arm64.SymExec.InvFrame
public import ProofLib.Arm64.ABI.DeriveFnSpecs
public import ProofLib.Arm64.ABI.FrameAuto
public meta import ProofLib.Arm64.ABI.FrameAuto
public import ProofLib.Arm64.Process.ElfInit
public import ProofLib.Arm64.Process.StaticCarve

/-!
# Clean-Slate Program Logic, Relocation-Native Symbolic Execution, & ELF Linking (`ProofLib`)

Top-level umbrella module for Arm D's compositional verification infrastructure:
- `ProofLib.Pure`: ISA-free pure byte, alignment, slice, SIMD lane, and wire-format helpers.
- `ProofLib.Solvers`: deterministic non-BV, non-SMT pure solvers (`list_solve`, `list_norm`, `nat_ring`, `nat_divmod`, `cond_norm`, `cond_solve`, `cond_solve!`, `list_sum_solve`, `enc_cursor_solve`, `cursor_solve`, `enc_cursor_norm`).
- `ProofLib.Logic`: strictly sealed `SepProp`, `Dfrac` ownership, `Reaches`, syscall specs, and `AbiCallOk`.
- `ProofLib.Core.ObjUnit`: per-atom `CodeAtomLoaded` / `RODataAtomLoaded` / `GotSlotFrozen` / `VeneerLoaded` assertions and relocation-native steppers.
- `ProofLib.Specs.Allocator`: existential allocator interface `AllocIface`.
- `ProofLib.BV.MemEval`: total pure GPR/SIMD memory evaluator and subslice `Reaches` steppers.
- `ProofLib.BV.Atomics`: pure LSE atomic RMW (`CAS*`, `SWP*`, `LD<op>*`) and `STXR*`/`STLXR*` evaluators and subslice `Reaches` steppers.
- `ProofLib.Sep.Tactics`: reflected `sepBig` spatial tactics (`sep_perm`, `sep_cancel`, `sep_frame`, `sep_rw`, `sep_apply`).
- `ProofLib.ABI.RustRepr`: canonical `rustc` pointer/niche layout predicates (`RustSliceOwn`, `RustVecOwn`, `NicheOptionOwn`, `NicheResultAt`) and `.rodata` jump-table dispatch (`sym_br_table`).
- `ProofLib.Codec`: separation-logic wire-cursor invariants and steppers (`ProofLib.Codec.Prost`).
- `ProofLib.SymExec.FnRegistry`: `@[fn_spec]` callee contract registry and `#check_fn_specs` completeness lint.
- `ProofLib.SymExec.Stepper`: `MachineRegs.mk`-normalizing symbolic execution (`sym_step`, `sym_stxr`, `sym_steps`, `sym_branch`, `sym_call`, `sym_jump`, `sym_stack_alloc`, `sym_stack_free`, `sym_ret`).
- `ProofLib.SymExec.BlockChunk`: isolated `Reaches.cut_at` chunked symbolic execution (`sym_chunk_steps`, `sym_cuts`, `sym_block_chunks`) and AdvSIMD lane bridges.
- `ProofLib.Process.ElfInit`: `ElfRunsTo` / `ElfCorrect` / `ElfSafe` adequacy, disjoint `memPool` carving, and `ExecveStackLayout`.
-/
