# `Hashbrown` x86-64 Machine-Code Proofs (`Proofs/X86`)

Whole-binary static x86-64 verification of `hashbrown-cli` against `CaseStudies/Hashbrown/Spec/TopX86.lean`, exported in `CaseStudies/Hashbrown/Theorems/TopX86.lean` (`hashbrown_cli_x86_universal : HashbrownCliX86UniversalStmt`).

## Key Invariants & Architecture
- **SSE2 16-byte control groups**: `SwissTable16.lean` and `MapSpecs.lean` model x86-64 SSE2 16-byte group probes (`tableAllocBytes16 buckets = 17 * buckets + 16`, matching `VerifiedLibraries.MallocngX86.tableAllocBytes16` and `tableAllocCost16`), with `entries.length ≤ 2^29`, tombstone monotonicity (`entries'.countP isDeleted`), and `Pure.CliModel.weightInv`.
- **Single-heap `TablePool` threading**: `RustMainDefs.lean` and `RustMain.lean` thread a single `HbAllocModel.Pool` + cold-start `StdoutRes` flag + fractional `ThreadId` `StderrUnix.stderrRefWriteAll_tidInit_fnSpecAt`.
- **Linking**: `LinkAlloc.lean` wires `VerifiedLibraries.MallocngX86.Proofs.TablePool` (`PoolInitHeap`, `TablePool`, `TableStdoutBorrow`); `LinkIo.lean` and `LinkCrt.lean` reuse `MuslRustX86.{RustIoGlue,RustCrtGlue,InitFiniArray,ReadWrite}`; `ExecveLink.lean` closes the concrete static ELF via `elab_x86_static_carve` and `crt_elfRunsTo_of_carve_static_with_tls_vm .gib64`.
