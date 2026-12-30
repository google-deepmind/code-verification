# `ProofLib/Core`: Re-Exported Object/Syscall Helpers vs. Sealed Iris Internals

`ProofLib/Core/` splits sharply into **6 publicly re-exported user-facing modules** (zero `Iris` imports, re-exported automatically by `public import ProofLib.Arm64`) and **62 sealed internal model & `prooflib-core` modules** (private to `ProofLib/Arm64/Logic/Core.lean` and `ProofLib/Arm64/Logic/Generic.lean`).

> [!IMPORTANT]
> **DO NOT search, import, or read `Core/World*.lean`, `Core/GroundBridge*.lean`, `Core/VaSlots*.lean`, `Core/GenericModel*.lean`, or `Core/Model*.lean` when writing proofs!**
> Those 62 internal files contain the sealed `Iris` camera, step-indexed `SafeRun` / `SafeRunEff` models, generic `Arm64.Program` / interactive syscall models, and adequacy proofs; they are privately imported inside [`../Logic/Core.lean`](../Arm64/Logic/Core.lean) and [`../Logic/Generic.lean`](../Arm64/Logic/Generic.lean) and inaccessible behind opaque `SepProp`.
> - For `SepProp`, world resources, `Reaches`, `AbiCallOk`, and Linux `SVC #0` Hoare rules, read **[`../Logic/README.md`](../Arm64/Logic/README.md)**.
> - For relocatable atoms, placements, `.rodata`, and static ELF linking, read **[`../Object/README.md`](../Arm64/Object/README.md)** and **[`../SymExec/README.md`](../Arm64/SymExec/README.md)**.

---

## 1. The 6 User-Facing Re-Exported Modules

All six modules below have **zero `Iris` imports** and are re-exported by `public import ProofLib.Arm64`:

### [`Lo12Reloc.lean`](../Arm64/Core/Lo12Reloc.lean) (`namespace AtomSep`)
Standalone single-relocation combinator and `:lo12:` memory load/store steppers decoupled from the symbolic execution tactic engine:
- **Relocation decoding**: `with_atom_singleReloc`, `lo12RelocScale?`, `decodeLo12MemWord?`, `decode_lo12MemWord_of_decodeLo12MemWord?`, `singleRelocProp_lo12`.
- **Relocated `:lo12:` memory steppers**: `step_atom_ldstLo12_memRead{,_slice}` and `step_atom_ldstLo12_memWrite_{ptsTo,uninit,slice,uninit_slice,uninit_prefix,uninit_suffix,uninit_exact}`.

### [`ObjUnit.lean`](../Arm64/Core/ObjUnit.lean) (`namespace AtomSep.ObjLink`)
Per-atom spatial assertions and relocation-native Hoare steppers backing `sym_*` tactics and [`../Object/README.md`](../Arm64/Object/README.md):
- **Per-atom ownership assertions** (`[SepPersistent]` except writable data/BSS):
  - `CodeAtomLoaded (atom : CodeAtom) (pl : LinkPlacement) : SepProp`
  - `CodeAtomRangeLoaded (atom : CodeAtom) (pl : LinkPlacement) (startOff endOff : Nat) : SepProp`
  - `RODataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement) : SepProp`
  - `GotSlotFrozen (pl : LinkPlacement) (tgt : TargetRef) : SepProp`
  - `VeneerLoaded (veneerAddr targetAddr : BitVec 64) : SepProp`
  - `RWDataAtomInit (atom : ObjDataAtom) (pl : LinkPlacement) : SepProp`
  - `BssDataAtomInit (atom : ObjDataAtom) (pl : LinkPlacement) : SepProp`
- **Single-instruction & $O(\log K)$ lookup helpers**: `CodeWordAt`, `CodeSingleRelocAt`, `CodeWordTree` (`CodeWordTree.Valid`, `CodeWordTree.codeWordAt_of_lookup`, range-loaded `CodeWordTree.codeWordAtRange_of_lookup` / `codeWordAtRange_of_chunkLookup`, plus 256-word chunked fallback `CodeWordTree.ValidChunk`, `CodeWordTree.codeWordAt_of_chunkLookup`, `word32OfBytesLE_of_chunkLookupRaw`, `word32MaskEq_of_chunkLookupRaw`), `BytesPartTree` (`BytesPartTree.check`, `lookup`, `lookupSpan`), `LinkPlacement.callTarget`, `LinkPlacement.callTargetAddend`.
- **`memPool` realization bridges**: `CodeAtomLoaded.of_phdrAndRealizes` / `.of_checkPhdrSlice`, `RODataAtomLoaded.of_checkPhdrSlice*` / `.of_phdrRw_freeze`, `RWDataAtomInit.of_phdrAndRealizes`, `BssDataAtomInit.of_checkPhdrBss`, `GotSlotFrozen.of_phdr_{ro,rw}`, `VeneerLoaded.of_phdr_rx`.
- **Relocation-native steppers** (invoked automatically by `sym_step`/`sym_call`/`sym_jump`):
  - Atom / range / single-reloc steppers: `step_atom_pure_noReloc`, `step_atom_adrpAdd`, `step_atom_gotPair`, `step_atom_tlsIePair`, `step_atom_single_{adrp,adrpNc,adrpGot,addLo12,gotLdr}`, `step_atom_call26*`, `step_atom_tail_jump26`, `step_atom_blr*`, `step_atom_bl_noReloc*`, `step_atom_tail_br`, `veneerLoaded_abiCallOk*`, and matching `step_range_*` / `step_singleReloc_*` / `step_word_*` variants.
- **Sub-atom slicing, placement rebinding, & dead-symbol masking**: `CodeAtomLoaded.rangeLoaded` / `sliceRangeLoaded` (default `decide +kernel`), `CodeAtomLoaded.sliceRange_noReloc`, `CodeAtomLoaded.sliceSubAtom_noReloc`, `codeAtomLoaded_rebindSym`, `*_maskDeadSyms`, `RODataAtomLoaded.of_subslice`, `CodeAtomLoaded.of_equiv`, `roDataAtomLoaded_{bounds,noRelocs,extract_slice,read_byte}`.

### [`SyscallDefs.lean`](../Arm64/Core/SyscallDefs.lean) (`namespace AtomSep`, plus `Arm64.SIGABRT_BIT`)
Pure syscall payload transformations, validity predicates, page-alignment helpers, and VA-slot granularity parameters shared with [`../Logic/Syscalls.lean`](../Arm64/Logic/Syscalls.lean):
- **`SYS_ppoll` & signal payloads**: `ppollClearRevents`, `ValidPpollStdioBuf`, `length_sigAction_toBytes`, `length_sigAltStack_toBytes`, `ValidRtSigactionSet`, `updateSigActions`, `evalRtSigactionUpdate`, `evalRtSigactionPending`, `ValidRtSigprocmaskHow`, `evalRtSigprocmaskUpdate` (`_block`/`_unblock`/`_setmask`), `evalSigAltStackUpdate`, `ValidSigAltStackSet`.
- **Page alignment & canonical user VA**: `pageAlignUp_{mod,pos,mono,eq_self,zero}`, `le_pageAlignUp`, `untaggedAddr_of_{le,lt}_userVaLimit`.
- **`SYS_madvise` classification**: `isMadviseBehaviorValid`, `isMadviseNoopHint`, `isMadviseBehaviorValid_of_isMadviseNoopHint`.
- **Anonymous-`mmap` VA-slot granularity (`VaGranularity`)**: `.gib64` (default), `.gib2`, `.gib1`, `.mib512`, `.mib256`, `.mib64`, with `.slotBytes`, `.numSlots`, `.lowerSkip`, `.initSupply`, `.maxVmaBytes`, and multi-slot medium/large-VMA definitions (`mib64MedMaxVmaBytes`, `mib64MedVaReserve`, `mib64LargeMaxVmaBytes`, `mib64LargeVaReserve`, `maxLargeVmaBytes`, `largeMmapReserve`, `vmaTokenSlotCost`).

### [`SyscallFsDefs.lean`](../Arm64/Core/SyscallFsDefs.lean) (`namespace AtomSep`)
Pure time, VFS, and vectored I/O payload helpers shared with [`../Logic/SyscallsFs.lean`](../Arm64/Logic/SyscallsFs.lean):
- **`timespec` / `stat` / `lseek`**: `length_encodeTimespec` (`= 16`), `length_encodeLinuxStat` (`= 128`), `SEEK_SET` / `SEEK_CUR` / `SEEK_END` (with compatibility aliases `SEEK_SET_W32`, `SEEK_CUR_W32`, `SEEK_END_W32`), `lseekBaseOffset`.
- **Pathnames, `openat`, & VFS updates**: `cStringOfBytes`, `OPEN_AUX_MASK`, `OPEN_WRONLY_CREAT_TRUNC_BASE`, `OPEN_RDWR_CREAT_TRUNC_BASE`, `ValidRelFilePath`, `updateFsEntries` (`_self`, `_ne`, `_idem`), `spliceFileWrite` (`_nil`, `_of_ne_nil`, `_append`).
- **`struct iovec` serialization (`writev`)**: `encodeIovecs` (`length_encodeIovecs`), `concatIovecBytes` (`_append`).

### [`GroundDefs.lean`](GroundDefs.lean) (`namespace AtomSep`)
Pure byte-granular ground partial-heap carrier publicly re-exported by [`../Logic/Core.lean`](../Arm64/Logic/Core.lean) (zero `Iris` imports):
- **Carrier & relations**: `GroundCell` (`.rw`, `.ro`, `.protNone`, `.lazy`), `GroundHeap`, `Disjoint`, `union`, `GhostValid`, `PhysMatches`, `Matches`, and `Sub` for bridging ground separation-logic specifications to `SepProp` and `Reaches`.

### [`MachineSemantics.lean`](../Arm64/Core/MachineSemantics.lean) (`namespace AtomSep`)
Pluggable OS resource-algebra and relational machine-semantics interface publicly re-exported by [`../Logic/Generic.lean`](../Arm64/Logic/Generic.lean) (zero `Iris` imports):
- **Resource & machine interfaces**: `CpuView`, `DiscreteUCMRA` (`.trivial`, `.excl`, `.agree`, `.natAdd`, `.prod`, `.map`), `WorldModel`, `MachineSemantics`, and `MachineModel`.
- **Trace-prefix safety definitions**: `SafeRunUntil`, `SafeForN`, `SafeForeverState`, and `Reachable` (with monotonicity and safety transfer lemmas).

---

## 2. The 62 Sealed Internal Model & `prooflib-core` Modules (Engine Internals Only)

Never import or read these files in user proofs — every theorem they expose is already re-exported in sealed form via [`../Logic/README.md`](../Arm64/Logic/README.md):

| Internal Module(s) | Sealed Engine Role |
|---|---|
| `World*.lean`, `LinuxWorld.lean`, `LinuxMemHelpers.lean`, `VaSlots*.lean`, `Dfrac.lean`, `SyscallArch.lean`, `Pkg.lean` | `Iris` `WorldUR` resource algebra (`OFEs`/CMRAs for memory, registers, FDs, signals, VA-slot pools, ghost state), `StateInterp`, and ISA-neutral `prooflib-core` plumbing. |
| `GroundBridge*.lean`, `ObjUnitCore.lean`, `SyscallDefsCore.lean`, `SyscallFsDefsCore.lean`, `MachineSemanticsCore.lean` | Sealed `Iris` `GroundHeap` bridge and ISA-neutral `prooflib-core` helper cores. |
| `GenericModel*.lean`, `ModelProg.lean` | OS-parametric `Iris` model (`ExecAtRawFor`, `ReachesRawFor`, `SafeForeverRaw`) over `MachineModel` and generic `Arm64.Program` support (`ExecAtProg`, `ReachesProg`, `AbiCallOkProg`). |
| `Model.lean`, `ModelCore.lean`, `ModelIcache.lean`, `ModelEffects*.lean`, `ModelAtomics.lean`, `ModelReactiveServer*.lean` | Step-indexed `ExecAt` / `SafeRun` adequacy model, AArch64 W^X I-cache coherency (`ModelIcache`), effect-traced `SafeRunEff` / `ExecAtEffRaw` & reactive-server (`always`/`Responsive`) adequacy models, instruction/memory step rules, and LSE/LL-SC atomic transitions. |
| `ModelSyscalls*.lean`, `ModelBasicSyscallsCore.lean`, `ModelStdinExit.lean`, `ModelSignalSyscallsCore.lean`, `ModelOracleSyscalls*.lean`, `ModelFsHelpers.lean`, `ModelFileSyscalls*.lean`, `ModelDirOpenSyscalls.lean`, `ModelReadvCore.lean`, `ModelInteractive*.lean` | Internal `Iris`-level proofs for exit (incl. stdin-witnessing exit), signals, `ppoll`, `getrandom`/`clock_gettime`/read-only `/dev/urandom`, stdio, interactive stdio/fs streams & divergence, `readv`/`writev`, and VFS file/dir/`openat` syscalls. |
| `ModelVmSyscalls*.lean`, `ModelVmProtect*.lean`, `ModelVmRemap*.lean`, `ModelVmBrkMadvise.lean`, `ModelVmMadviseCore.lean` | Internal `Iris`-level proofs for `mmap`, `munmap`, `mprotect`, `mremap`, `brk`, and `madvise`. |
| `MtCameras.lean`, `MtWorld.lean`, `MtWorldBridge.lean`, `MtInvariants.lean`, `MtWpUnified.lean`, `MtAdequacyUnified.lean`, `MtWp.lean`, `MtSteps.lean`, `MtAdequacy.lean`, `MtCoreBridge.lean` | Unified multi-threaded SC concurrency core (`MtIPropFor Extra`, `wpModeStop`/`wpStop`/`twpStop`, later credits `£ n`, Slot-13 `ExclMonUR`, `singleThread`/`multiThreaded` spawn mode, and `ProcessPartialRunsTo` adequacy) backing both the open `MtIPropFor Extra` library and the sealed `SepProp` facade. |
