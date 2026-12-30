/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL
open System (FilePath)

open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

include_lake_file "../../scripts/LakeExports.lean"

structure SubLibExport where
  subDir : String
  stampName : String
  genModPrefix : String
  specs : Array ExportTargetSpec

def arm64SubLibExports : Array SubLibExport := #[
  { subDir := "Musl"
    stampName := "rustExports"
    genModPrefix := "VerifiedLibraries.Musl.Generated"
    specs := #[
      { name := "musl"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslAtoms.lean",
          "Generated/MuslAtoms.bin"
        ] }
    ] },
  { subDir := "MuslRust"
    stampName := "rustExports_musl_rust"
    genModPrefix := "VerifiedLibraries.MuslRust.Generated"
    specs := #[
      { name := "musl_rust"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslRustAtoms.lean",
          "Generated/MuslRustAtoms.bin"
        ] }
    ] },
  { subDir := "Mallocng"
    stampName := "rustExports_mallocng"
    genModPrefix := "VerifiedLibraries.Mallocng.Generated"
    specs := #[
      { name := "mallocng"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MallocngAtoms.lean",
          "Generated/MallocngAtoms.bin"
        ] }
    ] },
  { subDir := "RustStd"
    stampName := "rustExports_rust_std"
    genModPrefix := "VerifiedLibraries.RustStd.Generated"
    specs := #[
      { name := "rust_std"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/RustStdAtoms.lean",
          "Generated/RustStdAtoms.bin"
        ] }
    ] },
  { subDir := "CxxAbi"
    stampName := "rustExports_cxx_abi"
    genModPrefix := "VerifiedLibraries.CxxAbi.Generated"
    specs := #[
      { name := "cxx_abi"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/cxx_abi.cc"
        ]
        outputs := #[
          "Generated/CxxAbiAtoms.lean"
        ] }
    ] },
  { subDir := "Libcxx"
    stampName := "rustExports_libcxx"
    genModPrefix := "VerifiedLibraries.Libcxx.Generated"
    specs := #[
      { name := "libcxx"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/LibcxxAtoms.lean",
          "Generated/LibcxxAtoms.bin"
        ] }
    ] }
]

package «verified-libraries-arm64» where
  version := v!"0.1.0"
  srcDir := "../.."
  packagesDir := "../../.lake/packages"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require arm64 from "../../Arm64"
require «prooflib-core» from "../../ProofLib/Core"
require «prooflib-arm64» from "../../ProofLib/Arm64"
require «verified-libraries-core» from "../Core"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let vlDir := pkg.dir / ".."
  let genRelDir := "Generated"
  let buildDir := pkg.dir / ".lake" / "build"
  let mut allOutFiles : Array FilePath := #[]
  for entry in arm64SubLibExports do
    let libDir := vlDir / entry.subDir
    let libOutputs := entry.specs.foldl (fun acc s => acc ++ s.outputs) #[]
    let (depTrace, outFiles) ←
      ensureRustExports libDir entry.specs entry.stampName #["none"] repoRoot genRelDir entry.genModPrefix buildDir
    addTrace depTrace
    let (decTrace, decFiles, decRelOutputs) ←
      ensureDecompiles libDir "Proofs/Build/decompile.toml" depTrace entry.stampName repoRoot genRelDir buildDir
    addTrace decTrace
    let knownOutputs := libOutputs ++ decRelOutputs
    cleanupStaleGeneratedFiles (libDir / "Generated") genRelDir knownOutputs
    let outTrace ← computeRelativeFilesTrace libDir s!"outputs:{entry.subDir}" knownOutputs
    addTrace outTrace
    allOutFiles := allOutFiles ++ outFiles ++ decFiles
  return allOutFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `VerifiedLibraries.Musl.Generated

lean_lib Generated where
  roots := #[`VerifiedLibraries.Musl.Generated.MuslAtoms,
             `VerifiedLibraries.MuslRust.Generated.MuslRustAtoms,
             `VerifiedLibraries.Mallocng.Generated.MallocngAtoms,
             `VerifiedLibraries.RustStd.Generated.RustStdAtoms,
             `VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms,
             `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms]
  globs := #[.submodules `VerifiedLibraries.Musl.Generated,
             .submodules `VerifiedLibraries.MuslRust.Generated,
             .submodules `VerifiedLibraries.Mallocng.Generated,
             .submodules `VerifiedLibraries.RustStd.Generated,
             .submodules `VerifiedLibraries.CxxAbi.Generated,
             .submodules `VerifiedLibraries.Libcxx.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- Pure modules under `VerifiedLibraries.*.Proofs.Pure` (and `Mallocng.Proofs.NontrivialFree*Pure`)
-- are owned by `verified-libraries-core` (`VerifiedLibraries/Core/lakefile.toml`). Keep `roots := #[]`
-- on the libraries below so Lake resolves pure imports from `verified-libraries-core` without
-- shadowing them as local modules.

@[default_target]
lean_lib «VerifiedLibraries.Musl» where
  roots := #[]
  globs := #[
    .one `VerifiedLibraries.Musl,
    .one `VerifiedLibraries.Musl.Proofs.AtomTemplate,
    .one `VerifiedLibraries.Musl.Proofs.Bsearch,
    .one `VerifiedLibraries.Musl.Proofs.BsearchAtoms,
    .one `VerifiedLibraries.Musl.Proofs.ConcurrentStrCaseCmp,
    .one `VerifiedLibraries.Musl.Proofs.CopyTls,
    .one `VerifiedLibraries.Musl.Proofs.Ctype,
    .one `VerifiedLibraries.Musl.Proofs.CtypeAtoms,
    .one `VerifiedLibraries.Musl.Proofs.ErrnoLocation,
    .one `VerifiedLibraries.Musl.Proofs.Exit,
    .one `VerifiedLibraries.Musl.Proofs.ExitFini,
    .one `VerifiedLibraries.Musl.Proofs.InitDummy,
    .one `VerifiedLibraries.Musl.Proofs.InitLibc,
    .one `VerifiedLibraries.Musl.Proofs.InitTp,
    .one `VerifiedLibraries.Musl.Proofs.Interfaces,
    .one `VerifiedLibraries.Musl.Proofs.LibcStartInit,
    .one `VerifiedLibraries.Musl.Proofs.LibcStartMain,
    .one `VerifiedLibraries.Musl.Proofs.MemCmp,
    .one `VerifiedLibraries.Musl.Proofs.MemScan,
    .one `VerifiedLibraries.Musl.Proofs.MemScanAtoms,
    .one `VerifiedLibraries.Musl.Proofs.Memcpy,
    .one `VerifiedLibraries.Musl.Proofs.Memmove,
    .one `VerifiedLibraries.Musl.Proofs.MemmoveAtoms,
    .one `VerifiedLibraries.Musl.Proofs.MemmoveHelpers,
    .one `VerifiedLibraries.Musl.Proofs.MemmoveInBuf,
    .one `VerifiedLibraries.Musl.Proofs.MemmoveUninit,
    .one `VerifiedLibraries.Musl.Proofs.Memset,
    .one `VerifiedLibraries.Musl.Proofs.NoRelocTemplate,
    .one `VerifiedLibraries.Musl.Proofs.Read,
    .one `VerifiedLibraries.Musl.Proofs.SetThreadArea,
    .one `VerifiedLibraries.Musl.Proofs.Start,
    .one `VerifiedLibraries.Musl.Proofs.StartupStandalone,
    .one `VerifiedLibraries.Musl.Proofs.StaticInitTls,
    .one `VerifiedLibraries.Musl.Proofs.StrCaseCmp,
    .one `VerifiedLibraries.Musl.Proofs.StrCaseCmpAtoms,
    .one `VerifiedLibraries.Musl.Proofs.StrCmp,
    .one `VerifiedLibraries.Musl.Proofs.StrCmpAtoms,
    .one `VerifiedLibraries.Musl.Proofs.StrCopy,
    .one `VerifiedLibraries.Musl.Proofs.StrCopyAtoms,
    .one `VerifiedLibraries.Musl.Proofs.StrCspn,
    .one `VerifiedLibraries.Musl.Proofs.StrCspnAtoms,
    .one `VerifiedLibraries.Musl.Proofs.StrPbrk,
    .one `VerifiedLibraries.Musl.Proofs.StrSearch,
    .one `VerifiedLibraries.Musl.Proofs.StrSearchAtoms,
    .one `VerifiedLibraries.Musl.Proofs.StrSpn,
    .one `VerifiedLibraries.Musl.Proofs.StrSpnAtoms,
    .one `VerifiedLibraries.Musl.Proofs.Strchr,
    .one `VerifiedLibraries.Musl.Proofs.StrchrAtoms,
    .one `VerifiedLibraries.Musl.Proofs.SyscallCp,
    .one `VerifiedLibraries.Musl.Proofs.SyscallRet,
    .one `VerifiedLibraries.Musl.Proofs.TsdDefs,
    .one `VerifiedLibraries.Musl.Proofs.UnderExit,
    .one `VerifiedLibraries.Musl.Proofs.V5Helpers,
    .one `VerifiedLibraries.Musl.Proofs.Write,
    .submodules `VerifiedLibraries.Musl.Proofs.Ct,
    .submodules `VerifiedLibraries.Musl.Proofs.Origin,
    .submodules `VerifiedLibraries.Musl.Proofs.F128,
    .submodules `VerifiedLibraries.Musl.Proofs.Floatscan,
    .submodules `VerifiedLibraries.Musl.Proofs.Intscan,
    .submodules `VerifiedLibraries.Musl.Proofs.Math,
    .submodules `VerifiedLibraries.Musl.Proofs.Pthread,
    .submodules `VerifiedLibraries.Musl.Proofs.Qsort,
    .submodules `VerifiedLibraries.Musl.Proofs.Snprintf,
    .submodules `VerifiedLibraries.Musl.Proofs.StdioExit,
    .submodules `VerifiedLibraries.Musl.Proofs.Syscalls
  ]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.MuslRust» where
  roots := #[]
  globs := #[
    .one `VerifiedLibraries.MuslRust,
    .one `VerifiedLibraries.MuslRust.Proofs.Contracts,
    .one `VerifiedLibraries.MuslRust.Proofs.VmaContracts,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Extra,
    .submodules `VerifiedLibraries.MuslRust.Proofs.F128,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Floatscan,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Leaves,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Locale,
    .submodules `VerifiedLibraries.MuslRust.Proofs.PrintfEngine,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Pthread,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Scan,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Startup,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Stdio,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Strings,
    .submodules `VerifiedLibraries.MuslRust.Proofs.Syscalls,
    .submodules `VerifiedLibraries.MuslRust.Proofs.V4
  ]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.Mallocng» where
  roots := #[]
  globs := #[
    .one `VerifiedLibraries.Mallocng,
    .one `VerifiedLibraries.Mallocng.Proofs.AlignedAlloc,
    .one `VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase,
    .one `VerifiedLibraries.Mallocng.Proofs.AlignedAllocMmap,
    .one `VerifiedLibraries.Mallocng.Proofs.AlignedIface,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocMeta,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocMetaFast,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocMetaGrow,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocMetaMmap,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocMetaSlow,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlot,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotActivate,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotFast,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCntBase,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmap,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapMid,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapPrep,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNested,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedBase,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedMid,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedTail,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotRing,
    .one `VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase,
    .one `VerifiedLibraries.Mallocng.Proofs.Allzerop,
    .one `VerifiedLibraries.Mallocng.Proofs.Calloc,
    .one `VerifiedLibraries.Mallocng.Proofs.CallocClear,
    .one `VerifiedLibraries.Mallocng.Proofs.CallocMmap,
    .one `VerifiedLibraries.Mallocng.Proofs.CcTable,
    .one `VerifiedLibraries.Mallocng.Proofs.Deps,
    .one `VerifiedLibraries.Mallocng.Proofs.Free,
    .one `VerifiedLibraries.Mallocng.Proofs.FreeBase,
    .one `VerifiedLibraries.Mallocng.Proofs.FreeFast,
    .one `VerifiedLibraries.Mallocng.Proofs.FreeFastMid,
    .one `VerifiedLibraries.Mallocng.Proofs.FreeNoVma,
    .one `VerifiedLibraries.Mallocng.Proofs.HeapP,
    .one `VerifiedLibraries.Mallocng.Proofs.Iface,
    .one `VerifiedLibraries.Mallocng.Proofs.Inv,
    .one `VerifiedLibraries.Mallocng.Proofs.LivePoolBase,
    .one `VerifiedLibraries.Mallocng.Proofs.LivePoolCredit,
    .one `VerifiedLibraries.Mallocng.Proofs.LivePoolOps,
    .one `VerifiedLibraries.Mallocng.Proofs.Malloc,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplCycling,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplEnframe,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplEnframeBase,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplFast,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplMmap,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplMmapBase,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplSlotted,
    .one `VerifiedLibraries.Mallocng.Proofs.MallocImplSlottedCore,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFree,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNested,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedBase,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedFinalize,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedQueue,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlink,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkBase,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkRing,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkStep,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeQueue,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnmap,
    .one `VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnmapBase,
    .one `VerifiedLibraries.Mallocng.Proofs.OpenCalloc,
    .one `VerifiedLibraries.Mallocng.Proofs.Realloc,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocBase,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocEntry,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocFallback,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocInPlace,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocMremap,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocMremapA,
    .one `VerifiedLibraries.Mallocng.Proofs.ReallocShrink,
    .one `VerifiedLibraries.Mallocng.Proofs.RefundHeap,
    .one `VerifiedLibraries.Mallocng.Proofs.RefundHeapAlloc,
    .one `VerifiedLibraries.Mallocng.Proofs.RefundHeapFree,
    .one `VerifiedLibraries.Mallocng.Proofs.V5Helpers,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolAlloc,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolBase,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolIface,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolLive,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolRealloc,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolTempRealloc,
    .one `VerifiedLibraries.Mallocng.Proofs.SlabPoolTempReallocBase,
    .one `VerifiedLibraries.Mallocng.Proofs.TablePool,
    .one `VerifiedLibraries.Mallocng.Proofs.TablePoolBase,
    .one `VerifiedLibraries.Mallocng.Proofs.TablePoolStep,
    .submodules `VerifiedLibraries.Mallocng.Proofs.Ct,
    .submodules `VerifiedLibraries.Mallocng.Proofs.Gib2Bridge,
    .submodules `VerifiedLibraries.Mallocng.Proofs.V4
  ]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.RustStd» where
  roots := #[]
  globs := #[
    .one `VerifiedLibraries.RustStd,
    .one `VerifiedLibraries.RustStd.Proofs.CcTable,
    .one `VerifiedLibraries.RustStd.Proofs.Focus,
    .one `VerifiedLibraries.RustStd.Proofs.Iface,
    .one `VerifiedLibraries.RustStd.Proofs.IfaceBase,
    .one `VerifiedLibraries.RustStd.Proofs.V5Helpers,
    .one `VerifiedLibraries.RustStd.Proofs.TableAlloc,
    .one `VerifiedLibraries.RustStd.Proofs.TableAllocBase,
    .submodules `VerifiedLibraries.RustStd.Proofs.Alloc,
    .submodules `VerifiedLibraries.RustStd.Proofs.Builtins,
    .submodules `VerifiedLibraries.RustStd.Proofs.Collections,
    .submodules `VerifiedLibraries.RustStd.Proofs.CompilerBuiltins,
    .submodules `VerifiedLibraries.RustStd.Proofs.Containers,
    .submodules `VerifiedLibraries.RustStd.Proofs.Detect,
    .submodules `VerifiedLibraries.RustStd.Proofs.Env,
    .submodules `VerifiedLibraries.RustStd.Proofs.Ffi,
    .submodules `VerifiedLibraries.RustStd.Proofs.Float,
    .submodules `VerifiedLibraries.RustStd.Proofs.Fmt,
    .submodules `VerifiedLibraries.RustStd.Proofs.Fs,
    .submodules `VerifiedLibraries.RustStd.Proofs.Gib2Bridge,
    .submodules `VerifiedLibraries.RustStd.Proofs.Io,
    .submodules `VerifiedLibraries.RustStd.Proofs.Iter,
    .submodules `VerifiedLibraries.RustStd.Proofs.Random,
    .submodules `VerifiedLibraries.RustStd.Proofs.Rt,
    .submodules `VerifiedLibraries.RustStd.Proofs.Sort,
    .submodules `VerifiedLibraries.RustStd.Proofs.Str,
    .submodules `VerifiedLibraries.RustStd.Proofs.Sync,
    .submodules `VerifiedLibraries.RustStd.Proofs.Testing,
    .submodules `VerifiedLibraries.RustStd.Proofs.Unicode
  ]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.CxxAbi» where
  roots := #[`VerifiedLibraries.CxxAbi]
  globs := #[.one `VerifiedLibraries.CxxAbi, .submodules `VerifiedLibraries.CxxAbi.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.Libcxx» where
  roots := #[]
  globs := #[
    .one `VerifiedLibraries.Libcxx,
    .one `VerifiedLibraries.Libcxx.Proofs.CcTable,
    .one `VerifiedLibraries.Libcxx.Proofs.Iface,
    .submodules `VerifiedLibraries.Libcxx.Proofs.Containers,
    .submodules `VerifiedLibraries.Libcxx.Proofs.Runtime,
    .submodules `VerifiedLibraries.Libcxx.Proofs.V4
  ]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
