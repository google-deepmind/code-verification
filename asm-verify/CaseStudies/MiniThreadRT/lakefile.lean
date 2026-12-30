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

def mtCommonInputs : Array String := #[
  "Proofs/Build/build_objects.sh",
  "Implementation/mt/mt.h",
  "Implementation/mt/mt.c"
]

def exportTargetSpecs : Array ExportTargetSpec := #[
  { name := "mt"
    config := "Proofs/Build/mt.toml"
    inputs := #[
      "Proofs/Build/mt.toml"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/MtAtoms.lean",
      "Generated/MtAtoms.bin"
    ] },
  { name := "goroutine_pipe"
    config := "Proofs/Build/goroutine_pipe.toml"
    inputs := #[
      "Proofs/Build/goroutine_pipe.toml",
      "Implementation/c/goroutine_pipe.c",
      "Implementation/bin/goroutine_pipe_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/GoroutinePipeAtoms.lean",
      "Generated/GoroutinePipeAtoms.bin"
    ] },
  { name := "pipeline_reverse"
    config := "Proofs/Build/pipeline_reverse.toml"
    inputs := #[
      "Proofs/Build/pipeline_reverse.toml",
      "Implementation/c/pipeline_reverse.c",
      "Implementation/bin/pipeline_reverse_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/PipelineReverseAtoms.lean",
      "Generated/PipelineReverseAtoms.bin"
    ] },
  { name := "parallel_count"
    config := "Proofs/Build/parallel_count.toml"
    inputs := #[
      "Proofs/Build/parallel_count.toml",
      "Implementation/c/parallel_count.c",
      "Implementation/bin/parallel_count_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/ParallelCountAtoms.lean",
      "Generated/ParallelCountAtoms.bin"
    ] },
  { name := "fanout_crc32"
    config := "Proofs/Build/fanout_crc32.toml"
    inputs := #[
      "Proofs/Build/fanout_crc32.toml",
      "Implementation/c/fanout_crc32.c",
      "Implementation/bin/fanout_crc32_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/FanoutCrc32Atoms.lean",
      "Generated/FanoutCrc32Atoms.bin"
    ] },
  { name := "par_mergesort"
    config := "Proofs/Build/par_mergesort.toml"
    inputs := #[
      "Proofs/Build/par_mergesort.toml",
      "Implementation/c/par_mergesort.c",
      "Implementation/bin/par_mergesort_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/ParMergesortAtoms.lean",
      "Generated/ParMergesortAtoms.bin"
    ] },
  { name := "prodcons_queue"
    config := "Proofs/Build/prodcons_queue.toml"
    inputs := #[
      "Proofs/Build/prodcons_queue.toml",
      "Implementation/c/prodcons_queue.c",
      "Implementation/bin/prodcons_queue_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/ProdconsQueueAtoms.lean",
      "Generated/ProdconsQueueAtoms.bin"
    ] },
  { name := "mutex_kv"
    config := "Proofs/Build/mutex_kv.toml"
    inputs := #[
      "Proofs/Build/mutex_kv.toml",
      "Implementation/c/mutex_kv.c",
      "Implementation/bin/mutex_kv_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/MutexKvAtoms.lean",
      "Generated/MutexKvAtoms.bin"
    ] },
  { name := "lazy_once_crc"
    config := "Proofs/Build/lazy_once_crc.toml"
    inputs := #[
      "Proofs/Build/lazy_once_crc.toml",
      "Implementation/c/lazy_once_crc.c",
      "Implementation/bin/lazy_once_crc_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/LazyOnceCrcAtoms.lean",
      "Generated/LazyOnceCrcAtoms.bin"
    ] },
  { name := "barrier_stencil"
    config := "Proofs/Build/barrier_stencil.toml"
    inputs := #[
      "Proofs/Build/barrier_stencil.toml",
      "Implementation/c/barrier_stencil.c",
      "Implementation/bin/barrier_stencil_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/BarrierStencilAtoms.lean",
      "Generated/BarrierStencilAtoms.bin"
    ] },
  { name := "cas_treiber_stack"
    config := "Proofs/Build/cas_treiber_stack.toml"
    inputs := #[
      "Proofs/Build/cas_treiber_stack.toml",
      "Implementation/c/cas_treiber_stack.c",
      "Implementation/bin/cas_treiber_stack_c.elf"
    ] ++ mtCommonInputs
    outputs := #[
      "Generated/CasTreiberStackAtoms.lean",
      "Generated/CasTreiberStackAtoms.bin"
    ] }
]

def mtUnitSpec : String :=
  "CaseStudies/MiniThreadRT/Proofs/Build/mt.toml=CaseStudies.MiniThreadRT.Generated.MtAtoms:CaseStudies.MiniThreadRT.Mt"

def elfPlacementSpecs : Array ElfPlacementSpec := #[
  { name := "goroutine_pipe"
    elf := "Implementation/bin/goroutine_pipe_c.elf"
    elfSha256 := "291dce7d83ce44efacf5c2a8856504dae9fbf9f57a3207140f044290dc08575d"
    placementOut := "Generated/GoroutinePipePlacement.lean"
    prefixIdent := "goroutinePipe"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit", "mt_memeq",
      "mt_mutex_lock", "mt_mutex_unlock", "mt_chan_init", "mt_chan_send", "mt_chan_recv",
      "mt_chan_close", "mt_spawn", "producer_fn", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/goroutine_pipe.toml=CaseStudies.MiniThreadRT.Generated.GoroutinePipeAtoms:CaseStudies.MiniThreadRT.GoroutinePipe"
    ] },
  { name := "pipeline_reverse"
    elf := "Implementation/bin/pipeline_reverse_c.elf"
    elfSha256 := "09bb77e272c93479d55f9dcb946b6f6bef1ecdb8279fa081d39cf2e4317b00aa"
    placementOut := "Generated/PipelineReversePlacement.lean"
    prefixIdent := "pipelineReverse"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit", "mt_memeq",
      "mt_mutex_lock", "mt_mutex_unlock", "mt_chan_init", "mt_chan_send", "mt_chan_recv",
      "mt_chan_close", "mt_spawn", "reverse_bytes", "stage1_fn", "stage2_fn", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/pipeline_reverse.toml=CaseStudies.MiniThreadRT.Generated.PipelineReverseAtoms:CaseStudies.MiniThreadRT.PipelineReverse"
    ] },
  { name := "parallel_count"
    elf := "Implementation/bin/parallel_count_c.elf"
    elfSha256 := "9b45ad8ef9e1b694e6ed94789eec0e811105e88f08e07fc4079fb61f78615bfe"
    placementOut := "Generated/ParallelCountPlacement.lean"
    prefixIdent := "parallelCount"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit",
      "mt_mutex_init", "mt_mutex_lock", "mt_mutex_unlock",
      "mt_atomic_i64_init", "mt_atomic_i64_add", "mt_atomic_i64_load",
      "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait", "mt_spawn",
      "count_chunk", "worker_fn", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/parallel_count.toml=CaseStudies.MiniThreadRT.Generated.ParallelCountAtoms:CaseStudies.MiniThreadRT.ParallelCount"
    ] },
  { name := "fanout_crc32"
    elf := "Implementation/bin/fanout_crc32_c.elf"
    elfSha256 := "d1367258a44d5b66ac7314c1f5d68ee82988027be111ab1e9ac2c35c21261b62"
    placementOut := "Generated/FanoutCrc32Placement.lean"
    prefixIdent := "fanoutCrc32"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit", "mt_crc32_update",
      "mt_mutex_lock", "mt_mutex_unlock", "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait",
      "mt_chan_init", "mt_chan_send", "mt_chan_recv", "mt_chan_close", "mt_spawn",
      "worker_fn", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/fanout_crc32.toml=CaseStudies.MiniThreadRT.Generated.FanoutCrc32Atoms:CaseStudies.MiniThreadRT.FanoutCrc32"
    ] },
  { name := "par_mergesort"
    elf := "Implementation/bin/par_mergesort_c.elf"
    elfSha256 := "baca4317a38828d5e22854351d2cf04b060eef843a236b7c5e808a076ec74a95"
    placementOut := "Generated/ParMergesortPlacement.lean"
    prefixIdent := "parMergesort"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit",
      "mt_merge_u64", "mt_sort_u64", "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait",
      "mt_spawn", "par_sort_worker", "par_mergesort", "is_sorted_u64", "eq_u64", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/par_mergesort.toml=CaseStudies.MiniThreadRT.Generated.ParMergesortAtoms:CaseStudies.MiniThreadRT.ParMergesort"
    ] },
  { name := "prodcons_queue"
    elf := "Implementation/bin/prodcons_queue_c.elf"
    elfSha256 := "e0c74e2ec07786b0c30c9ed048ad27b6b84d679026eebedf1b86788f9e003824"
    placementOut := "Generated/ProdconsQueuePlacement.lean"
    prefixIdent := "prodconsQueue"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit",
      "mt_mutex_init", "mt_mutex_lock", "mt_mutex_unlock",
      "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait",
      "mt_cond_init", "mt_cond_wait", "mt_cond_signal", "mt_cond_broadcast",
      "mt_spawn", "summarize_bytes", "producer_worker", "consumer_worker", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/prodcons_queue.toml=CaseStudies.MiniThreadRT.Generated.ProdconsQueueAtoms:CaseStudies.MiniThreadRT.ProdconsQueue"
    ] },
  { name := "mutex_kv"
    elf := "Implementation/bin/mutex_kv_c.elf"
    elfSha256 := "bace577abff69e2a06696207fec50f3c1fe04e89c2dc588ebd80bc0abe68c292"
    placementOut := "Generated/MutexKvPlacement.lean"
    prefixIdent := "mutexKv"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit",
      "mt_mutex_init", "mt_mutex_lock", "mt_mutex_unlock",
      "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait", "mt_spawn",
      "kv_inc_locked", "kv_get_locked", "kv_worker", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/mutex_kv.toml=CaseStudies.MiniThreadRT.Generated.MutexKvAtoms:CaseStudies.MiniThreadRT.MutexKv"
    ] },
  { name := "lazy_once_crc"
    elf := "Implementation/bin/lazy_once_crc_c.elf"
    elfSha256 := "66eae50af93196e91d5e673ae947e1a483ae8d861464774937aa9602c712a28c"
    placementOut := "Generated/LazyOnceCrcPlacement.lean"
    prefixIdent := "lazyOnceCrc"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit", "mt_crc32_update",
      "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait",
      "mt_once_init", "mt_once_call", "mt_spawn",
      "init_crc_table", "crc32_table_update", "crc_worker", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/lazy_once_crc.toml=CaseStudies.MiniThreadRT.Generated.LazyOnceCrcAtoms:CaseStudies.MiniThreadRT.LazyOnceCrc"
    ] },
  { name := "barrier_stencil"
    elf := "Implementation/bin/barrier_stencil_c.elf"
    elfSha256 := "9b7ba80ea97619fcbc6f01f3fb270943d11167e249f7a80fea90683cd9e87706"
    placementOut := "Generated/BarrierStencilPlacement.lean"
    prefixIdent := "barrierStencil"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit", "mt_memeq",
      "mt_mutex_lock", "mt_mutex_unlock", "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait",
      "mt_barrier_init", "mt_barrier_wait", "mt_spawn",
      "stencil_step_range", "stencil_worker", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/barrier_stencil.toml=CaseStudies.MiniThreadRT.Generated.BarrierStencilAtoms:CaseStudies.MiniThreadRT.BarrierStencil"
    ] },
  { name := "cas_treiber_stack"
    elf := "Implementation/bin/cas_treiber_stack_c.elf"
    elfSha256 := "9afccff99d7142af827b8cb85be1ee55170619a2ad367adc1e16426977c6848d"
    placementOut := "Generated/CasTreiberStackPlacement.lean"
    prefixIdent := "casTreiberStack"
    placementNamespace := "CaseStudies.MiniThreadRT"
    requireExports := #[
      "_start", "mt_exit_group", "mt_panic", "mt_read_stdin_limit",
      "mt_atomic_u64_init", "mt_atomic_u64_load", "mt_atomic_u64_cas",
      "mt_wg_init", "mt_wg_add", "mt_wg_done", "mt_wg_wait", "mt_spawn",
      "treiber_push", "treiber_pop", "push_worker", "pop_worker", "c_main"
    ]
    units := #[
      mtUnitSpec,
      "CaseStudies/MiniThreadRT/Proofs/Build/cas_treiber_stack.toml=CaseStudies.MiniThreadRT.Generated.CasTreiberStackAtoms:CaseStudies.MiniThreadRT.CasTreiberStack"
    ] }
]

def allGeneratedOutputs : Array String :=
  exportTargetSpecs.foldl (fun acc s => acc ++ s.outputs) #[] ++
    elfPlacementSpecs.map (·.placementOut)

package «casestudy-minithreadrt» where
  version := v!"0.1.0"
  srcDir := "../.."
  packagesDir := "../../.lake/packages"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require arm64 from "../../Arm64"
require «prooflib-core» from "../../ProofLib/Core"
require «prooflib-arm64» from "../../ProofLib/Arm64"
require «verified-libraries-arm64» from "../../VerifiedLibraries/Arm64"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".." / ".."
  let genRelDir := "Generated"
  let genModPrefix := "CaseStudies.MiniThreadRT.Generated"
  let (depTrace, outFiles) ←
    ensureRustExports pkg.dir exportTargetSpecs "rustExports" #["none"] repoRoot genRelDir genModPrefix
  addTrace depTrace
  let (plTrace, plFiles) ←
    ensureElfPlacements pkg.dir elfPlacementSpecs depTrace "rustExports" repoRoot genRelDir
  addTrace plTrace
  let (decTrace, decFiles, decRelOutputs) ←
    ensureDecompiles pkg.dir "Proofs/Build/decompile.toml" (depTrace.mix plTrace) "rustExports" repoRoot genRelDir
  addTrace decTrace
  let knownOutputs := allGeneratedOutputs ++ decRelOutputs
  cleanupStaleGeneratedFiles (pkg.dir / "Generated") genRelDir knownOutputs
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" knownOutputs
  addTrace outTrace
  return outFiles ++ plFiles ++ decFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `CaseStudies.MiniThreadRT.Generated

lean_lib Generated where
  roots := #[`CaseStudies.MiniThreadRT.Generated.MtAtoms,
             `CaseStudies.MiniThreadRT.Generated.GoroutinePipeAtoms,
             `CaseStudies.MiniThreadRT.Generated.GoroutinePipePlacement,
             `CaseStudies.MiniThreadRT.Generated.PipelineReverseAtoms,
             `CaseStudies.MiniThreadRT.Generated.PipelineReversePlacement,
             `CaseStudies.MiniThreadRT.Generated.ParallelCountAtoms,
             `CaseStudies.MiniThreadRT.Generated.ParallelCountPlacement,
             `CaseStudies.MiniThreadRT.Generated.FanoutCrc32Atoms,
             `CaseStudies.MiniThreadRT.Generated.FanoutCrc32Placement,
             `CaseStudies.MiniThreadRT.Generated.ParMergesortAtoms,
             `CaseStudies.MiniThreadRT.Generated.ParMergesortPlacement,
             `CaseStudies.MiniThreadRT.Generated.ProdconsQueueAtoms,
             `CaseStudies.MiniThreadRT.Generated.ProdconsQueuePlacement,
             `CaseStudies.MiniThreadRT.Generated.MutexKvAtoms,
             `CaseStudies.MiniThreadRT.Generated.MutexKvPlacement,
             `CaseStudies.MiniThreadRT.Generated.LazyOnceCrcAtoms,
             `CaseStudies.MiniThreadRT.Generated.LazyOnceCrcPlacement,
             `CaseStudies.MiniThreadRT.Generated.BarrierStencilAtoms,
             `CaseStudies.MiniThreadRT.Generated.BarrierStencilPlacement,
             `CaseStudies.MiniThreadRT.Generated.CasTreiberStackAtoms,
             `CaseStudies.MiniThreadRT.Generated.CasTreiberStackPlacement]
  globs := #[.submodules `CaseStudies.MiniThreadRT.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «CaseStudies.MiniThreadRT» where
  roots := #[`CaseStudies.MiniThreadRT.Spec]
  globs := #[.andSubmodules `CaseStudies.MiniThreadRT.Spec,
             .submodules `CaseStudies.MiniThreadRT.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Theorems where
  roots := #[`CaseStudies.MiniThreadRT.Theorems]
  globs := #[.andSubmodules `CaseStudies.MiniThreadRT.Theorems]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
