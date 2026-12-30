/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec

import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
import CaseStudies.MiniThreadRT.Proofs.Programs.ParallelCount
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
import CaseStudies.MiniThreadRT.Proofs.Programs.ParMergesort
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

/-!
# End-to-End Theorems: `CaseStudies.MiniThreadRT` (`Role::Theorems`)

Closed zero-`sorry` whole-binary multi-threaded panic-freedom theorems discharging all 10
concurrent `MiniThreadRT` statements and their conjunction `AllTenMtPanicFreeStmt` in
`CaseStudies.MiniThreadRT.Spec.Top`.

Each program proof is proved modularly over the sealed `MiniThreadRTIface` runtime specification
(`CaseStudies.MiniThreadRT.Proofs.Runtime.Interface`) and linked against the verified concrete
runtime implementation (`CaseStudies.MiniThreadRT.Proofs.Runtime.Impl`) at the final `ElfBridge`
step.
-/

namespace CaseStudies.MiniThreadRT

public theorem goroutinePipe_panicFree : GoroutinePipePanicFreeStmt :=
  Proofs.Programs.GoroutinePipe.goroutinePipe_panicFree

public theorem pipelineReverse_panicFree : PipelineReversePanicFreeStmt :=
  Proofs.Programs.PipelineReverse.pipelineReverse_panicFree

public theorem parallelCount_panicFree : ParallelCountPanicFreeStmt :=
  Proofs.Programs.ParallelCount.parallelCount_panicFree

public theorem fanoutCrc32_panicFree : FanoutCrc32PanicFreeStmt :=
  Proofs.Programs.FanoutCrc32.fanoutCrc32_panicFree

public theorem parMergesort_panicFree : ParMergesortPanicFreeStmt :=
  Proofs.Programs.ParMergesort.parMergesort_panicFree

public theorem prodconsQueue_panicFree : ProdconsQueuePanicFreeStmt :=
  Proofs.Programs.ProdconsQueue.prodconsQueue_panicFree

public theorem mutexKv_panicFree : MutexKvPanicFreeStmt :=
  Proofs.Programs.MutexKv.mutexKv_panicFree

public theorem lazyOnceCrc_panicFree : LazyOnceCrcPanicFreeStmt :=
  Proofs.Programs.LazyOnceCrc.lazyOnceCrc_panicFree

public theorem barrierStencil_panicFree : BarrierStencilPanicFreeStmt :=
  Proofs.Programs.BarrierStencil.barrierStencil_panicFree

public theorem casTreiberStack_panicFree : CasTreiberStackPanicFreeStmt :=
  Proofs.Programs.CasTreiberStack.casTreiberStack_panicFree

public theorem allTenMt_panicFree : AllTenMtPanicFreeStmt :=
  ⟨goroutinePipe_panicFree,
   pipelineReverse_panicFree,
   parallelCount_panicFree,
   fanoutCrc32_panicFree,
   parMergesort_panicFree,
   prodconsQueue_panicFree,
   mutexKv_panicFree,
   lazyOnceCrc_panicFree,
   barrierStencil_panicFree,
   casTreiberStack_panicFree⟩

end CaseStudies.MiniThreadRT
