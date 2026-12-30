/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
public import ProofLib.Arm64.Concurrent.Lib.EventpollSyscalls
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.TicketLock
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.RwLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SeqLock
public import ProofLib.Arm64.Concurrent.Lib.FutexCondvar
public import ProofLib.Arm64.Concurrent.Lib.Arc
public import ProofLib.Arm64.Concurrent.Lib.TreiberStack
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset
public import ProofLib.Arm64.Concurrent.Lib.MpscQueue
public import ProofLib.Arm64.Concurrent.Lib.OnceCell
public import ProofLib.Arm64.Concurrent.Lib.Examples
public import ProofLib.Arm64.Concurrent.Lib.BarrierExample
public import ProofLib.Arm64.Concurrent.Lib.RwLockExample
public import ProofLib.Arm64.Concurrent.Lib.SpscExample
public import ProofLib.Arm64.Concurrent.Lib.SeqLockExample
public import ProofLib.Arm64.Concurrent.Lib.CondvarExample
public import ProofLib.Arm64.Concurrent.Lib.ArcExample
public import ProofLib.Arm64.Concurrent.Lib.TreiberStackExample
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitsetExample
public import ProofLib.Arm64.Concurrent.Lib.MpscQueueExample
public import ProofLib.Arm64.Concurrent.Lib.OnceCellExample
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
public import ProofLib.Arm64.Concurrent.Lib.SignalPreempt
public import ProofLib.Arm64.Concurrent.Lib.SignalFrameRoundtrip
public import ProofLib.Arm64.Concurrent.Lib.EnvModel

/-!
# AArch64 Iris Concurrency Library Umbrella (`ProofLib.Arm64.Concurrent.Lib`)

Public umbrella module re-exporting the reusable, zero-TCB Iris-ARM64 concurrency library built
directly on `ProofLib.Core.{MtWorld,MtInvariants,MtWpUnified,MtAdequacyUnified}`.

See [`Lib/README.md`](Lib/README.md) for the module map, invariants, and usage notes.
-/
