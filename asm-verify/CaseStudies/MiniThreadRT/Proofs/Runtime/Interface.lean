/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models

/-!
# Sealed Runtime Hoare-Triple Interface (`CaseStudies.MiniThreadRT.Proofs.Runtime.Interface`)

Defines the opaque, human-readable `MiniThreadRTIface` specification layer for the
34-function freestanding C concurrency runtime `MiniThreadRT` (`Implementation/mt/mt.{h,c}`).
Optional entry points stripped by `-Wl,--gc-sections` are represented as `Option (BitVec 64)`
in `MtRuntimeAddrs` so each compiled ELF instantiates only the functions it links.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. Runtime Symbol Address Table & Shared Memory Helpers -/

/-- Entry addresses for `MiniThreadRT` runtime symbols in a linked AArch64 binary. -/
public structure MtRuntimeAddrs where
  startAddr : BitVec 64
  cMainAddr : BitVec 64
  readStdinLimitAddr : BitVec 64
  spawnAddr : BitVec 64
  exitGroupAddr : Option (BitVec 64) := none
  memeqAddr : Option (BitVec 64) := none
  crc32UpdateAddr : Option (BitVec 64) := none
  mergeU64Addr : Option (BitVec 64) := none
  sortU64Addr : Option (BitVec 64) := none
  mutexInitAddr : Option (BitVec 64) := none
  mutexLockAddr : Option (BitVec 64) := none
  mutexUnlockAddr : Option (BitVec 64) := none
  atomicI64InitAddr : Option (BitVec 64) := none
  atomicI64AddAddr : Option (BitVec 64) := none
  atomicI64LoadAddr : Option (BitVec 64) := none
  atomicU64InitAddr : Option (BitVec 64) := none
  atomicU64LoadAddr : Option (BitVec 64) := none
  atomicU64CasAddr : Option (BitVec 64) := none
  wgInitAddr : Option (BitVec 64) := none
  wgAddAddr : Option (BitVec 64) := none
  wgDoneAddr : Option (BitVec 64) := none
  wgWaitAddr : Option (BitVec 64) := none
  chanInitAddr : Option (BitVec 64) := none
  chanSendAddr : Option (BitVec 64) := none
  chanRecvAddr : Option (BitVec 64) := none
  chanCloseAddr : Option (BitVec 64) := none
  condInitAddr : Option (BitVec 64) := none
  condWaitAddr : Option (BitVec 64) := none
  condSignalAddr : Option (BitVec 64) := none
  condBroadcastAddr : Option (BitVec 64) := none
  barrierInitAddr : Option (BitVec 64) := none
  barrierWaitAddr : Option (BitVec 64) := none
  onceInitAddr : Option (BitVec 64) := none
  onceCallAddr : Option (BitVec 64) := none

/-- Three-word channel payload (`mt_msg_t`: `{ uint64_t a, b, c; }`) and points-to helpers. -/
public abbrev MtMsg := BitVec 64 × BitVec 64 × BitVec 64
@[expose] public def ptsToMsg {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (m : MtMsg) : MtIPropFor Extra :=
  iprop(ptsTo64 addr dq m.1 ∗ ptsTo64 (addr + 8#64) dq m.2.1 ∗ ptsTo64 (addr + 16#64) dq m.2.2)
public theorem ptsToMsg_def {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    ptsToMsg (Extra := Extra) addr dq m =
      iprop(ptsTo64 addr dq m.1 ∗ ptsTo64 (addr + 8#64) dq m.2.1 ∗ ptsTo64 (addr + 16#64) dq m.2.2) := rfl
public instance instTimelessPtsToMsg {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    Timeless (ptsToMsg (Extra := Extra) addr dq m) := by unfold ptsToMsg; infer_instance
@[expose] public def u64ArrayBytes (xs : List (BitVec 64)) : List (BitVec 8) := xs.flatMap leBytes64
@[expose] public def ptsToU64s {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) : MtIPropFor Extra :=
  ptsToBytes addr dq (u64ArrayBytes xs)
public theorem ptsToU64s_eq_ptsToBytes {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) :
    ptsToU64s (Extra := Extra) addr dq xs = ptsToBytes addr dq (u64ArrayBytes xs) := rfl
public instance instTimelessPtsToU64s {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) :
    Timeless (ptsToU64s (Extra := Extra) addr dq xs) := by unfold ptsToU64s; infer_instance
public instance instPersistentPtsToU64sDiscard {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (xs : List (BitVec 64)) :
    Persistent (ptsToU64s (Extra := Extra) addr .discard xs) := by unfold ptsToU64s; infer_instance
@[expose] public def sortStackDepth (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
@[expose] public def sortStackNeed (n : Nat) : Nat := 64 * sortStackDepth n
@[expose] public def MtPanicFreeExitPhi : MtState → TermOutcome → List Arm64.Effect → Prop :=
  fun _ outcome _ => match outcome with
    | .exited out => out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []
    | _ => False

/-! ## 2. Sealed `MiniThreadRTIface` Specification Structure -/

/-- Sealed, placement-generic runtime Hoare-triple interface for `MiniThreadRT`. -/
public structure MiniThreadRTIface (Extra : Nat → Iris.GFunctor) (addrs : MtRuntimeAddrs) where
  -- Opaque abstract resource predicates
  RuntimeCode : MtIPropFor Extra
  persistent_RuntimeCode : Persistent RuntimeCode
  Mutex : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra
  persistent_Mutex : ∀ N m R, Persistent (Mutex N m R)
  AtomicI64 : AtomSep.MtIris.Namespace → BitVec 64 → (BitVec 64 → MtIPropFor Extra) → MtIPropFor Extra
  persistent_AtomicI64 : ∀ N a J, Persistent (AtomicI64 N a J)
  AtomicU64 : AtomSep.MtIris.Namespace → BitVec 64 → (BitVec 64 → MtIPropFor Extra) → MtIPropFor Extra
  persistent_AtomicU64 : ∀ N a J, Persistent (AtomicU64 N a J)
  WgHandle : Type
  WaitGroup : AtomSep.MtIris.Namespace → BitVec 64 → WgHandle → (M : Nat) → (Fin M → MtIPropFor Extra) → MtIPropFor Extra
  WgAdder : WgHandle → Nat → MtIPropFor Extra
  WgWorkerTok : WgHandle → Nat → MtIPropFor Extra
  WgWaiter : WgHandle → MtIPropFor Extra
  persistent_WaitGroup : ∀ N wg γ M Q, Persistent (WaitGroup N wg γ M Q)
  timeless_WgAdder : ∀ γ k, Timeless (WgAdder γ k)
  timeless_WgWorkerTok : ∀ γ i, Timeless (WgWorkerTok γ i)
  timeless_WgWaiter : ∀ γ, Timeless (WgWaiter γ)
  ChanInit : BitVec 64 → BitVec 64 → Nat → MtIPropFor Extra
  Chan : AtomSep.MtIris.Namespace → AtomSep.MtIris.Namespace → BitVec 64 → BitVec 64 → Nat → (List MtMsg → Bool → MtIPropFor Extra) → MtIPropFor Extra
  persistent_Chan : ∀ N_mu N_seq ch buf cap G, Persistent (Chan N_mu N_seq ch buf cap G)
  Cond : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra
  persistent_Cond : ∀ N c, Persistent (Cond N c)
  BarrierHandle : Type
  BarrierInit : BitVec 64 → Nat → MtIPropFor Extra
  Barrier : AtomSep.MtIris.Namespace → AtomSep.MtIris.Namespace → BitVec 64 → BarrierHandle → (N : Nat) →
    (Nat → Fin N → MtIPropFor Extra) → (Nat → Fin N → MtIPropFor Extra) → MtIPropFor Extra
  BarrierTok : {N : Nat} → BarrierHandle → Nat → Fin N → MtIPropFor Extra
  persistent_Barrier : ∀ N_mu N_gen b γ N P Q, Persistent (Barrier N_mu N_gen b γ N P Q)
  OnceCell : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra → MtIPropFor Extra
  persistent_OnceCell : ∀ N o Pre Post, Persistent (OnceCell N o Pre Post)
  -- 1. Process entry & lifecycle (`_start`, `mt_exit_group`, `mt_read_stdin_limit`)
  start_spec_panicFree :
    ∀ {rb : MachineRegs},
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗
            (regsOwnAt mainTid { rb with x30 := addrs.startAddr + 4#64 } -∗
              (∀ (rb' : MachineRegs) (outBs : List (BitVec 8)) (dq : DFrac) (entries : FsPath → Option FsEntry),
                regsOwnAt mainTid rb' -∗ ownMtFrag (atTid mainTid (fragStdout outBs)) -∗
                ownMtFrag (atTid mainTid (fragStderr [])) -∗ ownMtFrag (atTid mainTid (fragFsEntries dq entries)) -∗
                wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ (addrs.startAddr + 4#64)) -∗
              wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ addrs.cMainAddr)) ⊢
        wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ addrs.startAddr
  exit_group_spec :
    ∀ {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
      {rb : MachineRegs} {outBs errBs : List (BitVec 8)} {dq : DFrac} {entries : FsPath → Option FsEntry},
      addrs.exitGroupAddr = some pc →
      (∀ (ms' : MtState) (tr' : List Arm64.Effect), ms'.shared.fs.entries = entries →
        Φ_exit ms' (.exited ⟨rb.x0 &&& 0xff#64, none, outBs, errBs, ms'.shared.fs⟩) tr') →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragStdout outBs)) ∗
            ownMtFrag (atTid tid (fragStderr errBs)) ∗ ownMtFrag (atTid tid (fragFsEntries dq entries))) ⊢
        wpStop Program.pureMem (termStop Φ_exit) tid E pc
  read_stdin_limit_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {buf : BitVec 64}
      {rb : MachineRegs} {rem oldBuf : List (BitVec 8)} {limit : Nat} {r : ExclRes},
      rb.x0 = buf → rb.x1 = BitVec.ofNat 64 limit → limit ≤ oldBuf.length → limit ≤ MAX_RW_COUNT → oldBuf.length ≤ 2 ^ 64 →
      let got := rem.take limit
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragStdin rem)) ∗
            ptsToBytes buf (.own 1) oldBuf ∗ exclMonAt tid r ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = BitVec.ofNat 64 got.length⌝ -∗
              regsOwnAt tid rb' -∗ ownMtFrag (atTid tid (fragStdin (rem.drop got.length))) -∗
              ptsToBytes buf (.own 1) (got ++ oldBuf.drop got.length) -∗
              exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E addrs.readStdinLimitAddr
  -- 2. Shared pure helpers (`mt_memeq`, `mt_crc32_update`, `mt_merge_u64`, `mt_sort_u64`)
  memeq_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc a b : BitVec 64}
      {rb : MachineRegs} {dq1 dq2 : DFrac} {bs1 bs2 : List (BitVec 8)} {n : Nat},
      addrs.memeqAddr = some pc → rb.x0 = a → rb.x1 = b → rb.x2 = BitVec.ofNat 64 n →
      bs1.length = n → bs2.length = n → n < 2 ^ 64 →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes a dq1 bs1 ∗ ptsToBytes b dq2 bs2 ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = (if bs1 == bs2 then 1#64 else 0#64)⌝ -∗
              regsOwnAt tid rb' -∗ ptsToBytes a dq1 bs1 -∗ ptsToBytes b dq2 bs2 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  crc32_update_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc buf : BitVec 64}
      {dq : DFrac} {crc : BitVec 32} {bs : List (BitVec 8)} {rb : MachineRegs},
      addrs.crc32UpdateAddr = some pc → bs.length < 2 ^ 64 →
      rb.x0 = crc.zeroExtend 64 → rb.x1 = buf → rb.x2 = BitVec.ofNat 64 bs.length →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes buf dq bs ∗
            (∀ rb' : MachineRegs, ⌜rb'.x0 = (crc32Update crc bs).zeroExtend 64 ∧ PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ ptsToBytes buf dq bs -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  merge_u64_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc dst left right : BitVec 64}
      {dqL dqR : DFrac} {dstOld lxs rxs : List (BitVec 64)} {rb : MachineRegs} {r : ExclRes},
      addrs.mergeU64Addr = some pc → dstOld.length = lxs.length + rxs.length → 8 * (lxs.length + rxs.length) < 2 ^ 64 →
      rb.x0 = dst → rb.x1 = left → rb.x2 = BitVec.ofNat 64 lxs.length → rb.x3 = right → rb.x4 = BitVec.ofNat 64 rxs.length →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64s dst (.own 1) dstOld ∗ ptsToU64s left dqL lxs ∗ ptsToU64s right dqR rxs ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64s dst (.own 1) (mergeU64 lxs rxs) -∗ ptsToU64s left dqL lxs -∗ ptsToU64s right dqR rxs -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  sort_u64_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc a tmp : BitVec 64}
      {xs tmpOld : List (BitVec 64)} {stkCap : Nat} {stkBytes : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.sortU64Addr = some pc → tmpOld.length = xs.length → 8 * xs.length < 2 ^ 64 →
      sortStackNeed xs.length ≤ stkCap → stkCap < 2 ^ 64 → stkBytes.length = stkCap →
      rb.sp.toNat % 16 = 0 → rb.x0 = a → rb.x1 = tmp → rb.x2 = BitVec.ofNat 64 xs.length →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToU64s a (.own 1) xs ∗ ptsToU64s tmp (.own 1) tmpOld ∗
            ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stkBytes ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToU64s a (.own 1) (sortU64 xs) -∗
              (∃ tmp' : List (BitVec 64), ⌜tmp'.length = xs.length⌝ ∗ ptsToU64s tmp (.own 1) tmp') -∗
              (∃ stk' : List (BitVec 8), ⌜stk'.length = stkCap⌝ ∗ ptsToBytes (rb.sp - BitVec.ofNat 64 stkCap) (.own 1) stk') -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  -- 3. Spin-mutex (`mt_mutex_init`, `mutex_alloc`, `mt_mutex_lock`, `mt_mutex_unlock`)
  mutex_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc m : BitVec 64}
      {old : BitVec 32} {rb : MachineRegs} {r : ExclRes},
      addrs.mutexInitAddr = some pc → rb.x0 = m →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 m (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 m (.own 1) 0#32 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  mutex_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {m : BitVec 64} (R : MtIPropFor Extra),
      m.toNat % 4 = 0 → iprop(ptsTo32 (Extra := Extra) m (.own 1) 0#32 ∗ R) ⊢ iprop(|={E}=> Mutex N m R)
  mutex_lock_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc m : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.mutexLockAddr = some pc → N.mask ⊆ E → rb.x0 = m →
      iprop(RuntimeCode ∗ Mutex N m R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗ R -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  mutex_unlock_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc m : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.mutexUnlockAddr = some pc → N.mask ⊆ E → rb.x0 = m →
      iprop(RuntimeCode ∗ Mutex N m R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  -- 4. Atomic 64-bit signed integer (`mt_atomic_i64_*`)
  atomic_i64_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc a : BitVec 64}
      {old : BitVec 64} {rb : MachineRegs} {r : ExclRes},
      addrs.atomicI64InitAddr = some pc → rb.x0 = a →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 a (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  atomic_i64_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {a v0 : BitVec 64} (J : BitVec 64 → MtIPropFor Extra),
      a.toNat % 8 = 0 → iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢ iprop(|={E}=> AtomicI64 N a J)
  atomic_i64_add_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
      {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.atomicI64AddAddr = some pc → N.mask ⊆ E → rb.x0 = a →
      (∀ v : BitVec 64, iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J (v + rb.x1) ∗ P_out v)) →
      iprop(RuntimeCode ∗ AtomicI64 N a J ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗
            (∀ v : BitVec 64, regsOwnAt tid { rb with x0 := v } -∗ exclMonAt tid none -∗ P_out v -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  atomic_i64_load_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
      {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra} {rb : MachineRegs},
      addrs.atomicI64LoadAddr = some pc → N.mask ⊆ E → rb.x0 = a →
      (∀ v : BitVec 64, iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J v ∗ P_out v)) →
      iprop(RuntimeCode ∗ AtomicI64 N a J ∗ erasedTrace ∗ regsOwnAt tid rb ∗ P_in ∗
            (∀ v : BitVec 64, regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  -- 5. Atomic 64-bit unsigned CAS (`mt_atomic_u64_*`)
  atomic_u64_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc a : BitVec 64}
      {old : BitVec 64} {rb : MachineRegs} {r : ExclRes},
      addrs.atomicU64InitAddr = some pc → rb.x0 = a →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 a (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  atomic_u64_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {a v0 : BitVec 64} (J : BitVec 64 → MtIPropFor Extra),
      a.toNat % 8 = 0 → iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢ iprop(|={E}=> AtomicU64 N a J)
  atomic_u64_load_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
      {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra} {rb : MachineRegs},
      addrs.atomicU64LoadAddr = some pc → N.mask ⊆ E → rb.x0 = a →
      (∀ v : BitVec 64, iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J v ∗ P_out v)) →
      iprop(RuntimeCode ∗ AtomicU64 N a J ∗ erasedTrace ∗ regsOwnAt tid rb ∗ P_in ∗
            (∀ v : BitVec 64, regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  atomic_u64_cas_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc a expected desired : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
      {P_in Q_ok : MtIPropFor Extra} {Q_fail : BitVec 64 → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.atomicU64CasAddr = some pc → N.mask ⊆ E → rb.x0 = a → rb.x1 = expected → rb.x2 = desired →
      (iprop(J expected ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J desired ∗ Q_ok)) →
      (∀ old : BitVec 64, old ≠ expected → iprop(J old ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J old ∗ Q_fail old)) →
      iprop(RuntimeCode ∗ AtomicU64 N a J ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ((⌜rb'.x0 = 1#64⌝ ∗ Q_ok) ∨ (⌜rb'.x0 = 0#64⌝ ∗ ∃ old : BitVec 64, ⌜old ≠ expected⌝ ∗ Q_fail old)) -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  -- 6. WaitGroup (`mt_wg_init`, `wg_alloc`, `mt_wg_add`, `mt_wg_done`, `mt_wg_wait`)
  wg_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc wg : BitVec 64}
      {old : BitVec 32} {rb : MachineRegs} {r : ExclRes},
      addrs.wgInitAddr = some pc → rb.x0 = wg →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 wg (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 wg (.own 1) 0#32 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  wg_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {wg : BitVec 64} (M : Nat) (Q : Fin M → MtIPropFor Extra),
      wg.toNat % 4 = 0 → wg.toNat + 4 ≤ USER_VA_LIMIT → M < 2 ^ 31 →
      ptsTo32 (Extra := Extra) wg (.own 1) 0#32 ⊢ iprop(|={E}=> ∃ γ : WgHandle, WaitGroup N wg γ M Q ∗ WgAdder γ 0 ∗ WgWaiter γ)
  wg_add_one_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc wg : BitVec 64} {γ : WgHandle} {M k : Nat} {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.wgAddAddr = some pc → N.mask ⊆ E → rb.x0 = wg → rb.x1.truncate 32 = 1#32 → k < M →
      iprop(RuntimeCode ∗ WaitGroup N wg γ M Q ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ WgAdder γ k ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              WgAdder γ (k + 1) -∗ WgWorkerTok γ k -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  wg_done_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc wg : BitVec 64} {γ : WgHandle} {M : Nat} {i : Fin M} {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes},
      addrs.wgDoneAddr = some pc → N.mask ⊆ E → rb.x0 = wg →
      iprop(RuntimeCode ∗ WaitGroup N wg γ M Q ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            WgWorkerTok γ i.val ∗ Q i ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  wg_wait_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc wg : BitVec 64} {γ : WgHandle} {M : Nat} {Q : Fin M → MtIPropFor Extra} {rb : MachineRegs},
      addrs.wgWaitAddr = some pc → N.mask ⊆ E → rb.x0 = wg →
      iprop(RuntimeCode ∗ WaitGroup N wg γ M Q ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid rb ∗ WgAdder γ M ∗ WgWaiter γ ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗
              WgAdder γ M -∗ bigSepFin M Q -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  -- 7. Bounded MPMC channel (`mt_chan_init`, `chan_alloc`, `send` [64B], `recv` [32B], `close` [32B])
  chan_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc ch buf : BitVec 64}
      {cap : Nat} {bs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor Extra},
      addrs.chanInitAddr = some pc → rb.x0 = ch → rb.x1 = buf →
      rb.x2.truncate 32 = BitVec.ofNat 32 cap → bs.length = 40 →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ch (.own 1) bs ∗ F ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ChanInit ch buf cap -∗ F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  chan_alloc :
    ∀ (N_mu N_seq : AtomSep.MtIris.Namespace) (E : CoPset) {ch buf : BitVec 64} {cap : Nat}
      {bufBs : List (BitVec 8)} (UserGhost : List MtMsg → Bool → MtIPropFor Extra),
      N_mu.mask ## N_seq.mask → ch.toNat % 4 = 0 → (ch + 24#64).toNat + 4 ≤ USER_VA_LIMIT →
      0 < cap → cap < 2 ^ 31 → bufBs.length = 24 * cap →
      iprop(ChanInit ch buf cap ∗ ptsToBytes buf (.own 1) bufBs ∗ UserGhost [] false) ⊢
        iprop(|={E}=> Chan N_mu N_seq ch buf cap UserGhost)
  chan_send_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc ch buf : BitVec 64} {cap : Nat} {msg : MtMsg} {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
      {P_in P_out F : MtIPropFor Extra} {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.chanSendAddr = some pc → N_mu.mask ⊆ E → N_seq.mask ⊆ E → rb.sp.toNat % 16 = 0 →
      rb.x0 = ch → rb.x1 = msg.1 → rb.x2 = msg.2.1 → rb.x3 = msg.2.2 → stkBs.length = 64 →
      (∀ q closed, q.length < cap → iprop(P_in ∗ UserGhost q closed) ⊢ iprop(|={E}=> UserGhost (q ++ [msg]) closed ∗ P_out)) →
      iprop(RuntimeCode ∗ Chan N_mu N_seq ch buf cap UserGhost ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            exclMonAt tid r ∗ ptsToBytes (rb.sp - 64#64) (.own 1) stkBs ∗ P_in ∗ F ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 64⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 64#64) (.own 1) stkBs' -∗ P_out -∗ F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  chan_recv_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc ch buf out : BitVec 64} {cap : Nat} {oldOut : MtMsg} {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
      {P_in : MtIPropFor Extra} {Q_some : MtMsg → MtIPropFor Extra} {Q_none F : MtIPropFor Extra}
      {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.chanRecvAddr = some pc → N_mu.mask ⊆ E → N_seq.mask ⊆ E → rb.sp.toNat % 16 = 0 →
      rb.x0 = ch → rb.x1 = out → stkBs.length = 32 →
      (∀ m q' closed, iprop(P_in ∗ UserGhost (m :: q') closed) ⊢ iprop(|={E}=> UserGhost q' closed ∗ Q_some m)) →
      (iprop(P_in ∗ UserGhost [] true) ⊢ iprop(|={E}=> UserGhost [] true ∗ Q_none)) →
      iprop(RuntimeCode ∗ Chan N_mu N_seq ch buf cap UserGhost ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            exclMonAt tid r ∗ ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ ptsToMsg out (.own 1) oldOut ∗ P_in ∗ F ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗
              ((⌜rb'.x0 = 1#64⌝ ∗ ∃ m : MtMsg, ptsToMsg out (.own 1) m ∗ Q_some m) ∨
               (⌜rb'.x0 = 0#64⌝ ∗ ptsToMsg out (.own 1) oldOut ∗ Q_none)) -∗
              F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  chan_close_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_mu N_seq : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc ch buf : BitVec 64} {cap : Nat} {UserGhost : List MtMsg → Bool → MtIPropFor Extra}
      {P_in P_out F : MtIPropFor Extra} {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.chanCloseAddr = some pc → N_mu.mask ⊆ E → N_seq.mask ⊆ E → rb.sp.toNat % 16 = 0 →
      rb.x0 = ch → stkBs.length = 32 →
      (∀ q closed, iprop(P_in ∗ UserGhost q closed) ⊢ iprop(|={E}=> UserGhost q true ∗ P_out)) →
      iprop(RuntimeCode ∗ Chan N_mu N_seq ch buf cap UserGhost ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            exclMonAt tid r ∗ ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ P_in ∗ F ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ P_out -∗ F -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  -- 8. Blocking futex condition variable (`mt_cond_init`, `cond_alloc`, `wait` [32B], `signal`, `broadcast`)
  cond_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc c : BitVec 64}
      {old : BitVec 32} {rb : MachineRegs} {r : ExclRes},
      addrs.condInitAddr = some pc → rb.x0 = c →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 c (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 c (.own 1) 0#32 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  cond_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {c : BitVec 64},
      c.toNat % 4 = 0 → c.toNat + 4 ≤ USER_VA_LIMIT → ptsTo32 (Extra := Extra) c (.own 1) 0#32 ⊢ iprop(|={E}=> Cond N c)
  cond_wait_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c N_m : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc c m : BitVec 64} {R : MtIPropFor Extra} {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.condWaitAddr = some pc → N_c.mask ⊆ E → N_m.mask ⊆ E → rb.sp.toNat % 16 = 0 →
      rb.x0 = c → rb.x1 = m → stkBs.length = 32 →
      iprop(RuntimeCode ∗ Cond N_c c ∗ Mutex N_m m R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ R ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ R -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  cond_signal_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc c : BitVec 64} {rb : MachineRegs} {r : ExclRes},
      addrs.condSignalAddr = some pc → N_c.mask ⊆ E → rb.x0 = c →
      iprop(RuntimeCode ∗ Cond N_c c ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  cond_broadcast_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc c : BitVec 64} {rb : MachineRegs} {r : ExclRes},
      addrs.condBroadcastAddr = some pc → N_c.mask ⊆ E → rb.x0 = c →
      iprop(RuntimeCode ∗ Cond N_c c ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              wpStop Program.pureMem stop tid E rb.x30)) ⊢ wpStop Program.pureMem stop tid E pc
  -- 9. Reusable generation barrier (`mt_barrier_init`, `barrier_alloc`, `mt_barrier_wait` [32B])
  barrier_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc b : BitVec 64}
      {n : Nat} {bs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.barrierInitAddr = some pc → rb.x0 = b → rb.x1.truncate 32 = BitVec.ofNat 32 n → bs.length = 16 →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes b (.own 1) bs ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ BarrierInit b n -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  barrier_alloc :
    ∀ (N_mu N_gen : AtomSep.MtIris.Namespace) (E : CoPset) {b : BitVec 64} (N : Nat) (P Q : Nat → Fin N → MtIPropFor Extra),
      N_mu.mask ## N_gen.mask → b.toNat % 4 = 0 → (b + 8#64).toNat + 4 ≤ USER_VA_LIMIT → 0 < N → N < 2 ^ 31 →
      (∀ r : Nat, bigSepFin N (P r) ⊢ iprop(|={((⊤ \ N_mu.mask) \ N_gen.mask)}=> bigSepFin N (Q r))) →
      BarrierInit b N ⊢ iprop(|={E}=> ∃ γ : BarrierHandle, Barrier N_mu N_gen b γ N P Q ∗ bigSepFin N (BarrierTok γ 0))
  barrier_wait_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_mu N_gen : AtomSep.MtIris.Namespace} {pc b : BitVec 64}
      {γ : BarrierHandle} {N r : Nat} {i : Fin N} {P Q : Nat → Fin N → MtIPropFor Extra}
      {stkBs : List (BitVec 8)} {rb : MachineRegs} {ex : ExclRes},
      addrs.barrierWaitAddr = some pc → rb.sp.toNat % 16 = 0 → rb.x0 = b → stkBs.length = 32 →
      iprop(RuntimeCode ∗ Barrier N_mu N_gen b γ N P Q ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid ex ∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ BarrierTok γ r i ∗ P r i ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ BarrierTok γ (r + 1) i -∗ Q r i -∗
              wpStop Program.pureMem stop tid ⊤ rb.x30)) ⊢ wpStop Program.pureMem stop tid ⊤ pc
  -- 10. Blocking lazy `OnceCell` (`mt_once_init`, `once_alloc`, `mt_once_call` [16B])
  once_init_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc o : BitVec 64}
      {old : BitVec 32} {rb : MachineRegs} {r : ExclRes},
      addrs.onceInitAddr = some pc → rb.x0 = o →
      iprop(RuntimeCode ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 o (.own 1) old ∗
            (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 o (.own 1) 0#32 -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  once_alloc :
    ∀ (N : AtomSep.MtIris.Namespace) (E : CoPset) {o : BitVec 64} (Pre Post : MtIPropFor Extra) [Persistent Post],
      o.toNat % 4 = 0 → o.toNat + 4 ≤ USER_VA_LIMIT →
      iprop(ptsTo32 (Extra := Extra) o (.own 1) 0#32 ∗ Pre) ⊢ iprop(|={E}=> OnceCell N o Pre Post)
  once_call_spec :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
      {pc o initFn : BitVec 64} {Pre Post F_init : MtIPropFor Extra} [Persistent Post]
      {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes},
      addrs.onceCallAddr = some pc → N.mask ⊆ E → rb.sp.toNat % 16 = 0 →
      rb.x0 = o → rb.x1 = initFn → stkBs.length = 16 →
      (∀ (rb0 : MachineRegs) (r0 : ExclRes), rb0.sp = rb.sp - 16#64 →
        iprop(erasedTrace ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ Pre ∗ F_init ∗
              (∀ rb1 : MachineRegs, ⌜PreservesCalleeRegs rb0 rb1⌝ -∗ regsOwnAt tid rb1 -∗ exclMonAt tid none -∗
                Post -∗ F_init -∗ wpStop Program.pureMem stop tid E rb0.x30)) ⊢ wpStop Program.pureMem stop tid E initFn) →
      iprop(RuntimeCode ∗ OnceCell N o Pre Post ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ptsToBytes (rb.sp - 16#64) (.own 1) stkBs ∗ F_init ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 16⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 16#64) (.own 1) stkBs' -∗ Post -∗ F_init -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
        wpStop Program.pureMem stop tid E pc
  -- 11. OS thread spawn (`mt_spawn`, uniform 1st..Nth spawns)
  spawn_spec_ret :
    ∀ {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {fn arg stackTop : BitVec 64}
      {stackSize : Nat} {stackBytes : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes} {dq : DFrac}
      {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64} {P_child F : MtIPropFor Extra},
      stackTop.toNat % 16 = 0 → 16 ≤ stackSize → stackSize ≤ 2 ^ 64 → stackBytes.length = stackSize →
      rb.x0 = fn → rb.x1 = arg → rb.x2 = stackTop → stackTop ≠ 16#64 →
      (∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
        iprop(multiThreaded ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ tpidrOwnAt tid dq tp ∗
              ownMtFrag (atTid tid (fragSigAltStack sas)) ∗ ownMtFrag (atTid tid (fragSigMask sm)) ∗
              erasedTrace ∗ F) ⊢ wpStop Program.pureMem stop tid E rb.x30) →
      (∀ (childTid : Tid) (childRb : MachineRegs) (stackBytes' : List (BitVec 8)),
        2 ≤ childTid → childRb.x0 = arg → childRb.sp = stackTop →
        childRb.x30 = addrs.spawnAddr + 60#64 → stackBytes'.length = stackSize →
        iprop((□ (∀ childRb' : MachineRegs, (regsOwnAt (Extra := Extra) childTid childRb' ∗ erasedTrace) -∗
                  wpStop Program.pureMem stop childTid ⊤ childRb.x30)) ∗
              P_child ∗ multiThreaded ∗ ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes' ∗
              regsOwnAt childTid childRb ∗ exclMonAt childTid none ∗ tpidrOwnAt childTid .discard tp ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
              erasedTrace) ⊢ wpStop Program.pureMem stop childTid ⊤ fn) →
      iprop(RuntimeCode ∗ (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            tpidrOwnAt tid dq tp ∗ ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗ erasedTrace ∗
            ptsToBytes (stackTop - BitVec.ofNat 64 stackSize) (.own 1) stackBytes ∗ P_child ∗ F) ⊢
        wpStop Program.pureMem stop tid E addrs.spawnAddr

/-! ## 3. Typeclass Projections for Opaque Predicates -/

section Instances
variable {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs} (rt : MiniThreadRTIface Extra addrs)

public instance : Persistent rt.RuntimeCode := rt.persistent_RuntimeCode
public instance (N : AtomSep.MtIris.Namespace) (m : BitVec 64) (R : MtIPropFor Extra) : Persistent (rt.Mutex N m R) := rt.persistent_Mutex N m R
public instance (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : Persistent (rt.AtomicI64 N a J) := rt.persistent_AtomicI64 N a J
public instance (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : Persistent (rt.AtomicU64 N a J) := rt.persistent_AtomicU64 N a J
public instance (N : AtomSep.MtIris.Namespace) (wg : BitVec 64) (γ : rt.WgHandle) (M : Nat) (Q : Fin M → MtIPropFor Extra) :
    Persistent (rt.WaitGroup N wg γ M Q) := rt.persistent_WaitGroup N wg γ M Q
public instance (γ : rt.WgHandle) (k : Nat) : Timeless (rt.WgAdder γ k) := rt.timeless_WgAdder γ k
public instance (γ : rt.WgHandle) (i : Nat) : Timeless (rt.WgWorkerTok γ i) := rt.timeless_WgWorkerTok γ i
public instance (γ : rt.WgHandle) : Timeless (rt.WgWaiter γ) := rt.timeless_WgWaiter γ
public instance (N_mu N_seq : AtomSep.MtIris.Namespace) (ch buf : BitVec 64) (cap : Nat) (G : List MtMsg → Bool → MtIPropFor Extra) :
    Persistent (rt.Chan N_mu N_seq ch buf cap G) := rt.persistent_Chan N_mu N_seq ch buf cap G
public instance (N : AtomSep.MtIris.Namespace) (c : BitVec 64) : Persistent (rt.Cond N c) := rt.persistent_Cond N c
public instance (N_mu N_gen : AtomSep.MtIris.Namespace) (b : BitVec 64) (γ : rt.BarrierHandle) (N : Nat)
    (P Q : Nat → Fin N → MtIPropFor Extra) : Persistent (rt.Barrier N_mu N_gen b γ N P Q) := rt.persistent_Barrier N_mu N_gen b γ N P Q
public instance (N : AtomSep.MtIris.Namespace) (o : BitVec 64) (Pre Post : MtIPropFor Extra) : Persistent (rt.OnceCell N o Pre Post) := rt.persistent_OnceCell N o Pre Post

end Instances

end CaseStudies.MiniThreadRT.Proofs.Runtime
