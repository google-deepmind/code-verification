/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Object.Types
public import ProofLib.Arm64.Object.ElfSlice

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Proofs.Runtime.StartAndStdin
import CaseStudies.MiniThreadRT.Proofs.Runtime.Sync
import CaseStudies.MiniThreadRT.Proofs.Runtime.Chan
import CaseStudies.MiniThreadRT.Proofs.Runtime.Spawn
import CaseStudies.MiniThreadRT.Proofs.Runtime.PureHelpers
import CaseStudies.MiniThreadRT.Proofs.Runtime.Crc32
import CaseStudies.MiniThreadRT.Proofs.Runtime.SortU64
import CaseStudies.MiniThreadRT.Proofs.Runtime.AtomicU64AndCond
import CaseStudies.MiniThreadRT.Proofs.Runtime.Barrier
import CaseStudies.MiniThreadRT.Proofs.Runtime.Once
import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.Pure.Bytes
import Iris.BI.DerivedLaws

/-!
# Sealed Concrete Implementation of `MiniThreadRTIface` (`CaseStudies.MiniThreadRT.Proofs.Runtime.Impl`)

Assembles the verified, opaque `miniThreadRTImpl` instantiation of `MiniThreadRTIface` from
the 10 independently verified runtime proof modules (`StartAndStdin`, `Sync`, `Chan`, `Spawn`,
`PureHelpers`, `Crc32`, `SortU64`, `AtomicU64AndCond`, `Barrier`, `Once`), keeping all
implementation modules and `Generated.MtAtoms` strictly private.

## Public API
- `MtStdExtra` / `MtDefaultExtra`: base ghost-camera stack (`GhostVarUR Nat`, `AuthSetUR Nat`,
  `ExclTokUR`); programs needing extra cameras prepend them with `consExtra MyCam MtStdExtra`.
- `miniThreadRTImpl`: sealed (non-`@[expose]`) `MiniThreadRTIface Extra addrs` for any `Extra`
  providing `[InConstG Extra (GhostVarUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra ExclTokUR]`.
- `mtRuntimeCodeFromAtoms` & `runtimeCode_of_atoms`: sparse code-provisioning predicate where
  every `none` field in `MtRuntimeAddrs` contributes `emp` with zero proof obligation, plus
  placement-generic `CodeAtom` → slot bridge theorems for direct `ElfBridge` linking.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask fragCodeAt)
open AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. Standard Ghost-Camera Stack -/

/-- Base Iris ghost-camera extension required by `MiniThreadRT`'s sealed runtime
    (`GhostVarUR Nat`, `AuthSetUR Nat`, `ExclTokUR` for `mt_wg_*`). Programs requiring
    additional cameras prepend them with `consExtra MyCamera MtStdExtra`; all three base
    `InConstG` instances synthesize automatically via `instInConstGConsTail`. -/
@[expose, reducible] public def MtStdExtra : Nat → Iris.GFunctor :=
  consExtra (GhostVarUR Nat) (consExtra (AuthSetUR Nat) (consExtra ExclTokUR emptyExtra))

/-- Default ghost-camera extension for programs that need no extra cameras beyond `MtStdExtra`. -/
public abbrev MtDefaultExtra : Nat → Iris.GFunctor := MtStdExtra

/-! ## 2. Public Machine-Word Templates & Code-Provisioning Predicates -/

namespace MtImplWords

@[expose] public def startTail : List (BitVec 32) :=
  [0xd2800000#32, 0xd2800bc8#32, 0xd4000001#32]

@[expose] public def start (blWord : BitVec 32) : List (BitVec 32) :=
  blWord :: startTail

@[expose] public def readStdinLimit : List (BitVec 32) :=
  [ 0xaa0103e9#32, 0xaa0003ea#32, 0xaa1f03e8#32, 0xaa0803eb#32, 0xeb080122#32,
    0x54000109#32, 0xaa1f03e0#32, 0x528007e8#32, 0x8b0b0141#32, 0xd4000001#32,
    0xf100001f#32, 0x8b0b0008#32, 0x54fffeec#32, 0xaa0b03e0#32, 0xd65f03c0#32 ]

@[expose] public def spawn : List (BitVec 32) :=
  [ 0xd1004049#32, 0xa9000520#32, 0xaa0903e1#32, 0xd2800002#32, 0xd2800003#32,
    0xd2800004#32, 0xd2801b88#32, 0xd281e000#32, 0xf2a000a0#32, 0xd4000001#32,
    0xb4000060#32, 0xb7ffff80#32, 0xd65f03c0#32, 0xa8c103e9#32, 0xd63f0120#32,
    0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32 ]

@[expose] public def exitGroup : List (BitVec 32) :=
  [0x52800bc8#32, 0xd4000001#32]

@[expose] public def memeq : List (BitVec 32) :=
  [ 0xb40000e2#32, 0x38401408#32, 0x38401429#32, 0x6b09011f#32, 0x540000a1#32,
    0xf1000442#32, 0x54ffff61#32, 0x52800020#32, 0xd65f03c0#32, 0x2a1f03e0#32, 0xd65f03c0#32 ]

@[expose] public def crc32Update : List (BitVec 32) :=
  [ 0xb4000222#32, 0x5290640a#32, 0xaa1f03e9#32, 0x2a2003e8#32,
    0x72bdb70a#32, 0x3869682b#32, 0x4a0b0108#32, 0x5280010b#32,
    0x1300010c#32, 0x7100056b#32, 0x0a0a018c#32, 0x4a480588#32,
    0x54ffff81#32, 0x91000529#32, 0xeb02013f#32, 0x54fffec1#32,
    0x2a2803e0#32, 0xd65f03c0#32 ]

@[expose] public def mergeU64 : List (BitVec 32) :=
  [ 0xaa1f03ea#32, 0xaa1f03e8#32, 0xaa1f03e9#32, 0xb4000202#32,
    0xb40001e4#32, 0xaa1f03e9#32, 0xaa1f03e8#32, 0xaa1f03ea#32,
    0xf86a782b#32, 0xf868786c#32, 0xeb0c017f#32, 0x9a8a854a#32,
    0x9a8c316b#32, 0x9a889508#32, 0xeb02015f#32, 0xf829780b#32,
    0x91000529#32, 0xfa443102#32, 0x54fffec3#32, 0xeb0a004b#32,
    0x54000149#32, 0x8b02012d#32, 0x8b090c09#32, 0x8b0a0c2c#32,
    0xcb0a01aa#32, 0xf840858d#32, 0xf100056b#32, 0xf800852d#32,
    0x54ffffa1#32, 0xaa0a03e9#32, 0xeb08008a#32, 0x540000e9#32,
    0x8b090c09#32, 0x8b080c68#32, 0xf840850b#32, 0xf100054a#32,
    0xf800852b#32, 0x54ffffa1#32, 0xd65f03c0#32 ]

@[expose] public def sortU64 (wMerge : BitVec 32) : List (BitVec 32) :=
  [ 0xf100085f#32, 0x540003e3#32, 0xf81c0ffe#32, 0xa90257f6#32,
    0xd341fc56#32, 0xaa0003f5#32, 0xa9034ff4#32, 0xaa0203f3#32,
    0xaa0103f4#32, 0xaa1603e2#32, 0xa9015ff8#32, 0x97fffff5#32,
    0x8b160eb7#32, 0xcb530678#32, 0x8b160e81#32, 0xaa1703e0#32,
    0xaa1803e2#32, 0x97ffffef#32, 0xaa1403e0#32, 0xaa1503e1#32,
    0xaa1603e2#32, 0xaa1703e3#32, 0xaa1803e4#32, wMerge,
    0xf8408688#32, 0xf1000673#32, 0xf80086a8#32, 0x54ffffa1#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32,
    0xd65f03c0#32 ]

@[expose] public def sortU64Template : List (BitVec 32) :=
  [ 0xf100085f#32, 0x540003e3#32, 0xf81c0ffe#32, 0xa90257f6#32,
    0xd341fc56#32, 0xaa0003f5#32, 0xa9034ff4#32, 0xaa0203f3#32,
    0xaa0103f4#32, 0xaa1603e2#32, 0xa9015ff8#32, 0x94000000#32,
    0x8b160eb7#32, 0xcb530678#32, 0x8b160e81#32, 0xaa1703e0#32,
    0xaa1803e2#32, 0x94000000#32, 0xaa1403e0#32, 0xaa1503e1#32,
    0xaa1603e2#32, 0xaa1703e3#32, 0xaa1803e4#32, 0x94000000#32,
    0xf8408688#32, 0xf1000673#32, 0xf80086a8#32, 0x54ffffa1#32,
    0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32, 0xf84407fe#32,
    0xd65f03c0#32 ]

@[expose] public def sortU64Relocs : List RelocSite :=
  [ { offset := 0x2c, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 },
    { offset := 0x44, kind := .call26, target := .sym "mt_sort_u64" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "mt_merge_u64" false, addend := 0 } ]

@[expose] public def mutexInit : List (BitVec 32) := [0xb900001f#32, 0xd65f03c0#32]
@[expose] public def mutexLock : List (BitVec 32) := [0x52800028#32, 0xb8a88009#32, 0x35ffffe9#32, 0xd65f03c0#32]
@[expose] public def mutexUnlock : List (BitVec 32) := [0x889ffc1f#32, 0xd65f03c0#32]
@[expose] public def atomicI64Init : List (BitVec 32) := [0xf9000001#32, 0xd65f03c0#32]
@[expose] public def atomicI64Add : List (BitVec 32) := [0xf8e10000#32, 0xd65f03c0#32]
@[expose] public def atomicI64Load : List (BitVec 32) := [0xc8dffc00#32, 0xd65f03c0#32]
@[expose] public def atomicU64Init : List (BitVec 32) := [0xf9000001#32, 0xd65f03c0#32]
@[expose] public def atomicU64Load : List (BitVec 32) := [0xc8dffc00#32, 0xd65f03c0#32]
@[expose] public def atomicU64Cas : List (BitVec 32) := [0xaa0103e8#32, 0xc8e8fc02#32, 0xeb01011f#32, 0x1a9f17e0#32, 0xd65f03c0#32]
@[expose] public def wgInit : List (BitVec 32) := [0xb900001f#32, 0xd65f03c0#32]
@[expose] public def wgAdd : List (BitVec 32) := [0xb8e10008#32, 0xd65f03c0#32]

@[expose] public def wgDone : List (BitVec 32) :=
  [ 0x12800008#32, 0xb8e80008#32, 0x7100051f#32, 0x540000a1#32,
    0x52801021#32, 0x12b00002#32, 0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

@[expose] public def wgWait : List (BitVec 32) :=
  [ 0x88dffc02#32, 0x34000122#32, 0xaa0003e9#32, 0xaa1f03e3#32,
    0xaa0903e0#32, 0x52801001#32, 0x52800c48#32, 0xd4000001#32,
    0x88dffd22#32, 0x35ffff62#32, 0xd65f03c0#32 ]

@[expose] public def chanInit : List (BitVec 32) :=
  [0xa9007c1f#32, 0xb9001002#32, 0xf801401f#32, 0xf9001001#32, 0xd65f03c0#32]

@[expose] public def chanSendWith (b1 b2 b3 b4 : BitVec 32) : List (BitVec 32) :=
  [ 0xf81c0ffe#32, 0xa9015ff8#32, 0xa90257f6#32, 0xaa0203f5#32,
    0xaa0103f6#32, 0xa9034ff4#32, 0xaa0303f4#32, 0xaa0003f3#32, b1,
    0x2941a668#32, 0x6b09011f#32, 0x54000203#32, 0x91006278#32,
    0x88dfff17#32, 0xaa1303e0#32, b2,
    0x91006260#32, 0x52801001#32, 0xaa1703e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32, 0xaa1303e0#32, b3,
    0x2941a668#32, 0x6b09011f#32, 0x54fffe62#32, 0xb9400a6a#32,
    0x5280030b#32, 0xf940126c#32, 0x11000508#32, 0xaa1303e0#32,
    0x9bab314b#32, 0x1100054c#32, 0x6b09019f#32, 0x1a8a07e9#32,
    0xa9005576#32, 0xf9000974#32, 0x91006274#32, 0x29012269#32,
    0x52800028#32, 0xb8680288#32, b4,
    0xaa1403e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0xa9434ff4#32, 0xa94257f6#32, 0xa9415ff8#32,
    0xf84407fe#32, 0xd65f03c0#32 ]

@[expose] public def chanSend (sendPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  chanSendWith
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x20#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x3c#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0x5c#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (sendPc + 0xa8#64) unlockPc)

@[expose] public def chanRecvWith (b1 b2 b3 b4 : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xa9014ff4#32, 0xaa0103f4#32, 0xaa0003f3#32, b1,
    0xb9400e68#32, 0x350001e8#32, 0xb9401668#32, 0x35000548#32,
    0x91006268#32, 0xaa1303e0#32, 0x88dffd15#32, b2,
    0x91006260#32, 0x52801001#32, 0xaa1503e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32, 0xaa1303e0#32, 0x17fffff0#32,
    0xb9400669#32, 0x5280030a#32, 0xf940126b#32, 0x51000508#32,
    0x91006275#32, 0xaa1303e0#32, 0x9baa2d2a#32, 0x1100052c#32,
    0x3dc00140#32, 0x3d800280#32, 0xb940126b#32, 0xf940094a#32,
    0xb9000e68#32, 0x6b0b019f#32, 0xf9000a8a#32, 0x52800034#32,
    0x1a8907e9#32, 0xb9000669#32, 0xb87402a8#32, b3,
    0xaa1503e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0x2a1403e0#32, 0xa9414ff4#32, 0xa8c257fe#32,
    0xd65f03c0#32, 0xaa1303e0#32, b4, 0x2a1f03f4#32, 0x17fffff9#32 ]

@[expose] public def chanRecv (recvPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  chanRecvWith
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x10#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0x30#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xa0#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (recvPc + 0xcc#64) unlockPc)

@[expose] public def chanCloseWith (b1 b2 : BitVec 32) : List (BitVec 32) :=
  [ 0xf81e0ffe#32, 0xa9014ff4#32, 0xaa0003f3#32, b1,
    0x52800028#32, 0x91006274#32, 0xaa1303e0#32, 0xb9001668#32,
    0xb8680288#32, b2,
    0xaa1403e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32,
    0xd4000001#32, 0xa9414ff4#32, 0xf84207fe#32, 0xd65f03c0#32 ]

@[expose] public def chanClose (closePc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  chanCloseWith
    (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x0c#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (closePc + 0x24#64) unlockPc)

@[expose] public def condInit : List (BitVec 32) := [0xb900001f#32, 0xd65f03c0#32]

@[expose] public def condWaitWith (bUnlock bLock : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32,
    0x88dffc14#32, 0xaa0103e0#32, bUnlock,
    0xaa1303e0#32, 0x52801001#32, 0xaa1403e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32,
    0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32, bLock ]

@[expose] public def condWait (waitPc unlockPc lockPc : BitVec 64) : List (BitVec 32) :=
  condWaitWith
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x18#64) unlockPc)
    (Arm64.Obj.branchWord 0x14000000#32 (waitPc + 0x40#64) lockPc)

@[expose] public def condSignal : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, 0x52800022#32, 0xb8680008#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

@[expose] public def condBroadcast : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, 0x12b00002#32, 0xb8680008#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

@[expose] public def barrierInit : List (BitVec 32) :=
  [0xb9000001#32, 0xf800401f#32, 0xb9000c1f#32, 0xd65f03c0#32]

@[expose] public def barrierWaitWith (bLock bUnl1 bUnl2 : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xaa0003f5#32, 0x91003000#32, 0xa9014ff4#32, bLock,
    0x910022b3#32, 0x88dffe74#32,
    0x294022a9#32, 0x11000508#32, 0x6b09011f#32, 0x540001c1#32,
    0x11000688#32, 0x910032a0#32, 0xb90006bf#32, 0x889ffe68#32, bUnl1,
    0xaa1303e0#32, 0x52801021#32, 0x12b00002#32, 0x52800c48#32, 0xd4000001#32,
    0xa9414ff4#32, 0xa8c257fe#32, 0xd65f03c0#32,
    0x910032a0#32, 0xb90006a8#32, bUnl2,
    0x88dffe68#32, 0x6b14011f#32, 0x54ffff01#32,
    0xaa1303e0#32, 0x52801001#32, 0xaa1403e2#32, 0xaa1f03e3#32, 0x52800c48#32,
    0xd4000001#32, 0x17fffff7#32 ]

@[expose] public def barrierWait (waitPc lockPc unlockPc : BitVec 64) : List (BitVec 32) :=
  barrierWaitWith
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x10#64) lockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x3c#64) unlockPc)
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x68#64) unlockPc)

@[expose] public def onceInit : List (BitVec 32) := [0xb900001f#32, 0xd65f03c0#32]

@[expose] public def onceCall : List (BitVec 32) :=
  [ 0xa9bf4ffe#32, 0x88dffc08#32, 0x7100091f#32, 0x540001e0#32,
    0x2a1f03e8#32, 0x52800029#32, 0xaa0003f3#32, 0x88e8fc09#32,
    0x7100011f#32, 0x54000161#32, 0xd63f0020#32, 0x52800048#32,
    0xaa1303e0#32, 0x52801021#32, 0x889ffe68#32, 0x12b00002#32,
    0x52800c48#32, 0xd4000001#32, 0xa8c14ffe#32, 0xd65f03c0#32,
    0x88dffe68#32, 0x7100091f#32, 0x54ffff80#32, 0xaa1303e0#32,
    0x52801001#32, 0x52800022#32, 0xaa1f03e3#32, 0x52800c48#32,
    0xd4000001#32, 0x17fffff7#32 ]

end MtImplWords

/-! ## 3. Sparse Code-Provisioning Slots (`mtRuntimeCodeFromAtoms`) -/

/-- Code slot for `_start` calling `c_main` at `cMainAddr`. -/
public def mtStartSlot {Extra : Nat → Iris.GFunctor}
    (startAddr cMainAddr : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ blWord : BitVec 32,
        ⌜startAddr.toNat % 4 = 0 ∧ Arm64.decode blWord = some (.bl (cMainAddr - startAddr))⌝ ∗
        codeWords startAddr (MtImplWords.start blWord))

public theorem mtStartSlot_eq {Extra : Nat → Iris.GFunctor} (startAddr cMainAddr : BitVec 64) :
    mtStartSlot (Extra := Extra) startAddr cMainAddr =
      iprop(∃ blWord : BitVec 32,
            ⌜startAddr.toNat % 4 = 0 ∧ Arm64.decode blWord = some (.bl (cMainAddr - startAddr))⌝ ∗
            codeWords startAddr (MtImplWords.start blWord)) := by
  unfold mtStartSlot; rfl

public instance instPersistentMtStartSlot {Extra : Nat → Iris.GFunctor}
    (startAddr cMainAddr : BitVec 64) :
    Persistent (mtStartSlot (Extra := Extra) startAddr cMainAddr) := by
  unfold mtStartSlot; infer_instance

/-- Optional zero-relocation code slot (`none` contributes `emp` with zero proof obligation). -/
public def mtOptCode {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) (ws : List (BitVec 32)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some pc => iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc ws)

@[simp] public theorem mtOptCode_none {Extra : Nat → Iris.GFunctor} (ws : List (BitVec 32)) :
    mtOptCode (Extra := Extra) none ws = iprop(emp) := by
  unfold mtOptCode; rfl

@[simp] public theorem mtOptCode_some {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (ws : List (BitVec 32)) :
    mtOptCode (Extra := Extra) (some pc) ws = iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc ws) := by
  unfold mtOptCode; rfl

public instance instPersistentMtOptCode {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) (ws : List (BitVec 32)) :
    Persistent (mtOptCode (Extra := Extra) addrOpt ws) := by
  cases addrOpt <;> unfold mtOptCode <;> infer_instance

/-- Optional zero-relocation code slot with virtual-address upper bound `pc + n ≤ 2 ^ 48`. -/
public def mtOptCodeBound {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) (n : Nat) (ws : List (BitVec 32)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some pc => iprop(⌜pc.toNat % 4 = 0 ∧ pc.toNat + n ≤ 2 ^ 48⌝ ∗ codeWords pc ws)

@[simp] public theorem mtOptCodeBound_none {Extra : Nat → Iris.GFunctor}
    (n : Nat) (ws : List (BitVec 32)) :
    mtOptCodeBound (Extra := Extra) none n ws = iprop(emp) := by
  unfold mtOptCodeBound; rfl

@[simp] public theorem mtOptCodeBound_some {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (n : Nat) (ws : List (BitVec 32)) :
    mtOptCodeBound (Extra := Extra) (some pc) n ws =
      iprop(⌜pc.toNat % 4 = 0 ∧ pc.toNat + n ≤ 2 ^ 48⌝ ∗ codeWords pc ws) := by
  unfold mtOptCodeBound; rfl

public instance instPersistentMtOptCodeBound {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) (n : Nat) (ws : List (BitVec 32)) :
    Persistent (mtOptCodeBound (Extra := Extra) addrOpt n ws) := by
  cases addrOpt <;> unfold mtOptCodeBound <;> infer_instance

/-- Optional code slot for `mt_sort_u64` paired with its `mt_merge_u64` callee. -/
public def mtOptSortU64Slot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some sortPc =>
    iprop(∃ mergePc : BitVec 64, ∃ wMerge : BitVec 32,
          ⌜sortPc.toNat % 4 = 0 ∧ mergePc.toNat % 4 = 0 ∧
           Arm64.decode wMerge = some (.bl (mergePc - (sortPc + 0x5c#64)))⌝ ∗
          codeWords sortPc (MtImplWords.sortU64 wMerge) ∗
          codeWords mergePc MtImplWords.mergeU64)

@[simp] public theorem mtOptSortU64Slot_none {Extra : Nat → Iris.GFunctor} :
    mtOptSortU64Slot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptSortU64Slot; rfl

@[simp] public theorem mtOptSortU64Slot_some {Extra : Nat → Iris.GFunctor} (sortPc : BitVec 64) :
    mtOptSortU64Slot (Extra := Extra) (some sortPc) =
      iprop(∃ mergePc : BitVec 64, ∃ wMerge : BitVec 32,
            ⌜sortPc.toNat % 4 = 0 ∧ mergePc.toNat % 4 = 0 ∧
             Arm64.decode wMerge = some (.bl (mergePc - (sortPc + 0x5c#64)))⌝ ∗
            codeWords sortPc (MtImplWords.sortU64 wMerge) ∗
            codeWords mergePc MtImplWords.mergeU64) := by
  unfold mtOptSortU64Slot; rfl

public instance instPersistentMtOptSortU64Slot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptSortU64Slot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptSortU64Slot <;> infer_instance

/-- Optional code slot for `mt_chan_send` paired with `mt_mutex_lock` and `mt_mutex_unlock`. -/
public def mtOptChanSendSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some sendPc =>
    iprop(∃ lockPc unlockPc : BitVec 64,
          ⌜sendPc.toNat % 4 = 0 ∧ sendPc.toNat + 212 ≤ 2 ^ 48 ∧
           lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
           Arm64.Obj.BranchInRange (sendPc + 0x20#64) lockPc ∧
           Arm64.Obj.BranchInRange (sendPc + 0x3c#64) unlockPc ∧
           Arm64.Obj.BranchInRange (sendPc + 0x5c#64) lockPc ∧
           Arm64.Obj.BranchInRange (sendPc + 0xa8#64) unlockPc⌝ ∗
          codeWords sendPc (MtImplWords.chanSend sendPc lockPc unlockPc) ∗
          codeWords lockPc MtImplWords.mutexLock ∗
          codeWords unlockPc MtImplWords.mutexUnlock)

@[simp] public theorem mtOptChanSendSlot_none {Extra : Nat → Iris.GFunctor} :
    mtOptChanSendSlot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptChanSendSlot; rfl

@[simp] public theorem mtOptChanSendSlot_some {Extra : Nat → Iris.GFunctor} (sendPc : BitVec 64) :
    mtOptChanSendSlot (Extra := Extra) (some sendPc) =
      iprop(∃ lockPc unlockPc : BitVec 64,
            ⌜sendPc.toNat % 4 = 0 ∧ sendPc.toNat + 212 ≤ 2 ^ 48 ∧
             lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
             Arm64.Obj.BranchInRange (sendPc + 0x20#64) lockPc ∧
             Arm64.Obj.BranchInRange (sendPc + 0x3c#64) unlockPc ∧
             Arm64.Obj.BranchInRange (sendPc + 0x5c#64) lockPc ∧
             Arm64.Obj.BranchInRange (sendPc + 0xa8#64) unlockPc⌝ ∗
            codeWords sendPc (MtImplWords.chanSend sendPc lockPc unlockPc) ∗
            codeWords lockPc MtImplWords.mutexLock ∗
            codeWords unlockPc MtImplWords.mutexUnlock) := by
  unfold mtOptChanSendSlot; rfl

public instance instPersistentMtOptChanSendSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptChanSendSlot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptChanSendSlot <;> infer_instance

/-- Optional code slot for `mt_chan_recv` paired with `mt_mutex_lock` and `mt_mutex_unlock`. -/
public def mtOptChanRecvSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some recvPc =>
    iprop(∃ lockPc unlockPc : BitVec 64,
          ⌜recvPc.toNat % 4 = 0 ∧ recvPc.toNat + 216 ≤ 2 ^ 48 ∧
           lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
           Arm64.Obj.BranchInRange (recvPc + 0x10#64) lockPc ∧
           Arm64.Obj.BranchInRange (recvPc + 0x30#64) unlockPc ∧
           Arm64.Obj.BranchInRange (recvPc + 0xa0#64) unlockPc ∧
           Arm64.Obj.BranchInRange (recvPc + 0xcc#64) unlockPc⌝ ∗
          codeWords recvPc (MtImplWords.chanRecv recvPc lockPc unlockPc) ∗
          codeWords lockPc MtImplWords.mutexLock ∗
          codeWords unlockPc MtImplWords.mutexUnlock)

@[simp] public theorem mtOptChanRecvSlot_none {Extra : Nat → Iris.GFunctor} :
    mtOptChanRecvSlot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptChanRecvSlot; rfl

@[simp] public theorem mtOptChanRecvSlot_some {Extra : Nat → Iris.GFunctor} (recvPc : BitVec 64) :
    mtOptChanRecvSlot (Extra := Extra) (some recvPc) =
      iprop(∃ lockPc unlockPc : BitVec 64,
            ⌜recvPc.toNat % 4 = 0 ∧ recvPc.toNat + 216 ≤ 2 ^ 48 ∧
             lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
             Arm64.Obj.BranchInRange (recvPc + 0x10#64) lockPc ∧
             Arm64.Obj.BranchInRange (recvPc + 0x30#64) unlockPc ∧
             Arm64.Obj.BranchInRange (recvPc + 0xa0#64) unlockPc ∧
             Arm64.Obj.BranchInRange (recvPc + 0xcc#64) unlockPc⌝ ∗
            codeWords recvPc (MtImplWords.chanRecv recvPc lockPc unlockPc) ∗
            codeWords lockPc MtImplWords.mutexLock ∗
            codeWords unlockPc MtImplWords.mutexUnlock) := by
  unfold mtOptChanRecvSlot; rfl

public instance instPersistentMtOptChanRecvSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptChanRecvSlot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptChanRecvSlot <;> infer_instance

/-- Optional code slot for `mt_chan_close` paired with `mt_mutex_lock` and `mt_mutex_unlock`. -/
public def mtOptChanCloseSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some closePc =>
    iprop(∃ lockPc unlockPc : BitVec 64,
          ⌜closePc.toNat % 4 = 0 ∧ closePc.toNat + 72 ≤ 2 ^ 48 ∧
           lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
           Arm64.Obj.BranchInRange (closePc + 0x0c#64) lockPc ∧
           Arm64.Obj.BranchInRange (closePc + 0x24#64) unlockPc⌝ ∗
          codeWords closePc (MtImplWords.chanClose closePc lockPc unlockPc) ∗
          codeWords lockPc MtImplWords.mutexLock ∗
          codeWords unlockPc MtImplWords.mutexUnlock)

@[simp] public theorem mtOptChanCloseSlot_none {Extra : Nat → Iris.GFunctor} :
    mtOptChanCloseSlot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptChanCloseSlot; rfl

@[simp] public theorem mtOptChanCloseSlot_some {Extra : Nat → Iris.GFunctor} (closePc : BitVec 64) :
    mtOptChanCloseSlot (Extra := Extra) (some closePc) =
      iprop(∃ lockPc unlockPc : BitVec 64,
            ⌜closePc.toNat % 4 = 0 ∧ closePc.toNat + 72 ≤ 2 ^ 48 ∧
             lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
             Arm64.Obj.BranchInRange (closePc + 0x0c#64) lockPc ∧
             Arm64.Obj.BranchInRange (closePc + 0x24#64) unlockPc⌝ ∗
            codeWords closePc (MtImplWords.chanClose closePc lockPc unlockPc) ∗
            codeWords lockPc MtImplWords.mutexLock ∗
            codeWords unlockPc MtImplWords.mutexUnlock) := by
  unfold mtOptChanCloseSlot; rfl

public instance instPersistentMtOptChanCloseSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptChanCloseSlot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptChanCloseSlot <;> infer_instance

/-- Optional code slot for `mt_cond_wait` paired with `mt_mutex_unlock` and `mt_mutex_lock`. -/
public def mtOptCondWaitSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some waitPc =>
    iprop(∃ unlockPc lockPc : BitVec 64,
          ⌜waitPc.toNat % 4 = 0 ∧ waitPc.toNat + 68 ≤ 2 ^ 48 ∧
           unlockPc.toNat % 4 = 0 ∧ lockPc.toNat % 4 = 0 ∧
           Arm64.Obj.BranchInRange (waitPc + 0x18#64) unlockPc ∧
           Arm64.Obj.BranchInRange (waitPc + 0x40#64) lockPc⌝ ∗
          codeWords waitPc (MtImplWords.condWait waitPc unlockPc lockPc) ∗
          codeWords lockPc MtImplWords.mutexLock ∗
          codeWords unlockPc MtImplWords.mutexUnlock)

@[simp] public theorem mtOptCondWaitSlot_none {Extra : Nat → Iris.GFunctor} :
    mtOptCondWaitSlot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptCondWaitSlot; rfl

@[simp] public theorem mtOptCondWaitSlot_some {Extra : Nat → Iris.GFunctor} (waitPc : BitVec 64) :
    mtOptCondWaitSlot (Extra := Extra) (some waitPc) =
      iprop(∃ unlockPc lockPc : BitVec 64,
            ⌜waitPc.toNat % 4 = 0 ∧ waitPc.toNat + 68 ≤ 2 ^ 48 ∧
             unlockPc.toNat % 4 = 0 ∧ lockPc.toNat % 4 = 0 ∧
             Arm64.Obj.BranchInRange (waitPc + 0x18#64) unlockPc ∧
             Arm64.Obj.BranchInRange (waitPc + 0x40#64) lockPc⌝ ∗
            codeWords waitPc (MtImplWords.condWait waitPc unlockPc lockPc) ∗
            codeWords lockPc MtImplWords.mutexLock ∗
            codeWords unlockPc MtImplWords.mutexUnlock) := by
  unfold mtOptCondWaitSlot; rfl

public instance instPersistentMtOptCondWaitSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptCondWaitSlot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptCondWaitSlot <;> infer_instance

/-- Optional code slot for `mt_barrier_wait` paired with `mt_mutex_lock` and `mt_mutex_unlock`. -/
public def mtOptBarrierWaitSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) : MtIPropFor Extra :=
  match addrOpt with
  | none => iprop(emp)
  | some waitPc =>
    iprop(∃ lockPc unlockPc : BitVec 64,
          ⌜waitPc.toNat % 4 = 0 ∧ waitPc.toNat + 148 ≤ 2 ^ 48 ∧
           lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
           Arm64.Obj.BranchInRange (waitPc + 0x10#64) lockPc ∧
           Arm64.Obj.BranchInRange (waitPc + 0x3c#64) unlockPc ∧
           Arm64.Obj.BranchInRange (waitPc + 0x68#64) unlockPc⌝ ∗
          codeWords waitPc (MtImplWords.barrierWait waitPc lockPc unlockPc) ∗
          codeWords lockPc MtImplWords.mutexLock ∗
          codeWords unlockPc MtImplWords.mutexUnlock)

@[simp] public theorem mtOptBarrierWaitSlot_none {Extra : Nat → Iris.GFunctor} :
    mtOptBarrierWaitSlot (Extra := Extra) none = iprop(emp) := by
  unfold mtOptBarrierWaitSlot; rfl

@[simp] public theorem mtOptBarrierWaitSlot_some {Extra : Nat → Iris.GFunctor} (waitPc : BitVec 64) :
    mtOptBarrierWaitSlot (Extra := Extra) (some waitPc) =
      iprop(∃ lockPc unlockPc : BitVec 64,
            ⌜waitPc.toNat % 4 = 0 ∧ waitPc.toNat + 148 ≤ 2 ^ 48 ∧
             lockPc.toNat % 4 = 0 ∧ unlockPc.toNat % 4 = 0 ∧
             Arm64.Obj.BranchInRange (waitPc + 0x10#64) lockPc ∧
             Arm64.Obj.BranchInRange (waitPc + 0x3c#64) unlockPc ∧
             Arm64.Obj.BranchInRange (waitPc + 0x68#64) unlockPc⌝ ∗
            codeWords waitPc (MtImplWords.barrierWait waitPc lockPc unlockPc) ∗
            codeWords lockPc MtImplWords.mutexLock ∗
            codeWords unlockPc MtImplWords.mutexUnlock) := by
  unfold mtOptBarrierWaitSlot; rfl

public instance instPersistentMtOptBarrierWaitSlot {Extra : Nat → Iris.GFunctor}
    (addrOpt : Option (BitVec 64)) :
    Persistent (mtOptBarrierWaitSlot (Extra := Extra) addrOpt) := by
  cases addrOpt <;> unfold mtOptBarrierWaitSlot <;> infer_instance

/-- Sparse runtime code-provisioning predicate covering all 33 `MiniThreadRT` entry points in
    `addrs`. Every `Option (BitVec 64)` field set to `none` reduces to `emp` with zero proof
    obligation, matching `-Wl,--gc-sections`. -/
public def mtRuntimeCodeFromAtoms {Extra : Nat → Iris.GFunctor}
    (addrs : MtRuntimeAddrs) : MtIPropFor Extra :=
  let core : MtIPropFor Extra :=
    iprop(mtStartSlot addrs.startAddr addrs.cMainAddr ∗
          mtOptCode (some addrs.readStdinLimitAddr) MtImplWords.readStdinLimit ∗
          mtOptCode (some addrs.spawnAddr) MtImplWords.spawn ∗
          mtOptCode addrs.exitGroupAddr MtImplWords.exitGroup ∗
          mtOptCode addrs.memeqAddr MtImplWords.memeq ∗
          mtOptCode addrs.crc32UpdateAddr MtImplWords.crc32Update ∗
          mtOptCode addrs.mergeU64Addr MtImplWords.mergeU64 ∗
          mtOptSortU64Slot addrs.sortU64Addr)
  let sync : MtIPropFor Extra :=
    iprop(mtOptCode addrs.mutexInitAddr MtImplWords.mutexInit ∗
          mtOptCode addrs.mutexLockAddr MtImplWords.mutexLock ∗
          mtOptCode addrs.mutexUnlockAddr MtImplWords.mutexUnlock ∗
          mtOptCode addrs.atomicI64InitAddr MtImplWords.atomicI64Init ∗
          mtOptCode addrs.atomicI64AddAddr MtImplWords.atomicI64Add ∗
          mtOptCode addrs.atomicI64LoadAddr MtImplWords.atomicI64Load ∗
          mtOptCode addrs.atomicU64InitAddr MtImplWords.atomicU64Init ∗
          mtOptCode addrs.atomicU64LoadAddr MtImplWords.atomicU64Load ∗
          mtOptCode addrs.atomicU64CasAddr MtImplWords.atomicU64Cas ∗
          mtOptCode addrs.wgInitAddr MtImplWords.wgInit ∗
          mtOptCode addrs.wgAddAddr MtImplWords.wgAdd ∗
          mtOptCode addrs.wgDoneAddr MtImplWords.wgDone ∗
          mtOptCode addrs.wgWaitAddr MtImplWords.wgWait)
  let block : MtIPropFor Extra :=
    iprop(mtOptCodeBound addrs.chanInitAddr 20 MtImplWords.chanInit ∗
          mtOptChanSendSlot addrs.chanSendAddr ∗
          mtOptChanRecvSlot addrs.chanRecvAddr ∗
          mtOptChanCloseSlot addrs.chanCloseAddr ∗
          mtOptCode addrs.condInitAddr MtImplWords.condInit ∗
          mtOptCondWaitSlot addrs.condWaitAddr ∗
          mtOptCode addrs.condSignalAddr MtImplWords.condSignal ∗
          mtOptCode addrs.condBroadcastAddr MtImplWords.condBroadcast ∗
          mtOptCodeBound addrs.barrierInitAddr 16 MtImplWords.barrierInit ∗
          mtOptBarrierWaitSlot addrs.barrierWaitAddr ∗
          mtOptCode addrs.onceInitAddr MtImplWords.onceInit ∗
          mtOptCode addrs.onceCallAddr MtImplWords.onceCall)
  iprop(core ∗ sync ∗ block)

public theorem mtRuntimeCodeFromAtoms_eq {Extra : Nat → Iris.GFunctor} (addrs : MtRuntimeAddrs) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs =
      iprop((mtStartSlot addrs.startAddr addrs.cMainAddr ∗
             mtOptCode (some addrs.readStdinLimitAddr) MtImplWords.readStdinLimit ∗
             mtOptCode (some addrs.spawnAddr) MtImplWords.spawn ∗
             mtOptCode addrs.exitGroupAddr MtImplWords.exitGroup ∗
             mtOptCode addrs.memeqAddr MtImplWords.memeq ∗
             mtOptCode addrs.crc32UpdateAddr MtImplWords.crc32Update ∗
             mtOptCode addrs.mergeU64Addr MtImplWords.mergeU64 ∗
             mtOptSortU64Slot addrs.sortU64Addr) ∗
            (mtOptCode addrs.mutexInitAddr MtImplWords.mutexInit ∗
             mtOptCode addrs.mutexLockAddr MtImplWords.mutexLock ∗
             mtOptCode addrs.mutexUnlockAddr MtImplWords.mutexUnlock ∗
             mtOptCode addrs.atomicI64InitAddr MtImplWords.atomicI64Init ∗
             mtOptCode addrs.atomicI64AddAddr MtImplWords.atomicI64Add ∗
             mtOptCode addrs.atomicI64LoadAddr MtImplWords.atomicI64Load ∗
             mtOptCode addrs.atomicU64InitAddr MtImplWords.atomicU64Init ∗
             mtOptCode addrs.atomicU64LoadAddr MtImplWords.atomicU64Load ∗
             mtOptCode addrs.atomicU64CasAddr MtImplWords.atomicU64Cas ∗
             mtOptCode addrs.wgInitAddr MtImplWords.wgInit ∗
             mtOptCode addrs.wgAddAddr MtImplWords.wgAdd ∗
             mtOptCode addrs.wgDoneAddr MtImplWords.wgDone ∗
             mtOptCode addrs.wgWaitAddr MtImplWords.wgWait) ∗
            (mtOptCodeBound addrs.chanInitAddr 20 MtImplWords.chanInit ∗
             mtOptChanSendSlot addrs.chanSendAddr ∗
             mtOptChanRecvSlot addrs.chanRecvAddr ∗
             mtOptChanCloseSlot addrs.chanCloseAddr ∗
             mtOptCode addrs.condInitAddr MtImplWords.condInit ∗
             mtOptCondWaitSlot addrs.condWaitAddr ∗
             mtOptCode addrs.condSignalAddr MtImplWords.condSignal ∗
             mtOptCode addrs.condBroadcastAddr MtImplWords.condBroadcast ∗
             mtOptCodeBound addrs.barrierInitAddr 16 MtImplWords.barrierInit ∗
             mtOptBarrierWaitSlot addrs.barrierWaitAddr ∗
             mtOptCode addrs.onceInitAddr MtImplWords.onceInit ∗
             mtOptCode addrs.onceCallAddr MtImplWords.onceCall)) := by
  unfold mtRuntimeCodeFromAtoms; rfl

public instance instPersistentMtRuntimeCodeFromAtoms {Extra : Nat → Iris.GFunctor}
    (addrs : MtRuntimeAddrs) : Persistent (mtRuntimeCodeFromAtoms (Extra := Extra) addrs) := by
  unfold mtRuntimeCodeFromAtoms; infer_instance

/-! ## 4. Private Word-Table Consistency & Slot Extraction Helpers -/

private theorem words_sync_check :
    MtImplWords.startTail = startTailWords ∧
    MtImplWords.readStdinLimit = mtReadStdinLimitWords ∧
    MtImplWords.spawn = mtSpawnWords ∧
    MtImplWords.exitGroup = mtExitGroupWords ∧
    MtImplWords.memeq = mtMemeqWords ∧
    MtImplWords.crc32Update = mtCrc32UpdateWords ∧
    MtImplWords.mergeU64 = mtMergeU64Words ∧
    MtImplWords.sortU64Template = mtSortU64TemplateWords ∧
    MtImplWords.sortU64Relocs = mtSortU64Relocs ∧
    MtImplWords.mutexInit = mtMutexInitWords ∧
    MtImplWords.mutexLock = mtMutexLockWords ∧
    MtImplWords.mutexUnlock = mtMutexUnlockWords ∧
    MtImplWords.mutexLock = Chan.mtMutexLockWords ∧
    MtImplWords.mutexUnlock = Chan.mtMutexUnlockWords ∧
    MtImplWords.atomicI64Init = mtAtomicI64InitWords ∧
    MtImplWords.atomicI64Add = mtAtomicI64AddWords ∧
    MtImplWords.atomicI64Load = mtAtomicI64LoadWords ∧
    MtImplWords.atomicU64Init = mtAtomicU64InitWords ∧
    MtImplWords.atomicU64Load = mtAtomicU64LoadWords ∧
    MtImplWords.atomicU64Cas = mtAtomicU64CasWords ∧
    MtImplWords.wgInit = mtWgInitWords ∧
    MtImplWords.wgAdd = mtWgAddWords ∧
    MtImplWords.wgDone = mtWgDoneWords ∧
    MtImplWords.wgWait = mtWgWaitWords ∧
    MtImplWords.chanInit = Chan.mtChanInitWords ∧
    MtImplWords.condInit = mtCondInitWords ∧
    MtImplWords.condSignal = mtCondSignalWords ∧
    MtImplWords.condBroadcast = mtCondBroadcastWords ∧
    MtImplWords.barrierInit = Barrier.mtBarrierInitWords ∧
    MtImplWords.onceInit = mtOnceInitWords ∧
    MtImplWords.onceCall = mtOnceCallWords :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem chan_ptsToMsg_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (m : MtMsg) :
    Chan.ptsToMsg (Extra := Extra) addr dq m = ptsToMsg addr dq m :=
  (Chan.ptsToMsg_def addr dq m).trans (ptsToMsg_def addr dq m).symm

private theorem ptsToU64sRaw_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (xs : List (BitVec 64)) :
    ptsToU64sRaw (Extra := Extra) addr dq xs = ptsToU64s addr dq xs :=
  (ptsToU64sRaw_eq_ptsToBytes addr dq xs).trans (ptsToU64s_eq_ptsToBytes addr dq xs).symm

private def chanInitPred {Extra : Nat → Iris.GFunctor}
    (ch buf : BitVec 64) (cap : Nat) : MtIPropFor Extra :=
  iprop(ptsTo32 ch (.own 1) 0#32 ∗
        ptsTo32 (ch + 4#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗
        ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
        ptsTo32 (ch + 24#64) (.own 1) 0#32 ∗
        ptsTo64 (ch + 32#64) (.own 1) buf)

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q := by
  mt_start as ⟨%hφ, hP⟩
  mt_apply (h hφ); mt_exact hP

private theorem pure_sep_assoc_elim {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {A B C : MtIPropFor Extra} (h : φ → iprop(A ∗ B) ⊢ C) :
    iprop((⌜φ⌝ ∗ A) ∗ B) ⊢ C :=
  sep_assoc.mp.trans (pure_elim_sep_l h)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) :
    iprop((∃ x : α, Φ x) ∗ P) ⊢ Q := by
  mt_start as ⟨⟨%x, hΦ⟩, hP⟩
  mt_apply (h x); mt_frame

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

-- Projection helpers from `mtRuntimeCodeFromAtoms addrs` into individual slots
section Projections
variable {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs}

private theorem rc_core :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      iprop(mtStartSlot addrs.startAddr addrs.cMainAddr ∗
            mtOptCode (some addrs.readStdinLimitAddr) MtImplWords.readStdinLimit ∗
            mtOptCode (some addrs.spawnAddr) MtImplWords.spawn ∗
            mtOptCode addrs.exitGroupAddr MtImplWords.exitGroup ∗
            mtOptCode addrs.memeqAddr MtImplWords.memeq ∗
            mtOptCode addrs.crc32UpdateAddr MtImplWords.crc32Update ∗
            mtOptCode addrs.mergeU64Addr MtImplWords.mergeU64 ∗
            mtOptSortU64Slot addrs.sortU64Addr) := by
  unfold mtRuntimeCodeFromAtoms; exact sep_elim_left

private theorem rc_sync :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      iprop(mtOptCode addrs.mutexInitAddr MtImplWords.mutexInit ∗
            mtOptCode addrs.mutexLockAddr MtImplWords.mutexLock ∗
            mtOptCode addrs.mutexUnlockAddr MtImplWords.mutexUnlock ∗
            mtOptCode addrs.atomicI64InitAddr MtImplWords.atomicI64Init ∗
            mtOptCode addrs.atomicI64AddAddr MtImplWords.atomicI64Add ∗
            mtOptCode addrs.atomicI64LoadAddr MtImplWords.atomicI64Load ∗
            mtOptCode addrs.atomicU64InitAddr MtImplWords.atomicU64Init ∗
            mtOptCode addrs.atomicU64LoadAddr MtImplWords.atomicU64Load ∗
            mtOptCode addrs.atomicU64CasAddr MtImplWords.atomicU64Cas ∗
            mtOptCode addrs.wgInitAddr MtImplWords.wgInit ∗
            mtOptCode addrs.wgAddAddr MtImplWords.wgAdd ∗
            mtOptCode addrs.wgDoneAddr MtImplWords.wgDone ∗
            mtOptCode addrs.wgWaitAddr MtImplWords.wgWait) := by
  unfold mtRuntimeCodeFromAtoms; exact sep_elim_right.trans sep_elim_left

private theorem rc_block :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      iprop(mtOptCodeBound addrs.chanInitAddr 20 MtImplWords.chanInit ∗
            mtOptChanSendSlot addrs.chanSendAddr ∗
            mtOptChanRecvSlot addrs.chanRecvAddr ∗
            mtOptChanCloseSlot addrs.chanCloseAddr ∗
            mtOptCode addrs.condInitAddr MtImplWords.condInit ∗
            mtOptCondWaitSlot addrs.condWaitAddr ∗
            mtOptCode addrs.condSignalAddr MtImplWords.condSignal ∗
            mtOptCode addrs.condBroadcastAddr MtImplWords.condBroadcast ∗
            mtOptCodeBound addrs.barrierInitAddr 16 MtImplWords.barrierInit ∗
            mtOptBarrierWaitSlot addrs.barrierWaitAddr ∗
            mtOptCode addrs.onceInitAddr MtImplWords.onceInit ∗
            mtOptCode addrs.onceCallAddr MtImplWords.onceCall) := by
  unfold mtRuntimeCodeFromAtoms; exact sep_elim_right.trans sep_elim_right

private theorem rc_start : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtStartSlot addrs.startAddr addrs.cMainAddr :=
  rc_core.trans sep_elim_left

private theorem rc_readStdinLimit :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      iprop(⌜addrs.readStdinLimitAddr.toNat % 4 = 0⌝ ∗ codeWords addrs.readStdinLimitAddr mtReadStdinLimitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      mtOptCode (some addrs.readStdinLimitAddr) MtImplWords.readStdinLimit :=
    rc_core.trans (sep_elim_right.trans sep_elim_left)
  simpa [mtOptCode_some, MtImplWords.readStdinLimit, mtReadStdinLimitWords] using h1

private theorem rc_spawn :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      iprop(⌜addrs.spawnAddr.toNat % 4 = 0⌝ ∗ codeWords addrs.spawnAddr mtSpawnWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢
      mtOptCode (some addrs.spawnAddr) MtImplWords.spawn :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
  simpa [mtOptCode_some, MtImplWords.spawn, mtSpawnWords] using h1

private theorem rc_exitGroup {pc : BitVec 64} (h : addrs.exitGroupAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtExitGroupWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.exitGroupAddr MtImplWords.exitGroup :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
  simpa [h, mtOptCode_some, MtImplWords.exitGroup, mtExitGroupWords] using h1

private theorem rc_memeq {pc : BitVec 64} (h : addrs.memeqAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtMemeqWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.memeqAddr MtImplWords.memeq :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))
  simpa [h, mtOptCode_some, MtImplWords.memeq, mtMemeqWords] using h1

private theorem rc_crc32 {pc : BitVec 64} (h : addrs.crc32UpdateAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtCrc32UpdateWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.crc32UpdateAddr MtImplWords.crc32Update :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))
  simpa [h, mtOptCode_some, MtImplWords.crc32Update, mtCrc32UpdateWords] using h1

private theorem rc_mergeU64 {pc : BitVec 64} (h : addrs.mergeU64Addr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtMergeU64Words) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.mergeU64Addr MtImplWords.mergeU64 :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))
  simpa [h, mtOptCode_some, MtImplWords.mergeU64, mtMergeU64Words] using h1

private theorem rc_sortU64 {pc : BitVec 64} (h : addrs.sortU64Addr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptSortU64Slot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptSortU64Slot addrs.sortU64Addr :=
    rc_core.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_right))))))
  rwa [h] at h1

private theorem rc_mutexInit {pc : BitVec 64} (h : addrs.mutexInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtMutexInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.mutexInitAddr MtImplWords.mutexInit :=
    rc_sync.trans sep_elim_left
  simpa [h, mtOptCode_some, MtImplWords.mutexInit, mtMutexInitWords] using h1

private theorem rc_mutexLock {pc : BitVec 64} (h : addrs.mutexLockAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtMutexLockWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.mutexLockAddr MtImplWords.mutexLock :=
    rc_sync.trans (sep_elim_right.trans sep_elim_left)
  simpa [h, mtOptCode_some, MtImplWords.mutexLock, mtMutexLockWords] using h1

private theorem rc_mutexUnlock {pc : BitVec 64} (h : addrs.mutexUnlockAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtMutexUnlockWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.mutexUnlockAddr MtImplWords.mutexUnlock :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
  simpa [h, mtOptCode_some, MtImplWords.mutexUnlock, mtMutexUnlockWords] using h1

private theorem rc_atomicI64Init {pc : BitVec 64} (h : addrs.atomicI64InitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicI64InitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicI64InitAddr MtImplWords.atomicI64Init :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
  simpa [h, mtOptCode_some, MtImplWords.atomicI64Init, mtAtomicI64InitWords] using h1

private theorem rc_atomicI64Add {pc : BitVec 64} (h : addrs.atomicI64AddAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicI64AddWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicI64AddAddr MtImplWords.atomicI64Add :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))
  simpa [h, mtOptCode_some, MtImplWords.atomicI64Add, mtAtomicI64AddWords] using h1

private theorem rc_atomicI64Load {pc : BitVec 64} (h : addrs.atomicI64LoadAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicI64LoadWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicI64LoadAddr MtImplWords.atomicI64Load :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))
  simpa [h, mtOptCode_some, MtImplWords.atomicI64Load, mtAtomicI64LoadWords] using h1

private theorem rc_atomicU64Init {pc : BitVec 64} (h : addrs.atomicU64InitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicU64InitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicU64InitAddr MtImplWords.atomicU64Init :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))
  simpa [h, mtOptCode_some, MtImplWords.atomicU64Init, mtAtomicU64InitWords] using h1

private theorem rc_atomicU64Load {pc : BitVec 64} (h : addrs.atomicU64LoadAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicU64LoadWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicU64LoadAddr MtImplWords.atomicU64Load :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))))
  simpa [h, mtOptCode_some, MtImplWords.atomicU64Load, mtAtomicU64LoadWords] using h1

private theorem rc_atomicU64Cas {pc : BitVec 64} (h : addrs.atomicU64CasAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtAtomicU64CasWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.atomicU64CasAddr MtImplWords.atomicU64Cas :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))))
  simpa [h, mtOptCode_some, MtImplWords.atomicU64Cas, mtAtomicU64CasWords] using h1

private theorem rc_wgInit {pc : BitVec 64} (h : addrs.wgInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtWgInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.wgInitAddr MtImplWords.wgInit :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))))))
  simpa [h, mtOptCode_some, MtImplWords.wgInit, mtWgInitWords] using h1

private theorem rc_wgAdd {pc : BitVec 64} (h : addrs.wgAddAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtWgAddWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.wgAddAddr MtImplWords.wgAdd :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))))))
  simpa [h, mtOptCode_some, MtImplWords.wgAdd, mtWgAddWords] using h1

private theorem rc_wgDone {pc : BitVec 64} (h : addrs.wgDoneAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtWgDoneWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.wgDoneAddr MtImplWords.wgDone :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))))))))
  simpa [h, mtOptCode_some, MtImplWords.wgDone, mtWgDoneWords] using h1

private theorem rc_wgWait {pc : BitVec 64} (h : addrs.wgWaitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtWgWaitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.wgWaitAddr MtImplWords.wgWait :=
    rc_sync.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_right)))))))))))
  simpa [h, mtOptCode_some, MtImplWords.wgWait, mtWgWaitWords] using h1

private theorem rc_chanInit {pc : BitVec 64} (h : addrs.chanInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0 ∧ pc.toNat + 20 ≤ 2 ^ 48⌝ ∗ codeWords pc Chan.mtChanInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCodeBound addrs.chanInitAddr 20 MtImplWords.chanInit :=
    rc_block.trans sep_elim_left
  simpa [h, mtOptCodeBound_some, MtImplWords.chanInit, Chan.mtChanInitWords] using h1

private theorem rc_chanSend {pc : BitVec 64} (h : addrs.chanSendAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanSendSlot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanSendSlot addrs.chanSendAddr :=
    rc_block.trans (sep_elim_right.trans sep_elim_left)
  rwa [h] at h1

private theorem rc_chanRecv {pc : BitVec 64} (h : addrs.chanRecvAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanRecvSlot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanRecvSlot addrs.chanRecvAddr :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
  rwa [h] at h1

private theorem rc_chanClose {pc : BitVec 64} (h : addrs.chanCloseAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanCloseSlot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptChanCloseSlot addrs.chanCloseAddr :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))
  rwa [h] at h1

private theorem rc_condInit {pc : BitVec 64} (h : addrs.condInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtCondInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.condInitAddr MtImplWords.condInit :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))
  simpa [h, mtOptCode_some, MtImplWords.condInit, mtCondInitWords] using h1

private theorem rc_condWait {pc : BitVec 64} (h : addrs.condWaitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCondWaitSlot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCondWaitSlot addrs.condWaitAddr :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))
  rwa [h] at h1

private theorem rc_condSignal {pc : BitVec 64} (h : addrs.condSignalAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtCondSignalWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.condSignalAddr MtImplWords.condSignal :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))
  simpa [h, mtOptCode_some, MtImplWords.condSignal, mtCondSignalWords] using h1

private theorem rc_condBroadcast {pc : BitVec 64} (h : addrs.condBroadcastAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtCondBroadcastWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.condBroadcastAddr MtImplWords.condBroadcast :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))))
  simpa [h, mtOptCode_some, MtImplWords.condBroadcast, mtCondBroadcastWords] using h1

private theorem rc_barrierInit {pc : BitVec 64} (h : addrs.barrierInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0 ∧ pc.toNat + 16 ≤ 2 ^ 48⌝ ∗ codeWords pc Barrier.mtBarrierInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCodeBound addrs.barrierInitAddr 16 MtImplWords.barrierInit :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))))
  simpa [h, mtOptCodeBound_some, MtImplWords.barrierInit, Barrier.mtBarrierInitWords] using h1

private theorem rc_barrierWait {pc : BitVec 64} (h : addrs.barrierWaitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptBarrierWaitSlot (some pc) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptBarrierWaitSlot addrs.barrierWaitAddr :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))))))))
  rwa [h] at h1

private theorem rc_onceInit {pc : BitVec 64} (h : addrs.onceInitAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtOnceInitWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.onceInitAddr MtImplWords.onceInit :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))))))))
  simpa [h, mtOptCode_some, MtImplWords.onceInit, mtOnceInitWords] using h1

private theorem rc_onceCall {pc : BitVec 64} (h : addrs.onceCallAddr = some pc) :
    mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜pc.toNat % 4 = 0⌝ ∗ codeWords pc mtOnceCallWords) := by
  have h1 : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ mtOptCode addrs.onceCallAddr MtImplWords.onceCall :=
    rc_block.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_right))))))))))
  simpa [h, mtOptCode_some, MtImplWords.onceCall, mtOnceCallWords] using h1

end Projections

/-! ## 5. Sealed `miniThreadRTImpl` Instantiation -/

private theorem rc_with_lse_elim {Extra : Nat → Iris.GFunctor} {addrs : MtRuntimeAddrs} {P : Prop}
    {C R Q : MtIPropFor Extra}
    (h : mtRuntimeCodeFromAtoms (Extra := Extra) addrs ⊢ iprop(⌜P⌝ ∗ C))
    (hk : P → iprop(mtCpuLse ∗ C ∗ R) ⊢ Q) :
    iprop((mtCpuLse ∗ mtRuntimeCodeFromAtoms (Extra := Extra) addrs) ∗ R) ⊢ Q := by
  mt_start as ⟨⟨#hLse, #hAtoms⟩, hR⟩
  mt_apply (entails_cut h)
  mt_splitl []; · mt_exact hAtoms
  mt_intro ⟨%hP, hC⟩
  mt_apply (hk hP)
  mt_frame

/-- Sealed concrete implementation of `MiniThreadRTIface` backed by the 10 verified
    `MiniThreadRT` runtime modules. Not `@[expose]` so client proofs cannot unfold internal
    invariants (`CompiledSpinLockInv`, `CompiledWgInv`, `CompiledChanInv`, etc.).
    `RuntimeCode` bundles persistent `mtCpuLse` (`FEAT_LSE`) alongside the runtime code words. -/
public noncomputable def miniThreadRTImpl {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (addrs : MtRuntimeAddrs) : MiniThreadRTIface Extra addrs where
  RuntimeCode := iprop(mtCpuLse ∗ mtRuntimeCodeFromAtoms addrs)
  persistent_RuntimeCode := inferInstance
  Mutex := CompiledSpinLockInv
  persistent_Mutex := fun _ _ _ => inferInstance
  AtomicI64 := CompiledAtomicI64Inv
  persistent_AtomicI64 := fun _ _ _ => inferInstance
  AtomicU64 := AtomicU64Inv
  persistent_AtomicU64 := fun _ _ _ => inferInstance
  WgHandle := CompiledWgHandle
  WaitGroup := CompiledWgInv
  WgAdder := WgAdder
  WgWorkerTok := WgWorkerTok
  WgWaiter := WgWaiter
  persistent_WaitGroup := fun _ _ _ _ _ => inferInstance
  timeless_WgAdder := fun _ _ => inferInstance
  timeless_WgWorkerTok := fun _ _ => inferInstance
  timeless_WgWaiter := fun _ => inferInstance
  ChanInit := chanInitPred
  Chan := Chan.CompiledChanInv
  persistent_Chan := fun _ _ _ _ _ _ => inferInstance
  Cond := CondInv
  persistent_Cond := fun _ _ => inferInstance
  BarrierHandle := Barrier.BarrierHandle
  BarrierInit := Barrier.BarrierInit
  Barrier := Barrier.Barrier CompiledSpinLockInv
  BarrierTok := Barrier.BarrierTok
  persistent_Barrier := fun _ _ _ _ _ _ _ => inferInstance
  OnceCell := CompiledOnceInv
  persistent_OnceCell := fun _ _ _ _ => inferInstance
  -- 1. Process entry & lifecycle
  start_spec_panicFree := fun {rb} =>
    (sep_mono (sep_elim_right.trans rc_start) .rfl).trans <| by
      rw [mtStartSlot_eq]
      exact exists_elim_sep_l fun blWord => pure_sep_assoc_elim fun hstart =>
        start_spec_panicFree (rb := rb) hstart.1 hstart.2
  exit_group_spec := fun hAddr hpost =>
    (sep_mono (sep_elim_right.trans (rc_exitGroup hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_exit_group_spec halign hpost)
  read_stdin_limit_spec := fun hx0 hx1 hle hmax hlen =>
    (sep_mono (sep_elim_right.trans rc_readStdinLimit) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_read_stdin_limit_spec halign hx0 hx1 hle hmax hlen)
  -- 2. Shared pure helpers
  memeq_spec := fun hAddr hx0 hx1 hx2 hlen1 hlen2 hn =>
    (sep_mono (sep_elim_right.trans (rc_memeq hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_memeq_spec halign hx0 hx1 hx2 hlen1 hlen2 hn)
  crc32_update_spec := fun hAddr hlen hx0 hx1 hx2 =>
    (sep_mono (sep_elim_right.trans (rc_crc32 hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_crc32_update_spec halign hlen hx0 hx1 hx2)
  merge_u64_spec := fun hAddr hdst hbound hx0 hx1 hx2 hx3 hx4 => by
    simp only [← ptsToU64sRaw_eq]
    exact (sep_mono (sep_elim_right.trans (rc_mergeU64 hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_merge_u64_spec halign hdst hbound hx0 hx1 hx2 hx3 hx4)
  sort_u64_spec := fun hAddr htmp hbound hstk hstkCap hstkLen hsp hx0 hx1 hx2 => by
    simp only [← ptsToU64sRaw_eq]
    refine (sep_mono (sep_elim_right.trans (rc_sortU64 hAddr)) .rfl).trans ?_
    rw [mtOptSortU64Slot_some]
    exact exists_elim_sep_l fun mergePc => exists_elim_sep_l fun wMerge =>
      pure_sep_assoc_elim fun hp => sep_assoc.mp.trans
        (mt_sort_u64_spec hp.1 hp.2.1 hp.2.2 htmp hbound hstk hstkCap hstkLen hsp hx0 hx1 hx2)
  -- 3. Spin-mutex
  mutex_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_mutexInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_mutex_init_spec halign hx0)
  mutex_alloc := fun N E {_} R hl => compiledSpinLock_alloc N E R hl
  mutex_lock_spec := fun hAddr hsub hx0 =>
    rc_with_lse_elim (rc_mutexLock hAddr) fun halign =>
      mt_mutex_lock_spec halign hsub hx0
  mutex_unlock_spec := fun hAddr hsub hx0 =>
    (sep_mono (sep_elim_right.trans (rc_mutexUnlock hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_mutex_unlock_spec halign hsub hx0)
  -- 4. Atomic 64-bit signed integer
  atomic_i64_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_atomicI64Init hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_atomic_i64_init_spec halign hx0)
  atomic_i64_alloc := fun N E {_ _} J ha => compiledAtomicI64_alloc N E J ha
  atomic_i64_add_spec := fun hAddr hsub hx0 hshift =>
    rc_with_lse_elim (rc_atomicI64Add hAddr) fun halign =>
      mt_atomic_i64_add_spec halign hsub hx0 hshift
  atomic_i64_load_spec := fun hAddr hsub hx0 hshift =>
    (sep_mono (sep_elim_right.trans (rc_atomicI64Load hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_atomic_i64_load_spec halign hsub hx0 hshift)
  -- 5. Atomic 64-bit unsigned CAS
  atomic_u64_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_atomicU64Init hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_atomic_u64_init_spec halign hx0)
  atomic_u64_alloc := fun N E {_ _} J ha => atomicU64_alloc N E J ha
  atomic_u64_load_spec := fun hAddr hsub hx0 hshift =>
    (sep_mono (sep_elim_right.trans (rc_atomicU64Load hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_atomic_u64_load_spec halign hsub hx0 hshift)
  atomic_u64_cas_spec := fun hAddr hsub hx0 hx1 hx2 hok hfail =>
    rc_with_lse_elim (rc_atomicU64Cas hAddr) fun halign =>
      mt_atomic_u64_cas_spec halign hsub hx0 hx1 hx2 hok hfail
  -- 6. WaitGroup
  wg_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_wgInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_wg_init_spec halign hx0)
  wg_alloc := fun N E {_} M Q halign hva hM => compiledWg_alloc N E M Q halign hva hM
  wg_add_one_spec := fun hAddr hsub hx0 hx1 hk =>
    rc_with_lse_elim (rc_wgAdd hAddr) fun halign =>
      mt_wg_add_one_spec halign hsub hx0 hx1 hk
  wg_done_spec := fun hAddr hsub hx0 =>
    rc_with_lse_elim (rc_wgDone hAddr) fun halign =>
      mt_wg_done_spec halign hsub hx0
  wg_wait_spec := fun hAddr hsub hx0 =>
    (sep_mono (sep_elim_right.trans (rc_wgWait hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_wg_wait_spec halign hsub hx0)
  -- 7. Bounded MPMC channel
  chan_init_spec := fun {stop tid E pc ch buf cap bs rb r F} hAddr hx0 hx1 hx2 hbs =>
    (sep_mono (sep_elim_right.trans (rc_chanInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun hp => by
      mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hBuf, ⟨hF, hK⟩⟩⟩⟩⟩⟩
      mt_apply (Chan.mt_chan_init_spec (r := r) (F := F) hp.1 hp.2 hx0 hx1 hx2 hbs)
      mt_frame
      mt_intro hR' hEx' h0 h4 h8 h12 h16 h20 h24 h32 hF'
      mt_apply (entails_cut (show iprop(ptsTo32 ch (.own 1) 0#32 ∗ ptsTo32 (ch + 4#64) (.own 1) 0#32 ∗
          ptsTo32 (ch + 8#64) (.own 1) 0#32 ∗ ptsTo32 (ch + 12#64) (.own 1) 0#32 ∗
          ptsTo32 (ch + 16#64) (.own 1) (BitVec.ofNat 32 cap) ∗ ptsTo32 (ch + 20#64) (.own 1) 0#32 ∗
          ptsTo32 (ch + 24#64) (.own 1) 0#32 ∗ ptsTo64 (ch + 32#64) (.own 1) buf) ⊢ chanInitPred ch buf cap by
        unfold chanInitPred; exact .rfl))
      mt_splitl [h0, h4, h8, h12, h16, h20, h24, h32]; · mt_frame
      · mt_intro hCh; mt_specialize hK with hR' hEx' hCh hF'; mt_exact hK)
  chan_alloc := fun N_mu N_seq E {ch buf cap bufBs} UserGhost hdisj halign hva hpos hlt hbuf => by
    unfold chanInitPred
    mt_start as ⟨⟨h0, ⟨h4, ⟨h8, ⟨h12, ⟨h16, ⟨h20, ⟨h24, h32⟩⟩⟩⟩⟩⟩⟩, ⟨hBuf, hUG⟩⟩
    mt_apply (entails_cut (Chan.ringSlots_of_ptsToBytes buf cap bufBs hbuf (by omega)))
    mt_splitl [hBuf]; · mt_exact hBuf
    · mt_intro hRing
      mt_apply (Chan.compiledChan_alloc N_mu N_seq E UserGhost hdisj halign hva hpos hlt)
      mt_frame
  chan_send_spec := fun {stop tid N_mu N_seq E pc ch buf cap msg UserGhost P_in P_out F stkBs rb r}
      hAddr hsub_mu hsub_seq hsp16 hx0 hx1 hx2 hx3 hstk hUpd =>
    (sep_mono (sep_mono .rfl (rc_chanSend hAddr)) .rfl).trans <| by
      rw [mtOptChanSendSlot_some]
      mt_start as ⟨⟨#hLse, ⟨%lockPc, ⟨%unlockPc, ⟨%hp, ⟨#hSC, ⟨#hLC, #hUC⟩⟩⟩⟩⟩⟩,
        ⟨#hCh, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
      mt_apply (Chan.mt_chan_send_spec (buf := buf) (UserGhost := UserGhost) (P_in := P_in) (P_out := P_out) (F := F)
        (stkBs := stkBs) (r := r) h1 h2 h3 h4 h5 h6 h7 h8 hsub_mu hsub_seq hsp16 hx0 hx1 hx2 hx3 hstk hUpd)
      mt_frame
      mt_intro %rb' %hcs %stkBs' %hsl hR' hEx' hStk' hPout hF'
      mt_specialize hK with %rb'
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hcs))
      mt_splitl []; · mt_frame
      · mt_intro hP1; mt_specialize hK with hP1 %stkBs'
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hsl))
        mt_splitl []; · mt_frame
        · mt_intro hP2; mt_specialize hK with hP2 hR' hEx' hStk' hPout hF'; mt_exact hK
  chan_recv_spec := fun {stop tid N_mu N_seq E pc ch buf out cap oldOut UserGhost P_in Q_some Q_none F stkBs rb r}
      hAddr hsub_mu hsub_seq hsp16 hx0 hx1 hstk hSome hClosed => by
    simp only [← chan_ptsToMsg_eq]
    refine (sep_mono (sep_mono .rfl (rc_chanRecv hAddr)) .rfl).trans ?_
    rw [mtOptChanRecvSlot_some]
    mt_start as ⟨⟨#hLse, ⟨%lockPc, ⟨%unlockPc, ⟨%hp, ⟨#hRC, ⟨#hLC, #hUC⟩⟩⟩⟩⟩⟩,
      ⟨#hCh, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hOut, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
    mt_apply (Chan.mt_chan_recv_spec (buf := buf) (cap := cap) (oldOut := oldOut) (UserGhost := UserGhost) (P_in := P_in)
      (Q_some := Q_some) (Q_none := Q_none) (F := F) (stkBs := stkBs) (r := r)
      h1 h2 h3 h4 h5 h6 h7 h8 hsub_mu hsub_seq hsp16 hx0 hx1 hstk hSome hClosed)
    mt_frame
    mt_intro %rb' %hcs %stkBs' %hsl hR' hEx' hStk' hRes hF'
    mt_specialize hK with %rb'
    mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hcs))
    mt_splitl []; · mt_frame
    · mt_intro hP1; mt_specialize hK with hP1 %stkBs'
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hsl))
      mt_splitl []; · mt_frame
      · mt_intro hP2; mt_specialize hK with hP2 hR' hEx' hStk' hRes hF'; mt_exact hK
  chan_close_spec := fun {stop tid N_mu N_seq E pc ch buf cap UserGhost P_in P_out F stkBs rb r}
      hAddr hsub_mu hsub_seq hsp16 hx0 hstk hClose =>
    (sep_mono (sep_mono .rfl (rc_chanClose hAddr)) .rfl).trans <| by
      rw [mtOptChanCloseSlot_some]
      mt_start as ⟨⟨#hLse, ⟨%lockPc, ⟨%unlockPc, ⟨%hp, ⟨#hCC, ⟨#hLC, #hUC⟩⟩⟩⟩⟩⟩,
        ⟨#hCh, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hPin, ⟨hF, hK⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
      mt_apply (Chan.mt_chan_close_spec (buf := buf) (cap := cap) (UserGhost := UserGhost) (P_in := P_in) (P_out := P_out) (F := F)
        (stkBs := stkBs) (r := r) h1 h2 h3 h4 h5 h6 hsub_mu hsub_seq hsp16 hx0 hstk hClose)
      mt_frame
      mt_intro %rb' %hcs %stkBs' %hsl hR' hEx' hStk' hPout hF'
      mt_specialize hK with %rb'
      mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hcs))
      mt_splitl []; · mt_frame
      · mt_intro hP1; mt_specialize hK with hP1 %stkBs'
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hsl))
        mt_splitl []; · mt_frame
        · mt_intro hP2; mt_specialize hK with hP2 hR' hEx' hStk' hPout hF'; mt_exact hK
  -- 8. Blocking futex condition variable
  cond_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_condInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_cond_init_spec halign hx0)
  cond_alloc := fun N E {_} halign hva => cond_alloc N E halign hva
  cond_wait_spec := fun {stop tid N_c N_m E pc c m R stkBs rb r} hAddr hsub_c hsub_m hsp16 hx0 hx1 hstk =>
    (sep_mono (sep_mono .rfl (rc_condWait hAddr)) .rfl).trans <| by
      rw [mtOptCondWaitSlot_some]
      mt_start as ⟨⟨#hLse, ⟨%unlockPc, ⟨%lockPc, ⟨%hp, ⟨#hWC, #hMC⟩⟩⟩⟩⟩,
        ⟨#hCond, ⟨#hMu, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hRes, hK⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨halign, hbound, hunlockAlign, hlockAlign, hbrU, hbrL⟩ := hp
      mt_apply (mt_cond_wait_spec (MutexPred := CompiledSpinLockInv)
        (MutexCode := iprop(mtCpuLse ∗ codeWords lockPc MtImplWords.mutexLock ∗ codeWords unlockPc MtImplWords.mutexUnlock))
        (R := R) (stkBs := stkBs) (r := r)
        halign hbound hbrU hbrL hsub_c hsp16 hx0 hx1 hstk
        (fun rb_u r_u hxu => (sep_mono (sep_elim_right.trans sep_elim_right) .rfl).trans (mt_mutex_unlock_spec hunlockAlign hsub_m hxu))
        (fun rb_l r_l hxl => (sep_mono (sep_mono .rfl sep_elim_left) .rfl).trans (sep_assoc.mp.trans (mt_mutex_lock_spec hlockAlign hsub_m hxl))))
      mt_splitl []
      · mt_exact hWC
      · mt_frame
  cond_signal_spec := fun hAddr hsub hx0 =>
    rc_with_lse_elim (rc_condSignal hAddr) fun halign =>
      mt_cond_signal_spec halign hsub hx0
  cond_broadcast_spec := fun hAddr hsub hx0 =>
    rc_with_lse_elim (rc_condBroadcast hAddr) fun halign =>
      mt_cond_broadcast_spec halign hsub hx0
  -- 9. Reusable generation barrier
  barrier_init_spec := fun hAddr hx0 hx1 hbs =>
    (sep_mono (sep_elim_right.trans (rc_barrierInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun hp =>
      Barrier.mt_barrier_init_spec hp.1 hp.2 hx0 hx1 hbs)
  barrier_alloc := fun N_mu N_gen E {_} N P Q hdisj halign hva hpos hlt hshift =>
    Barrier.barrier_alloc (MutexPred := CompiledSpinLockInv)
      (fun N E {_} R hl => compiledSpinLock_alloc N E R hl)
      N_mu N_gen E N P Q hdisj halign hva hpos hlt hshift
  barrier_wait_spec := fun {stop tid N_mu N_gen pc b γ N r i P Q stkBs rb ex} hAddr hsp16 hx0 hstk =>
    (sep_mono (sep_mono .rfl (rc_barrierWait hAddr)) .rfl).trans <| by
      rw [mtOptBarrierWaitSlot_some]
      mt_start as ⟨⟨#hLse, ⟨%lockPc, ⟨%unlockPc, ⟨%hp, ⟨#hWC, #hMC⟩⟩⟩⟩⟩,
        ⟨#hB, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, ⟨hTok, ⟨hP, hK⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨halign, hbound, hlockAlign, hunlockAlign, hbrL, hbrU1, hbrU2⟩ := hp
      mt_apply (Barrier.mt_barrier_wait_spec (MutexPred := CompiledSpinLockInv)
        (MutexCode := iprop(mtCpuLse ∗ codeWords lockPc mtMutexLockWords ∗ codeWords unlockPc mtMutexUnlockWords))
        (N_mu := N_mu) (N_gen := N_gen) (γ := γ) (N := N) (r := r) (i := i) (P := P) (Q := Q) (stkBs := stkBs) (ex := ex)
        (fun {_ _ _} hxl => (sep_mono (sep_mono .rfl sep_elim_left) .rfl).trans (sep_assoc.mp.trans (mt_mutex_lock_spec hlockAlign CoPset.subseteq_top hxl)))
        (fun {_ _ _} hxu => (sep_mono (sep_elim_right.trans sep_elim_right) .rfl).trans (mt_mutex_unlock_spec hunlockAlign CoPset.subseteq_top hxu))
        halign hbound hbrL hbrU1 hbrU2 hsp16 hx0 hstk)
      mt_frame
  -- 10. Blocking lazy OnceCell
  once_init_spec := fun hAddr hx0 =>
    (sep_mono (sep_elim_right.trans (rc_onceInit hAddr)) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_once_init_spec halign hx0)
  once_alloc := fun N E {_} Pre Post _ ho_align ho_va => compiledOnce_alloc N E Pre Post ho_align ho_va
  once_call_spec := fun hAddr hsub hsp16 hx0 hx1 hstk hInit =>
    rc_with_lse_elim (rc_onceCall hAddr) fun halign =>
      mt_once_call_spec halign hsub hsp16 hx0 hx1 hstk hInit
  -- 11. OS thread spawn
  spawn_spec_ret := fun hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont hChild =>
    (sep_mono (sep_elim_right.trans rc_spawn) .rfl).trans (pure_sep_assoc_elim fun halign =>
      mt_spawn_spec_ret hsp16 hsz16 hsz64 hlen hx0 hx1 hx2 hsp_nz hCont hChild halign)

/-! ## 6. Code-Provisioning Bridge Theorems for `ElfBridge` Linking -/

/-- Seal-respecting constructor discharging `(miniThreadRTImpl addrs).RuntimeCode` from
    `mtCpuLse` and `mtRuntimeCodeFromAtoms addrs`. -/
public theorem runtimeCode_of_atoms {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra ExclTokUR]
    (addrs : MtRuntimeAddrs) :
    iprop(mtCpuLse (Extra := Extra) ∗ mtRuntimeCodeFromAtoms (Extra := Extra) addrs) ⊢
      (miniThreadRTImpl addrs).RuntimeCode := by
  unfold miniThreadRTImpl; exact .rfl

private theorem align4_of_max_mod {align : Nat} {addr : BitVec 64}
    (h1 : Nat.max align 4 % 4 = 0) (h2 : addr.toNat % Nat.max align 4 = 0) :
    addr.toNat % 4 = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))

private theorem align4_of_atom_mod {align : Nat} (h : align % 4 = 0) :
    Nat.max align 4 % 4 = 0 := by
  change (if align ≤ 4 then 4 else align) % 4 = 0
  split <;> omega

/-- Build any zero-relocation `mtOptCode (some pc) ws` slot directly from a realized `CodeAtom`. -/
public theorem mtCodeSlot_of_noReloc_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {ws : List (BitVec 32)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : Nat.max atom.align 4 % 4 = 0)
    (hno : atom.relocs = [])
    (hbytes : atom.bytes = wordsToBytes ws) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      mtOptCode (some (pl.atomAddr atom.id)) ws := by
  obtain ⟨halign, hcw⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hreal halign4 hno hbytes
  rw [mtOptCode_some]
  exact (pure_intro_sep_l halign).trans (sep_mono .rfl hcw)

/-- Build any bounded zero-relocation `mtOptCodeBound (some pc) n ws` slot (`mt_chan_init`,
    `mt_barrier_init`) directly from a realized `CodeAtom`. -/
public theorem mtCodeSlotBound_of_noReloc_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {ws : List (BitVec 32)} {n : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : Nat.max atom.align 4 % 4 = 0)
    (hno : atom.relocs = [])
    (hbytes : atom.bytes = wordsToBytes ws)
    (hlen : n ≤ atom.bytes.length) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      mtOptCodeBound (some (pl.atomAddr atom.id)) n ws := by
  obtain ⟨_, _, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨halign, hcw⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hreal halign4 hno hbytes
  rw [mtOptCodeBound_some]
  exact (pure_intro_sep_l ⟨halign, by omega⟩).trans (sep_mono .rfl hcw)

/-- Build `mtStartSlot` directly from a realized `_start` `CodeAtom` calling `sym`. -/
public theorem mtStartSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {sym : String}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign4 : Nat.max atom.align 4 % 4 = 0)
    (hbytes : atom.bytes.length = 16)
    (hrel : atom.relocs = [{ offset := 0, kind := .call26, target := .sym sym false, addend := 0 }])
    (hw0 : Arm64.word32OfBytesLE atom.bytes 0 = 0x94000000#32)
    (htail : bytesToWords32 (atom.bytes.drop 4) = MtImplWords.startTail)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hnoven : pl.veneerAt atom.id 0 = none) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      mtStartSlot (pl.atomAddr atom.id) (pl.symAddr sym) := by
  obtain ⟨_, _, hal, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have halign : (pl.atomAddr atom.id).toNat % 4 = 0 := align4_of_max_mod halign4 hal
  obtain ⟨blWord, hdec, hcw⟩ := start_codeWords_of_codeAtom (Extra := Extra) hreal hbytes hrel hw0 htail hdef hnoven
  rw [mtStartSlot_eq]
  mt_start as hF
  mt_exists blWord
  mt_splitl []
  · mt_pure; exact ⟨halign, hdec⟩
  · mt_apply hcw; mt_exact hF

/-- Build `mtOptSortU64Slot (some sortPc)` directly from realized `mt_sort_u64` and `mt_merge_u64`
    `CodeAtom`s. -/
public theorem mtSortU64Slot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {sortAtom mergeAtom : CodeAtom} {pl : LinkPlacement} {sortSlice mergeSlice : List (BitVec 8)}
    (hrealS : codeAtomRealizesSlice sortAtom pl sortSlice = true)
    (hrealM : codeAtomRealizesSlice mergeAtom pl mergeSlice = true)
    (halignS : Nat.max sortAtom.align 4 % 4 = 0)
    (halignM : Nat.max mergeAtom.align 4 % 4 = 0)
    (hbytesS : sortAtom.bytes = wordsToBytes MtImplWords.sortU64Template)
    (hrelS : sortAtom.relocs = MtImplWords.sortU64Relocs)
    (hbytesM : mergeAtom.bytes = wordsToBytes MtImplWords.mergeU64)
    (hrelM : mergeAtom.relocs = [])
    (hself : pl.symAddr "mt_sort_u64" = pl.atomAddr sortAtom.id)
    (hmerge : pl.symAddr "mt_merge_u64" = pl.atomAddr mergeAtom.id)
    (hdefSelf : pl.isUndefWeakTarget (.sym "mt_sort_u64" false) = false)
    (hdefMerge : pl.isUndefWeakTarget (.sym "mt_merge_u64" false) = false)
    (hv1 : pl.veneerAt sortAtom.id 0x2c = none)
    (hv2 : pl.veneerAt sortAtom.id 0x44 = none)
    (hv3 : pl.veneerAt sortAtom.id 0x5c = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr sortAtom.id) sortSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr mergeAtom.id) mergeSlice))) ⊢
      mtOptSortU64Slot (some (pl.atomAddr sortAtom.id)) := by
  obtain ⟨wMerge, halignSort, hdecMerge, hcwS⟩ :=
    mtSortU64_codeWords_of_codeAtom (Extra := Extra) hrealS halignS hbytesS hrelS hself hmerge hdefSelf hdefMerge hv1 hv2 hv3
  obtain ⟨halignMerge, hcwM⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealM halignM hrelM hbytesM
  rw [mtOptSortU64Slot_some]
  mt_start as ⟨hS, hM⟩
  mt_exists (pl.atomAddr mergeAtom.id), wMerge
  mt_splitl []
  · mt_pure; exact ⟨halignSort, halignMerge, hdecMerge⟩
  · mt_splitl [hS]; · mt_apply hcwS; mt_exact hS
    · mt_apply hcwM; mt_exact hM

/-- Build `mtOptChanSendSlot (some sendPc)` directly from realized `mt_chan_send`, `mt_mutex_lock`,
    and `mt_mutex_unlock` `CodeAtom`s. -/
public theorem mtChanSendSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {sendAtom lockAtom unlockAtom : CodeAtom} {pl : LinkPlacement}
    {sendSlice lockSlice unlockSlice : List (BitVec 8)}
    (hrealS : codeAtomRealizesSlice sendAtom pl sendSlice = true)
    (hrealL : codeAtomRealizesSlice lockAtom pl lockSlice = true)
    (hrealU : codeAtomRealizesSlice unlockAtom pl unlockSlice = true)
    (hbytesS : sendAtom.bytes = wordsToBytes (MtImplWords.chanSendWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelS : sendAtom.relocs =
      [ { offset := 32, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 60, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 92, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 168, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halignS : sendAtom.align % 4 = 0)
    (hbytesL : lockAtom.bytes = wordsToBytes MtImplWords.mutexLock) (hrelL : lockAtom.relocs = []) (halignL : lockAtom.align % 4 = 0)
    (hbytesU : unlockAtom.bytes = wordsToBytes MtImplWords.mutexUnlock) (hrelU : unlockAtom.relocs = []) (halignU : unlockAtom.align % 4 = 0)
    (hlockSym : pl.symAddr "mt_mutex_lock" = pl.atomAddr lockAtom.id)
    (hunlockSym : pl.symAddr "mt_mutex_unlock" = pl.atomAddr unlockAtom.id)
    (hv1 : pl.veneerAt sendAtom.id 32 = none) (hv2 : pl.veneerAt sendAtom.id 60 = none)
    (hv3 : pl.veneerAt sendAtom.id 92 = none) (hv4 : pl.veneerAt sendAtom.id 168 = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr sendAtom.id) sendSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr lockAtom.id) lockSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr unlockAtom.id) unlockSlice))) ⊢
      mtOptChanSendSlot (some (pl.atomAddr sendAtom.id)) := by
  obtain ⟨haS, hbS, hbr1, hbr2, hbr3, hbr4, hwsS⟩ :=
    Chan.mtChanSend_of_codeAtom hbytesS hrelS halignS hv1 hv2 hv3 hv4 hrealS
  obtain ⟨haL, hcwL⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealL (align4_of_atom_mod halignL) hrelL hbytesL
  obtain ⟨haU, hcwU⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealU (align4_of_atom_mod halignU) hrelU hbytesU
  have hcwS := mtOwnCodeWords_of_codeAtom (Extra := Extra) hrealS
  rw [hwsS, hlockSym, hunlockSym] at hcwS
  rw [hlockSym] at hbr1 hbr3; rw [hunlockSym] at hbr2 hbr4
  rw [mtOptChanSendSlot_some]
  mt_start as ⟨hS, ⟨hL, hU⟩⟩
  mt_exists (pl.atomAddr lockAtom.id), (pl.atomAddr unlockAtom.id)
  mt_splitl []
  · mt_pure; exact ⟨haS, hbS, haL, haU, hbr1, hbr2, hbr3, hbr4⟩
  · mt_splitl [hS]; · mt_apply hcwS; mt_exact hS
    · mt_splitl [hL]; · mt_apply hcwL; mt_exact hL
      · mt_apply hcwU; mt_exact hU

/-- Build `mtOptChanRecvSlot (some recvPc)` directly from realized `mt_chan_recv`, `mt_mutex_lock`,
    and `mt_mutex_unlock` `CodeAtom`s. -/
public theorem mtChanRecvSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {recvAtom lockAtom unlockAtom : CodeAtom} {pl : LinkPlacement}
    {recvSlice lockSlice unlockSlice : List (BitVec 8)}
    (hrealR : codeAtomRealizesSlice recvAtom pl recvSlice = true)
    (hrealL : codeAtomRealizesSlice lockAtom pl lockSlice = true)
    (hrealU : codeAtomRealizesSlice unlockAtom pl unlockSlice = true)
    (hbytesR : recvAtom.bytes = wordsToBytes (MtImplWords.chanRecvWith 0x94000000#32 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelR : recvAtom.relocs =
      [ { offset := 16, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 48, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 160, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 204, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halignR : recvAtom.align % 4 = 0)
    (hbytesL : lockAtom.bytes = wordsToBytes MtImplWords.mutexLock) (hrelL : lockAtom.relocs = []) (halignL : lockAtom.align % 4 = 0)
    (hbytesU : unlockAtom.bytes = wordsToBytes MtImplWords.mutexUnlock) (hrelU : unlockAtom.relocs = []) (halignU : unlockAtom.align % 4 = 0)
    (hlockSym : pl.symAddr "mt_mutex_lock" = pl.atomAddr lockAtom.id)
    (hunlockSym : pl.symAddr "mt_mutex_unlock" = pl.atomAddr unlockAtom.id)
    (hv1 : pl.veneerAt recvAtom.id 16 = none) (hv2 : pl.veneerAt recvAtom.id 48 = none)
    (hv3 : pl.veneerAt recvAtom.id 160 = none) (hv4 : pl.veneerAt recvAtom.id 204 = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr recvAtom.id) recvSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr lockAtom.id) lockSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr unlockAtom.id) unlockSlice))) ⊢
      mtOptChanRecvSlot (some (pl.atomAddr recvAtom.id)) := by
  obtain ⟨haR, hbR, hbr1, hbr2, hbr3, hbr4, hwsR⟩ :=
    Chan.mtChanRecv_of_codeAtom hbytesR hrelR halignR hv1 hv2 hv3 hv4 hrealR
  obtain ⟨haL, hcwL⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealL (align4_of_atom_mod halignL) hrelL hbytesL
  obtain ⟨haU, hcwU⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealU (align4_of_atom_mod halignU) hrelU hbytesU
  have hcwR := mtOwnCodeWords_of_codeAtom (Extra := Extra) hrealR
  rw [hwsR, hlockSym, hunlockSym] at hcwR
  rw [hlockSym] at hbr1; rw [hunlockSym] at hbr2 hbr3 hbr4
  rw [mtOptChanRecvSlot_some]
  mt_start as ⟨hR, ⟨hL, hU⟩⟩
  mt_exists (pl.atomAddr lockAtom.id), (pl.atomAddr unlockAtom.id)
  mt_splitl []
  · mt_pure; exact ⟨haR, hbR, haL, haU, hbr1, hbr2, hbr3, hbr4⟩
  · mt_splitl [hR]; · mt_apply hcwR; mt_exact hR
    · mt_splitl [hL]; · mt_apply hcwL; mt_exact hL
      · mt_apply hcwU; mt_exact hU

/-- Build `mtOptChanCloseSlot (some closePc)` directly from realized `mt_chan_close`,
    `mt_mutex_lock`, and `mt_mutex_unlock` `CodeAtom`s. -/
public theorem mtChanCloseSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {closeAtom lockAtom unlockAtom : CodeAtom} {pl : LinkPlacement}
    {closeSlice lockSlice unlockSlice : List (BitVec 8)}
    (hrealC : codeAtomRealizesSlice closeAtom pl closeSlice = true)
    (hrealL : codeAtomRealizesSlice lockAtom pl lockSlice = true)
    (hrealU : codeAtomRealizesSlice unlockAtom pl unlockSlice = true)
    (hbytesC : closeAtom.bytes = wordsToBytes (MtImplWords.chanCloseWith 0x94000000#32 0x94000000#32))
    (hrelC : closeAtom.relocs =
      [ { offset := 12, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 36, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halignC : closeAtom.align % 4 = 0)
    (hbytesL : lockAtom.bytes = wordsToBytes MtImplWords.mutexLock) (hrelL : lockAtom.relocs = []) (halignL : lockAtom.align % 4 = 0)
    (hbytesU : unlockAtom.bytes = wordsToBytes MtImplWords.mutexUnlock) (hrelU : unlockAtom.relocs = []) (halignU : unlockAtom.align % 4 = 0)
    (hlockSym : pl.symAddr "mt_mutex_lock" = pl.atomAddr lockAtom.id)
    (hunlockSym : pl.symAddr "mt_mutex_unlock" = pl.atomAddr unlockAtom.id)
    (hv1 : pl.veneerAt closeAtom.id 12 = none) (hv2 : pl.veneerAt closeAtom.id 36 = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr closeAtom.id) closeSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr lockAtom.id) lockSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr unlockAtom.id) unlockSlice))) ⊢
      mtOptChanCloseSlot (some (pl.atomAddr closeAtom.id)) := by
  obtain ⟨haC, hbC, hbr1, hbr2, hwsC⟩ :=
    Chan.mtChanClose_of_codeAtom hbytesC hrelC halignC hv1 hv2 hrealC
  obtain ⟨haL, hcwL⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealL (align4_of_atom_mod halignL) hrelL hbytesL
  obtain ⟨haU, hcwU⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealU (align4_of_atom_mod halignU) hrelU hbytesU
  have hcwC := mtOwnCodeWords_of_codeAtom (Extra := Extra) hrealC
  rw [hwsC, hlockSym, hunlockSym] at hcwC
  rw [hlockSym] at hbr1; rw [hunlockSym] at hbr2
  rw [mtOptChanCloseSlot_some]
  mt_start as ⟨hC, ⟨hL, hU⟩⟩
  mt_exists (pl.atomAddr lockAtom.id), (pl.atomAddr unlockAtom.id)
  mt_splitl []
  · mt_pure; exact ⟨haC, hbC, haL, haU, hbr1, hbr2⟩
  · mt_splitl [hC]; · mt_apply hcwC; mt_exact hC
    · mt_splitl [hL]; · mt_apply hcwL; mt_exact hL
      · mt_apply hcwU; mt_exact hU

private theorem bytesToWords32_getElem_aux {bs : List (BitVec 8)} {i : Nat}
    (h4 : bs.length % 4 = 0) (hi : i < (bytesToWords32 bs).length) :
    (bytesToWords32 bs)[i]'hi = Arm64.word32OfBytesLE bs (4 * i) := by
  fun_induction bytesToWords32 bs generalizing i with
  | case1 b0 b1 b2 b3 rest ih =>
    cases i with
    | zero => simp [Arm64.word32OfBytesLE]
    | succ j =>
      have hrest4 : rest.length % 4 = 0 := by simp at h4; omega
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ]
      rw [ih hrest4 (by omega)]
      simp only [Arm64.word32OfBytesLE]
      congr 1 <;> congr 1 <;>
        (simp only [show 4 * (j + 1) = (4 * j) + 4 by omega,
          show 4 * j + 4 + 1 = (4 * j + 1) + 4 by omega,
          show 4 * j + 4 + 2 = (4 * j + 2) + 4 by omega,
          show 4 * j + 4 + 3 = (4 * j + 3) + 4 by omega,
          List.getElem?_cons_succ]; rfl)
  | case2 rest hmatch =>
    simp at hi

private theorem wordsToBytes_length_aux (ws : List (BitVec 32)) :
    (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : wordsToBytes (w :: rest) = leBytes32 w ++ wordsToBytes rest := rfl
    rw [hcons, List.length_append, List.length_cons, ih, show (leBytes32 w).length = 4 by rfl]
    omega

private theorem bytesToWords32_wordsToBytes_aux (ws : List (BitVec 32)) :
    bytesToWords32 (wordsToBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : wordsToBytes (w :: rest) = leBytes32 w ++ wordsToBytes rest := rfl
    have hstep : bytesToWords32 (leBytes32 w ++ wordsToBytes rest) =
        Arm64.word32OfBytesLE (leBytes32 w) 0 :: bytesToWords32 (wordsToBytes rest) := rfl
    rw [hcons, hstep, AtomSep.Pure.word32OfBytesLE_leBytes32, ih]

private theorem word32OfBytesLE_wordsToBytes_aux (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    Arm64.word32OfBytesLE (wordsToBytes ws) (4 * i) = ws[i]'hi := by
  have h4 : (wordsToBytes ws).length % 4 = 0 := by rw [wordsToBytes_length_aux]; omega
  have hbw : bytesToWords32 (wordsToBytes ws) = ws := bytesToWords32_wordsToBytes_aux ws
  have hi' : i < (bytesToWords32 (wordsToBytes ws)).length := by rw [hbw]; exact hi
  have h1 := bytesToWords32_getElem_aux h4 hi'
  rw [← h1]
  simp [hbw]

private theorem not_inRelaxablePair_of_branch26 {atom : CodeAtom}
    (hall : ∀ r ∈ atom.relocs, r.kind = .call26 ∨ r.kind = .jump26) (off : Nat) :
    isInRelaxablePair atom off = false := by
  unfold isInRelaxablePair isRelaxableSecondWord relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · cases h : relocSiteAt atom.relocs off with
    | none => rfl
    | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
  · cases h : relocSiteAt atom.relocs off with
    | none => rfl
    | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
  · cases h : relocSiteAt atom.relocs off with
    | none => rfl
    | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
  · by_cases hge : 4 ≤ off
    · simp only [hge, decide_true, Bool.true_and, Bool.or_eq_false_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · cases h : relocSiteAt atom.relocs (off - 4) with
        | none => rfl
        | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
      · cases h : relocSiteAt atom.relocs (off - 4) with
        | none => rfl
        | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
      · cases h : relocSiteAt atom.relocs (off - 4) with
        | none => rfl
        | some r => rcases hall r (List.mem_of_find?_eq_some h) with hk | hk <;> simp [hk]
    · simp [hge]

/-- Build `mtOptCondWaitSlot (some waitPc)` directly from realized `mt_cond_wait`,
    `mt_mutex_unlock`, and `mt_mutex_lock` `CodeAtom`s. -/
public theorem mtCondWaitSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {waitAtom unlockAtom lockAtom : CodeAtom} {pl : LinkPlacement}
    {waitSlice unlockSlice lockSlice : List (BitVec 8)}
    (hrealW : codeAtomRealizesSlice waitAtom pl waitSlice = true)
    (hrealU : codeAtomRealizesSlice unlockAtom pl unlockSlice = true)
    (hrealL : codeAtomRealizesSlice lockAtom pl lockSlice = true)
    (hbytesW : waitAtom.bytes = wordsToBytes (MtImplWords.condWaitWith 0x94000000#32 0x14000000#32))
    (hrelW : waitAtom.relocs =
      [ { offset := 0x18, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 0x40, kind := .jump26, target := .sym "mt_mutex_lock" false, addend := 0 } ])
    (halignW : waitAtom.align % 4 = 0)
    (hbytesU : unlockAtom.bytes = wordsToBytes MtImplWords.mutexUnlock) (hrelU : unlockAtom.relocs = []) (halignU : unlockAtom.align % 4 = 0)
    (hbytesL : lockAtom.bytes = wordsToBytes MtImplWords.mutexLock) (hrelL : lockAtom.relocs = []) (halignL : lockAtom.align % 4 = 0)
    (hunlockSym : pl.symAddr "mt_mutex_unlock" = pl.atomAddr unlockAtom.id)
    (hlockSym : pl.symAddr "mt_mutex_lock" = pl.atomAddr lockAtom.id)
    (hv1 : pl.veneerAt waitAtom.id 0x18 = none) (hv2 : pl.veneerAt waitAtom.id 0x40 = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr waitAtom.id) waitSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr unlockAtom.id) unlockSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr lockAtom.id) lockSlice))) ⊢
      mtOptCondWaitSlot (some (pl.atomAddr waitAtom.id)) := by
  obtain ⟨_, hlenW, halW, hboundW, _⟩ := codeAtomRealizesSlice_bounds hrealW
  have haW : (pl.atomAddr waitAtom.id).toNat % 4 = 0 := align4_of_max_mod (align4_of_atom_mod halignW) halW
  have hblenW : waitAtom.bytes.length = 68 := by rw [hbytesW]; decide
  have hnp : ∀ off, isInRelaxablePair waitAtom off = false :=
    not_inRelaxablePair_of_branch26 fun r hr => by
      rw [hrelW] at hr; simp at hr; rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  obtain ⟨_, _, hs1, _⟩ := codeAtomRealizesSlice_singleReloc hrealW (off := 0x18)
    (r := { offset := 0x18, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 })
    (by rw [hrelW]; rfl) (hnp 0x18)
  obtain ⟨_, _, hs2, _⟩ := codeAtomRealizesSlice_singleReloc hrealW (off := 0x40)
    (r := { offset := 0x40, kind := .jump26, target := .sym "mt_mutex_lock" false, addend := 0 })
    (by rw [hrelW]; rfl) (hnp 0x40)
  have hw0_1 : Arm64.word32OfBytesLE waitAtom.bytes 0x18 = 0x94000000#32 := by rw [hbytesW]; decide
  have hw0_2 : Arm64.word32OfBytesLE waitAtom.bytes 0x40 = 0x14000000#32 := by rw [hbytesW]; decide
  simp only [singleRelocRealizesWord, LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget,
    LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    Bool.false_eq_true, ↓reduceIte, hv1, hv2, Option.getD_none, hw0_1, hw0_2, hunlockSym, hlockSym,
    Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hs1 hs2
  have hwsW : bytesToWords32 waitSlice =
      MtImplWords.condWait (pl.atomAddr waitAtom.id) (pl.atomAddr unlockAtom.id) (pl.atomAddr lockAtom.id) := by
    have hset : MtImplWords.condWait (pl.atomAddr waitAtom.id) (pl.atomAddr unlockAtom.id) (pl.atomAddr lockAtom.id) =
        ((MtImplWords.condWaitWith 0x94000000#32 0x14000000#32).set 6
          (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr waitAtom.id + 0x18#64) (pl.atomAddr unlockAtom.id))).set 16
          (Arm64.Obj.branchWord 0x14000000#32 (pl.atomAddr waitAtom.id + 0x40#64) (pl.atomAddr lockAtom.id)) := rfl
    have hlen : (bytesToWords32 waitSlice).length =
        (MtImplWords.condWait (pl.atomAddr waitAtom.id) (pl.atomAddr unlockAtom.id) (pl.atomAddr lockAtom.id)).length := by
      rw [bytesToWords32_length, hlenW, hblenW]; rfl
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    rw [bytesToWords32_getElem_aux (by omega) hi1]
    have hi17 : i < 17 := by
      simp only [MtImplWords.condWait, MtImplWords.condWaitWith, List.length_cons, List.length_nil] at hi2; omega
    by_cases h6 : i = 6
    · subst h6; simpa [MtImplWords.condWait, MtImplWords.condWaitWith] using hs1.2
    · by_cases h16 : i = 16
      · subst h16; simpa [MtImplWords.condWait, MtImplWords.condWaitWith] using hs2.2
      · have hnone : relocSiteAt waitAtom.relocs (4 * i) = none := by
          rw [hrelW]; simp [relocSiteAt]; omega
        have hno := codeAtomRealizesSlice_noReloc hrealW (off := 4 * i) (by omega) (by omega) hnone
        rw [hno, hbytesW, word32OfBytesLE_wordsToBytes_aux _ i (by simp [MtImplWords.condWaitWith]; exact hi17)]
        have hget : (MtImplWords.condWait (pl.atomAddr waitAtom.id) (pl.atomAddr unlockAtom.id) (pl.atomAddr lockAtom.id))[i]'hi2 =
            (((MtImplWords.condWaitWith 0x94000000#32 0x14000000#32).set 6
              (Arm64.Obj.branchWord 0x94000000#32 (pl.atomAddr waitAtom.id + 0x18#64) (pl.atomAddr unlockAtom.id))).set 16
              (Arm64.Obj.branchWord 0x14000000#32 (pl.atomAddr waitAtom.id + 0x40#64) (pl.atomAddr lockAtom.id)))[i]'(by rw [← hset]; exact hi2) := by
          cases hset; rfl
        rw [hget, List.getElem_set_ne (Ne.symm h16), List.getElem_set_ne (Ne.symm h6)]
  obtain ⟨haU, hcwU⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealU (align4_of_atom_mod halignU) hrelU hbytesU
  obtain ⟨haL, hcwL⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealL (align4_of_atom_mod halignL) hrelL hbytesL
  have hcwW := mtOwnCodeWords_of_codeAtom (Extra := Extra) hrealW
  rw [hwsW] at hcwW
  rw [mtOptCondWaitSlot_some]
  mt_start as ⟨hW, ⟨hU, hL⟩⟩
  mt_exists (pl.atomAddr unlockAtom.id), (pl.atomAddr lockAtom.id)
  mt_splitl []
  · mt_pure; exact ⟨haW, by omega, haU, haL, hs1.1, hs2.1⟩
  · mt_splitl [hW]; · mt_apply hcwW; mt_exact hW
    · mt_splitl [hL]; · mt_apply hcwL; mt_exact hL
      · mt_apply hcwU; mt_exact hU

/-- Build `mtOptBarrierWaitSlot (some waitPc)` directly from realized `mt_barrier_wait`,
    `mt_mutex_lock`, and `mt_mutex_unlock` `CodeAtom`s. -/
public theorem mtBarrierWaitSlot_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {waitAtom lockAtom unlockAtom : CodeAtom} {pl : LinkPlacement}
    {waitSlice lockSlice unlockSlice : List (BitVec 8)}
    (hrealW : codeAtomRealizesSlice waitAtom pl waitSlice = true)
    (hrealL : codeAtomRealizesSlice lockAtom pl lockSlice = true)
    (hrealU : codeAtomRealizesSlice unlockAtom pl unlockSlice = true)
    (hbytesW : waitAtom.bytes = wordsToBytes (MtImplWords.barrierWaitWith 0x94000000#32 0x94000000#32 0x94000000#32))
    (hrelW : waitAtom.relocs =
      [ { offset := 16, kind := .call26, target := .sym "mt_mutex_lock" false, addend := 0 },
        { offset := 60, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 },
        { offset := 104, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 } ])
    (halignW : waitAtom.align % 4 = 0)
    (hbytesL : lockAtom.bytes = wordsToBytes MtImplWords.mutexLock) (hrelL : lockAtom.relocs = []) (halignL : lockAtom.align % 4 = 0)
    (hbytesU : unlockAtom.bytes = wordsToBytes MtImplWords.mutexUnlock) (hrelU : unlockAtom.relocs = []) (halignU : unlockAtom.align % 4 = 0)
    (hlockSym : pl.symAddr "mt_mutex_lock" = pl.atomAddr lockAtom.id)
    (hunlockSym : pl.symAddr "mt_mutex_unlock" = pl.atomAddr unlockAtom.id)
    (hv1 : pl.veneerAt waitAtom.id 16 = none) (hv2 : pl.veneerAt waitAtom.id 60 = none)
    (hv3 : pl.veneerAt waitAtom.id 104 = none) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr waitAtom.id) waitSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr lockAtom.id) lockSlice)) ∗
          ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr unlockAtom.id) unlockSlice))) ⊢
      mtOptBarrierWaitSlot (some (pl.atomAddr waitAtom.id)) := by
  obtain ⟨haW, hbW, hbr1, hbr2, hbr3, hwsW⟩ :=
    Barrier.mtBarrierWait_of_codeAtom hbytesW hrelW halignW hv1 hv2 hv3 hrealW
  obtain ⟨haL, hcwL⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealL (align4_of_atom_mod halignL) hrelL hbytesL
  obtain ⟨haU, hcwU⟩ := codeWords_of_codeAtom_eq (Extra := Extra) hrealU (align4_of_atom_mod halignU) hrelU hbytesU
  have hcwW := mtOwnCodeWords_of_codeAtom (Extra := Extra) hrealW
  rw [hwsW, hlockSym, hunlockSym] at hcwW
  rw [hlockSym] at hbr1; rw [hunlockSym] at hbr2 hbr3
  rw [mtOptBarrierWaitSlot_some]
  mt_start as ⟨hW, ⟨hL, hU⟩⟩
  mt_exists (pl.atomAddr lockAtom.id), (pl.atomAddr unlockAtom.id)
  mt_splitl []
  · mt_pure; exact ⟨haW, hbW, haL, haU, hbr1, hbr2, hbr3⟩
  · mt_splitl [hW]; · mt_apply hcwW; mt_exact hW
    · mt_splitl [hL]; · mt_apply hcwL; mt_exact hL
      · mt_apply hcwU; mt_exact hU

end CaseStudies.MiniThreadRT.Proofs.Runtime
