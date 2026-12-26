/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1a

/-!
# `SessionRecord::promote_matching_session` Spec & Budgets (`P062`, `Protocol.SessionRecord5a`)

Defines `sessionRecordPromoteMatchingSpec` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`) and its heap/stack ceilings
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5a

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec Dfrac SepProp ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  PromoteMatchingResultOwn prevSessionDecodePhys prevSessionDecodeSlots
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (prevNextStackNeed)

/-! ## 1. `sessionRecordPromoteMatchingSpec` (`rfl`-Aligned with `Cli.ExtDepsProtocol2`) & Budgets -/

/-- Allocation-safety bounds for `SessionRecord::promote_matching_session`:
`ArchiveCurrBounded curr` plus `PROTO_LEN_CAP` bound on each archived session slice. -/
@[expose] def PromoteMatchingBounded (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Prop :=
  ArchiveCurrBounded curr ∧ ∀ raw ∈ prev, raw.length ≤ PROTO_LEN_CAP

/-- Worst-case physical-memory ceiling across the archived-session iterator loop. -/
@[expose] def promoteMatchLoopPhys (curr : Option ProtoSessionData) :
    List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: rest =>
    prevSessionDecodePhys raw + Nat.max (archiveCurrPhys curr) (promoteMatchLoopPhys curr rest)

/-- Worst-case `vaSlots` ceiling across the archived-session iterator loop. -/
@[expose] def promoteMatchLoopSlots (curr : Option ProtoSessionData) :
    List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: rest =>
    prevSessionDecodeSlots raw + Nat.max (archiveCurrSlots curr) (promoteMatchLoopSlots curr rest)

@[expose] def promoteMatchSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max (prevNextStackNeed m) (archiveStackNeed m)

@[expose] def promoteMatchStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  1184 + promoteMatchSubStack m

/-- `SessionRecord::promote_matching_session(recPtr @ x0, ver @ w1, baseKey @ x2/x3, sret @ x8 : 16 B)`
(`100%` `rfl`-identical to `Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`). -/
@[expose] def sessionRecordPromoteMatchingSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 ver ∧
      rb.x2 = bkPtr ∧ rb.x3 = BitVec.ofNat 64 bkBs.length ∧
      ver < 2 ^ 63 ∧ bkBs.length < 2 ^ 63 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bkPtr.toNat + bkBs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 16 ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    ptsTo bkPtr dqBk bkBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match promoteMatch prev curr ver bkBs with
       | some (matched, prev', curr') =>
         PromoteMatchingResultOwn sretPtr (some matched) ∗
         SessionRecordRawOwn block recPtr .full prev' curr'
       | none =>
         ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
           PromoteMatchingResultOwn sretPtr none ∗
           SessionRecordRawOwn block recPtr .full prev' curr') ∗
      ptsTo bkPtr dqBk bkBs ∗
      heap pa sa

#derive_abi_frames sessionRecordPromoteMatchingSpec

end LibsignalBinary.Proofs.Protocol.SessionRecord5a
