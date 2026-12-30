/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs

/-!
# SPQR v1.6.0 `Chain::into_pb` Specification (`LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop`)

Exports the `AbiSpec` contract `chainIntoPbSpec` for `spqrChainIntoPbSym` (`Chain::into_pb`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop

open AtomSep (AbiSpec SepProp ptsToUninit)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (Chain)
open LibsignalBinary.Proofs.Spqr.Defs (ChainOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (optAllocPhysCost optAllocSlotsCost)

/-- `AbiSpec` for `spqrChainIntoPbSym` (`Chain::into_pb(self @ x0, sret @ x8)`). -/
@[expose] def chainIntoPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 352 + allocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat + 0x50 ≤ 2 ^ 64 ∧
      112 * ch.links.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (112 * ch.links.length) ≤ physAvail ∧
      optAllocSlotsCost (112 * ch.links.length) ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x50 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit selfPtr 0x58 ∗
    ChainPBOwn block sretPtr .full ch.intoPb ∗
    heap (physAvail - optAllocPhysCost (112 * ch.links.length))
      (slotsAvail - optAllocSlotsCost (112 * ch.links.length))

end LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop
