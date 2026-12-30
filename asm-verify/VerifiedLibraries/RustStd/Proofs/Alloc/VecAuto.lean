/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Core
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Tactics
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.DropAuto

/-!
# ProofLib V5 `VecAuto` Barrel (`VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto`)

Re-exports the uniform ProofLib V5 `Vec<T>` automation modules:
- `VecAuto.Core`: `AtomId`-keyed registry, allocator/dead-callee `Arm64ExtCallee` builders,
  `BitVec 64` / `RawVecLayout` / overflow arithmetic lemmas, and `V4Fn` inspection helpers;
- `VecAuto.Tactics`: signature-adaptive V5 tactics (`rust_finish_grow_auto`, `rust_do_reserve_auto`,
  `rust_grow_one_auto`, `rust_grow_exact_auto`, `rust_try_alloc_auto`);
- `VecAuto.DropAuto`: parametric `withCallFam` drop-callee builders and `rust_vec_drop_auto` /
  `rust_vec_drop_loop_auto` tactics for `Copy` and nested `Drop` element types.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.VecAuto

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.RustStd

/-- One-shot V5 wrapper combinator for `RawVecInner::finish_grow` lifted uniformly to ANY `[SplitElemRep T]`. -/
theorem prove_rawVecFinishGrow_v5 {B T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecFinishGrowArity) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entryAddr ctx
      (rawVecFinishGrowBytesSpec ops arity r.layout selfPtr oldPtr oldCap newCap bs b frameStack maxReq)) :
    AbiCallOk onExit entryAddr ctx
      (rawVecFinishGrowSpec ops arity selfPtr oldPtr oldCap newCap xs b frameStack maxReq) :=
  rawVecFinishGrow_of_bytes ops arity r.layout rfl selfPtr oldPtr oldCap newCap xs b frameStack maxReq hbase

/-- One-shot V5 wrapper combinator for `RawVecInner::do_reserve_and_handle` lifted uniformly to ANY `[SplitElemRep T]`. -/
theorem prove_rawVecDoReserve_v5 {B T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecDoReserveArity) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entryAddr ctx
      (rawVecDoReserveBytesSpec ops arity r.layout selfPtr oldPtr oldCap bs b frameStack maxReq)) :
    AbiCallOk onExit entryAddr ctx
      (rawVecDoReserveSpec ops arity selfPtr oldPtr oldCap xs b frameStack maxReq) :=
  rawVecDoReserve_of_bytes ops arity r.layout rfl selfPtr oldPtr oldCap xs b frameStack maxReq hbase

/-- One-shot V5 wrapper combinator for `RawVec<T>::grow_one` lifted uniformly to ANY `[SplitElemRep T]`. -/
theorem prove_rawVecGrowOne_v5 {B T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entryAddr ctx
      (rawVecGrowOneBytesSpec ops r.layout selfPtr oldPtr oldCap bs b frameStack maxReq)) :
    AbiCallOk onExit entryAddr ctx
      (rawVecGrowOneSpec ops selfPtr oldPtr oldCap xs b frameStack maxReq) :=
  rawVecGrowOne_of_bytes ops r.layout rfl selfPtr oldPtr oldCap xs b frameStack maxReq hbase

/-- One-shot V5 wrapper combinator for `RawVecInner::grow_exact` lifted uniformly to ANY `[SplitElemRep T]`. -/
theorem prove_rawVecGrowExact_v5 {B T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecFinishGrowArity := .args2) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entryAddr ctx
      (rawVecGrowExactBytesSpec ops arity r.layout selfPtr oldPtr oldCap newCap bs b frameStack maxReq)) :
    AbiCallOk onExit entryAddr ctx
      (rawVecGrowExactAlignedSpec ops arity selfPtr oldPtr oldCap newCap xs b frameStack maxReq) :=
  rawVecGrowExact_of_bytes ops arity r.layout rfl selfPtr oldPtr oldCap newCap xs b frameStack maxReq hbase

end VerifiedLibraries.RustStd.VecAuto

end
