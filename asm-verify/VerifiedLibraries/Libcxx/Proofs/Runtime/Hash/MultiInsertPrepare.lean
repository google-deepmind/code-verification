/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableInsert
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.RehashTrigger
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Find
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashMulti
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.NextPrime

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.HashTableNodeInsertMultiPrepareDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::__hash_table::__node_insert_multi_prepare` Verification

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** machine-code proof of LLVM 22 `libc++`
`std::__1::__hash_table::__node_insert_multi_prepare(size_t __cp_hash, value_type& __cp_val)`
(`hashTableNodeInsertMultiPrepareCanonAtom`, `520` B, `130` insns, `frameSize = 96`,
value-type-agnostic and node-size-agnostic over `std::string_view`-keyed `HashNodeRo` chains).

- Checks the IEEE-754 single-precision load factor (`htMultiNeedsRehash`), optionally rounding the
  growth target via `std::__1::__next_prime` and rehashing via `__do_rehash<false>` (proving the
  shrink path at `+0x108` dead whenever `bc < 2^63`).
- Scans the target bucket with the `found`-flag state machine (`bcmp` key equality) so the returned
  predecessor pointer `pn` matches `hashTableMultiPrepareResult` and preserves
  `HashBucketsWf` and `EqualKeysContiguous`.
- Exports both allocator-parametric
  (`libcxx_hashTable_nodeInsertMultiPrepare_{liveVeneers_,}{fnSpecAt,abi_ok}`) and
  `CxxAbiIface`-bundled
  (`libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_{liveVeneers_,}{fnSpecAt,abi_ok}`)
  machine-code theorems.
-/

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashTableNodeInsertMultiPrepareDecomp

/-! ## 1. Public Specifications -/

public section

/-- Total stack requirement of `std::__1::__hash_table::__node_insert_multi_prepare`:
    `96`-byte local frame plus the maximum callee stack across `__next_prime` (`16`),
    `__do_rehash<false>` (`rehashStack`), and `bcmp` (`bcmpStack`). -/
@[expose] def hashTableNodeInsertMultiPrepareStackNeed
    (rehashStack bcmpStack : Nat) : Nat :=
  96 + max 16 (max rehashStack bcmpStack)

/-- Callee `AbiSpec` for `std::__1::__hash_table::__do_rehash<false>(size_t)` as invoked by
    `__node_insert_multi_prepare`, matching `hashTableDoRehashMultiSpec` with a single
    post-rehash allocator predicate `allocPost`. -/
@[expose] def hashTableMultiPrepareRehashSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (rehashStack : Nat) : AbiSpec where
  stackNeed := rehashStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
      thisPtr + 16#64 ≠ 0#64 ∧ targetBc.toNat < 2 ^ 61 ∧
      HashConsistent HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
    ptsToU64 thisPtr .full oldBucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full oldBc ∗
    CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
    HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
    allocPre
  post _ _ :=
    let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
    ∃ₛ newBucketsPtr : BitVec 64, ∃ₛ newBuckets : List (BitVec 64),
      ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
        nodes'.Perm nodes ∧
        (EqualKeysContiguous HashNodeRo.key nodes →
          EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
      ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
      allocPost

/-- Adapter from `hashTableDoRehashMultiSpec` to `hashTableMultiPrepareRehashSpec` when
    `targetBc ≠ 0#64`. -/
theorem abiCallOk_hashTableMultiPrepareRehashSpec_of_doRehashMulti
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp}
    {allocPre allocMid allocPost : SepProp}
    {dqRo : Dfrac} {thisPtr oldBucketsPtr oldBc : BitVec 64}
    {oldBuckets : List (BitVec 64)} {nodes : List HashNodeRo}
    {targetBc : BitVec 64} {newStack deleteStack memsetStack bcmpStack : Nat}
    (htarget : targetBc ≠ 0#64)
    (hok : AbiCallOk onExit entry ctx
      (hashTableDoRehashMultiSpec block allocPre allocMid allocPost dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc
        newStack deleteStack memsetStack bcmpStack)) :
    AbiCallOk onExit entry ctx
      (hashTableMultiPrepareRehashSpec block allocPre
        (if oldBc = 0#64 then allocMid else allocPost) dqRo thisPtr
        oldBucketsPtr oldBc oldBuckets nodes targetBc
        (hashTableDoRehashMultiStackNeed newStack deleteStack memsetStack bcmpStack)) := by
  refine AbiCallOk.conseq
    (spec := hashTableDoRehashMultiSpec block allocPre allocMid allocPost dqRo thisPtr
      oldBucketsPtr oldBc oldBuckets nodes targetBc newStack deleteStack memsetStack bcmpStack)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [hashTableDoRehashMultiSpec, hashTableMultiPrepareRehashSpec]
  simp only [htarget, ↓reduceIte]
  exact Entails.rfl

/-- Pure postcondition relating the pre-call table `(bucketsPtr, bc, buckets, ns)` and post-call
    table `(bucketsPtr', bc', buckets', ns')` together with the returned splice predecessor `ret`. -/
@[expose] def MultiPreparePostProp
    (thisPtr h : BitVec 64) (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64))
    (ns' : List HashNodeRo) (ret : BitVec 64) : Prop :=
  (if htMultiNeedsRehash size.toNat bc.toNat mlf then
    htRehashTargetProp size.toNat bc.toNat mlf bc' ∧
    bc.toNat < bc'.toNat ∧
    ns' = rehashDetOrderOn HashNodeRo.hash HashNodeRo.key bc' ns
  else
    bucketsPtr' = bucketsPtr ∧ bc' = bc ∧ buckets' = buckets ∧ ns' = ns) ∧
  bc' ≠ 0#64 ∧
  HashBucketsWf bc' (thisPtr + 16#64) buckets' ns' HashNodeRo.ptr HashNodeRo.hash ∧
  ns'.Perm ns ∧
  HashConsistent HashNodeRo.key HashNodeRo.hash ns' ∧
  EqualKeysContiguous HashNodeRo.key ns' ∧
  let bptr := buckets'.getD (constrainHash h bc').toNat 0#64
  (bptr = 0#64 ∧ ret = 0#64) ∨
  (∃ pre mid suf : List HashNodeRo,
    bptr ≠ 0#64 ∧
    ns' = pre ++ mid ++ suf ∧ mid ≠ [] ∧
    bptr = hashLastPtr (thisPtr + 16#64) pre HashNodeRo.ptr ∧
    (∀ n ∈ mid, constrainHash n.hash bc' = constrainHash h bc') ∧
    (∀ n ∈ pre ++ suf, constrainHash n.hash bc' ≠ constrainHash h bc') ∧
    ret = hashTableMultiPrepareResult bc' h bptr key
            HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key (mid ++ suf))

/-- Allocator-parametric `AbiSpec` for
    `std::__1::__hash_table::__node_insert_multi_prepare(size_t __cp_hash, value_type& __cp_val)`
    over `HashChainSvOwn`. -/
@[expose] def hashTableNodeInsertMultiPrepareSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat) : AbiSpec where
  stackNeed := hashTableNodeInsertMultiPrepareStackNeed rehashStack bcmpStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = h ∧ rb.x2 = keyDescPtr ∧
      thisPtr + 16#64 ≠ 0#64 ∧
      HashBucketsWf bc (thisPtr + 16#64) buckets ns HashNodeRo.ptr HashNodeRo.hash ∧
      HashConsistent HashNodeRo.key HashNodeRo.hash ns ∧
      EqualKeysContiguous HashNodeRo.key ns ∧
      (htMultiNeedsRehash size.toNat bc.toNat mlf = true →
        (htRehashTarget size.toNat bc.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
        ∀ newBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf newBc →
          newBc.toNat < 2 ^ 61)⌝ ∗
    ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
    ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
    ptsTo keyPtr dqKey key ∗
    ptsToU64 thisPtr .full bucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full bc ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    ptsToU32 (thisPtr + 32#64) .full mlf ∗
    CxxBucketListAt block bucketsPtr bc buckets ∗
    HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
    allocPre
  post _ rb' :=
    ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
    ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
    ptsTo keyPtr dqKey key ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    ptsToU32 (thisPtr + 32#64) .full mlf ∗
    ∃ₛ bucketsPtr' : BitVec 64, ∃ₛ bc' : BitVec 64,
    ∃ₛ buckets' : List (BitVec 64), ∃ₛ ns' : List HashNodeRo,
      ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
         bucketsPtr' bc' buckets' ns' rb'.x0⌝ ∗
      ptsToU64 thisPtr .full bucketsPtr' ∗
      ptsToU64 (thisPtr + 8#64) .full bc' ∗
      CxxBucketListAt block bucketsPtr' bc' buckets' ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
      (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre)

/-- `CallSpec` counterpart of `hashTableNodeInsertMultiPrepareSpec`. -/
@[expose] def hashTableNodeInsertMultiPrepareCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat) : CallSpec :=
  let abi := hashTableNodeInsertMultiPrepareSpec block allocPre allocPost dqKeyDesc dqKey dqRo
    thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns rehashStack bcmpStack
  CallSpec.ofAbiSpec (CallSig.c 3 1 abi.stackNeed) abi

/-- `CxxAbiIface`-specialized `AbiSpec` for
    `std::__1::__hash_table::__node_insert_multi_prepare`. -/
@[expose] def hashTableNodeInsertMultiPrepareCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16) : AbiSpec :=
  let rehashStack := hashTableDoRehashMultiStackNeed
    cxx.newStackNeed cxx.deleteStackNeed memsetStack bcmpStack
  let allocPost (newBc : BitVec 64) : SepProp :=
    let physMid := physAvail - mallocPhysCost (newBc.toNat * 8)
    let slotsMid := slotsAvail - mallocSlotsCost (newBc.toNat * 8)
    let physAfter := if bc = 0#64 then physMid else physMid + freePhysRefund (bc.toNat * 8)
    cxx.Heap physAfter slotsMid
  hashTableNodeInsertMultiPrepareSpec cxx.Block (cxx.Heap physAvail slotsAvail) allocPost
    dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    rehashStack bcmpStack

/-- `CallSpec` counterpart of `hashTableNodeInsertMultiPrepareCxxAbiSpec`. -/
@[expose] def hashTableNodeInsertMultiPrepareCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16) : CallSpec :=
  let abi := hashTableNodeInsertMultiPrepareCxxAbiSpec cxx dqKeyDesc dqKey dqRo
    thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    physAvail slotsAvail memsetStack bcmpStack
  CallSpec.ofAbiSpec (CallSig.c 3 1 abi.stackNeed) abi

end

/-! ## 2. Private Pure & Separation-Logic Helpers -/

private theorem constrainHash_eq_and_of_pow2 {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) = 0#64) :
    h &&& (bc - 1#64) = constrainHash h bc := by
  unfold constrainHash
  simp only [hpow, beq_self_eq_true, ↓reduceIte]

private theorem constrainHash_eq_and_comm_of_pow2 {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) = 0#64) :
    (bc - 1#64) &&& h = constrainHash h bc := by
  rw [BitVec.and_comm, constrainHash_eq_and_of_pow2 hpow]

private theorem constrainHash_eq_self_of_lt {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hlt : h < bc) :
    h = constrainHash h bc := by
  unfold constrainHash
  have hneq : ((bc &&& (bc - 1#64)) == 0#64) = false := beq_false_of_ne hpow
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, hlt]

private theorem constrainHash_eq_msub_of_ge {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hge : ¬ (h < bc)) :
    h - (h / bc) * bc = constrainHash h bc := by
  unfold constrainHash
  have hneq : ((bc &&& (bc - 1#64)) == 0#64) = false := beq_false_of_ne hpow
  simp only [hneq, Bool.false_eq_true, ↓reduceIte, hge]

private theorem shl3_constrainHash_eq {h bc : BitVec 64} (hbc : bc ≠ 0#64)
    (_hbound : bc.toNat < 2 ^ 61) :
    constrainHash h bc <<< 3#64 = BitVec.ofNat 64 (8 * (constrainHash h bc).toNat) := by
  have hlt := constrainHash_lt (h := h) hbc
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change ((constrainHash h bc).toNat <<< 3) % 2 ^ 64 = (8 * (constrainHash h bc).toNat) % 2 ^ 64
  rw [Nat.shiftLeft_eq]
  omega

private theorem ptsTo_bound64_self (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  cases bs with
  | nil =>
    have hlt := addr.isLt
    exact pure_sepConj_intro_left ⟨by simp; omega, by simp⟩ Entails.rfl
  | cons b rest =>
    have hva := ptsTo_va_bound (addr := addr) (dq := dq) (bs := b :: rest) (by simp)
    have hlim : USER_VA_LIMIT < 2 ^ 64 := by unfold USER_VA_LIMIT; omega
    have hdup : ptsTo addr dq (b :: rest) ⊢
        ⌜addr.toNat + (b :: rest).length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr dq (b :: rest) := by
      rw [← pers_and_eq_sepConj]
      exact sepAnd_intro hva Entails.rfl
    refine Entails.trans hdup (pure_sepConj_elim_left fun hle => ?_)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

private theorem htRehashDoubled_b2_eq (bc : BitVec 64) :
    ((if (3#64).ule bc = true then
        BitVec.zeroExtend 64 (if (bc &&& bc - 1#64 == 0#64) = true then 0#32 else 1#32)
      else 1#64) ||| bc <<< 1) =
      htRehashDoubled bc := by
  unfold htRehashDoubled htIsHashPower2
  by_cases h3 : (3#64).ule bc = true
  · have hge3 : 3#64 ≤ bc := BitVec.ule_iff_le.mp h3
    have hge3b : decide (3#64 ≤ bc) = true := decide_eq_true hge3
    by_cases hp : (bc &&& bc - 1#64 == 0#64) = true
    · simp only [h3, hp, ↓reduceIte, hge3b, Bool.and_self]
      have h0 : BitVec.zeroExtend 64 0#32 = 0#64 := rfl
      rw [h0]; exact BitVec.or_comm _ _
    · have hpf : (bc &&& bc - 1#64 == 0#64) = false := Bool.eq_false_iff.mpr hp
      simp only [h3, hp, ↓reduceIte, hge3b, Bool.and_false, Bool.false_eq_true]
      have h1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
      rw [h1]; exact BitVec.or_comm _ _
  · have hge3 : ¬ (3#64 ≤ bc) := fun hle => h3 (BitVec.ule_iff_le.mpr hle)
    have hge3b : decide (3#64 ≤ bc) = false := decide_eq_false hge3
    simp only [h3, ↓reduceIte, hge3b, Bool.false_and, Bool.false_eq_true]
    exact BitVec.or_comm _ _

private theorem htRehashTargetProp_gt_and_ne_zero {sz : Nat} {bc targetBc : BitVec 64}
    {mlf : BitVec 32} (hbcLt : bc.toNat < 2 ^ 63)
    (hprop : htRehashTargetProp sz bc.toNat mlf targetBc) :
    bc.toNat < targetBc.toNat ∧ targetBc ≠ 0#64 := by
  have hgt : bc.toNat < (htRehashTarget sz bc.toNat mlf).toNat :=
    htRehashTarget_gt hbcLt
  unfold htRehashTargetProp at hprop
  dsimp only [] at hprop
  have hlt : bc.toNat < targetBc.toNat := by
    by_cases h1 : htRehashTarget sz bc.toNat mlf = 1#64
    · rw [ite_eq_left h1] at hprop
      subst hprop
      have hn1 : (htRehashTarget sz bc.toNat mlf).toNat = 1 := by rw [h1]; rfl
      have : (2#64 : BitVec 64).toNat = 2 := rfl
      omega
    · rw [ite_eq_right h1] at hprop
      by_cases h2 : (htRehashTarget sz bc.toNat mlf &&& (htRehashTarget sz bc.toNat mlf - 1#64)) = 0#64
      · rw [ite_eq_left h2] at hprop; subst hprop; exact hgt
      · rw [ite_eq_right h2] at hprop
        rcases hprop with ⟨hn0, _⟩ | ⟨_, hle, _, _⟩
        · omega
        · omega
  refine ⟨hlt, ?_⟩
  intro h0
  rw [h0] at hlt
  simp at hlt

private theorem hashConsistent_of_perm {ns' ns : List HashNodeRo}
    (hperm : ns'.Perm ns)
    (hcons : HashConsistent HashNodeRo.key HashNodeRo.hash ns) :
    HashConsistent HashNodeRo.key HashNodeRo.hash ns' := by
  intro a ha b hb hkey
  exact hcons a (hperm.subset ha) b (hperm.subset hb) hkey

private theorem liveVeneers_multiPrepare_entails_atomLiveVeneers (pl : LinkPlacement) :
    HashTableNodeInsertMultiPrepareLiveVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom pl ⊢
      AtomLiveVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom
        hashTableNodeInsertMultiPrepare_hints pl := by
  unfold AtomLiveVeneersLoaded
  rw [← pers_eq_self (HashTableNodeInsertMultiPrepareLiveVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom pl)]
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  apply pure_sepConj_elim_left
  rintro ⟨hmem, hkind, hlive, hven⟩
  have hoff : r.offset = 0x98 ∨ r.offset = 0xb4 ∨ r.offset = 0x1d0 := by
    have hrel : r.offset = 152 ∨ r.offset = 180 ∨ r.offset = 264 ∨ r.offset = 464 := by
      have hall : hashTableNodeInsertMultiPrepareCanonAtom.relocs.all
          (fun r => r.offset == 152 || r.offset == 180 || r.offset == 264 || r.offset == 464) = true := by
        decide
      have h1 := List.all_eq_true.mp hall r hmem
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hrel with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso
      rcases hlive with ⟨b, hbMem, hbNotDead, hlo, hhi⟩
      have hnot :
          (hashTableNodeInsertMultiPrepare_hints.blocks.any fun bh =>
            !bh.dead && decide (bh.off ≤ 264) && decide (264 < bh.off + bh.insnsLen * 4)) = false := by
        decide
      have hex :
          (hashTableNodeInsertMultiPrepare_hints.blocks.any fun bh =>
            !bh.dead && decide (bh.off ≤ 264) && decide (264 < bh.off + bh.insnsLen * 4)) = true := by
        rw [List.any_eq_true]
        refine ⟨b, hbMem, ?_⟩
        rw [hbNotDead]; simp [h ▸ hlo, h ▸ hhi]
      rw [hnot] at hex; cases hex
    · exact Or.inr (Or.inr h)
  exact HashTableNodeInsertMultiPrepareLiveVeneersLoaded.get hmem hkind hoff hven

/-! ## 3. V5 External Callee Specs & Bucket-Scan Loop (`B22..B30, B21, B32`) -/

private def nextPrimeV4Spec (n : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 a0] => ⌜n.toNat ≤ MAX_U64_PRIME ∧ a0 = n⌝
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [.int .w64 r0] => ⌜IsNextPrime n.toNat r0.toNat⌝
    | _ => ⌜False⌝

private def rehashMultiV4Spec
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqRo : Dfrac) (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (nodes : List HashNodeRo)
    (targetBc : BitVec 64) : V4CallSpec SepProp where
  cc := 2
  pre args :=
    match args with
    | [.int .w64 a0, .int .w64 a1] =>
        ⌜a0 = thisPtr ∧ a1 = targetBc ∧
          thisPtr + 16#64 ≠ 0#64 ∧ targetBc.toNat < 2 ^ 61 ∧
          HashConsistent HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
        ptsToU64 thisPtr .full oldBucketsPtr ∗
        ptsToU64 (thisPtr + 8#64) .full oldBc ∗
        CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
        HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
        allocPre
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [] =>
        let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
        ∃ₛ newBucketsPtr : BitVec 64, ∃ₛ newBuckets : List (BitVec 64),
          ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes'
              HashNodeRo.ptr HashNodeRo.hash ∧
            nodes'.Perm nodes ∧
            (EqualKeysContiguous HashNodeRo.key nodes →
              EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
          ptsToU64 thisPtr .full newBucketsPtr ∗
          ptsToU64 (thisPtr + 8#64) .full targetBc ∗
          CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
          allocPost targetBc
    | _ => ⌜False⌝

private def bcmpV4Spec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre args :=
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
        ⌜a0 = p1 ∧ a1 = p2 ∧ a2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [.int .w64 r0] =>
        ⌜r0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
    | _ => ⌜False⌝

/-- `B22` bucket-scan loop proof by structural induction on `suffix : List HashNodeRo`. -/
private theorem wp_multiPrepare_loop
    {onExit : ProcessOutcome → List (Effect RegWidth) → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {dqRo dqKey : Dfrac} {bc h keyPtr : BitVec 64} {key : List (BitVec 8)}
    (hbc : bc ≠ 0#64)
    (hExtBcmp : P.fns 2 = none)
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      ext.calls 2 3 (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2))
    (prev headPtr : BitVec 64) (found : Bool) (suffix : List HashNodeRo) :
    (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full headPtr ∗
     HashChainRo .full dqRo headPtr suffix) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableNodeInsertMultiPrepare_l2 ab
        (fun rets =>
          match rets with
          | [Val.int .w64 ret] =>
              ⌜ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key
                       prev found suffix⌝ ∗
              ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full headPtr ∗
              HashChainRo .full dqRo headPtr suffix
          | _ => ⌜False⌝)
        (fun _ => ⌜False⌝) onExit 22
        [Val.int .w64 h,
         Val.int .w64 (BitVec.ofNat 64 key.length),
         Val.int .w64 bc,
         Val.int .w64 keyPtr,
         Val.int .w64 (bc - 1#64),
         Val.int .w64 (constrainHash h bc),
         Val.int .w64 prev,
         Val.int .w64 (if found then 1#64 else 0#64)] := by
  induction suffix generalizing prev headPtr found with
  | nil =>
    rw [hashChainRo_nil]
    refine Entails.trans (Q := ⌜headPtr = 0#64⌝ ∗ (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full headPtr))
      (by sep_perm) ?_
    apply pure_sepConj_elim_left; intro hHead; subst hHead
    prog_steps_block
    prog_steps_block
    dsimp only []
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full 0#64 ∗ emp) (by sep_perm) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro rfl))
  | cons n rest ih =>
    rw [hashChainRo_cons]
    refine Entails.trans (Q :=
      ⌜headPtr = n.ptr ∧ n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64 ∧
        keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 64 ∧
        n.keyPtr.toNat + n.key.length ≤ 2 ^ 64⌝ ∗
      ∃ₛ nextPtr : BitVec 64,
        ptsTo keyPtr dqKey key ∗
        ptsToU64 prev .full headPtr ∗
        ptsToU64 n.ptr .full nextPtr ∗
        ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
        ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
        ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
        ptsTo n.keyPtr n.dqKey n.key ∗
        HashChainRo .full dqRo nextPtr rest) ?_ ?_
    · unfold HashNodeRoFields
      refine Entails.trans (sepConj_mono (ptsTo_bound64_self keyPtr dqKey key) Entails.rfl) ?_
      refine Entails.trans (Q :=
        ⌜keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 64⌝ ∗
        ⌜headPtr = n.ptr⌝ ∗
        ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
        (ptsTo n.keyPtr n.dqKey n.key ∗
         (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full headPtr ∗
          ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
          ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
          ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
          ∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr .full nextPtr ∗ HashChainRo .full dqRo nextPtr rest)))
        (by sep_perm) ?_
      apply pure_sepConj_elim_left; rintro ⟨hKeyBnd, hKeyLen⟩
      apply pure_sepConj_elim_left; intro hHead
      apply pure_sepConj_elim_left; rintro ⟨hPtrNe, hNLen⟩
      refine Entails.trans (sepConj_mono (ptsTo_bound64_self n.keyPtr n.dqKey n.key) Entails.rfl) ?_
      refine Entails.trans (Q :=
        ⌜n.keyPtr.toNat + n.key.length ≤ 2 ^ 64 ∧ n.key.length < 2 ^ 64⌝ ∗
        (∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr .full nextPtr ∗ HashChainRo .full dqRo nextPtr rest) ∗
        (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full headPtr ∗
         ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
         ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
         ptsTo n.keyPtr n.dqKey n.key)) (by sep_perm) ?_
      apply pure_sepConj_elim_left; rintro ⟨hNKeyBnd, _⟩
      rw [sepExists_sepConj_left]
      apply sepExists_elim; intro nextPtr
      refine pure_sepConj_intro_left ⟨hHead, hPtrNe, hNLen, hKeyBnd, hKeyLen, hNKeyBnd⟩ ?_
      refine Entails.trans ?_ (sepExists_intro _ nextPtr)
      sep_perm
    apply pure_sepConj_elim_left; rintro ⟨hHead, hPtrNe, hNLen, hKeyBnd, hKeyLen, hNKeyBnd⟩
    subst hHead
    apply sepExists_elim; intro nextPtr
    have hPackSelf :
        (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
         ptsToU64 n.ptr .full nextPtr ∗
         ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
         ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
         ptsTo n.keyPtr n.dqKey n.key ∗
         HashChainRo .full dqRo nextPtr rest) ⊢
        (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
         ⌜n.ptr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
         ∃ₛ nextPtr' : BitVec 64, ptsToU64 n.ptr .full nextPtr' ∗ HashChainRo .full dqRo nextPtr' rest) := by
      unfold HashNodeRoFields
      refine Entails.trans (Q :=
        ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
        (ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key) ∗
        (ptsToU64 n.ptr .full nextPtr ∗ HashChainRo .full dqRo nextPtr rest)) (by sep_perm) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (pure_sepConj_intro_left rfl
          (sepConj_mono (pure_sepConj_intro_left ⟨hPtrNe, hNLen⟩ Entails.rfl)
            (sepExists_intro
              (fun nextPtr' => ptsToU64 n.ptr .full nextPtr' ∗ HashChainRo .full dqRo nextPtr' rest)
              nextPtr))))
    -- B22: load cur = [prev] = n.ptr ≠ 0 → B23
    prog_steps_block
    rw [ite_eq_right (by simp [hPtrNe])]
    -- B23: load n.hash = [n.ptr + 8], test pow2 → B26 or B24
    prog_steps_block
    have hB27 :
        (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
         ptsToU64 n.ptr .full nextPtr ∗
         ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
         ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
         ptsTo n.keyPtr n.dqKey n.key ∗
         HashChainRo .full dqRo nextPtr rest) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableNodeInsertMultiPrepare_l2 ab
            (fun rets =>
              match rets with
              | [Val.int .w64 ret] =>
                  ⌜ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                           HashNodeRo.key prev found (n :: rest)⌝ ∗
                  ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
                  ⌜n.ptr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
                  ∃ₛ nextPtr' : BitVec 64,
                    ptsToU64 n.ptr .full nextPtr' ∗ HashChainRo .full dqRo nextPtr' rest
              | _ => ⌜False⌝)
            (fun _ => ⌜False⌝) onExit 27
            [Val.int .w64 h,
             Val.int .w64 prev,
             Val.int .w64 (BitVec.ofNat 64 key.length),
             Val.int .w64 bc,
             Val.int .w64 n.hash,
             Val.int .w64 keyPtr,
             Val.int .w64 (bc - 1#64),
             Val.int .w64 (constrainHash h bc),
             Val.int .w64 n.ptr,
             Val.int .w64 (if found then 1#64 else 0#64),
             Val.int .w64 (constrainHash n.hash bc)] := by
      prog_steps_block
      by_cases hChEq : constrainHash n.hash bc = constrainHash h bc
      · rw [ite_eq_right (by simp [hChEq])]
        have hB21 : ∀ (isEq : Bool),
            (isEq = true ↔ n.hash = h ∧ n.key = key) →
            (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
             ptsToU64 n.ptr .full nextPtr ∗
             ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
             ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
             ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
             ptsTo n.keyPtr n.dqKey n.key ∗
             HashChainRo .full dqRo nextPtr rest) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
                hashTableNodeInsertMultiPrepare_l2 ab
                (fun rets =>
                  match rets with
                  | [Val.int .w64 ret] =>
                      ⌜ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                               HashNodeRo.key prev found (n :: rest)⌝ ∗
                      ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
                      ⌜n.ptr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
                      ∃ₛ nextPtr' : BitVec 64,
                        ptsToU64 n.ptr .full nextPtr' ∗ HashChainRo .full dqRo nextPtr' rest
                  | _ => ⌜False⌝)
                (fun _ => ⌜False⌝) onExit 21
                [Val.int .w64 h,
                 Val.int .w64 prev,
                 Val.int .w64 (BitVec.ofNat 64 key.length),
                 Val.int .w64 bc,
                 Val.int .w64 (if found != isEq then 1#64 else 0#64),
                 Val.int .w64 keyPtr,
                 Val.int .w64 (bc - 1#64),
                 Val.int .w64 (constrainHash h bc),
                 Val.int .w64 n.ptr,
                 Val.int .w64 (if found then 1#64 else 0#64)] := by
          intro isEq hIsEq
          have hIsEqRaw : (n.hash == h && @BEq.beq _ instBEqOfDecidableEq n.key key) = isEq := by
            cases isEq
            · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
              by_cases hh' : n.hash = h
              · right; intro hk'; exact absurd (hIsEq.mpr ⟨hh', hk'⟩) (by decide)
              · left; exact hh'
            · rcases hIsEq.mp rfl with ⟨hh', hk'⟩
              simp [hh', hk']
          prog_steps_block
          have hStepNext : ∀ (found' : Bool),
              found' = (found || isEq) →
              (found && !isEq) = false →
              (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
               ptsToU64 n.ptr .full nextPtr ∗
               ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
               ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
               ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
               ptsTo n.keyPtr n.dqKey n.key ∗
               HashChainRo .full dqRo nextPtr rest) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
                  hashTableNodeInsertMultiPrepare_l2 ab
                  (fun rets =>
                    match rets with
                    | [Val.int .w64 ret] =>
                        ⌜ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                                 HashNodeRo.key prev found (n :: rest)⌝ ∗
                        ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
                        ⌜n.ptr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
                        ∃ₛ nextPtr' : BitVec 64,
                          ptsToU64 n.ptr .full nextPtr' ∗ HashChainRo .full dqRo nextPtr' rest
                    | _ => ⌜False⌝)
                  (fun _ => ⌜False⌝) onExit 22
                  [Val.int .w64 h,
                   Val.int .w64 (BitVec.ofNat 64 key.length),
                   Val.int .w64 bc,
                   Val.int .w64 keyPtr,
                   Val.int .w64 (bc - 1#64),
                   Val.int .w64 (constrainHash h bc),
                   Val.int .w64 n.ptr,
                   Val.int .w64 (if found' then 1#64 else 0#64)] := by
            intro found' hf' hnotstop
            let F := ptsToU64 prev .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
              ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
              ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
              ptsTo n.keyPtr n.dqKey n.key
            refine Entails.trans (Q :=
              (ptsTo keyPtr dqKey key ∗ ptsToU64 n.ptr .full nextPtr ∗
               HashChainRo .full dqRo nextPtr rest) ∗ F) (by dsimp only [F]; sep_perm) ?_
            refine Entails.trans (sepConj_mono (ih n.ptr nextPtr found') Entails.rfl) ?_
            refine Entails.trans (wpBlockTerm_frame_r F) ?_
            apply wpBlockTerm_mono_sep
            · intro rets
              cases rets with
              | nil => simp; exact Entails.rfl
              | cons r0 rs =>
                cases rs with
                | cons _ _ => simp; exact Entails.rfl
                | nil =>
                  cases r0 with
                  | int w ret =>
                    cases w with
                    | w64 =>
                      dsimp only []
                      refine Entails.trans (Q :=
                        ⌜ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                                 HashNodeRo.key n.ptr found' rest⌝ ∗
                        (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
                         ptsToU64 n.ptr .full nextPtr ∗
                         ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
                         ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
                         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
                         ptsTo n.keyPtr n.dqKey n.key ∗
                         HashChainRo .full dqRo nextPtr rest)) (by dsimp only [F]; sep_perm) ?_
                      apply pure_sepConj_elim_left; intro hRet
                      have hRetFull :
                          ret = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                                  HashNodeRo.key prev found (n :: rest) := by
                        simp only [hashChainMultiPrepare, hChEq, ne_eq, not_true_eq_false, ↓reduceIte]
                        rw [hIsEqRaw, hnotstop, ← hf']
                        exact hRet
                      exact pure_sepConj_intro_left hRetFull hPackSelf
                    | _ => simp; exact Entails.rfl
                  | _ => simp; exact Entails.rfl
            · intro _
              simp; exact Entails.rfl
            · rfl
          cases found <;> cases isEq
          · rw [ite_eq_right (by decide)]
            exact hStepNext false rfl rfl
          · rw [ite_eq_right (by decide)]
            exact hStepNext true rfl rfl
          · rw [ite_eq_left (by decide)]
            prog_steps_block
            dsimp only []
            have hRet : prev = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
                HashNodeRo.key prev true (n :: rest) := by
              simp only [hashChainMultiPrepare, hChEq, ne_eq, not_true_eq_false, ↓reduceIte]
              rw [hIsEqRaw]; rfl
            exact pure_sepConj_intro_left hRet hPackSelf
          · rw [ite_eq_right (by decide)]
            exact hStepNext true rfl rfl
        -- B28: compare n.hash vs h
        prog_steps_block
        by_cases hh : n.hash = h
        · rw [ite_eq_right (by simp [hh])]
          -- B29: load n.key.length and compare vs key.length
          prog_steps_block
          by_cases hlen : BitVec.ofNat 64 n.key.length = BitVec.ofNat 64 key.length
          · have hlenNat : n.key.length = key.length := by
              have hto := congrArg BitVec.toNat hlen
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hNLen, Nat.mod_eq_of_lt hKeyLen] at hto
              exact hto
            rw [ite_eq_right (by simp [hlen])]
            -- B30: load n.keyPtr and call bcmp(n.keyPtr, keyPtr, keyLen)
            prog_steps_block
            prog_ext_call! (hBcmp n.keyPtr keyPtr n.dqKey dqKey n.key key) => r0
            · exact ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKeyLen, hlenNat],
                hlenNat, hNKeyBnd, hKeyBnd⟩
            · prog_steps_block
              refine Entails.trans (Q :=
                ⌜r0.truncate 32 = 0#32 ↔ n.key = key⌝ ∗
                (ptsTo keyPtr dqKey key ∗ ptsToU64 prev .full n.ptr ∗
                 ptsToU64 n.ptr .full nextPtr ∗
                 ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
                 ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
                 ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
                 ptsTo n.keyPtr n.dqKey n.key ∗
                 HashChainRo .full dqRo nextPtr rest)) (by sep_perm) ?_
              apply pure_sepConj_elim_left; intro hBcmpEq
              by_cases hzero : r0.truncate 32 = 0#32
              · have hkeq : n.key = key := hBcmpEq.mp hzero
                have hstep := hB21 true (by simp [hh, hkeq])
                have hxor :
                    (BitVec.zeroExtend 64
                      (BitVec.truncate 32 (if found then 1#64 else 0#64) ^^^
                       (if (r0.truncate 32 != 0#32) = true then 0#32 else 1#32))) =
                    (if found != true then 1#64 else 0#64) := by
                  cases found <;> simp [hzero]
                rw [hxor]; exact hstep
              · have hkne : n.key ≠ key := fun hkeq => hzero (hBcmpEq.mpr hkeq)
                have hstep := hB21 false (by simp [hkne])
                have hxor :
                    (BitVec.zeroExtend 64
                      (BitVec.truncate 32 (if found then 1#64 else 0#64) ^^^
                       (if (r0.truncate 32 != 0#32) = true then 0#32 else 1#32))) =
                    (if found != false then 1#64 else 0#64) := by
                  cases found <;> simp [hzero]
                rw [hxor]; exact hstep
          · rw [ite_eq_left (by simp [hlen])]
            have hkne : n.key ≠ key := fun hkeq => hlen (by rw [hkeq])
            have hstep := hB21 false (by simp [hkne])
            have hw : (BitVec.zeroExtend 64 (BitVec.truncate 32 (if found then 1#64 else 0#64))) =
                (if found != false then 1#64 else 0#64) := by cases found <;> rfl
            rw [hw]; exact hstep
        · rw [ite_eq_left (by simp [hh])]
          have hstep := hB21 false (by simp [hh])
          have hw : (BitVec.zeroExtend 64 (BitVec.truncate 32 (if found then 1#64 else 0#64))) =
              (if found != false then 1#64 else 0#64) := by cases found <;> rfl
          rw [hw]; exact hstep
      · -- Different bucket: B27 → B32 returning prev
        rw [ite_eq_left (by simp [hChEq])]
        prog_steps_block
        dsimp only []
        have hRet : prev = hashChainMultiPrepare bc h key HashNodeRo.ptr HashNodeRo.hash
            HashNodeRo.key prev found (n :: rest) := by
          simp [hashChainMultiPrepare, hChEq]
        exact pure_sepConj_intro_left hRet hPackSelf
    -- Dispatch B23 → B26 / B24 → B25 → B27
    by_cases hpow : (bc &&& (bc - 1#64)) = 0#64
    · rw [ite_eq_left (by simp [hpow])]
      prog_steps_block
      have heq := constrainHash_eq_and_of_pow2 (h := n.hash) hpow
      rw [heq]; exact hB27
    · rw [ite_eq_right (by simp [hpow])]
      prog_steps_block
      by_cases hlt : n.hash < bc
      · have hult : n.hash.ult bc = true := by rw [BitVec.ult_iff_lt]; exact hlt
        rw [ite_eq_left hult]
        have heq := constrainHash_eq_self_of_lt hpow hlt
        have hargs :
            [Val.int .w64 h, Val.int .w64 prev,
             Val.int .w64 (BitVec.ofNat 64 key.length), Val.int .w64 bc, Val.int .w64 n.hash,
             Val.int .w64 keyPtr, Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc),
             Val.int .w64 n.ptr, Val.int .w64 (if found then 1#64 else 0#64), Val.int .w64 n.hash] =
            [Val.int .w64 h, Val.int .w64 prev,
             Val.int .w64 (BitVec.ofNat 64 key.length), Val.int .w64 bc, Val.int .w64 n.hash,
             Val.int .w64 keyPtr, Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc),
             Val.int .w64 n.ptr, Val.int .w64 (if found then 1#64 else 0#64),
             Val.int .w64 (constrainHash n.hash bc)] := by
          exact congrArg (fun x =>
            [Val.int .w64 h, Val.int .w64 prev,
             Val.int .w64 (BitVec.ofNat 64 key.length), Val.int .w64 bc, Val.int .w64 n.hash,
             Val.int .w64 keyPtr, Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc),
             Val.int .w64 n.ptr, Val.int .w64 (if found then 1#64 else 0#64), Val.int .w64 x]) heq
        rw [hargs]; exact hB27
      · have hult : n.hash.ult bc ≠ true := fun h' => hlt (BitVec.ult_iff_lt.mp h')
        rw [ite_eq_right hult]
        prog_steps_block
        have hudiv : evalBinOp BinOp.udiv W.w64 n.hash bc = n.hash / bc := by
          simp only [evalBinOp]
          have hbc0 : bc.toNat ≠ 0 := fun h0 => hbc (BitVec.eq_of_toNat_eq (by simpa using h0))
          simp [hbc0]
        rw [hudiv]
        have heq := constrainHash_eq_msub_of_ge hpow hlt
        rw [heq]; exact hB27

/-- `B15..B20, B31, B32` bucket lookup and loop dispatch on a post-rehash table state. -/
private theorem wp_multiPrepare_bucket_lookup
    {onExit : ProcessOutcome → List (Effect RegWidth) → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {block : BitVec 64 → Nat → SepProp}
    {dqKeyDesc dqKey dqRo : Dfrac}
    {thisPtr h keyDescPtr keyPtr : BitVec 64} {key : List (BitVec 8)}
    {bucketsPtr' bc' : BitVec 64} {buckets' : List (BitVec 64)} {ns' : List HashNodeRo}
    (hbc' : bc' ≠ 0#64)
    (hWf' : HashBucketsWf bc' (thisPtr + 16#64) buckets' ns' HashNodeRo.ptr HashNodeRo.hash)
    (hExtBcmp : P.fns 2 = none)
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      ext.calls 2 3 (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2)) :
    (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr' ∗
     CxxBucketListAt block bucketsPtr' bc' buckets' ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) ns') ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableNodeInsertMultiPrepare_l2 ab
        (fun rets =>
          match rets with
          | [Val.int .w64 ret] =>
              ⌜let bptr := buckets'.getD (constrainHash h bc').toNat 0#64
               (bptr = 0#64 ∧ ret = 0#64) ∨
               (∃ pre mid suf : List HashNodeRo,
                 bptr ≠ 0#64 ∧
                 ns' = pre ++ mid ++ suf ∧ mid ≠ [] ∧
                 bptr = hashLastPtr (thisPtr + 16#64) pre HashNodeRo.ptr ∧
                 (∀ n ∈ mid, constrainHash n.hash bc' = constrainHash h bc') ∧
                 (∀ n ∈ pre ++ suf, constrainHash n.hash bc' ≠ constrainHash h bc') ∧
                 ret = hashTableMultiPrepareResult bc' h bptr key
                         HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key (mid ++ suf))⌝ ∗
              ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
              ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
              ptsTo keyPtr dqKey key ∗
              ptsToU64 thisPtr .full bucketsPtr' ∗
              CxxBucketListAt block bucketsPtr' bc' buckets' ∗
              HashChainSvOwn dqRo (thisPtr + 16#64) ns'
          | _ => ⌜False⌝)
        (fun _ => ⌜False⌝) onExit 15
        [Val.int .w64 h,
         Val.int .w64 keyDescPtr,
         Val.int .w64 thisPtr,
         Val.int .w64 bc'] := by
  have hB19 :
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr' ∗
       CxxBucketListAt block bucketsPtr' bc' buckets' ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns') ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableNodeInsertMultiPrepare_l2 ab
          (fun rets =>
            match rets with
            | [Val.int .w64 ret] =>
                ⌜let bptr := buckets'.getD (constrainHash h bc').toNat 0#64
                 (bptr = 0#64 ∧ ret = 0#64) ∨
                 (∃ pre mid suf : List HashNodeRo,
                   bptr ≠ 0#64 ∧
                   ns' = pre ++ mid ++ suf ∧ mid ≠ [] ∧
                   bptr = hashLastPtr (thisPtr + 16#64) pre HashNodeRo.ptr ∧
                   (∀ n ∈ mid, constrainHash n.hash bc' = constrainHash h bc') ∧
                   (∀ n ∈ pre ++ suf, constrainHash n.hash bc' ≠ constrainHash h bc') ∧
                   ret = hashTableMultiPrepareResult bc' h bptr key
                           HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key (mid ++ suf))⌝ ∗
                ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                ptsTo keyPtr dqKey key ∗
                ptsToU64 thisPtr .full bucketsPtr' ∗
                CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                HashChainSvOwn dqRo (thisPtr + 16#64) ns'
            | _ => ⌜False⌝)
          (fun _ => ⌜False⌝) onExit 19
          [Val.int .w64 h,
           Val.int .w64 keyDescPtr,
           Val.int .w64 thisPtr,
           Val.int .w64 bc',
           Val.int .w64 (bc' - 1#64),
           Val.int .w64 (constrainHash h bc')] := by
    -- Unpack CxxBucketListAt for bc' ≠ 0#64 and focus bucket entry ch.toNat
    unfold CxxBucketListAt
    rw [ite_eq_right hbc']
    refine Entails.trans (Q :=
      ⌜buckets'.length = bc'.toNat ∧ bc'.toNat < 2 ^ 61 ∧ (bc' = 0#64 ↔ bucketsPtr' = 0#64)⌝ ∗
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr' ∗
       PtsToU64Array bucketsPtr' .full buckets' ∗
       block bucketsPtr' (bc'.toNat * 8) ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns')) (by sep_perm) ?_
    apply pure_sepConj_elim_left; rintro ⟨hLenB, hBcLt61, hBcIff⟩
    have hChLt : (constrainHash h bc').toNat < buckets'.length := by
      rw [hLenB]; exact constrainHash_lt hbc'
    have hOffEq : bucketsPtr' + (constrainHash h bc' <<< 3#64) =
        bucketsPtr' + BitVec.ofNat 64 (8 * (constrainHash h bc').toNat) := by
      rw [shl3_constrainHash_eq hbc' hBcLt61]
    have hFocus := PtsToArray_focus_ro (base := bucketsPtr') (dq := .full) (stride := 8)
      (encode := leBytes64) (xs := buckets') (i := (constrainHash h bc').toNat)
      (addr := bucketsPtr' + (constrainHash h bc' <<< 3#64)) hChLt hOffEq
    let bptr : BitVec 64 := buckets'[(constrainHash h bc').toNat]'hChLt
    have hbptrEq : buckets'.getD (constrainHash h bc').toNat 0#64 = bptr := by
      simp [bptr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hChLt]
    -- Focus the bucket slot, step B19, then unfocus
    refine Entails.trans (Q :=
      PtsToU64Array bucketsPtr' .full buckets' ∗
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr' ∗
       block bucketsPtr' (bc'.toNat * 8) ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns')) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hFocus Entails.rfl) ?_
    -- Step B19: load bucketsPtr', load bptr = [bucketsPtr' + ch <<< 3], test bptr == 0
    prog_steps_block
    -- Unfocus bucket array back into PtsToU64Array
    have hUnfocus :
        (ptsTo (bucketsPtr' + (constrainHash h bc' <<< 3#64)) .full (leBytes64 bptr) ∗
         (ptsTo (bucketsPtr' + (constrainHash h bc' <<< 3#64)) .full (leBytes64 bptr) -∗
          PtsToU64Array bucketsPtr' .full buckets')) ⊢
        PtsToU64Array bucketsPtr' .full buckets' := sepImp_mp_symm _ _
    refine Entails.trans (Q :=
      (ptsTo (bucketsPtr' + (constrainHash h bc' <<< 3#64)) .full (leBytes64 bptr) ∗
       (ptsTo (bucketsPtr' + (constrainHash h bc' <<< 3#64)) .full (leBytes64 bptr) -∗
        PtsToU64Array bucketsPtr' .full buckets')) ∗
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr' ∗
       block bucketsPtr' (bc'.toNat * 8) ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns')) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono hUnfocus Entails.rfl) ?_
    have hPackBkt :
        (PtsToU64Array bucketsPtr' .full buckets' ∗ block bucketsPtr' (bc'.toNat * 8)) ⊢
        (⌜buckets'.length = bc'.toNat ∧ bc'.toNat < 2 ^ 61 ∧ (bc' = 0#64 ↔ bucketsPtr' = 0#64)⌝ ∗
         PtsToU64Array bucketsPtr' .full buckets' ∗ block bucketsPtr' (bc'.toNat * 8)) :=
      pure_sepConj_intro_left ⟨hLenB, hBcLt61, hBcIff⟩ Entails.rfl
    by_cases hb0 : bptr = 0#64
    · rw [ite_eq_left (by simp [bptr] at hb0; simp [hb0])]
      prog_steps_block
      prog_steps_block
      dsimp only []
      refine pure_sepConj_intro_left (Or.inl ⟨by rw [hbptrEq, hb0], rfl⟩) ?_
      refine Entails.trans (Q :=
        ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
        ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
        ptsTo keyPtr dqKey key ∗
        ptsToU64 thisPtr .full bucketsPtr' ∗
        (PtsToU64Array bucketsPtr' .full buckets' ∗ block bucketsPtr' (bc'.toNat * 8)) ∗
        HashChainSvOwn dqRo (thisPtr + 16#64) ns') (by sep_perm) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono hPackBkt Entails.rfl))))
    · rw [ite_eq_right (by simp [bptr] at hb0; simp [hb0])]
      -- Non-empty bucket: decompose ns' = pre ++ mid ++ suf via hashBucketsWf_bucket_lookup
      have hLookup := (hashBucketsWf_bucket_lookup (h := h) hbc' hWf').2 (by rwa [hbptrEq])
      rcases hLookup with ⟨pre, mid, suf, hNsEq, hMidNe, hMidCh, hPreSufCh, hBptrLast⟩
      rw [hbptrEq] at hBptrLast
      have hNsAssoc : ns' = pre ++ (mid ++ suf) := by rw [hNsEq, List.append_assoc]
      have hRoFocus := hashChainSvOwn_to_ro_focus dqRo (thisPtr + 16#64) pre (mid ++ suf)
      rw [← hNsAssoc, ← hBptrLast] at hRoFocus
      -- Step B20 (loads keyPtr and keyLen from keyDescPtr, branches to B22 with found = 0)
      prog_steps_block
      -- Focus HashChainSvOwn into (ptsToU64 bptr .full headPtr ∗ HashChainRo ... ∗ wandBack)
      refine Entails.trans (Q :=
        HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
        (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
         ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
         ptsTo keyPtr dqKey key ∗
         ptsToU64 thisPtr .full bucketsPtr' ∗
         PtsToU64Array bucketsPtr' .full buckets' ∗
         block bucketsPtr' (bc'.toNat * 8))) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono hRoFocus Entails.rfl) ?_
      let F := ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
        ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
        ptsToU64 thisPtr .full bucketsPtr' ∗
        PtsToU64Array bucketsPtr' .full buckets' ∗
        block bucketsPtr' (bc'.toNat * 8) ∗
        (ptsToU64 bptr .full (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) ∗
         HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) (mid ++ suf) -∗
         HashChainSvOwn dqRo (thisPtr + 16#64) ns')
      refine Entails.trans (Q :=
        (ptsTo keyPtr dqKey key ∗
         ptsToU64 bptr .full (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) ∗
         HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) (mid ++ suf)) ∗ F)
        (by dsimp only [F]; sep_perm) ?_
      have hLoop := wp_multiPrepare_loop (onExit := onExit) (P := P) (ext := ext) (cfg := cfg) (ab := ab)
        (dqRo := dqRo) (dqKey := dqKey) (bc := bc') (h := h) (keyPtr := keyPtr) (key := key)
        hbc' hExtBcmp hBcmp bptr (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) false (mid ++ suf)
      refine Entails.trans (sepConj_mono hLoop Entails.rfl) ?_
      refine Entails.trans (wpBlockTerm_frame_r F) ?_
      apply wpBlockTerm_mono_sep
      · intro rets
        cases rets with
        | nil => simp; exact Entails.rfl
        | cons r0 rs =>
          cases rs with
          | cons _ _ => simp; exact Entails.rfl
          | nil =>
            cases r0 with
            | int w ret =>
              cases w with
              | w64 =>
                dsimp only []
                refine Entails.trans (Q :=
                  ⌜ret = hashChainMultiPrepare bc' h key HashNodeRo.ptr HashNodeRo.hash
                           HashNodeRo.key bptr false (mid ++ suf)⌝ ∗
                  (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                   ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                   ptsTo keyPtr dqKey key ∗
                   ptsToU64 thisPtr .full bucketsPtr' ∗
                   (PtsToU64Array bucketsPtr' .full buckets' ∗ block bucketsPtr' (bc'.toNat * 8)) ∗
                   ((ptsToU64 bptr .full (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) ∗
                     HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) (mid ++ suf)) ∗
                    (ptsToU64 bptr .full (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) ∗
                     HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr (mid ++ suf)) (mid ++ suf) -∗
                     HashChainSvOwn dqRo (thisPtr + 16#64) ns'))))
                  (by dsimp only [F]; sep_perm) ?_
                apply pure_sepConj_elim_left; intro hRet
                have hRes : ret = hashTableMultiPrepareResult bc' h bptr key
                    HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key (mid ++ suf) := by
                  unfold hashTableMultiPrepareResult
                  simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
                  exact hRet
                refine pure_sepConj_intro_left (Or.inr ⟨pre, mid, suf, by rwa [hbptrEq],
                  hNsEq, hMidNe, by rw [hbptrEq]; exact hBptrLast, hMidCh, hPreSufCh,
                  by rw [hbptrEq]; exact hRes⟩) ?_
                exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                  (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                    (sepConj_mono hPackBkt (sepImp_mp_symm _ _)))))
              | _ => simp; exact Entails.rfl
            | _ => simp; exact Entails.rfl
      · intro _; simp; exact Entails.rfl
      · rfl
  -- Dispatch B15 → B18 / B16 → B17 → B19
  prog_steps_block
  by_cases hpow : (bc' &&& (bc' - 1#64)) = 0#64
  · rw [ite_eq_left (by simp [hpow])]
    prog_steps_block
    have heq := constrainHash_eq_and_comm_of_pow2 (h := h) hpow
    rw [heq]; exact hB19
  · rw [ite_eq_right (by simp [hpow])]
    prog_steps_block
    by_cases hlt : h < bc'
    · have hult : h.ult bc' = true := by rw [BitVec.ult_iff_lt]; exact hlt
      rw [ite_eq_left hult]
      have heq := constrainHash_eq_self_of_lt hpow hlt
      have hargs :
          [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr, Val.int .w64 bc',
           Val.int .w64 (bc' - 1#64), Val.int .w64 h] =
          [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr, Val.int .w64 bc',
           Val.int .w64 (bc' - 1#64), Val.int .w64 (constrainHash h bc')] :=
        congrArg (fun x => [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr,
          Val.int .w64 bc', Val.int .w64 (bc' - 1#64), Val.int .w64 x]) heq
      rw [hargs]; exact hB19
    · have hult : h.ult bc' ≠ true := fun h' => hlt (BitVec.ult_iff_lt.mp h')
      rw [ite_eq_right hult]
      prog_steps_block
      have hudiv : evalBinOp BinOp.udiv W.w64 h bc' = h / bc' := by
        simp only [evalBinOp]
        have hbc0 : bc'.toNat ≠ 0 := fun h0 => hbc' (BitVec.eq_of_toNat_eq (by simpa using h0))
        simp [hbc0]
      rw [hudiv]
      have heq := constrainHash_eq_msub_of_ge hpow hlt
      rw [heq]; exact hB19

/-- Full `MidProg` body proof (`B0..B32`) for `hashTableNodeInsertMultiPrepare_l2`. -/
private theorem wp_multiPrepare_body
    {onExit : ProcessOutcome → List (Effect RegWidth) → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {block : BitVec 64 → Nat → SepProp}
    {allocPre : SepProp} {allocPost : BitVec 64 → SepProp}
    {dqKeyDesc dqKey dqRo : Dfrac}
    {thisPtr h keyDescPtr keyPtr : BitVec 64} {key : List (BitVec 8)}
    {bucketsPtr bc size : BitVec 64} {mlf : BitVec 32}
    {buckets : List (BitVec 64)} {ns : List HashNodeRo}
    (hSentNe : thisPtr + 16#64 ≠ 0#64)
    (hWf : HashBucketsWf bc (thisPtr + 16#64) buckets ns HashNodeRo.ptr HashNodeRo.hash)
    (hCons : HashConsistent HashNodeRo.key HashNodeRo.hash ns)
    (hEqc : EqualKeysContiguous HashNodeRo.key ns)
    (hRehashBounds : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      (htRehashTarget size.toNat bc.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
      ∀ newBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf newBc →
        newBc.toNat < 2 ^ 61)
    (hExt0 : P.fns 0 = none) (hExt1 : P.fns 1 = none) (hExt2 : P.fns 2 = none)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ext.calls 0 1 (nextPrimeV4Spec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        ext.calls 1 2 (rehashMultiV4Spec block allocPre allocPost dqRo thisPtr
          bucketsPtr bc buckets ns targetBc))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      ext.calls 2 3 (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2)) :
    (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full bc ∗
     ptsToU64 (thisPtr + 24#64) .full size ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     CxxBucketListAt block bucketsPtr bc buckets ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
     allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableNodeInsertMultiPrepare_l2 ab
        (fun rets =>
          match rets with
          | [Val.int .w64 ret] =>
              ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
              ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
              ptsTo keyPtr dqKey key ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              ptsToU32 (thisPtr + 32#64) .full mlf ∗
              ∃ₛ bucketsPtr' : BitVec 64, ∃ₛ bc' : BitVec 64,
              ∃ₛ buckets' : List (BitVec 64), ∃ₛ ns' : List HashNodeRo,
                ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                   bucketsPtr' bc' buckets' ns' ret⌝ ∗
                ptsToU64 thisPtr .full bucketsPtr' ∗
                ptsToU64 (thisPtr + 8#64) .full bc' ∗
                CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
                (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre)
          | _ => ⌜False⌝)
        (fun _ => ⌜False⌝) onExit 0
        [Val.int .w64 thisPtr, Val.int .w64 h, Val.int .w64 keyDescPtr] := by
  -- Extract bc.toNat < 2^61 (hence < 2^63) from CxxBucketListAt without losing it
  have hBcLt61Ent :
      CxxBucketListAt block bucketsPtr bc buckets ⊢
        ⌜bc.toNat < 2 ^ 61⌝ ∗ CxxBucketListAt block bucketsPtr bc buckets := by
    unfold CxxBucketListAt
    apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩
    exact pure_sepConj_intro_left h2 (pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
  refine Entails.trans (Q :=
    CxxBucketListAt block bucketsPtr bc buckets ∗
    (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full bc ∗
     ptsToU64 (thisPtr + 24#64) .full size ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
     allocPre)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hBcLt61Ent Entails.rfl) ?_
  refine Entails.trans (Q :=
    ⌜bc.toNat < 2 ^ 61⌝ ∗
    (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full bc ∗
     ptsToU64 (thisPtr + 24#64) .full size ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     CxxBucketListAt block bucketsPtr bc buckets ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
     allocPre)) (by sep_perm) ?_
  apply pure_sepConj_elim_left; intro hBcLt61
  -- Reusable B15 finisher for both no-rehash and post-rehash states
  have hFinishB15 :
      ∀ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo)
        (allocCur : SepProp),
        (if htMultiNeedsRehash size.toNat bc.toNat mlf then
          htRehashTargetProp size.toNat bc.toNat mlf bc' ∧
          bc.toNat < bc'.toNat ∧
          ns' = rehashDetOrderOn HashNodeRo.hash HashNodeRo.key bc' ns
        else
          bucketsPtr' = bucketsPtr ∧ bc' = bc ∧ buckets' = buckets ∧ ns' = ns) →
        bc' ≠ 0#64 →
        HashBucketsWf bc' (thisPtr + 16#64) buckets' ns' HashNodeRo.ptr HashNodeRo.hash →
        ns'.Perm ns →
        EqualKeysContiguous HashNodeRo.key ns' →
        allocCur = (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre) →
        (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
         ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
         ptsTo keyPtr dqKey key ∗
         ptsToU64 thisPtr .full bucketsPtr' ∗
         ptsToU64 (thisPtr + 8#64) .full bc' ∗
         ptsToU64 (thisPtr + 24#64) .full size ∗
         ptsToU32 (thisPtr + 32#64) .full mlf ∗
         CxxBucketListAt block bucketsPtr' bc' buckets' ∗
         HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
         allocCur) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableNodeInsertMultiPrepare_l2 ab
            (fun rets =>
              match rets with
              | [Val.int .w64 ret] =>
                  ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                  ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                  ptsTo keyPtr dqKey key ∗
                  ptsToU64 (thisPtr + 24#64) .full size ∗
                  ptsToU32 (thisPtr + 32#64) .full mlf ∗
                  ∃ₛ bucketsPtr' : BitVec 64, ∃ₛ bc' : BitVec 64,
                  ∃ₛ buckets' : List (BitVec 64), ∃ₛ ns' : List HashNodeRo,
                    ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                       bucketsPtr' bc' buckets' ns' ret⌝ ∗
                    ptsToU64 thisPtr .full bucketsPtr' ∗
                    ptsToU64 (thisPtr + 8#64) .full bc' ∗
                    CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                    HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
                    (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre)
              | _ => ⌜False⌝)
            (fun _ => ⌜False⌝) onExit 15
            [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr, Val.int .w64 bc'] := by
    intro bucketsPtr' bc' buckets' ns' allocCur hBranch hbc' hWf' hPerm' hEqc' hAllocEq
    let F := ptsToU64 (thisPtr + 8#64) .full bc' ∗
      ptsToU64 (thisPtr + 24#64) .full size ∗
      ptsToU32 (thisPtr + 32#64) .full mlf ∗
      allocCur
    refine Entails.trans (Q :=
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr' ∗
       CxxBucketListAt block bucketsPtr' bc' buckets' ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns') ∗ F) (by dsimp only [F]; sep_perm) ?_
    have hLook := wp_multiPrepare_bucket_lookup (onExit := onExit) (P := P) (ext := ext)
      (cfg := cfg) (ab := ab) (block := block) (dqKeyDesc := dqKeyDesc) (dqKey := dqKey)
      (dqRo := dqRo) (thisPtr := thisPtr) (h := h) (keyDescPtr := keyDescPtr) (keyPtr := keyPtr)
      (key := key) (bucketsPtr' := bucketsPtr') (bc' := bc') (buckets' := buckets') (ns' := ns')
      hbc' hWf' hExt2 hBcmp
    refine Entails.trans (sepConj_mono hLook Entails.rfl) ?_
    refine Entails.trans (wpBlockTerm_frame_r F) ?_
    apply wpBlockTerm_mono_sep
    · intro rets
      cases rets with
      | nil => simp; exact Entails.rfl
      | cons r0 rs =>
        cases rs with
        | cons _ _ => simp; exact Entails.rfl
        | nil =>
          cases r0 with
          | int w ret =>
            cases w with
            | w64 =>
              dsimp only []
              refine Entails.trans (Q :=
                ⌜let bptr := buckets'.getD (constrainHash h bc').toNat 0#64
                 (bptr = 0#64 ∧ ret = 0#64) ∨
                 (∃ pre mid suf : List HashNodeRo,
                   bptr ≠ 0#64 ∧ ns' = pre ++ mid ++ suf ∧ mid ≠ [] ∧
                   bptr = hashLastPtr (thisPtr + 16#64) pre HashNodeRo.ptr ∧
                   (∀ n ∈ mid, constrainHash n.hash bc' = constrainHash h bc') ∧
                   (∀ n ∈ pre ++ suf, constrainHash n.hash bc' ≠ constrainHash h bc') ∧
                   ret = hashTableMultiPrepareResult bc' h bptr key
                           HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key (mid ++ suf))⌝ ∗
                (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                 ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                 ptsTo keyPtr dqKey key ∗
                 ptsToU64 (thisPtr + 24#64) .full size ∗
                 ptsToU32 (thisPtr + 32#64) .full mlf ∗
                 (ptsToU64 thisPtr .full bucketsPtr' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc' ∗
                  CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre))))
                (by dsimp only [F]; rw [hAllocEq]; sep_perm) ?_
              apply pure_sepConj_elim_left; intro hRetProp
              have hPostProp : MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                  bucketsPtr' bc' buckets' ns' ret :=
                ⟨hBranch, hbc', hWf', hPerm', hashConsistent_of_perm hPerm' hCons, hEqc', hRetProp⟩
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
              refine Entails.trans (pure_sepConj_intro_left hPostProp Entails.rfl) ?_
              refine Entails.trans (sepExists_intro
                (fun ns'' =>
                  ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                     bucketsPtr' bc' buckets' ns'' ret⌝ ∗
                  ptsToU64 thisPtr .full bucketsPtr' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc' ∗
                  CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre))
                ns') ?_
              refine Entails.trans (sepExists_intro
                (fun buckets'' => ∃ₛ ns'' : List HashNodeRo,
                  ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                     bucketsPtr' bc' buckets'' ns'' ret⌝ ∗
                  ptsToU64 thisPtr .full bucketsPtr' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc' ∗
                  CxxBucketListAt block bucketsPtr' bc' buckets'' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre))
                buckets') ?_
              refine Entails.trans (sepExists_intro
                (fun bc'' => ∃ₛ buckets'' : List (BitVec 64), ∃ₛ ns'' : List HashNodeRo,
                  ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                     bucketsPtr' bc'' buckets'' ns'' ret⌝ ∗
                  ptsToU64 thisPtr .full bucketsPtr' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc'' ∗
                  CxxBucketListAt block bucketsPtr' bc'' buckets'' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc'' else allocPre))
                bc') ?_
              exact sepExists_intro
                (fun bucketsPtr'' => ∃ₛ bc'' : BitVec 64, ∃ₛ buckets'' : List (BitVec 64),
                  ∃ₛ ns'' : List HashNodeRo,
                  ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                     bucketsPtr'' bc'' buckets'' ns'' ret⌝ ∗
                  ptsToU64 thisPtr .full bucketsPtr'' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc'' ∗
                  CxxBucketListAt block bucketsPtr'' bc'' buckets'' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc'' else allocPre))
                bucketsPtr'
            | _ => simp; exact Entails.rfl
          | _ => simp; exact Entails.rfl
    · intro _; simp; exact Entails.rfl
    · rfl
  -- Reusable B2 rehash path (reached whenever htMultiNeedsRehash = true)
  have hB2 : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr ∗
       ptsToU64 (thisPtr + 8#64) .full bc ∗
       ptsToU64 (thisPtr + 24#64) .full size ∗
       ptsToU32 (thisPtr + 32#64) .full mlf ∗
       CxxBucketListAt block bucketsPtr bc buckets ∗
       HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
       allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableNodeInsertMultiPrepare_l2 ab
          (fun rets =>
            match rets with
            | [Val.int .w64 ret] =>
                ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                ptsTo keyPtr dqKey key ∗
                ptsToU64 (thisPtr + 24#64) .full size ∗
                ptsToU32 (thisPtr + 32#64) .full mlf ∗
                ∃ₛ bucketsPtr' : BitVec 64, ∃ₛ bc' : BitVec 64,
                ∃ₛ buckets' : List (BitVec 64), ∃ₛ ns' : List HashNodeRo,
                  ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                     bucketsPtr' bc' buckets' ns' ret⌝ ∗
                  ptsToU64 thisPtr .full bucketsPtr' ∗
                  ptsToU64 (thisPtr + 8#64) .full bc' ∗
                  CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                  HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
                  (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre)
            | _ => ⌜False⌝)
          (fun _ => ⌜False⌝) onExit 2
          [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr, Val.int .w64 bc,
           Val.v128 ((evalIntToFp32_64 true (size + 1#64)).zeroExtend 128),
           Val.v128 (mlf.zeroExtend 128)] := by
    intro hNeed
    rcases hRehashBounds hNeed with ⟨hMaxP, hTargetLt61⟩
    -- Reusable B6 handler for any targetBc satisfying htRehashTargetProp
    have hB6 : ∀ targetBc : BitVec 64,
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
         ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
         ptsTo keyPtr dqKey key ∗
         ptsToU64 thisPtr .full bucketsPtr ∗
         ptsToU64 (thisPtr + 8#64) .full bc ∗
         ptsToU64 (thisPtr + 24#64) .full size ∗
         ptsToU32 (thisPtr + 32#64) .full mlf ∗
         CxxBucketListAt block bucketsPtr bc buckets ∗
         HashChainSvOwn dqRo (thisPtr + 16#64) ns ∗
         allocPre) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableNodeInsertMultiPrepare_l2 ab
            (fun rets =>
              match rets with
              | [Val.int .w64 ret] =>
                  ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
                  ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
                  ptsTo keyPtr dqKey key ∗
                  ptsToU64 (thisPtr + 24#64) .full size ∗
                  ptsToU32 (thisPtr + 32#64) .full mlf ∗
                  ∃ₛ bucketsPtr' : BitVec 64, ∃ₛ bc' : BitVec 64,
                  ∃ₛ buckets' : List (BitVec 64), ∃ₛ ns' : List HashNodeRo,
                    ⌜MultiPreparePostProp thisPtr h key bucketsPtr bc size mlf buckets ns
                       bucketsPtr' bc' buckets' ns' ret⌝ ∗
                    ptsToU64 thisPtr .full bucketsPtr' ∗
                    ptsToU64 (thisPtr + 8#64) .full bc' ∗
                    CxxBucketListAt block bucketsPtr' bc' buckets' ∗
                    HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
                    (if htMultiNeedsRehash size.toNat bc.toNat mlf then allocPost bc' else allocPre)
              | _ => ⌜False⌝)
            (fun _ => ⌜False⌝) onExit 6
            [Val.int .w64 h, Val.int .w64 keyDescPtr, Val.int .w64 thisPtr,
             Val.int .w64 bc, Val.int .w64 targetBc] := by
      intro targetBc hTargetProp
      rcases htRehashTargetProp_gt_and_ne_zero (by omega) hTargetProp with ⟨hBcGt, hTargetNe⟩
      have hTarget61 := hTargetLt61 targetBc hTargetProp
      prog_steps_block
      -- ule targetBc bc is false because bc.toNat < targetBc.toNat (dead shrink path pruned!)
      have hNotUle : targetBc.ule bc ≠ true := by
        intro h'; rw [BitVec.ule_iff_le, BitVec.le_def] at h'; omega
      rw [ite_eq_right hNotUle]
      -- B7: call __do_rehash<false>(thisPtr, targetBc)
      prog_steps_block
      prog_ext_call! (hRehash hNeed targetBc hTargetNe hTargetProp) => _
      -- Unpack existentials from __do_rehash<false> postcondition
      rw [sepExists_sepConj_left]
      apply sepExists_elim; intro newBucketsPtr
      rw [sepExists_sepConj_left]
      apply sepExists_elim; intro newBuckets
      refine Entails.trans
        (Q := ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
                  (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc ns)
                  HashNodeRo.ptr HashNodeRo.hash ∧
                (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc ns).Perm ns ∧
                (EqualKeysContiguous HashNodeRo.key ns →
                  EqualKeysContiguous HashNodeRo.key
                    (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc ns))⌝ ∗
              (ptsToU64 keyDescPtr dqKeyDesc keyPtr ∗
               ptsToU64 (keyDescPtr + 8#64) dqKeyDesc (BitVec.ofNat 64 key.length) ∗
               ptsTo keyPtr dqKey key ∗
               ptsToU64 thisPtr .full newBucketsPtr ∗
               ptsToU64 (thisPtr + 8#64) .full targetBc ∗
               ptsToU64 (thisPtr + 24#64) .full size ∗
               ptsToU32 (thisPtr + 32#64) .full mlf ∗
               CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
               HashChainSvOwn dqRo (thisPtr + 16#64)
                 (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc ns) ∗
               allocPost targetBc))
        (by sep_perm) ?_
      apply pure_sepConj_elim_left; rintro ⟨hWf', hPerm', hEqcImp⟩
      -- Finish B7 -> B14 (reloads targetBc from [thisPtr + 8]) -> B15
      prog_steps_block
      exact hFinishB15 newBucketsPtr targetBc newBuckets
        (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc ns) (allocPost targetBc)
        (by simp [hNeed, hTargetProp, hBcGt]) hTargetNe hWf' hPerm' (hEqcImp hEqc)
        (by simp [hNeed])
    -- Step B2 (fdiv, doubled, fcvtpu, max, compare vs 1)
    prog_steps_block
    have hTrunc32 : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 128 x) = x := by
      intro x; bv_omega
    have hMinB : evalFpToInt64_32 true 1#2
        (evalFp2Op32 1#4 (evalIntToFp32_64 true (size + 1#64)) mlf) =
        htRehashMinBuckets size.toNat mlf :=
      (htRehashMinBuckets_toNat size mlf).symm
    have hTargetEq :
        (if (htRehashMinBuckets size.toNat mlf).ult (htRehashDoubled bc) = true then
          htRehashDoubled bc
        else htRehashMinBuckets size.toNat mlf) =
        htRehashTarget size.toNat bc.toNat mlf := by
      unfold htRehashTarget
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ult_iff_lt]
    simp only [↓reduceIte, hTrunc32, hMinB, htRehashDoubled_b2_eq bc, hTargetEq]
    generalize hnDef : htRehashTarget size.toNat bc.toNat mlf = n
    by_cases hn1 : n = 1#64
    · rw [ite_eq_right (by simp [hn1])]
      -- B3: n = 1 => targetBc = 2
      prog_steps_block
      exact hB6 2#64 (by unfold htRehashTargetProp; rw [hnDef, ite_eq_left hn1])
    · rw [ite_eq_left (by simp [hn1])]
      -- B4: check power-of-two (n &&& (n - 1)) == 0
      prog_steps_block
      by_cases hpow : (n &&& (n - 1#64)) = 0#64
      · rw [ite_eq_left (by simp [hpow])]
        exact hB6 n (by
          unfold htRehashTargetProp
          rw [hnDef, ite_eq_right hn1, ite_eq_left (by simp [hpow])])
      · rw [ite_eq_right (by simp [hpow])]
        -- B5: call __next_prime(n), reload bc from [thisPtr + 8], jump to B6
        prog_steps_block
        have hMaxPN : n.toNat ≤ MAX_U64_PRIME := hnDef ▸ hMaxP
        have hNextPrimeN : ext.calls 0 1 (nextPrimeV4Spec n) := by
          rw [← hnDef]; exact hNextPrime hNeed
        prog_ext_call hNextPrimeN
        · dsimp only [nextPrimeV4Spec]
          exact pure_sepConj_intro_left ⟨hMaxPN, rfl⟩ Entails.rfl
        · intro rets
          rcases rets with _ | ⟨v, _ | _⟩
          · dsimp only [nextPrimeV4Spec]; exact pure_sepConj_elim_left False.elim
          · cases v with
            | int w res =>
              cases w with
              | w64 =>
                dsimp only [nextPrimeV4Spec]
                apply pure_sepConj_elim_left; intro hPrime
                prog_steps_block
                exact hB6 res (by
                  unfold htRehashTargetProp
                  rw [hnDef, ite_eq_right hn1, ite_eq_right (by simp [hpow])]
                  exact hPrime)
              | _ => dsimp only [nextPrimeV4Spec]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp only [nextPrimeV4Spec]; exact pure_sepConj_elim_left False.elim
          · dsimp only [nextPrimeV4Spec]
            simp only []
            exact pure_sepConj_elim_left False.elim
  -- Step B0 (loads size, bc, mlf, runs ucvtf s0, (size+1), checks bc == 0)
  prog_steps_block
  by_cases hbc0 : bc = 0#64
  · rw [ite_eq_left (by simp [hbc0])]
    have hNeed : htMultiNeedsRehash size.toNat bc.toNat mlf = true := by
      simp [htMultiNeedsRehash, hbc0]
    exact hB2 hNeed
  · rw [ite_eq_right (by simp [hbc0])]
    -- Step B1 (ucvtf s2, bc; fmul s2, mlf, s2; fcmp s2, s0; branch on N flag)
    prog_steps_block
    have hTrunc32 : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 128 x) = x := by
      intro x; bv_omega
    simp only [hTrunc32]
    have hTrigEq : (evalFpCmp32 false
        (evalFp2Op32 0#4 mlf (evalIntToFp32_64 true bc))
        (evalIntToFp32_64 true (size + 1#64))).n =
        htRehashTrigger size.toNat bc.toNat mlf := by
      rw [htRehashTrigger_toNat]; simp [ConditionHolds]
    rw [hTrigEq]
    by_cases hTrig : htRehashTrigger size.toNat bc.toNat mlf = true
    · simp only [hTrig, ↓reduceIte]
      have hNeed : htMultiNeedsRehash size.toNat bc.toNat mlf = true := by
        simp [htMultiNeedsRehash, hTrig]
      exact hB2 hNeed
    · have hTrigF : htRehashTrigger size.toNat bc.toNat mlf = false := Bool.eq_false_iff.mpr hTrig
      simp only [hTrigF, Bool.false_eq_true, ↓reduceIte]
      have hbcNat : bc.toNat ≠ 0 := by intro h0; exact hbc0 (BitVec.eq_of_toNat_eq h0)
      have hNoNeed : htMultiNeedsRehash size.toNat bc.toNat mlf = false := by
        simp [htMultiNeedsRehash, hbcNat, hTrigF]
      exact hFinishB15 bucketsPtr bc buckets ns allocPre
        (by simp [hNoNeed]) hbc0 hWf (List.Perm.refl ns) hEqc (by simp [hNoNeed])

/-! ## 4. Machine-Code Linking & Public Exports -/

private theorem multiPrepare_liveVeneers_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableMultiPrepareRehashSpec block allocPre (allocPost targetBc) dqRo
            thisPtr bucketsPtr bc buckets ns targetBc rehashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiPrepareCallSpec block allocPre allocPost dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        rehashStack bcmpStack) := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableNodeInsertMultiPrepareId real.id)
    (hashNodeInsertMultiPrepareSymMap rehashSym)
  have hCode' : ctx ⊢ CodeAtomLoaded hashTableNodeInsertMultiPrepareCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableNodeInsertMultiPrepare_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom
      hashTableNodeInsertMultiPrepare_hints pl' :=
    Entails.trans
      (Entails.trans hVenLive (hashTableNodeInsertMultiPrepareLiveVeneersLoaded_of_match hMatch))
      (liveVeneers_multiPrepare_entails_atomLiveVeneers pl')
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.symAddr "_ZNSt3__112__next_primeEm"
    | 1 => pl.symAddr rehashSym
    | 2 => pl.symAddr "bcmp"
    | _ => pl.atomAddr real.id
  let maxCalleeStack := max 16 (max rehashStack bcmpStack)
  let stackOf : SymId → Nat := fun
    | 0 => 16
    | 1 => rehashStack
    | 2 => bcmpStack
    | _ => hashTableNodeInsertMultiPrepareStackNeed rehashStack bcmpStack
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      callConvs := hashTableNodeInsertMultiPrepare_ccTable
      callsInd := fun _ _ _ => False
      calls := fun s cId sp =>
        (s = 0 ∧ cId = 1 ∧ htMultiNeedsRehash size.toNat bc.toNat mlf = true ∧
          sp = nextPrimeV4Spec (htRehashTarget size.toNat bc.toNat mlf)) ∨
        (s = 1 ∧ cId = 2 ∧ htMultiNeedsRehash size.toNat bc.toNat mlf = true ∧
          ∃ targetBc, targetBc ≠ 0#64 ∧ htRehashTargetProp size.toNat bc.toNat mlf targetBc ∧
            sp = rehashMultiV4Spec block allocPre allocPost dqRo thisPtr bucketsPtr bc buckets ns targetBc) ∨
        (s = 2 ∧ cId = 3 ∧
          ∃ p1 p2 dq1 dq2 bs1 bs2, sp = bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2) }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, hNeed, rfl⟩ | ⟨rfl, rfl, hNeed, targetBc, hTargetNe, hTargetProp, rfl⟩ |
        ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩
    · have hCcEq : c = aapcs64CallConv 1 1 0 0 false := by
        rw [show ext.callConvs.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) from rfl] at hCc
        exact Option.some.inj hCc.symm
      subst hCcEq
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 16)
        (fun rb => by
          dsimp only [nextPrimeV4Spec, nextPrimeSpec, readCallConvArgs, aapcs64CallConv,
            List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (fun rb rb' => by
          dsimp only [nextPrimeV4Spec, nextPrimeSpec, readCallConvArgs, readCallConvRets,
            aapcs64CallConv, List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (hNextPrime hNeed)
    · have hCcEq : c = aapcs64CallConv 2 0 0 0 false := by
        rw [show ext.callConvs.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) from rfl] at hCc
        exact Option.some.inj hCc.symm
      subst hCcEq
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl rehashStack)
        (fun rb => by
          dsimp only [rehashMultiV4Spec, hashTableMultiPrepareRehashSpec, readCallConvArgs,
            aapcs64CallConv, List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (fun rb rb' => by
          dsimp only [rehashMultiV4Spec, hashTableMultiPrepareRehashSpec, readCallConvArgs,
            readCallConvRets, aapcs64CallConv, List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (hRehash hNeed targetBc hTargetNe hTargetProp)
    · have hCcEq : c = aapcs64CallConv 3 1 0 0 false := by
        rw [show ext.callConvs.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) from rfl] at hCc
        exact Option.some.inj hCc.symm
      subst hCcEq
      exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl bcmpStack)
        (fun rb => by
          dsimp only [bcmpV4Spec, bcmpAbiSpec, readCallConvArgs, aapcs64CallConv,
            List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (fun rb rb' => by
          dsimp only [bcmpV4Spec, bcmpAbiSpec, readCallConvArgs, readCallConvRets,
            aapcs64CallConv, List.map, List.range, List.range.loop, List.append]
          exact Entails.rfl)
        (hBcmp p1 p2 dq1 dq2 bs1 bs2)
  let mf : MidFn :=
    { fn := hashTableNodeInsertMultiPrepare_l2
      cc := 0
      abPred := FrameChunksAbLayout hashTableNodeInsertMultiPrepare_hints.frameSize
                  hashTableNodeInsertMultiPrepare_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty 3 mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := hashTableNodeInsertMultiPrepare_cc)
      (by rfl) ?_
    intro envCtx hSymAddr _hCallsInd hCallConvs hEnvCalls
    have hEntryAddr : pl'.atomAddr hashTableNodeInsertMultiPrepareCanonAtom.id = ext.symAddr 3 := by
      dsimp only [pl', pullPlacement0, hashAtomIdMap1, ext, symAddr]
      rfl
    have hStackEq : hashTableNodeInsertMultiPrepare_hints.frameSize + maxCalleeStack = stackOf 3 := by
      rfl
    rw [← hEntryAddr, ← hStackEq]
    refine hashTableNodeInsertMultiPrepare_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
      maxCalleeStack (fun d => stackOf d.sym) hCode' hVen' ?_ ?_
    · intro d hd
      simp [hashTableNodeInsertMultiPrepare_hints] at hd
      rcases hd with rfl | rfl | rfl <;> simp only [stackOf, maxCalleeStack] <;> omega
    · intro d calleeCc sig sp hd hCc hSig hCall
      simp [hashTableNodeInsertMultiPrepare_hints] at hd
      rcases hd with rfl | rfl | rfl
      · have hFn := hEnvCalls 0 1 calleeCc sig sp hCc hSig hCall
        refine ⟨by rfl, ?_⟩
        simpa [pl', pullPlacement0, hashNodeInsertMultiPrepareSymMap,
          stdHashTableDoRehashMultiSym, LinkPlacement.resolveTarget, BitVec.add_zero,
          ext, symAddr] using hFn
      · have hFn := hEnvCalls 1 2 calleeCc sig sp hCc hSig hCall
        refine ⟨by
          simp [pl', hashNodeInsertMultiPrepareSymMap, stdHashTableDoRehashMultiSym,
            LinkPlacement.isUndefWeakTarget, hRehashDefined], ?_⟩
        simpa [pl', pullPlacement0, hashNodeInsertMultiPrepareSymMap,
          stdHashTableDoRehashMultiSym, LinkPlacement.resolveTarget, BitVec.add_zero,
          ext, symAddr] using hFn
      · have hFn := hEnvCalls 2 3 calleeCc sig sp hCc hSig hCall
        refine ⟨by rfl, ?_⟩
        simpa [pl', pullPlacement0, hashNodeInsertMultiPrepareSymMap,
          stdHashTableDoRehashMultiSym, LinkPlacement.resolveTarget, BitVec.add_zero,
          ext, symAddr] using hFn
  let targetSpec := hashTableNodeInsertMultiPrepareCallSpec block allocPre allocPost
    dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    rehashStack bcmpStack
  let entryV4Spec : V4CallSpec SepProp := V4CallSpec.ofCallSpecExact 0 3 1 targetSpec
  have hFnV4 : ctx ⊢ FnSpecAt onExit (ext.symAddr 3)
      (V4CallSpec.toCallSpec (CallSig.c 3 1 (stackOf 3) .sysv) entryV4Spec) := by
    refine fnSpecAt_of_wpProgCall (sym := 3) (ccId := 0) (tp := 0#64) hLinked
      (cc := hashTableNodeInsertMultiPrepare_cc) (by rfl) (by rfl) ?_
    intro args
    dsimp only [entryV4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
    refine Bridges.matchGprList_elim3 (Q := fun vs => wpProgCall arm64V4Arch .erased P ext
      { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 vs
      (fun rets => Bridges.matchGprList 3 vs fun xs =>
        Bridges.matchGprList 1 rets fun rs =>
          targetSpec.post (List.map AbiVal.gpr xs) (List.map AbiVal.gpr rs))) fun a0 a1 a2 => ?_
    dsimp only [targetSpec, hashTableNodeInsertMultiPrepareCallSpec, CallSpec.ofAbiSpec,
      hashTableNodeInsertMultiPrepareSpec]
    apply pure_sepConj_elim_left
    rintro ⟨ha0, ha1, ha2, hSentNe, hWf, hCons, hEqc, hRehashBounds⟩
    have ha0' : a0 = thisPtr := ha0
    have ha1' : a1 = h := ha1
    have ha2' : a2 = keyDescPtr := ha2
    rw [ha0', ha1', ha2']
    prog_inline
    intro ab _
    have hWp := wp_multiPrepare_body
      (onExit := fun o _ => onExit o) (P := P) (ext := ext) (cfg := { tlsBase := 0#64 })
      (ab := ab) (block := block) (allocPre := allocPre) (allocPost := allocPost)
      (dqKeyDesc := dqKeyDesc) (dqKey := dqKey) (dqRo := dqRo)
      (thisPtr := thisPtr) (h := h) (keyDescPtr := keyDescPtr) (keyPtr := keyPtr)
      (key := key) (bucketsPtr := bucketsPtr) (bc := bc) (size := size) (mlf := mlf)
      (buckets := buckets) (ns := ns)
      hSentNe hWf hCons hEqc hRehashBounds
      (by rfl) (by rfl) (by rfl)
      (fun hNeed => Or.inl ⟨rfl, rfl, hNeed, rfl⟩)
      (fun hNeed targetBc hTargetNe hTargetProp =>
        Or.inr (Or.inl ⟨rfl, rfl, hNeed, targetBc, hTargetNe, hTargetProp, rfl⟩))
      (fun p1 p2 dq1 dq2 bs1 bs2 => Or.inr (Or.inr ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩))
    refine Entails.trans (by sep_perm) (Entails.trans hWp ?_)
    apply wpBlockTerm_mono_sep
    · intro rets
      rcases rets with _ | ⟨v, _ | _⟩
      · exact pure_elim False.elim
      · cases v with
        | int w ret =>
          cases w with
          | w64 =>
            dsimp only [Bridges.matchGprList, targetSpec, hashTableNodeInsertMultiPrepareCallSpec,
              CallSpec.ofAbiSpec, hashTableNodeInsertMultiPrepareSpec]
            exact Entails.rfl
          | _ => exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      · simp only []; exact pure_elim False.elim
    · intro _; exact pure_elim False.elim
    · rfl
  have hAbiOk : AbiCallOk onExit (ext.symAddr 3) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 3 1 0 0 false) (stackOf 3) entryV4Spec) .sysv :=
    abiCallOk_of_fnSpecAt hFnV4
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (by rfl) (Nat.le_refl _) hAbiOk

public section

/-- Allocator-parametric V2 `FnSpecAt` theorem for
    `std::__1::__hash_table::__node_insert_multi_prepare` requiring only the three live
    call-site veneers (`0x98`, `0xb4`, `0x1d0`); the dead shrink site (`0x108`) is unconstrained. -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableMultiPrepareRehashSpec block allocPre (allocPost targetBc) dqRo
            thisPtr bucketsPtr bc buckets ns targetBc rehashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiPrepareCallSpec block allocPre allocPost dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        rehashStack bcmpStack) :=
  multiPrepare_liveVeneers_fnSpecAt_core block allocPre allocPost dqKeyDesc dqKey dqRo
    thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns rehashStack bcmpStack
    hMatch hRehashDefined hCode hVenLive hNextPrime hRehash hBcmp

/-- Allocator-parametric V1 `AbiCallOk` theorem for
    `std::__1::__hash_table::__node_insert_multi_prepare` with live-veneers-only hypothesis. -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableMultiPrepareRehashSpec block allocPre (allocPost targetBc) dqRo
            thisPtr bucketsPtr bc buckets ns targetBc rehashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiPrepareSpec block allocPre allocPost dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        rehashStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_nodeInsertMultiPrepare_liveVeneers_fnSpecAt block allocPre allocPost
      dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
      rehashStack bcmpStack hMatch hRehashDefined hCode hVenLive hNextPrime hRehash hBcmp)

/-- Allocator-parametric V2 `FnSpecAt` theorem for
    `std::__1::__hash_table::__node_insert_multi_prepare` with full `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableMultiPrepareRehashSpec block allocPre (allocPost targetBc) dqRo
            thisPtr bucketsPtr bc buckets ns targetBc rehashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiPrepareCallSpec block allocPre allocPost dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        rehashStack bcmpStack) :=
  libcxx_hashTable_nodeInsertMultiPrepare_liveVeneers_fnSpecAt block allocPre allocPost
    dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    rehashStack bcmpStack hMatch hRehashDefined hCode
    (Entails.trans hVen hashTableNodeInsertMultiPrepare_liveVeneers_of_atomVeneersLoaded)
    hNextPrime hRehash hBcmp

/-- Allocator-parametric V1 `AbiCallOk` theorem for
    `std::__1::__hash_table::__node_insert_multi_prepare` with full `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp) (allocPost : BitVec 64 → SepProp)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (rehashStack bcmpStack : Nat)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hRehash : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64,
        targetBc ≠ 0#64 →
        htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableMultiPrepareRehashSpec block allocPre (allocPost targetBc) dqRo
            thisPtr bucketsPtr bc buckets ns targetBc rehashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiPrepareSpec block allocPre allocPost dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        rehashStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_nodeInsertMultiPrepare_fnSpecAt block allocPre allocPost
      dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
      rehashStack bcmpStack hMatch hRehashDefined hCode hVen hNextPrime hRehash hBcmp)

/-- `CxxAbiIface`-bundled V2 `FnSpecAt` theorem for
    `std::__1::__hash_table::__node_insert_multi_prepare` composing directly with
    `libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_abi_ok` (live veneers only). -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real rehashAtom : CodeAtom} {rehashSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16)
    (hMax : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        targetBc.toNat * 8 ≤ MAX_MALLOC_REQ)
    (hPhys : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl)
    (hRehashAddr : pl.symAddr rehashSym = pl.atomAddr rehashAtom.id)
    (hRehashMatch : isHashTableDoRehashMultiAtom rehashAtom throwBadArraySym = true)
    (hRehashCode : ctx ⊢ CodeAtomLoaded rehashAtom pl)
    (hRehashVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded rehashAtom pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hMemset : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "memset") ctx
        (hashRehashMultiMemsetSpec memsetStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiPrepareCxxAbiCallSpec cxx dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        physAvail slotsAvail memsetStack bcmpStack) := by
  let rehashStack := hashTableDoRehashMultiStackNeed
    cxx.newStackNeed cxx.deleteStackNeed memsetStack bcmpStack
  refine libcxx_hashTable_nodeInsertMultiPrepare_liveVeneers_fnSpecAt
    cxx.Block (cxx.Heap physAvail slotsAvail)
    (fun newBc =>
      let physMid := physAvail - mallocPhysCost (newBc.toNat * 8)
      let slotsMid := slotsAvail - mallocSlotsCost (newBc.toNat * 8)
      let physAfter := if bc = 0#64 then physMid else physMid + freePhysRefund (bc.toNat * 8)
      cxx.Heap physAfter slotsMid)
    dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    rehashStack bcmpStack hMatch hRehashDefined hCode hVenLive hNextPrime ?_ hBcmp
  intro hNeed targetBc hTargetNe hTargetProp
  rw [hRehashAddr]
  have hRehashOk := libcxx_hashTable_doRehash_multi_cxxAbi_liveVeneers_abi_ok
    cxx hCxx dqRo thisPtr bucketsPtr bc buckets ns targetBc physAvail slotsAvail
    memsetStack bcmpStack
    (fun _ => hMax hNeed targetBc hTargetProp)
    (fun _ => hPhys hNeed targetBc hTargetProp)
    (fun _ => hSlots hNeed targetBc hTargetProp)
    hRehashMatch hRehashCode hRehashVenLive
    (fun _ => hMemset hNeed)
    (fun _ p1 p2 dq1 dq2 bs1 bs2 =>
      AbiCallOk.conseq (spec := bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)
        (Nat.le_refl bcmpStack) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hBcmp p1 p2 dq1 dq2 bs1 bs2))
  have hRehashOk' := abiCallOk_hashTableMultiPrepareRehashSpec_of_doRehashMulti
    (targetBc := targetBc) (htarget := hTargetNe) hRehashOk
  refine AbiCallOk.conseq
    (spec := hashTableMultiPrepareRehashSpec cxx.Block (cxx.Heap physAvail slotsAvail)
      (if bc = 0#64 then
         cxx.Heap (if targetBc = 0#64 then physAvail else physAvail - mallocPhysCost (targetBc.toNat * 8))
           (if targetBc = 0#64 then slotsAvail else slotsAvail - mallocSlotsCost (targetBc.toNat * 8))
       else
         cxx.Heap
           ((if targetBc = 0#64 then physAvail else physAvail - mallocPhysCost (targetBc.toNat * 8)) +
             freePhysRefund (bc.toNat * 8))
           (if targetBc = 0#64 then slotsAvail else slotsAvail - mallocSlotsCost (targetBc.toNat * 8)))
      dqRo thisPtr bucketsPtr bc buckets ns targetBc rehashStack)
    (Nat.le_refl rehashStack) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [hashTableMultiPrepareRehashSpec]
      by_cases hbc0 : bc = 0#64 <;> simp [hTargetNe, hbc0] <;> exact Entails.rfl)
    hRehashOk'

/-- `CxxAbiIface`-bundled V1 `AbiCallOk` theorem (live veneers only). -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real rehashAtom : CodeAtom} {rehashSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16)
    (hMax : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        targetBc.toNat * 8 ≤ MAX_MALLOC_REQ)
    (hPhys : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl)
    (hRehashAddr : pl.symAddr rehashSym = pl.atomAddr rehashAtom.id)
    (hRehashMatch : isHashTableDoRehashMultiAtom rehashAtom throwBadArraySym = true)
    (hRehashCode : ctx ⊢ CodeAtomLoaded rehashAtom pl)
    (hRehashVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded rehashAtom pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hMemset : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "memset") ctx
        (hashRehashMultiMemsetSpec memsetStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiPrepareCxxAbiSpec cxx dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        physAvail slotsAvail memsetStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_liveVeneers_fnSpecAt cxx hCxx
      dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
      physAvail slotsAvail memsetStack bcmpStack hMax hPhys hSlots hMatch hRehashDefined hCode hVenLive
      hRehashAddr hRehashMatch hRehashCode hRehashVenLive hNextPrime hMemset hBcmp)

/-- `CxxAbiIface`-bundled V2 `FnSpecAt` theorem (full `AtomVeneersLoaded`). -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real rehashAtom : CodeAtom} {rehashSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16)
    (hMax : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        targetBc.toNat * 8 ≤ MAX_MALLOC_REQ)
    (hPhys : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hRehashAddr : pl.symAddr rehashSym = pl.atomAddr rehashAtom.id)
    (hRehashMatch : isHashTableDoRehashMultiAtom rehashAtom throwBadArraySym = true)
    (hRehashCode : ctx ⊢ CodeAtomLoaded rehashAtom pl)
    (hRehashVen : ctx ⊢ AtomVeneersLoaded rehashAtom pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hMemset : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "memset") ctx
        (hashRehashMultiMemsetSpec memsetStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiPrepareCxxAbiCallSpec cxx dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        physAvail slotsAvail memsetStack bcmpStack) :=
  libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_liveVeneers_fnSpecAt cxx hCxx
    dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
    physAvail slotsAvail memsetStack bcmpStack hMax hPhys hSlots hMatch hRehashDefined hCode
    (Entails.trans hVen hashTableNodeInsertMultiPrepare_liveVeneers_of_atomVeneersLoaded)
    hRehashAddr hRehashMatch hRehashCode
    (Entails.trans hRehashVen hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded)
    hNextPrime hMemset hBcmp

/-- `CxxAbiIface`-bundled V1 `AbiCallOk` theorem (full `AtomVeneersLoaded`). -/
theorem libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real rehashAtom : CodeAtom} {rehashSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqKeyDesc dqKey dqRo : Dfrac)
    (thisPtr h keyDescPtr keyPtr : BitVec 64)
    (key : List (BitVec 8))
    (bucketsPtr bc size : BitVec 64) (mlf : BitVec 32)
    (buckets : List (BitVec 64)) (ns : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (memsetStack : Nat := 0) (bcmpStack : Nat := 16)
    (hMax : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        targetBc.toNat * 8 ≤ MAX_MALLOC_REQ)
    (hPhys : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      ∀ targetBc : BitVec 64, htRehashTargetProp size.toNat bc.toNat mlf targetBc →
        mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true)
    (hRehashDefined : pl.undefWeak rehashSym = false)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hRehashAddr : pl.symAddr rehashSym = pl.atomAddr rehashAtom.id)
    (hRehashMatch : isHashTableDoRehashMultiAtom rehashAtom throwBadArraySym = true)
    (hRehashCode : ctx ⊢ CodeAtomLoaded rehashAtom pl)
    (hRehashVen : ctx ⊢ AtomVeneersLoaded rehashAtom pl)
    (hNextPrime : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (nextPrimeSpec (htRehashTarget size.toNat bc.toNat mlf)))
    (hMemset : htMultiNeedsRehash size.toNat bc.toNat mlf = true →
      AbiCallOk onExit (pl.symAddr "memset") ctx
        (hashRehashMultiMemsetSpec memsetStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx
        (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiPrepareCxxAbiSpec cxx dqKeyDesc dqKey dqRo
        thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
        physAvail slotsAvail memsetStack bcmpStack) :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (libcxx_hashTable_nodeInsertMultiPrepare_cxxAbi_fnSpecAt cxx hCxx
      dqKeyDesc dqKey dqRo thisPtr h keyDescPtr keyPtr key bucketsPtr bc size mlf buckets ns
      physAvail slotsAvail memsetStack bcmpStack hMax hPhys hSlots hMatch hRehashDefined hCode hVen
      hRehashAddr hRehashMatch hRehashCode hRehashVen hNextPrime hMemset hBcmp)

end

end VerifiedLibraries.Libcxx.Hash
