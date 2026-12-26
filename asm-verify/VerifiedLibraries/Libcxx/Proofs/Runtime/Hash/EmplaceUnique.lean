/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableInsert
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.RehashTrigger
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Find
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashUnique
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.NextPrime

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.HashTableEmplaceUniqueSetSvDecomp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.EmplaceUniqueLoop

/-!
# Verified LLVM 22 `libc++` `std::__1::__hash_table<std::string_view, ...>::__emplace_unique`

Verifies the canonical LLVM 22 `libc++` `std::unordered_set<std::string_view>` `__emplace_unique`
insertion lambda (`hashTableEmplaceUniqueSetSvCanonAtom`, `704` B, `176` insns, `frameSize = 96`,
args `(x0 = clPtr, x1 = keyDescPtr, x2 = keyDescPtr)`, returns `(x0 = nodePtr, x1 = inserted)`) on
ProofLib V5 Tier 0 (`MidProg`), parameterized over:

- an arbitrary pure hash function `hashFn : List (BitVec 8) → BitVec 64` (matched against
  `hashMemoryAbiSpec` for `_ZNSt3__113__hash_memoryEPKvm`),
- an arbitrary allocator (`block`, `allocPre`, `allocAfterNew`, `allocAfterRehash`) for `_Znwm(32)`
  and optional `__do_rehash<true>(thisPtr, newBc)`,
- `bcmpAbiSpec` for byte comparison and `nextPrimeSpec` for prime bucket growth, and
- live-site veneer loading (`HashTableEmplaceUniqueSetSvLiveVeneersLoaded`, leaving the unreachable
  shrink-path `__next_prime` call site at `+0x1dc` unconstrained whenever `bc0 < 2^63`).

Also provides a convenience `CxxAbiIface` specialization using `cxx.new_ok_in_ctx` for `_Znwm(32)`
and `hashTableDoRehashUniqueCxxAbiSpec` for `__do_rehash<true>`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Libcxx.Generated.HashTableEmplaceUniqueSetSvDecomp
open VerifiedLibraries.Libcxx.Hash.EmplaceUniqueInternal

/-! ## 1. Parametric Callee & Main `__emplace_unique` Specifications -/

public section

/-- Abstract `_Znwm(32)` node-allocation contract parameterized over `(allocPre, allocAfterNew)`
    and allocator ownership predicate `block`. Definitionally equal to
    `hashRehashNewSpec allocPre allocAfterNew block 32 newStack`. -/
@[expose] def hashEmplaceNewNodeSpec (allocPre allocAfterNew : SepProp)
    (block : BitVec 64 → Nat → SepProp) (newStack : Nat) : AbiSpec :=
  hashRehashNewSpec allocPre allocAfterNew block 32 newStack

/-- Abstract `std::__1::__next_prime(size_t)` contract parameterized by `nextPrimeStack`
    (definitionally equal to `nextPrimeSpec n` at the default `nextPrimeStack := 16`). -/
@[expose] def hashEmplaceNextPrimeSpec (n : BitVec 64) (nextPrimeStack : Nat := 16) : AbiSpec where
  stackNeed := nextPrimeStack
  pre rb := ⌜n.toNat ≤ MAX_U64_PRIME ∧ rb.x0 = n⌝
  post _ rb' := ⌜IsNextPrime n.toNat rb'.x0.toNat⌝

/-- Abstract non-empty `std::__1::__hash_table::__do_rehash<true>(size_t)` contract
    (`targetBc ≠ 0#64`) parameterized over allocator states `(allocPre, allocPost)` and
    stack bound `rehashStack`. -/
@[expose] def hashEmplaceRehashUniqueSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac)
    (nodes : List HashNodeMeta) (rehashStack : Nat) : AbiSpec where
  stackNeed := rehashStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
      targetBc ≠ 0#64 ∧ targetBc.toNat < 2 ^ 61 ∧
      thisPtr + 16#64 ≠ 0#64⌝ ∗
    ptsToU64 thisPtr .full oldBucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full oldBc ∗
    CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
    HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
    allocPre
  post _ _ :=
    ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
      ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
      ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
        (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
      allocPost

/-- Lift `hashTableDoRehashUniqueSpec` (for `targetBc ≠ 0#64`) into
    `hashEmplaceRehashUniqueSpec`. -/
theorem hashEmplaceRehashUnique_of_doRehashUnique
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat)
    (hne : targetBc ≠ 0#64)
    (hok : AbiCallOk onExit entry ctx
      (hashTableDoRehashUniqueSpec block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack)) :
    AbiCallOk onExit entry ctx
      (hashEmplaceRehashUniqueSpec block allocPre
        (if oldBc = 0#64 then allocMid else allocPost)
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes
        (48 + Nat.max newStack deleteStack)) := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ (hok rb cap hsp hcap)
  · dsimp only [hashEmplaceRehashUniqueSpec, hashTableDoRehashUniqueSpec]
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun ⟨h0, h1, _, hlt, hsent⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h1, hlt, hsent⟩ Entails.rfl
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    dsimp only [hashEmplaceRehashUniqueSpec, hashTableDoRehashUniqueSpec]
    simp only [hne, ite_false]
    exact Entails.rfl

/-- Stack footprint (`96 + max` of the five live callee stack bounds) for
    `hashTableEmplaceUniqueSetSvCanonAtom`. -/
@[expose] def hashEmplaceUniqueStackNeed
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat) : Nat :=
  96 + Nat.max hashStack
    (Nat.max newStack (Nat.max bcmpStack (Nat.max nextPrimeStack rehashStack)))

/-- Allocator-parametric, hash-function-parametric AAPCS64 `AbiSpec` for LLVM 22 `libc++`
    `std::__1::__hash_table<std::string_view, ...>::__emplace_unique` lambda
    (`hashTableEmplaceUniqueSetSvCanonAtom`, `704` B, `176` insns, `frameSize = 96`).

    - **Hit (`nodes.find? (fun n => n.key == key) = some foundNode`)**: returns `(foundNode.ptr, 0)`
      with table, key, and allocator state unchanged.
    - **Miss (`nodes.find? (fun n => n.key == key) = none`)**: allocates a 32-byte node via
      `_Znwm(32)` (`allocPre → allocAfterNew`), triggers `__do_rehash<true>` iff
      `htRehashTrigger nodes.length bc0.toNat mlf = true` (`allocAfterNew → allocAfterRehash bc1`),
      splices `newNode := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩` into `emplaceUniqueChain` and
      `emplaceUniqueBuckets`, preserves `HashBucketsWf` and `HashConsistentWith`, increments `size`,
      and returns `(newPtr, 1)`. -/
@[expose] def hashTableEmplaceUniqueSetSvSpec
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat) : AbiSpec where
  stackNeed := hashEmplaceUniqueStackNeed hashStack newStack bcmpStack nextPrimeStack rehashStack
  pre rb :=
    let found := nodes.find? (fun n => n.key == key)
    ⌜rb.x0 = clPtr ∧ rb.x1 = keyDescPtr ∧ rb.x2 = keyDescPtr ∧
      thisPtr + 16#64 ≠ 0#64 ∧
      key.length < 2 ^ 64 ∧
      nodes.length < 2 ^ 64 ∧
      (bc0 = 0#64 → nodes = []) ∧
      (bc0 = 0#64 → htRehashTrigger nodes.length 0 mlf = true) ∧
      HashBucketsWf bc0 (thisPtr + 16#64) buckets0 nodes HashNodeRo.ptr HashNodeRo.hash ∧
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes ∧
      (found = none → htRehashTrigger nodes.length bc0.toNat mlf = true →
        (htRehashTarget nodes.length bc0.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
        ∀ newBc : BitVec 64,
          htRehashTargetProp nodes.length bc0.toNat mlf newBc → newBc.toNat < 2 ^ 61)⌝ ∗
    ptsToU64 clPtr dqCl thisPtr ∗
    ptsToU64 keyDescPtr dqDesc keyPtr ∗
    ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
    ptsTo keyPtr dqKey key ∗
    ptsToU64 thisPtr .full bucketsPtr0 ∗
    ptsToU64 (thisPtr + 8#64) .full bc0 ∗
    ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
    ptsToU32 (thisPtr + 32#64) .full mlf ∗
    CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
    HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
    allocPre
  post _ rb' :=
    match nodes.find? (fun n => n.key == key) with
    | some foundNode =>
      ⌜rb'.x0 = foundNode.ptr ∧ rb'.x1 = 0#64⌝ ∗
      ptsToU64 clPtr dqCl thisPtr ∗
      ptsToU64 keyDescPtr dqDesc keyPtr ∗
      ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
      ptsTo keyPtr dqKey key ∗
      ptsToU64 thisPtr .full bucketsPtr0 ∗
      ptsToU64 (thisPtr + 8#64) .full bc0 ∗
      ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
      ptsToU32 (thisPtr + 32#64) .full mlf ∗
      CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
      HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
      allocPre
    | none =>
      let newPtr := rb'.x0
      let newNode : HashNodeRo := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩
      let needsRehash := htRehashTrigger nodes.length bc0.toNat mlf
      ∃ₛ (bucketsPtr1 bc1 : BitVec 64) (buckets1 : List (BitVec 64)),
        let preNodes :=
          if needsRehash then rehashUniqueOrderOn HashNodeRo.hash bc1 nodes else nodes
        let newNodes := emplaceUniqueChain bc1 newNode HashNodeRo.hash preNodes
        let newBuckets :=
          emplaceUniqueBuckets bc1 (thisPtr + 16#64) newPtr (hashFn key) buckets1 preNodes
            HashNodeRo.hash
        ⌜rb'.x1 = 1#64 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat + 32 ≤ 2 ^ 64 ∧
          bc1 ≠ 0#64 ∧
          (if needsRehash then htRehashTargetProp nodes.length bc0.toNat mlf bc1
           else bucketsPtr1 = bucketsPtr0 ∧ bc1 = bc0 ∧ buckets1 = buckets0) ∧
          HashBucketsWf bc1 (thisPtr + 16#64) newBuckets newNodes
            HashNodeRo.ptr HashNodeRo.hash ∧
          HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash newNodes⌝ ∗
        ptsToU64 clPtr dqCl thisPtr ∗
        ptsToU64 keyDescPtr dqDesc keyPtr ∗
        ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
        ptsToU64 thisPtr .full bucketsPtr1 ∗
        ptsToU64 (thisPtr + 8#64) .full bc1 ∗
        ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length + 1#64) ∗
        ptsToU32 (thisPtr + 32#64) .full mlf ∗
        CxxBucketListAt block bucketsPtr1 bc1 newBuckets ∗
        HashChainSvOwn .full (thisPtr + 16#64) newNodes ∗
        block newPtr 32 ∗
        (if needsRehash then allocAfterRehash bc1 else allocAfterNew)

/-- V2 `CallSpec` (3 GPR args, 2 GPR returns) corresponding to `hashTableEmplaceUniqueSetSvSpec`. -/
@[expose] def hashTableEmplaceUniqueSetSvCallSpec
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 2
      (hashEmplaceUniqueStackNeed hashStack newStack bcmpStack nextPrimeStack rehashStack) .sysv)
    (hashTableEmplaceUniqueSetSvSpec hashFn block allocPre allocAfterNew allocAfterRehash
      clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      hashStack newStack bcmpStack nextPrimeStack rehashStack)

/-- Budgeted `CxxAbiIface` specialization of `hashTableEmplaceUniqueSetSvSpec`, using
    `cxx.Heap` / `cxx.Block` for `_Znwm(32)` and `hashTableDoRehashUniqueCxxAbiSpec` for
    optional rehash. -/
@[expose] def hashTableEmplaceUniqueSetSvCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16) : AbiSpec :=
  let physAfterNew := physAvail - Mallocng.Pure.mallocPhysCost 32
  let slotsAfterNew := slotsAvail - Mallocng.Pure.mallocSlotsCost 32
  let rehashStack := 48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  hashTableEmplaceUniqueSetSvSpec hashFn cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physAfterNew slotsAfterNew)
    (fun newBc =>
      let physMid := physAfterNew - Mallocng.Pure.mallocPhysCost (newBc.toNat * 8)
      let slotsMid := slotsAfterNew - Mallocng.Pure.mallocSlotsCost (newBc.toNat * 8)
      let physPost :=
        if bc0 = 0#64 then physMid else physMid + Mallocng.Pure.freePhysRefund (bc0.toNat * 8)
      cxx.Heap physPost slotsMid)
    clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
    hashStack cxx.newStackNeed bcmpStack nextPrimeStack rehashStack

/-- V2 `CallSpec` corresponding to `hashTableEmplaceUniqueSetSvCxxAbiSpec`. -/
@[expose] def hashTableEmplaceUniqueSetSvCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 2
      (hashEmplaceUniqueStackNeed hashStack cxx.newStackNeed bcmpStack nextPrimeStack
        (48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)) .sysv)
    (hashTableEmplaceUniqueSetSvCxxAbiSpec cxx hashFn clPtr thisPtr keyDescPtr keyPtr
      dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes physAvail slotsAvail
      hashStack bcmpStack nextPrimeStack)

end -- public section

/-! ## 2. Live-Veneer Bridge & Absent-Key Insert (`B8 → B9/B39`) -/

private theorem hashTableEmplaceUniqueSetSv_liveReloc_offsets :
    ∀ r ∈ hashTableEmplaceUniqueSetSvCanonAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset hashTableEmplaceUniqueSetSv_hints r.offset →
      r.offset = 0x30 ∨ r.offset = 0x84 ∨ r.offset = 0x110 ∨ r.offset = 0x16c ∨ r.offset = 0x188 := by
  have hcheck :
      hashTableEmplaceUniqueSetSvCanonAtom.relocs.all (fun r =>
        if (r.kind == .call26 || r.kind == .jump26) &&
           hashTableEmplaceUniqueSetSv_hints.blocks.any (fun b =>
             !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x30 || r.offset == 0x84 || r.offset == 0x110 ||
             r.offset == 0x16c || r.offset == 0x188
        else true) = true := by decide
  intro r hmem hkind ⟨b, hbMem, hbDead, hlo, hhi⟩
  have hr := List.all_eq_true.mp hcheck r hmem
  have hkindB : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with hk | hk <;> simp [hk]
  have hanyB : hashTableEmplaceUniqueSetSv_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hkindB, hanyB, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

private theorem hashTableEmplaceUniqueSetSv_atomLiveVeneersLoaded (pl : LinkPlacement) :
    HashTableEmplaceUniqueSetSvLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom pl ⊢
      AtomLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom
        hashTableEmplaceUniqueSetSv_hints pl := by
  unfold AtomLiveVeneersLoaded
  have hPers : HashTableEmplaceUniqueSetSvLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom pl ⊢
      □ HashTableEmplaceUniqueSetSvLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom pl :=
    Entails.of_eq (pers_eq_self _).symm
  refine Entails.trans hPers
    (pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_))
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hlive, hven⟩ => ?_
  have hoff := hashTableEmplaceUniqueSetSv_liveReloc_offsets r hmem hkind hlive
  exact HashTableEmplaceUniqueSetSvLiveVeneersLoaded.get hmem hkind hoff hven

/-- `B8` absent-key insertion: allocates a 32-byte node via `_Znwm(32)`, initializes its fields
    from `keyDescPtr` and `h`, checks `htRehashTrigger`, optionally rehashes (`B9..B38`),
    splices into the table (`B39..B48`), increments `size`, and returns `(newPtr, 1#64)`. -/
private theorem emplaceUnique_b8_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 ch0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hP1 : P.fns 1 = none) (hP3 : P.fns 3 = none) (hP4 : P.fns 4 = none)
    (hNew : ext.calls 1 2 (newNodeV4Spec allocPre allocAfterNew block))
    (hNextPrime :
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      ext.calls 3 2 (nextPrimeV4Spec (htRehashTarget nodes.length bc0.toNat mlf)))
    (hRehash :
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        ext.calls 4 4 (rehashUniqueV4Spec block allocAfterNew (allocAfterRehash newBc)
          thisPtr bucketsPtr0 bc0 newBc buckets0 .full (nodes.map HashNodeRo.toMeta)))
    (hsent : thisPtr + 16#64 ≠ 0#64)
    (hkeyLen : key.length < 2 ^ 64)
    (hnodesLen : nodes.length < 2 ^ 64)
    (hbc0Trig : bc0 = 0#64 → htRehashTrigger nodes.length 0 mlf = true)
    (hch0 : bc0 ≠ 0#64 → ch0 = constrainHash (hashFn key) bc0)
    (hwf0 : HashBucketsWf bc0 (thisPtr + 16#64) buckets0 nodes HashNodeRo.ptr HashNodeRo.hash)
    (hcons0 : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes)
    (hRehashBnds : htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc → newBc.toNat < 2 ^ 61)
    (hPost : ∀ (newPtr bucketsPtr1 bc1 : BitVec 64) (buckets1 : List (BitVec 64)),
      let newNode : HashNodeRo := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩
      let needsRehash := htRehashTrigger nodes.length bc0.toNat mlf
      let preNodes :=
        if needsRehash then rehashUniqueOrderOn HashNodeRo.hash bc1 nodes else nodes
      let newNodes := emplaceUniqueChain bc1 newNode HashNodeRo.hash preNodes
      let newBuckets :=
        emplaceUniqueBuckets bc1 (thisPtr + 16#64) newPtr (hashFn key) buckets1 preNodes
          HashNodeRo.hash
      newPtr ≠ 0#64 → newPtr.toNat + 32 ≤ 2 ^ 64 → bc1 ≠ 0#64 →
      (if needsRehash then htRehashTargetProp nodes.length bc0.toNat mlf bc1
       else bucketsPtr1 = bucketsPtr0 ∧ bc1 = bc0 ∧ buckets1 = buckets0) →
      HashBucketsWf bc1 (thisPtr + 16#64) newBuckets newNodes HashNodeRo.ptr HashNodeRo.hash →
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash newNodes →
      (ptsToU64 clPtr dqCl thisPtr ∗
       ptsToU64 keyDescPtr dqDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
       ptsToU64 thisPtr .full bucketsPtr1 ∗
       ptsToU64 (thisPtr + 8#64) .full bc1 ∗
       ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length + 1#64) ∗
       ptsToU32 (thisPtr + 32#64) .full mlf ∗
       CxxBucketListAt block bucketsPtr1 bc1 newBuckets ∗
       HashChainSvOwn .full (thisPtr + 16#64) newNodes ∗
       block newPtr 32 ∗
       (if needsRehash then allocAfterRehash bc1 else allocAfterNew)) ⊢
        post [.int .w64 newPtr, .int .w64 1#64]) :
    (ptsToU64 clPtr dqCl thisPtr ∗
     ptsToU64 keyDescPtr dqDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 8
        [.int .w64 thisPtr, .int .w64 (hashFn key), .int .w64 keyDescPtr,
         .int .w64 bc0, .int .w64 ch0] := by
  have hSizeNat : (BitVec.ofNat 64 nodes.length).toNat = nodes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnodesLen]
  -- Extract `bc0.toNat < 2 ^ 61` from `CxxBucketListAt` before stepping
  have hbcLt61 :
      CxxBucketListAt block bucketsPtr0 bc0 buckets0 ⊢
        ⌜bc0.toNat < 2 ^ 61⌝ ∗ CxxBucketListAt block bucketsPtr0 bc0 buckets0 := by
    unfold CxxBucketListAt
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left h.2.1 (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢ CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗ _) ?_
  refine Entails.trans (sepConj_mono hbcLt61 Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bc0.toNat < 2 ^ 61⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hbcLt => ?_
  have hbcLt63 : bc0.toNat < 2 ^ 63 := by omega
  -- Step `B8` up to `_Znwm(32)`
  prog_steps_block
  prog_ext_call! hNew => newPtr
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜newPtr ≠ 0#64 ∧ newPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit newPtr 32 ∗
          (ptsToU64 keyDescPtr dqDesc keyPtr ∗
           ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length)) ∗
          ptsTo keyPtr dqKey key ∗
          ptsToU64 clPtr dqCl thisPtr ∗
          ptsToU64 thisPtr .full bucketsPtr0 ∗
          ptsToU64 (thisPtr + 8#64) .full bc0 ∗
          ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
          ptsToU32 (thisPtr + 32#64) .full mlf ∗
          CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
          HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
          block newPtr 32 ∗ allocAfterNew) ?_
  refine pure_sepConj_elim_left fun ⟨hNewNe, hNewWrap⟩ => ?_
  rw [ptsToUninit_32_split, ptsToU64_pair_eq_u128]
  -- Step `ldr q0, [keyDescPtr]`, store fields into `[newPtr..newPtr+32]`, and FP load-factor check
  prog_steps_block
  change (ptsToU128 (newPtr + 16#64) .full ((BitVec.ofNat 64 key.length).append keyPtr) ∗
          ptsToU64 newPtr .full 0#64 ∗
          ptsToU64 (newPtr + 8#64) .full (hashFn key) ∗ _) ⊢ _
  -- Split `ptsToU128` at `keyDescPtr` and `newPtr + 16#64` back into `ptsToU64` pairs
  have hPairBack : ∀ (addr : BitVec 64) (dq : Dfrac),
      ptsToU128 addr dq (BitVec.append (BitVec.ofNat 64 key.length) keyPtr) =
        (ptsToU64 addr dq keyPtr ∗ ptsToU64 (addr + 8#64) dq (BitVec.ofNat 64 key.length)) := by
    intro addr dq; exact (ptsToU64_pair_eq_u128 addr dq keyPtr (BitVec.ofNat 64 key.length)).symm
  have hNewAdd24 : newPtr + 16#64 + 8#64 = newPtr + 24#64 := by bv_solve
  rw [hPairBack keyDescPtr dqDesc, hPairBack (newPtr + 16#64) .full, hNewAdd24]
  -- Pack `HashNodeRoFields .full newNode`
  let newNode : HashNodeRo := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩
  have hPackNode :
      (ptsToU64 (newPtr + 8#64) .full (hashFn key) ∗
       ptsToU64 (newPtr + 16#64) .full keyPtr ∗
       ptsToU64 (newPtr + 24#64) .full (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key) ⊢
      HashNodeRoFields .full newNode := by
    change _ ⊢ (⌜newPtr ≠ 0#64 ∧ key.length < 2 ^ 64⌝ ∗
      ptsToU64 (newPtr + 8#64) .full (hashFn key) ∗
      ptsToU64 (newPtr + 16#64) .full keyPtr ∗
      ptsToU64 (newPtr + 24#64) .full (BitVec.ofNat 64 key.length) ∗
      ptsTo keyPtr dqKey key)
    exact pure_sepConj_intro_left ⟨hNewNe, hkeyLen⟩ Entails.rfl
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (newPtr + 8#64) .full (hashFn key) ∗
           ptsToU64 (newPtr + 16#64) .full keyPtr ∗
           ptsToU64 (newPtr + 24#64) .full (BitVec.ofNat 64 key.length) ∗
           ptsTo keyPtr dqKey key) ∗
          (ptsToU64 clPtr dqCl thisPtr ∗
           ptsToU64 keyDescPtr dqDesc keyPtr ∗
           ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
           ptsToU64 thisPtr .full bucketsPtr0 ∗
           ptsToU64 (thisPtr + 8#64) .full bc0 ∗
           ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
           ptsToU32 (thisPtr + 32#64) .full mlf ∗
           CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
           HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
           ptsToU64 newPtr .full 0#64 ∗
           block newPtr 32 ∗ allocAfterNew)) ?_
  refine Entails.trans (sepConj_mono hPackNode Entails.rfl) ?_
  -- Identify the `fcmp` branch condition with `htRehashTrigger nodes.length bc0.toNat mlf`
  have hTruncZext : ∀ x : BitVec 32, (x.zeroExtend 128).truncate 32 = x := by
    intro x; bv_solve
  have hTrigEq :
      (evalFpCmp32 false
        (evalFp2Op32 0#4 mlf (evalIntToFp32_64 true bc0))
        (evalIntToFp32_64 true (BitVec.ofNat 64 nodes.length + 1#64))).n =
      htRehashTrigger nodes.length bc0.toNat mlf := by
    have h := htRehashTrigger_toNat (BitVec.ofNat 64 nodes.length) bc0 mlf
    rw [hSizeNat] at h
    rw [h]
    simp [ConditionHolds]
  simp only [hTruncZext, hTrigEq]
  generalize hTrigDef : htRehashTrigger nodes.length bc0.toNat mlf = needsRehash
  prog_branch
  · -- `needsRehash = true` → B9 (rehash) → B39 (splice)
    rename_i hTrigTrue
    have hTrigT : htRehashTrigger nodes.length bc0.toNat mlf = true := by
      rw [hTrigDef]; exact hTrigTrue
    have ⟨hTargetLe, hNewBcLt⟩ := hRehashBnds hTrigT
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 thisPtr .full bucketsPtr0 ∗
            ptsToU64 (thisPtr + 8#64) .full bc0 ∗
            CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
            HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
            allocAfterNew ∗
            (ptsToU64 clPtr dqCl thisPtr ∗
             ptsToU64 keyDescPtr dqDesc keyPtr ∗
             ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
             ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
             ptsToU32 (thisPtr + 32#64) .full mlf ∗
             ptsToU64 newPtr .full 0#64 ∗
             HashNodeRoFields .full newNode ∗
             block newPtr 32)) ?_
    refine emplaceUnique_rehash_wp P ext cfg onExit ab post tailPost block
      allocAfterNew allocAfterRehash thisPtr (hashFn key) bucketsPtr0 bc0
      (BitVec.ofNat 64 nodes.length) newPtr mlf buckets0 nodes _
      hP3 hP4
      (by rw [hSizeNat]; exact hNextPrime hTrigT)
      (by rw [hSizeNat]; exact hRehash hTrigT)
      hbcLt63 hsent (by rw [hSizeNat]; exact hTargetLe) (by rw [hSizeNat]; exact hNewBcLt) ?_
    intro newBc newBucketsPtr newBuckets hProp hNewBcNe hwfReh
    rw [hSizeNat] at hProp
    -- Unfold `CxxBucketListAt` for `newBc ≠ 0` to expose `PtsToU64Array`
    have hUnfoldBkt : CxxBucketListAt block newBucketsPtr newBc newBuckets =
        (⌜newBuckets.length = newBc.toNat ∧ newBc.toNat < 2 ^ 61 ∧
          (newBc = 0#64 ↔ newBucketsPtr = 0#64)⌝ ∗
         PtsToU64Array newBucketsPtr .full newBuckets ∗ block newBucketsPtr (newBc.toNat * 8)) := by
      unfold CxxBucketListAt; simp [hNewBcNe]
    rw [hUnfoldBkt]
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜newBuckets.length = newBc.toNat ∧ newBc.toNat < 2 ^ 61 ∧
              (newBc = 0#64 ↔ newBucketsPtr = 0#64)⌝ ∗
            (ptsToU64 thisPtr .full newBucketsPtr ∗
             ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
             PtsToU64Array newBucketsPtr .full newBuckets ∗
             HashChainSvOwn .full (thisPtr + 16#64)
               (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) ∗
             ptsToU64 newPtr .full 0#64 ∗
             HashNodeRoFields .full newNode ∗
             (block newBucketsPtr (newBc.toNat * 8) ∗
              ptsToU64 clPtr dqCl thisPtr ∗
              ptsToU64 keyDescPtr dqDesc keyPtr ∗
              ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
              ptsToU64 (thisPtr + 8#64) .full newBc ∗
              ptsToU32 (thisPtr + 32#64) .full mlf ∗
              block newPtr 32 ∗ allocAfterRehash newBc))) ?_
    refine pure_sepConj_elim_left fun ⟨_, hNewLt, hNewIff⟩ => ?_
    refine emplaceUnique_splice_wp P ext cfg onExit ab post tailPost
      thisPtr newBucketsPtr newBc (BitVec.ofNat 64 nodes.length) newBuckets
      (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) newNode _
      hNewBcNe hwfReh ?_
    have hwfFinal := hashBucketsWf_emplaceUnique (newNode := newNode) hNewBcNe hsent hNewNe hwfReh
    have hconsFinal := hashConsistentWith_emplaceUnique (bc := newBc) (newNode := newNode)
      (hashConsistentWith_rehashUnique_sv (targetBc := newBc) hcons0) rfl
    have hRepackBkt :
        (PtsToU64Array newBucketsPtr .full
           (emplaceUniqueBuckets newBc (thisPtr + 16#64) newPtr (hashFn key) newBuckets
             (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) HashNodeRo.hash) ∗
         block newBucketsPtr (newBc.toNat * 8)) ⊢
        CxxBucketListAt block newBucketsPtr newBc
          (emplaceUniqueBuckets newBc (thisPtr + 16#64) newPtr (hashFn key) newBuckets
            (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) HashNodeRo.hash) := by
      unfold CxxBucketListAt; rw [ite_eq_right_iff.mpr (fun h => False.elim (hNewBcNe h))]
      exact pure_sepConj_intro_left ⟨hwfFinal.1, hNewLt, hNewIff⟩ Entails.rfl
    have hPostInst := hPost newPtr newBucketsPtr newBc newBuckets
      hNewNe hNewWrap hNewBcNe (by simp [hTrigT, hProp])
      (by simp [hTrigT]; exact hwfFinal) (by simp [hTrigT]; exact hconsFinal)
    simp only [hTrigT, ite_true] at hPostInst
    dsimp only [newNode] at hPostInst ⊢
    refine Entails.trans (by sep_perm :
        _ ⊢ (PtsToU64Array newBucketsPtr .full
               (emplaceUniqueBuckets newBc (thisPtr + 16#64) newPtr (hashFn key) newBuckets
                 (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) HashNodeRo.hash) ∗
             block newBucketsPtr (newBc.toNat * 8)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hRepackBkt Entails.rfl) ?_
    exact Entails.trans (by sep_perm) hPostInst
  · -- `needsRehash = false` → B39 (splice directly without rehash)
    rename_i hTrigFalse
    have hTrigF : htRehashTrigger nodes.length bc0.toNat mlf = false := by
      rw [hTrigDef]; cases needsRehash <;> simp_all
    have hbc0Ne : bc0 ≠ 0#64 := by
      intro h0
      have ht := hbc0Trig h0
      rw [h0, BitVec.toNat_zero] at hTrigF
      rw [ht] at hTrigF
      exact Bool.noConfusion hTrigF
    rw [hch0 hbc0Ne]
    have hUnfoldBkt : CxxBucketListAt block bucketsPtr0 bc0 buckets0 =
        (⌜buckets0.length = bc0.toNat ∧ bc0.toNat < 2 ^ 61 ∧
          (bc0 = 0#64 ↔ bucketsPtr0 = 0#64)⌝ ∗
         PtsToU64Array bucketsPtr0 .full buckets0 ∗ block bucketsPtr0 (bc0.toNat * 8)) := by
      unfold CxxBucketListAt; simp [hbc0Ne]
    rw [hUnfoldBkt]
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜buckets0.length = bc0.toNat ∧ bc0.toNat < 2 ^ 61 ∧
              (bc0 = 0#64 ↔ bucketsPtr0 = 0#64)⌝ ∗
            (ptsToU64 thisPtr .full bucketsPtr0 ∗
             ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
             PtsToU64Array bucketsPtr0 .full buckets0 ∗
             HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
             ptsToU64 newPtr .full 0#64 ∗
             HashNodeRoFields .full newNode ∗
             (block bucketsPtr0 (bc0.toNat * 8) ∗
              ptsToU64 clPtr dqCl thisPtr ∗
              ptsToU64 keyDescPtr dqDesc keyPtr ∗
              ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
              ptsToU64 (thisPtr + 8#64) .full bc0 ∗
              ptsToU32 (thisPtr + 32#64) .full mlf ∗
              block newPtr 32 ∗ allocAfterNew))) ?_
    refine pure_sepConj_elim_left fun ⟨_, hOldLt, hOldIff⟩ => ?_
    refine emplaceUnique_splice_wp P ext cfg onExit ab post tailPost
      thisPtr bucketsPtr0 bc0 (BitVec.ofNat 64 nodes.length) buckets0 nodes newNode _
      hbc0Ne hwf0 ?_
    have hwfFinal := hashBucketsWf_emplaceUnique (newNode := newNode) hbc0Ne hsent hNewNe hwf0
    have hconsFinal := hashConsistentWith_emplaceUnique (bc := bc0) (newNode := newNode) hcons0 rfl
    have hRepackBkt :
        (PtsToU64Array bucketsPtr0 .full
           (emplaceUniqueBuckets bc0 (thisPtr + 16#64) newPtr (hashFn key) buckets0
             nodes HashNodeRo.hash) ∗
         block bucketsPtr0 (bc0.toNat * 8)) ⊢
        CxxBucketListAt block bucketsPtr0 bc0
          (emplaceUniqueBuckets bc0 (thisPtr + 16#64) newPtr (hashFn key) buckets0
            nodes HashNodeRo.hash) := by
      unfold CxxBucketListAt; rw [ite_eq_right_iff.mpr (fun h => False.elim (hbc0Ne h))]
      exact pure_sepConj_intro_left ⟨hwfFinal.1, hOldLt, hOldIff⟩ Entails.rfl
    have hPostInst := hPost newPtr bucketsPtr0 bc0 buckets0
      hNewNe hNewWrap hbc0Ne (by simp [hTrigF])
      (by simp [hTrigF]; exact hwfFinal) (by simp [hTrigF]; exact hconsFinal)
    simp only [hTrigF, Bool.false_eq_true, ite_false] at hPostInst
    dsimp only [newNode] at hPostInst ⊢
    refine Entails.trans (by sep_perm :
        _ ⊢ (PtsToU64Array bucketsPtr0 .full
               (emplaceUniqueBuckets bc0 (thisPtr + 16#64) newPtr (hashFn key) buckets0
                 nodes HashNodeRo.hash) ∗
             block bucketsPtr0 (bc0.toNat * 8)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hRepackBkt Entails.rfl) ?_
    exact Entails.trans (by sep_perm) hPostInst

/-! ## 3. Entry & Bucket Lookup (`B0..B7`) -/

private theorem hashChainSvOwn_all_ptr_ne (dqRo : Dfrac) (sentinel : BitVec 64)
    (ns : List HashNodeRo) :
    HashChainSvOwn dqRo sentinel ns ⊢
      ⌜∀ n ∈ ns, n.ptr ≠ 0#64⌝ ∗ HashChainSvOwn dqRo sentinel ns := by
  induction ns generalizing sentinel with
  | nil =>
      refine pure_sepConj_intro_left (by simp) Entails.rfl
  | cons n rest ih =>
      rw [hashChainSvOwn_cons]
      have hNodeNe : HashNodeRoFields dqRo n ⊢ ⌜n.ptr ≠ 0#64⌝ ∗ HashNodeRoFields dqRo n := by
        change (⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗ _) ⊢ _
        refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
        exact pure_sepConj_intro_left h1 (pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl)
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hNodeNe (ih n.ptr))) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜n.ptr ≠ 0#64⌝ ∗ ⌜∀ m ∈ rest, m.ptr ≠ 0#64⌝ ∗
              (ptsToU64 sentinel .full n.ptr ∗ HashNodeRoFields dqRo n ∗
               HashChainSvOwn dqRo n.ptr rest)) ?_
      refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h1
      · exact h2 m hm'

/-- `B0..B7` full body proof: loads `(keyPtr, keyLen, thisPtr)`, calls `__hash_memory`, checks
    `bc0 = 0`, computes `constrainHash h bc0`, checks the bucket slot, runs `emplaceUnique_loop_wp`
    when non-empty, and dispatches hit `(foundNode.ptr, 0)` vs miss `emplaceUnique_b8_wp`. -/
private theorem emplaceUnique_body_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hP0 : P.fns 0 = none) (hP1 : P.fns 1 = none) (hP2 : P.fns 2 = none)
    (hP3 : P.fns 3 = none) (hP4 : P.fns 4 = none)
    (hHash : ext.calls 0 1 (hashMemV4Spec hashFn keyPtr dqKey key))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      ext.calls 1 2 (newNodeV4Spec allocPre allocAfterNew block))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      ext.calls 2 3 (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2))
    (hNextPrime :
      nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      ext.calls 3 2 (nextPrimeV4Spec (htRehashTarget nodes.length bc0.toNat mlf)))
    (hRehash :
      nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        ext.calls 4 4 (rehashUniqueV4Spec block allocAfterNew (allocAfterRehash newBc)
          thisPtr bucketsPtr0 bc0 newBc buckets0 .full (nodes.map HashNodeRo.toMeta)))
    (hsent : thisPtr + 16#64 ≠ 0#64)
    (hkeyLen : key.length < 2 ^ 64)
    (hnodesLen : nodes.length < 2 ^ 64)
    (hbc0Empty : bc0 = 0#64 → nodes = [])
    (hbc0Trig : bc0 = 0#64 → htRehashTrigger nodes.length 0 mlf = true)
    (hwf0 : HashBucketsWf bc0 (thisPtr + 16#64) buckets0 nodes HashNodeRo.ptr HashNodeRo.hash)
    (hcons0 : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes)
    (hRehashBnds :
      nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc → newBc.toNat < 2 ^ 61)
    (hPostHit : ∀ foundNode : HashNodeRo,
      nodes.find? (fun n => n.key == key) = some foundNode →
      (ptsToU64 clPtr dqCl thisPtr ∗
       ptsToU64 keyDescPtr dqDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
       ptsTo keyPtr dqKey key ∗
       ptsToU64 thisPtr .full bucketsPtr0 ∗
       ptsToU64 (thisPtr + 8#64) .full bc0 ∗
       ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
       ptsToU32 (thisPtr + 32#64) .full mlf ∗
       CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
       HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
       allocPre) ⊢
        post [.int .w64 foundNode.ptr, .int .w64 0#64])
    (hPostMiss : nodes.find? (fun n => n.key == key) = none →
      ∀ (newPtr bucketsPtr1 bc1 : BitVec 64) (buckets1 : List (BitVec 64)),
      let newNode : HashNodeRo := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩
      let needsRehash := htRehashTrigger nodes.length bc0.toNat mlf
      let preNodes :=
        if needsRehash then rehashUniqueOrderOn HashNodeRo.hash bc1 nodes else nodes
      let newNodes := emplaceUniqueChain bc1 newNode HashNodeRo.hash preNodes
      let newBuckets :=
        emplaceUniqueBuckets bc1 (thisPtr + 16#64) newPtr (hashFn key) buckets1 preNodes
          HashNodeRo.hash
      newPtr ≠ 0#64 → newPtr.toNat + 32 ≤ 2 ^ 64 → bc1 ≠ 0#64 →
      (if needsRehash then htRehashTargetProp nodes.length bc0.toNat mlf bc1
       else bucketsPtr1 = bucketsPtr0 ∧ bc1 = bc0 ∧ buckets1 = buckets0) →
      HashBucketsWf bc1 (thisPtr + 16#64) newBuckets newNodes HashNodeRo.ptr HashNodeRo.hash →
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash newNodes →
      (ptsToU64 clPtr dqCl thisPtr ∗
       ptsToU64 keyDescPtr dqDesc keyPtr ∗
       ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
       ptsToU64 thisPtr .full bucketsPtr1 ∗
       ptsToU64 (thisPtr + 8#64) .full bc1 ∗
       ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length + 1#64) ∗
       ptsToU32 (thisPtr + 32#64) .full mlf ∗
       CxxBucketListAt block bucketsPtr1 bc1 newBuckets ∗
       HashChainSvOwn .full (thisPtr + 16#64) newNodes ∗
       block newPtr 32 ∗
       (if needsRehash then allocAfterRehash bc1 else allocAfterNew)) ⊢
        post [.int .w64 newPtr, .int .w64 1#64]) :
    (ptsToU64 clPtr dqCl thisPtr ∗
     ptsToU64 keyDescPtr dqDesc keyPtr ∗
     ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
     ptsTo keyPtr dqKey key ∗
     ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 0
        [.int .w64 clPtr, .int .w64 keyDescPtr, .int .w64 keyDescPtr] := by
  -- Extract key no-wrap bound and `∀ n ∈ nodes, n.ptr ≠ 0`
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo keyPtr dqKey key ∗ HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
          (ptsToU64 clPtr dqCl thisPtr ∗
           ptsToU64 keyDescPtr dqDesc keyPtr ∗
           ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
           ptsToU64 thisPtr .full bucketsPtr0 ∗
           ptsToU64 (thisPtr + 8#64) .full bc0 ∗
           ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
           ptsToU32 (thisPtr + 32#64) .full mlf ∗
           CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
           allocPre)) ?_
  refine Entails.trans (sepConj_mono (ptsTo_noWrap keyPtr dqKey key)
    (sepConj_mono (hashChainSvOwn_all_ptr_ne .full (thisPtr + 16#64) nodes) Entails.rfl)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜keyPtr.toNat + key.length ≤ 2 ^ 64⌝ ∗ ⌜∀ n ∈ nodes, n.ptr ≠ 0#64⌝ ∗
          (ptsToU64 clPtr dqCl thisPtr ∗
           ptsToU64 keyDescPtr dqDesc keyPtr ∗
           ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
           ptsTo keyPtr dqKey key ∗
           ptsToU64 thisPtr .full bucketsPtr0 ∗
           ptsToU64 (thisPtr + 8#64) .full bc0 ∗
           ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
           ptsToU32 (thisPtr + 32#64) .full mlf ∗
           CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
           HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
           allocPre)) ?_
  refine pure_sepConj_elim_left fun hkWrap => pure_sepConj_elim_left fun hAllPtrNe => ?_
  -- Step `B0` up to `__hash_memory(keyPtr, key.length)`
  prog_steps_block
  prog_ext_call! hHash => hVal
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hhEq => ?_
  subst hhEq
  -- Step rest of `B0` (load `bc0`, test `bc0 = 0`)
  prog_steps_block
  prog_branch
  · -- `bc0 = 0#64` → B4 (`undef ch0`) → B8
    rename_i hbc0Eq
    have hbc0Eq' : bc0 = 0#64 := by simpa [beq_iff_eq] using hbc0Eq
    have hNil : nodes = [] := hbc0Empty hbc0Eq'
    have hNone : nodes.find? (fun n => n.key == key) = none := by rw [hNil]; rfl
    prog_steps_block
    rename_i chVal hchTy
    cases chVal with
    | bool _ => cases hchTy
    | v128 _ => cases hchTy
    | int w chUndef =>
        cases hchTy
        exact Entails.trans (by sep_perm)
          (emplaceUnique_b8_wp P ext cfg onExit ab post tailPost hashFn block
            allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
            dqCl dqDesc dqKey key bucketsPtr0 bc0 chUndef mlf buckets0 nodes
            hP1 hP3 hP4 (hNew hNone) (hNextPrime hNone) (hRehash hNone)
            hsent hkeyLen hnodesLen hbc0Trig (fun hne => False.elim (hne hbc0Eq'))
            hwf0 hcons0 (hRehashBnds hNone) (hPostMiss hNone))
  · -- `bc0 ≠ 0#64` → B1..B5 (compute `constrainHash (hashFn key) bc0`) → B6
    rename_i hbc0Ne
    have hbc0Ne' : bc0 ≠ 0#64 := by simpa [beq_iff_eq] using hbc0Ne
    let ch := constrainHash (hashFn key) bc0
    -- Helper for `B6` given `ch = constrainHash (hashFn key) bc0`
    have hB6 :
        (ptsToU64 clPtr dqCl thisPtr ∗
         ptsToU64 keyDescPtr dqDesc keyPtr ∗
         ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
         ptsTo keyPtr dqKey key ∗
         ptsToU64 thisPtr .full bucketsPtr0 ∗
         ptsToU64 (thisPtr + 8#64) .full bc0 ∗
         ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
         ptsToU32 (thisPtr + 32#64) .full mlf ∗
         CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
         HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
         allocPre) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 6
            [.int .w64 thisPtr, .int .w64 (hashFn key), .int .w64 keyDescPtr,
             .int .w64 bc0, .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
             .int .w64 ch, .int .w64 (bc0 - 1#64)] := by
      have hchLt : ch.toNat < bc0.toNat := constrainHash_toNat_lt hbc0Ne'
      have hBktLen : buckets0.length = bc0.toNat := hwf0.1
      have hchLtLen : ch.toNat < buckets0.length := by omega
      -- Open `CxxBucketListAt` and focus `buckets0[ch.toNat]`
      have hOpenBkt :
          CxxBucketListAt block bucketsPtr0 bc0 buckets0 ⊢
            ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) ∗
            (ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) -∗
              CxxBucketListAt block bucketsPtr0 bc0 buckets0) := by
        unfold CxxBucketListAt
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hbc0Ne' h))]
        refine pure_sepConj_elim_left fun hMeta => ?_
        have hAddrEq : bucketsPtr0 + (ch <<< 3#64) =
            bucketsPtr0 + BitVec.ofNat 64 (8 * ch.toNat) :=
          bv64_add_shl3_eq bucketsPtr0 ch
        have hGetEq : buckets0[ch.toNat]'hchLtLen = buckets0.getD ch.toNat 0#64 := by
          simp [List.getD, hchLtLen]
        have hSetSelf : buckets0.set ch.toNat (buckets0.getD ch.toNat 0#64) = buckets0 := by
          rw [← hGetEq]; simp
        have hFoc := PtsToArray_focus_rw (dq := .full) (stride := 8) (encode := leBytes64)
          (base := bucketsPtr0) (xs := buckets0) (i := ch.toNat) (addr := bucketsPtr0 + (ch <<< 3#64))
          hchLtLen hAddrEq
        change PtsToU64Array bucketsPtr0 .full buckets0 ⊢
            ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0[ch.toNat]'hchLtLen) ∗
            (∀ₛ v', ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full v' -∗
              PtsToU64Array bucketsPtr0 .full (buckets0.set ch.toNat v')) at hFoc
        rw [hGetEq] at hFoc
        have hFocRead :
            PtsToU64Array bucketsPtr0 .full buckets0 ⊢
              ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) ∗
              (ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) -∗
                PtsToU64Array bucketsPtr0 .full buckets0) := by
          refine Entails.trans hFoc (sepConj_mono Entails.rfl ?_)
          refine Entails.trans (sepForall_elim _ (buckets0.getD ch.toNat 0#64)) ?_
          rw [hSetSelf]; exact Entails.rfl
        refine Entails.trans (sepConj_mono hFocRead Entails.rfl) ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) ∗
                ((ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) -∗
                    PtsToU64Array bucketsPtr0 .full buckets0) ∗
                  block bucketsPtr0 (bc0.toNat * 8))) ?_
        refine sepConj_mono Entails.rfl (sepImp_intro ?_)
        refine pure_sepConj_intro_left hMeta ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) -∗
                    PtsToU64Array bucketsPtr0 .full buckets0) ∗
                 ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64)) ∗
                block bucketsPtr0 (bc0.toNat * 8)) ?_
        exact sepConj_mono (sepImp_elim Entails.rfl) Entails.rfl
      refine Entails.trans (by sep_perm : _ ⊢ CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗ _) ?_
      refine Entails.trans (sepConj_mono hOpenBkt Entails.rfl) ?_
      -- Step `B6`: load `bucketsPtr0`, load `bptr0 = buckets0[ch]`, branch on `bptr0 = 0`
      prog_steps_block
      -- Close `CxxBucketListAt` right away!
      refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64) -∗
                 CxxBucketListAt block bucketsPtr0 bc0 buckets0) ∗
               ptsToU64 (bucketsPtr0 + (ch <<< 3#64)) .full (buckets0.getD ch.toNat 0#64)) ∗ _) ?_
      refine Entails.trans (sepConj_mono (sepImp_elim Entails.rfl) Entails.rfl) ?_
      prog_branch
      · -- `bptr0 = 0#64` (empty bucket) → B8 (key guaranteed absent!)
        rename_i hb0
        have hb0' : buckets0.getD ch.toNat 0#64 = 0#64 := by simpa [beq_iff_eq] using hb0
        have hNoMatch : ∀ n ∈ nodes, (constrainHash n.hash bc0).toNat ≠ ch.toNat :=
          (hwf0.2 ch.toNat hchLt).1 hb0'
        have hNone : nodes.find? (fun n => n.key == key) = none := by
          cases hF : nodes.find? (fun n => n.key == key) with
          | none => rfl
          | some n =>
              have hMem : n ∈ nodes := List.mem_of_find?_eq_some hF
              have hKeyEq : n.key = key := by simpa [beq_iff_eq] using List.find?_some hF
              have hHashEq : n.hash = hashFn key := by rw [hcons0 n hMem, hKeyEq]
              exact False.elim (hNoMatch n hMem (by rw [hHashEq]))
        exact Entails.trans (by sep_perm)
          (emplaceUnique_b8_wp P ext cfg onExit ab post tailPost hashFn block
            allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
            dqCl dqDesc dqKey key bucketsPtr0 bc0 ch mlf buckets0 nodes
            hP1 hP3 hP4 (hNew hNone) (hNextPrime hNone) (hRehash hNone)
            hsent hkeyLen hnodesLen hbc0Trig (fun _ => rfl)
            hwf0 hcons0 (hRehashBnds hNone) (hPostMiss hNone))
      · -- `bptr0 ≠ 0#64` → B7: focus chain at `bptr0`, load `head0`, enter loop `B14`
        rename_i hbNe
        have hbNe' : buckets0.getD ch.toNat 0#64 ≠ 0#64 := by simpa [beq_iff_eq] using hbNe
        rcases (hwf0.2 ch.toNat hchLt).2 hbNe' with
          ⟨pre, mid, suf, hSplit, hmidNe, hmid, hps, hlast⟩
        have hMidSufNe : mid ++ suf ≠ [] := by
          intro h; apply hmidNe; exact (List.append_eq_nil_iff.mp h).1
        -- Connect `hashChainFindRo bc0 (hashFn key) key (mid ++ suf)` to `nodes.find?`
        have hFindEq :
            hashChainFindRo bc0 (hashFn key) key (mid ++ suf) =
              ((nodes.find? (fun n => n.key == key)).map HashNodeRo.ptr).getD 0#64 := by
          rw [hSplit]
          refine hashChainFindRo_eq_find? ?_ ?_ ?_ ?_
          · intro n hn hkeq
            rw [← hSplit] at hn
            rw [hcons0 n hn, hkeq]
          · intro n hn hEq
            exact hps n (List.mem_append_left _ hn) (congrArg BitVec.toNat hEq)
          · intro n hn
            exact BitVec.eq_of_toNat_eq (hmid n hn)
          · intro n hn hEq
            exact hps n (List.mem_append_right _ hn) (congrArg BitVec.toNat hEq)
        -- Focus `HashChainSvOwn` at `pre ++ (mid ++ suf)`
        have hSplitAssoc : nodes = pre ++ (mid ++ suf) := by
          rw [hSplit, List.append_assoc]
        rw [hSplitAssoc]
        refine Entails.trans (by sep_perm :
            _ ⊢ HashChainSvOwn .full (thisPtr + 16#64) (pre ++ (mid ++ suf)) ∗ _) ?_
        refine Entails.trans (sepConj_mono
          (hashChainSvOwn_to_ro_focus .full (thisPtr + 16#64) pre (mid ++ suf)) Entails.rfl) ?_
        rw [← hlast]
        -- Extract `head0 ≠ 0#64` from `mid ++ suf ≠ []`
        cases hMS : mid ++ suf with
        | nil => exact False.elim (hMidSufNe hMS)
        | cons m0 ms =>
            have hGetHeadNe :
                HashChainRo .full .full (hashHeadPtr HashNodeRo.ptr (m0 :: ms)) (m0 :: ms) ⊢
                  ⌜m0.ptr ≠ 0#64⌝ ∗
                  HashChainRo .full .full (hashHeadPtr HashNodeRo.ptr (m0 :: ms)) (m0 :: ms) := by
              rw [hashHeadPtr_cons, hashChainRo_cons]
              have hu : HashNodeRoFields .full m0 =
                  (⌜m0.ptr ≠ 0#64 ∧ m0.key.length < 2 ^ 64⌝ ∗
                   ptsToU64 (m0.ptr + 8#64) .full m0.hash ∗
                   ptsToU64 (m0.ptr + 16#64) .full m0.keyPtr ∗
                   ptsToU64 (m0.ptr + 24#64) .full (BitVec.ofNat 64 m0.key.length) ∗
                   ptsTo m0.keyPtr m0.dqKey m0.key) := rfl
              rw [hu]
              refine Entails.trans (by sep_perm :
                  _ ⊢ ⌜m0.ptr ≠ 0#64 ∧ m0.key.length < 2 ^ 64⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
              refine pure_sepConj_intro_left h1 ?_
              refine Entails.trans (pure_sepConj_intro_left
                (φ := m0.ptr ≠ 0#64 ∧ m0.key.length < 2 ^ 64) ⟨h1, h2⟩ Entails.rfl) ?_
              sep_perm
            refine Entails.trans (by sep_perm :
                _ ⊢ HashChainRo .full .full (hashHeadPtr HashNodeRo.ptr (m0 :: ms)) (m0 :: ms) ∗
                    ptsToU64 (buckets0.getD ch.toNat 0#64) .full
                      (hashHeadPtr HashNodeRo.ptr (m0 :: ms)) ∗ _) ?_
            refine Entails.trans (sepConj_mono hGetHeadNe Entails.rfl) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hm0Ne => ?_
            rw [hashHeadPtr_cons]
            -- Step `B7`: load `m0.ptr ≠ 0#64`, branch to `B14` (`prog_branch` auto-prunes B8)
            prog_steps_block
            prog_branch
            -- Helper to close the `HashChainSvOwn` focus wand back to `nodes`
            let closeWand :=
              (ptsToU64 (buckets0.getD ch.toNat 0#64) .full m0.ptr ∗
                HashChainRo .full .full m0.ptr (m0 :: ms)) -∗
              HashChainSvOwn .full (thisPtr + 16#64) (pre ++ (m0 :: ms))
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo keyPtr dqKey key ∗
                    HashChainRo .full .full m0.ptr (m0 :: ms) ∗
                    (ptsToU64 (buckets0.getD ch.toNat 0#64) .full m0.ptr ∗
                     closeWand ∗
                     ptsToU64 clPtr dqCl thisPtr ∗
                     ptsToU64 keyDescPtr dqDesc keyPtr ∗
                     ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
                     ptsToU64 thisPtr .full bucketsPtr0 ∗
                     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
                     ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 (pre ++ (m0 :: ms)).length) ∗
                     ptsToU32 (thisPtr + 32#64) .full mlf ∗
                     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
                     allocPre)) ?_
            refine emplaceUnique_loop_wp P ext cfg onExit ab post tailPost
              thisPtr (hashFn key) keyDescPtr bc0 keyPtr dqKey key hP2 hBcmp
              hbc0Ne' hkeyLen (m0 :: ms) m0.ptr _ (List.cons_ne_nil _ _) ?_ ?_
            · -- Hit (`hashChainFindRo ≠ 0`)
              intro hFindNe
              rw [hMS] at hFindEq
              cases hF : nodes.find? (fun n => n.key == key) with
              | none =>
                  rw [hF] at hFindEq
                  exact False.elim (hFindNe hFindEq)
              | some foundNode =>
                  rw [hF] at hFindEq
                  simp only [Option.map_some, Option.getD_some] at hFindEq
                  rw [hFindEq]
                  refine Entails.trans (by sep_perm :
                      _ ⊢ (closeWand ∗
                           (ptsToU64 (buckets0.getD ch.toNat 0#64) .full m0.ptr ∗
                            HashChainRo .full .full m0.ptr (m0 :: ms))) ∗ _) ?_
                  refine Entails.trans (sepConj_mono (sepImp_elim Entails.rfl) Entails.rfl) ?_
                  rw [← hMS, ← hSplitAssoc]
                  exact Entails.trans (by sep_perm) (hPostHit foundNode hF)
            · -- Miss (`hashChainFindRo = 0`) → close wand and jump to `B8`
              intro hFind0
              rw [hMS] at hFindEq
              have hNone : nodes.find? (fun n => n.key == key) = none := by
                cases hF : nodes.find? (fun n => n.key == key) with
                | none => rfl
                | some foundNode =>
                    rw [hF] at hFindEq
                    simp only [Option.map_some, Option.getD_some] at hFindEq
                    have hIn : foundNode ∈ nodes := List.mem_of_find?_eq_some hF
                    exact False.elim (hAllPtrNe foundNode hIn (by rw [← hFindEq, hFind0]))
              refine Entails.trans (by sep_perm :
                  _ ⊢ (closeWand ∗
                       (ptsToU64 (buckets0.getD ch.toNat 0#64) .full m0.ptr ∗
                        HashChainRo .full .full m0.ptr (m0 :: ms))) ∗ _) ?_
              refine Entails.trans (sepConj_mono (sepImp_elim Entails.rfl) Entails.rfl) ?_
              rw [← hMS, ← hSplitAssoc]
              exact Entails.trans (by sep_perm)
                (emplaceUnique_b8_wp P ext cfg onExit ab post tailPost hashFn block
                  allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
                  dqCl dqDesc dqKey key bucketsPtr0 bc0 ch mlf buckets0 nodes
                  hP1 hP3 hP4 (hNew hNone) (hNextPrime hNone) (hRehash hNone)
                  hsent hkeyLen hnodesLen hbc0Trig (fun _ => rfl)
                  hwf0 hcons0 (hRehashBnds hNone) (hPostMiss hNone))
    -- Compute `constrainHash (hashFn key) bc0` in `B1..B5` → `B6`
    prog_steps_block
    prog_branch
    · -- Power-of-2 → B5 → B6
      rename_i hpow
      have hpow' : (bc0 &&& (bc0 - 1#64)) = 0#64 := by simpa [beq_iff_eq] using hpow
      have hEq : (bc0 - 1#64) &&& hashFn key = ch := by
        rw [BitVec.and_comm]; exact (Pure.constrainHash_eq_and hpow').symm
      prog_steps_block
      rw [hEq]
      exact Entails.trans (by sep_perm) hB6
    · -- Non-power-of-2 → B2
      rename_i hnpow
      have hnpow' : (bc0 &&& (bc0 - 1#64)) ≠ 0#64 := by simpa [beq_iff_eq] using hnpow
      prog_steps_block
      prog_branch
      · -- `hashFn key < bc0` → B6
        rename_i hlt
        have hlt' : hashFn key < bc0 := by simpa [BitVec.ult_iff_lt] using hlt
        have hEq : hashFn key = ch := (Pure.constrainHash_eq_self hnpow' hlt').symm
        have hArg := congrArg (fun x =>
            ([.int .w64 thisPtr, .int .w64 (hashFn key), .int .w64 keyDescPtr,
              .int .w64 bc0, .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
              .int .w64 x, .int .w64 (bc0 - 1#64)] : List Val)) hEq
        rw [hArg]
        exact Entails.trans (by sep_perm) hB6
      · -- `¬ hashFn key < bc0` → B3 → B6
        rename_i hnlt
        have hnlt' : ¬ hashFn key < bc0 := by simpa [BitVec.ult_iff_lt] using hnlt
        have hEq : hashFn key - (hashFn key / bc0) * bc0 = ch :=
          (Pure.constrainHash_eq_msub hnpow' hnlt').symm
        prog_steps_block
        have hmsub : hashFn key - evalBinOp BinOp.udiv W.w64 (hashFn key) bc0 * bc0 = ch := by
          rw [evalBinOp_udiv64 hbc0Ne']; exact hEq
        rw [hmsub]
        exact Entails.trans (by sep_perm) hB6

/-! ## 4. V5 `Arm64ProgLinked` Bridge & All Public Theorems -/

/-- Lift an `AbiCallOk` proof into `FnSpecAt` for a `mkV4GprSpec` V4 call spec. -/
private theorem fnSpecAt_mkV4GprSpec_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {ccId : CallConvId} {nArgs nRets sn : Nat}
    {cc : CallConv Arm64Loc} {sig : CallSig} {abi : AbiSpec}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hSig : callConvToCallSig? cc sn .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abi.stackNeed ≤ sn)
    (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hPre : ∀ rb : MachineRegs,
      matchGprList nArgs (readCallConvArgs cc rb) preFn ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abi.post rb rb' ⊢
        matchGprList nArgs (readCallConvArgs cc rb) fun xs =>
          matchGprList nRets (readCallConvRets cc rb') (postFn xs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig (mkV4GprSpec ccId nArgs nRets preFn postFn)) := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx
    (V4CallSpec.toAbiSpec cc sn (mkV4GprSpec ccId nArgs nRets preFn postFn)) sig.flavor
  rw [hFlav]
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec, mkV4GprSpec] at hcap ⊢
  have hcap' : abi.stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.conseq ?_ ?_ (hOk rb cap hsp hcap')
  · exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hPre rb)))
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hPost rb rb'))))

/-- Core canonical-atom theorem over `hashTableEmplaceUniqueSetSvCanonAtom` with live veneers. -/
private theorem libcxx_hashTable_emplaceUnique_setSv_canon_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded hashTableEmplaceUniqueSetSvCanonAtom pl)
    (hVenLive : ctx ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded
      hashTableEmplaceUniqueSetSvCanonAtom pl)
    (hNonWeak : pl.undefWeak stdHashTableDoRehashUniqueSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (hashEmplaceNewNodeSpec allocPre allocAfterNew block newStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr stdHashTableDoRehashUniqueSym) ctx
          (hashEmplaceRehashUniqueSpec block allocAfterNew (allocAfterRehash newBc)
            thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta) rehashStack)) :
    AbiCallOk onExit (pl.atomAddr canonHashTableEmplaceUniqueSetSvId) ctx
      (hashTableEmplaceUniqueSetSvSpec hashFn block allocPre allocAfterNew allocAfterRehash
        clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
        hashStack newStack bcmpStack nextPrimeStack rehashStack) := by
  let found := nodes.find? (fun n => n.key == key)
  let maxCallee := Nat.max hashStack
    (Nat.max newStack (Nat.max bcmpStack (Nat.max nextPrimeStack rehashStack)))
  let stackOf : SymId → Nat
    | 0 => hashStack
    | 1 => newStack
    | 2 => bcmpStack
    | 3 => nextPrimeStack
    | 4 => rehashStack
    | _ => 96 + maxCallee
  let P : MidProg :=
    MidProg.add MidProg.empty 5
      { fn := hashTableEmplaceUniqueSetSv_l2, cc := 0,
        abPred := FrameChunksAbLayout hashTableEmplaceUniqueSetSv_hints.frameSize
          hashTableEmplaceUniqueSetSv_hints.chunks }
  let ext : Arm64EnvCtx := {
    symAddr := fun
      | 0 => pl.symAddr "_ZNSt3__113__hash_memoryEPKvm"
      | 1 => pl.symAddr "_Znwm"
      | 2 => pl.symAddr "bcmp"
      | 3 => pl.symAddr "_ZNSt3__112__next_primeEm"
      | 4 => pl.symAddr stdHashTableDoRehashUniqueSym
      | _ => pl.atomAddr canonHashTableEmplaceUniqueSetSvId
    calls := fun s cId sp =>
      match s, cId with
      | 0, 1 => sp = hashMemV4Spec hashFn keyPtr dqKey key
      | 1, 2 => found = none ∧ sp = newNodeV4Spec allocPre allocAfterNew block
      | 2, 3 => ∃ p1 p2 dq1 dq2 bs1 bs2, sp = bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2
      | 3, 2 => found = none ∧ htRehashTrigger nodes.length bc0.toNat mlf = true ∧
          (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 ∧
          ((htRehashTarget nodes.length bc0.toNat mlf) &&&
            ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 ∧
          sp = nextPrimeV4Spec (htRehashTarget nodes.length bc0.toNat mlf)
      | 4, 4 => found = none ∧ htRehashTrigger nodes.length bc0.toNat mlf = true ∧
          ∃ newBc, htRehashTargetProp nodes.length bc0.toNat mlf newBc ∧
            sp = rehashUniqueV4Spec block allocAfterNew (allocAfterRehash newBc)
              thisPtr bucketsPtr0 bc0 newBc buckets0 .full (nodes.map HashNodeRo.toMeta)
      | _, _ => False
    callsInd := fun _ _ _ => False
    callConvs := hashTableEmplaceUniqueSetSv_ccTable
  }
  have hExtSound :
      ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
        (spec : V4CallSpec SepProp),
        P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
        callConvToCallSig? cc (stackOf sym) .sysv = some sig →
        ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) := by
    intro sym ccId cc sig spec _ hCall hLk hSig
    match sym, ccId with
    | 0, 1 =>
        dsimp only [ext] at hCall hLk ⊢; subst hCall
        have hCc : cc = aapcs64CallConv 2 1 0 0 false := by
          have : hashTableEmplaceUniqueSetSv_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := rfl
          rw [this] at hLk; exact (Option.some.inj hLk).symm
        subst hCc
        have hSigEq : sig = CallSig.c 2 1 (stackOf 0) .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) (stackOf 0) .sysv =
              some (CallSig.c 2 1 (stackOf 0) .sysv) := rfl
          rw [this] at hSig; exact (Option.some.inj hSig).symm
        refine fnSpecAt_mkV4GprSpec_of_abiCallOk hSig (by rw [hSigEq]; rfl) (Nat.le_refl _) hHash
          (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [aapcs64CallConv, readCallConvArgs, matchGprList, hashMemoryAbiSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hwrap, hlen⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hwrap, hlen⟩ Entails.rfl
        · dsimp only [aapcs64CallConv, readCallConvArgs, readCallConvRets, matchGprList, hashMemoryAbiSpec]
          exact Entails.rfl
    | 1, 2 =>
        dsimp only [ext] at hCall hLk ⊢
        rcases hCall with ⟨hNone, rfl⟩
        have hCc : cc = aapcs64CallConv 1 1 0 0 false := by
          have : hashTableEmplaceUniqueSetSv_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := rfl
          rw [this] at hLk; exact (Option.some.inj hLk).symm
        subst hCc
        have hSigEq : sig = CallSig.c 1 1 (stackOf 1) .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (stackOf 1) .sysv =
              some (CallSig.c 1 1 (stackOf 1) .sysv) := rfl
          rw [this] at hSig; exact (Option.some.inj hSig).symm
        refine fnSpecAt_mkV4GprSpec_of_abiCallOk hSig (by rw [hSigEq]; rfl) (Nat.le_refl _)
          (hNew hNone) (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [aapcs64CallConv, readCallConvArgs, matchGprList, hashEmplaceNewNodeSpec, hashRehashNewSpec]
          refine pure_sepConj_elim_left fun hxs => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left hxs Entails.rfl
        · dsimp only [aapcs64CallConv, readCallConvArgs, readCallConvRets, matchGprList,
            hashEmplaceNewNodeSpec, hashRehashNewSpec]
          exact Entails.rfl
    | 2, 3 =>
        dsimp only [ext] at hCall hLk ⊢
        rcases hCall with ⟨p1, p2, dq1, dq2, bs1, bs2, rfl⟩
        have hCc : cc = aapcs64CallConv 3 1 0 0 false := by
          have : hashTableEmplaceUniqueSetSv_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := rfl
          rw [this] at hLk; exact (Option.some.inj hLk).symm
        subst hCc
        have hSigEq : sig = CallSig.c 3 1 (stackOf 2) .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 2) .sysv =
              some (CallSig.c 3 1 (stackOf 2) .sysv) := rfl
          rw [this] at hSig; exact (Option.some.inj hSig).symm
        refine fnSpecAt_mkV4GprSpec_of_abiCallOk hSig (by rw [hSigEq]; rfl) (Nat.le_refl _)
          (hBcmp p1 p2 dq1 dq2 bs1 bs2) (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [aapcs64CallConv, readCallConvArgs, matchGprList, bcmpAbiSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hlenEq, hlen, hw1, hw2⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          have hx2 : (rb.readGpr 2#5).toNat = bs1.length := by
            rw [hxs.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2.1, hx2, hlenEq, hw1, hw2⟩ Entails.rfl
        · dsimp only [aapcs64CallConv, readCallConvArgs, readCallConvRets, matchGprList, bcmpAbiSpec]
          exact Entails.rfl
    | 3, 2 =>
        dsimp only [ext] at hCall hLk ⊢
        rcases hCall with ⟨hNone, hTrig, hNe1, hNPow2, rfl⟩
        have hCc : cc = aapcs64CallConv 1 1 0 0 false := by
          have : hashTableEmplaceUniqueSetSv_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := rfl
          rw [this] at hLk; exact (Option.some.inj hLk).symm
        subst hCc
        have hSigEq : sig = CallSig.c 1 1 (stackOf 3) .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (stackOf 3) .sysv =
              some (CallSig.c 1 1 (stackOf 3) .sysv) := rfl
          rw [this] at hSig; exact (Option.some.inj hSig).symm
        refine fnSpecAt_mkV4GprSpec_of_abiCallOk hSig (by rw [hSigEq]; rfl) (Nat.le_refl _)
          (hNextPrime hNone hTrig hNe1 hNPow2) (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [aapcs64CallConv, readCallConvArgs, matchGprList, hashEmplaceNextPrimeSpec]
          refine pure_elim fun ⟨hxs, hle⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_intro ⟨hle, hxs⟩
        · dsimp only [aapcs64CallConv, readCallConvArgs, readCallConvRets, matchGprList,
            hashEmplaceNextPrimeSpec]
          exact Entails.rfl
    | 4, 4 =>
        dsimp only [ext] at hCall hLk ⊢
        rcases hCall with ⟨hNone, hTrig, newBc, hProp, rfl⟩
        have hCc : cc = aapcs64CallConv 2 0 0 0 false := by
          have : hashTableEmplaceUniqueSetSv_ccTable.lookup 4 = some (aapcs64CallConv 2 0 0 0 false) := rfl
          rw [this] at hLk; exact (Option.some.inj hLk).symm
        subst hCc
        have hSigEq : sig = CallSig.c 2 0 (stackOf 4) .sysv := by
          have : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 4) .sysv =
              some (CallSig.c 2 0 (stackOf 4) .sysv) := rfl
          rw [this] at hSig; exact (Option.some.inj hSig).symm
        refine fnSpecAt_mkV4GprSpec_of_abiCallOk hSig (by rw [hSigEq]; rfl) (Nat.le_refl _)
          (hRehash hNone hTrig newBc hProp) (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [aapcs64CallConv, readCallConvArgs, matchGprList, hashEmplaceRehashUniqueSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hne, hlt, hsent⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hne, hlt, hsent⟩ Entails.rfl
        · dsimp only [aapcs64CallConv, readCallConvArgs, readCallConvRets, matchGprList,
            hashEmplaceRehashUniqueSpec]
          exact Entails.rfl
    | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5
    | 1, 0 | 1, 1 | 1, 3 | 1, 4 | 1, _ + 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, _ + 5
    | 3, 0 | 3, 1 | 3, 3 | 3, 4 | 3, _ + 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, _ + 5
    | _ + 5, _ => exact False.elim hCall
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := {
    extSound := hExtSound
    fnLower := fun sym mf cc envCtx hF hLk hSym hInd hCC hEnvCalls => by
      have hSymEq : sym = 5 := by
        dsimp only [P, MidProg.add] at hF
        by_cases h5 : sym = 5
        · exact h5
        · simp [h5] at hF
      subst hSymEq
      have hMf : mf = MidFn.mk hashTableEmplaceUniqueSetSv_l2 0
          (FrameChunksAbLayout hashTableEmplaceUniqueSetSv_hints.frameSize
            hashTableEmplaceUniqueSetSv_hints.chunks) := by
        dsimp only [P, MidProg.add] at hF
        simp only [ite_true, Option.some.injEq] at hF
        exact hF.symm
      subst hMf
      have hCc : cc = hashTableEmplaceUniqueSetSv_cc := by
        have : hashTableEmplaceUniqueSetSv_ccTable.lookup 0 = some hashTableEmplaceUniqueSetSv_cc := rfl
        rw [this] at hLk; exact (Option.some.inj hLk).symm
      subst hCc
      have hVenAtom : ctx ⊢ AtomLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom
          hashTableEmplaceUniqueSetSv_hints pl :=
        Entails.trans hVenLive (hashTableEmplaceUniqueSetSv_atomLiveVeneersLoaded pl)
      have hStackLe : ∀ d ∈ hashTableEmplaceUniqueSetSv_hints.callees, stackOf d.sym ≤ maxCallee := by
        intro d hd
        simp only [hashTableEmplaceUniqueSetSv_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        · exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
        · exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
        · exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
      exact hashTableEmplaceUniqueSetSv_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        maxCallee (fun d => stackOf d.sym) hCode hVenAtom hStackLe fun desc calleeCc sig spec hMem hCLk hCSig hECall => by
          simp only [hashTableEmplaceUniqueSetSv_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, by
              simpa [ext, LinkPlacement.resolveTarget] using
                hEnvCalls 0 1 calleeCc sig spec hCLk hCSig hECall⟩
          · exact ⟨rfl, by
              simpa [ext, LinkPlacement.resolveTarget] using
                hEnvCalls 1 2 calleeCc sig spec hCLk hCSig hECall⟩
          · exact ⟨rfl, by
              simpa [ext, LinkPlacement.resolveTarget] using
                hEnvCalls 2 3 calleeCc sig spec hCLk hCSig hECall⟩
          · exact ⟨rfl, by
              simpa [ext, LinkPlacement.resolveTarget] using
                hEnvCalls 3 2 calleeCc sig spec hCLk hCSig hECall⟩
          · exact ⟨by simpa [LinkPlacement.isUndefWeakTarget, stdHashTableDoRehashUniqueSym] using hNonWeak, by
              simpa [ext, LinkPlacement.resolveTarget, stdHashTableDoRehashUniqueSym] using
                hEnvCalls 4 4 calleeCc sig spec hCLk hCSig hECall⟩
  }
  let entrySpec := mkV4GprSpec 0 3 2
    (fun xs =>
      ⌜xs = [clPtr, keyDescPtr, keyDescPtr] ∧
        thisPtr + 16#64 ≠ 0#64 ∧
        key.length < 2 ^ 64 ∧
        nodes.length < 2 ^ 64 ∧
        (bc0 = 0#64 → nodes = []) ∧
        (bc0 = 0#64 → htRehashTrigger nodes.length 0 mlf = true) ∧
        HashBucketsWf bc0 (thisPtr + 16#64) buckets0 nodes HashNodeRo.ptr HashNodeRo.hash ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes ∧
        (found = none → htRehashTrigger nodes.length bc0.toNat mlf = true →
          (htRehashTarget nodes.length bc0.toNat mlf).toNat ≤ MAX_U64_PRIME ∧
          ∀ newBc : BitVec 64,
            htRehashTargetProp nodes.length bc0.toNat mlf newBc → newBc.toNat < 2 ^ 61)⌝ ∗
      ptsToU64 clPtr dqCl thisPtr ∗
      ptsToU64 keyDescPtr dqDesc keyPtr ∗
      ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
      ptsTo keyPtr dqKey key ∗
      ptsToU64 thisPtr .full bucketsPtr0 ∗
      ptsToU64 (thisPtr + 8#64) .full bc0 ∗
      ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
      ptsToU32 (thisPtr + 32#64) .full mlf ∗
      CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
      HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
      allocPre)
    (fun _ rs =>
      match rs with
      | [r0, r1] =>
        match found with
        | some foundNode =>
          ⌜r0 = foundNode.ptr ∧ r1 = 0#64⌝ ∗
          ptsToU64 clPtr dqCl thisPtr ∗
          ptsToU64 keyDescPtr dqDesc keyPtr ∗
          ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
          ptsTo keyPtr dqKey key ∗
          ptsToU64 thisPtr .full bucketsPtr0 ∗
          ptsToU64 (thisPtr + 8#64) .full bc0 ∗
          ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
          ptsToU32 (thisPtr + 32#64) .full mlf ∗
          CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
          HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
          allocPre
        | none =>
          let newPtr := r0
          let newNode : HashNodeRo := ⟨newPtr, hashFn key, keyPtr, key, dqKey⟩
          let needsRehash := htRehashTrigger nodes.length bc0.toNat mlf
          ∃ₛ (bucketsPtr1 bc1 : BitVec 64) (buckets1 : List (BitVec 64)),
            let preNodes :=
              if needsRehash then rehashUniqueOrderOn HashNodeRo.hash bc1 nodes else nodes
            let newNodes := emplaceUniqueChain bc1 newNode HashNodeRo.hash preNodes
            let newBuckets :=
              emplaceUniqueBuckets bc1 (thisPtr + 16#64) newPtr (hashFn key) buckets1 preNodes
                HashNodeRo.hash
            ⌜r1 = 1#64 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat + 32 ≤ 2 ^ 64 ∧
              bc1 ≠ 0#64 ∧
              (if needsRehash then htRehashTargetProp nodes.length bc0.toNat mlf bc1
               else bucketsPtr1 = bucketsPtr0 ∧ bc1 = bc0 ∧ buckets1 = buckets0) ∧
              HashBucketsWf bc1 (thisPtr + 16#64) newBuckets newNodes
                HashNodeRo.ptr HashNodeRo.hash ∧
              HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash newNodes⌝ ∗
            ptsToU64 clPtr dqCl thisPtr ∗
            ptsToU64 keyDescPtr dqDesc keyPtr ∗
            ptsToU64 (keyDescPtr + 8#64) dqDesc (BitVec.ofNat 64 key.length) ∗
            ptsToU64 thisPtr .full bucketsPtr1 ∗
            ptsToU64 (thisPtr + 8#64) .full bc1 ∗
            ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length + 1#64) ∗
            ptsToU32 (thisPtr + 32#64) .full mlf ∗
            CxxBucketListAt block bucketsPtr1 bc1 newBuckets ∗
            HashChainSvOwn .full (thisPtr + 16#64) newNodes ∗
            block newPtr 32 ∗
            (if needsRehash then allocAfterRehash bc1 else allocAfterNew)
      | _ => ⌜False⌝)
  have hAbiV4 : AbiCallOk onExit (ext.symAddr 5) ctx
      (V4CallSpec.toAbiSpec hashTableEmplaceUniqueSetSv_cc (stackOf 5) entrySpec) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 5) (ccId := 0)
      (cc := hashTableEmplaceUniqueSetSv_cc)
      (sig := CallSig.c 3 2 (stackOf 5) .sysv)
      (spec := entrySpec) hLinked rfl rfl ?_
    intro args
    dsimp only [entrySpec, mkV4GprSpec]
    have hMatch3 : ∀ (vs : List Val) (f : List (BitVec 64) → SepProp) (Q : SepProp),
        (∀ a0 a1 a2 : BitVec 64, vs = [.int .w64 a0, .int .w64 a1, .int .w64 a2] → f [a0, a1, a2] ⊢ Q) →
        matchGprList 3 vs f ⊢ Q := by
      intro vs f Q h
      rcases vs with _ | ⟨v0, vs1⟩
      · exact pure_elim False.elim
      · cases v0 with
        | bool _ | v128 _ => exact pure_elim False.elim
        | int w0 a0 =>
          cases w0 <;> try exact pure_elim False.elim
          rcases vs1 with _ | ⟨v1, vs2⟩
          · exact pure_elim False.elim
          · cases v1 with
            | bool _ | v128 _ => exact pure_elim False.elim
            | int w1 a1 =>
              cases w1 <;> try exact pure_elim False.elim
              rcases vs2 with _ | ⟨v2, vs3⟩
              · exact pure_elim False.elim
              · cases v2 with
                | bool _ | v128 _ => exact pure_elim False.elim
                | int w2 a2 =>
                  cases w2 <;> try exact pure_elim False.elim
                  rcases vs3 with _ | ⟨_, _⟩
                  · exact h a0 a1 a2 rfl
                  · exact pure_elim False.elim
    refine hMatch3 args _ _ fun a0 a1 a2 hArgsEq => ?_
    rw [hArgsEq]
    refine pure_sepConj_elim_left fun ⟨hxs, hsent, hkeyLen, hnodesLen, hbc0Empty, hbc0Trig,
      hwf0, hcons0, hRehashBnds⟩ => ?_
    simp only [List.cons.injEq, and_true] at hxs
    rcases hxs with ⟨ha0, ha1, ha2⟩
    rw [ha0, ha1, ha2]
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := P) (sym := 5) (cc := 0)
      (mf := MidFn.mk hashTableEmplaceUniqueSetSv_l2 0
        (FrameChunksAbLayout hashTableEmplaceUniqueSetSv_hints.frameSize
          hashTableEmplaceUniqueSetSv_hints.chunks))
      rfl rfl rfl fun ab _ => ?_
    change _ ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } hashTableEmplaceUniqueSetSv_l2 ab
      (entrySpec.post [.int .w64 clPtr, .int .w64 keyDescPtr, .int .w64 keyDescPtr])
      (entrySpec.post [.int .w64 clPtr, .int .w64 keyDescPtr, .int .w64 keyDescPtr])
      (fun o _ => onExit o) 0 [.int .w64 clPtr, .int .w64 keyDescPtr, .int .w64 keyDescPtr]
    refine emplaceUnique_body_wp P ext { tlsBase := 0#64 } (fun o _ => onExit o) ab _ _
      hashFn block allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
      dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      rfl rfl rfl rfl rfl
      rfl (fun hNone => ⟨hNone, rfl⟩)
      (fun p1 p2 dq1 dq2 bs1 bs2 => ⟨p1, p2, dq1, dq2, bs1, bs2, rfl⟩)
      (fun hNone hTrig hNe1 hNPow2 => ⟨hNone, hTrig, hNe1, hNPow2, rfl⟩)
      (fun hNone hTrig newBc hProp => ⟨hNone, hTrig, newBc, hProp, rfl⟩)
      hsent hkeyLen hnodesLen hbc0Empty hbc0Trig hwf0 hcons0 hRehashBnds ?_ ?_
    · intro foundNode hF
      dsimp only [entrySpec, mkV4GprSpec, matchGprList, found]
      rw [hF]
      exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl
    · intro hNone newPtr bucketsPtr1 bc1 buckets1 _ _ _ _ _ hNewNe hNewWrap hbc1Ne hBktRel hwfF hconsF
      dsimp only [entrySpec, mkV4GprSpec, matchGprList, found]
      rw [hNone]
      refine Entails.trans ?_ (sepExists_intro _ bucketsPtr1)
      refine Entails.trans ?_ (sepExists_intro _ bc1)
      refine Entails.trans ?_ (sepExists_intro _ buckets1)
      exact pure_sepConj_intro_left
        ⟨rfl, hNewNe, hNewWrap, hbc1Ne, hBktRel, hwfF, hconsF⟩ Entails.rfl
  rw [AbiCallOk.def_iff] at hAbiV4 ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ (hAbiV4 rb cap hsp hcap)
  · dsimp only [V4CallSpec.toAbiSpec, entrySpec, mkV4GprSpec, matchGprList,
      hashTableEmplaceUniqueSetSv_cc, aapcs64CallConv, readCallConvArgs,
      hashTableEmplaceUniqueSetSvSpec]
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hrest⟩ => ?_
    exact pure_sepConj_intro_left ⟨by simp only [List.cons.injEq, and_true]; exact ⟨h0, h1, h2⟩, hrest⟩ Entails.rfl
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    dsimp only [V4CallSpec.toAbiSpec, entrySpec, mkV4GprSpec, matchGprList,
      hashTableEmplaceUniqueSetSv_cc, aapcs64CallConv, readCallConvArgs, readCallConvRets,
      hashTableEmplaceUniqueSetSvSpec, found]
    exact Entails.rfl

public section

/-- Allocator-parametric, hash-function-parametric `AbiCallOk` theorem for any LLVM 22 `libc++`
    `std::__1::__hash_table<std::string_view, ...>::__emplace_unique` lambda atom matching
    `hashTableEmplaceUniqueSetSvCanonAtom`, requiring only live-site veneers
    (`0x30`, `0x84`, `0x110`, `0x16c`, `0x188`; dead shrink-path site `0x1dc` unconstrained). -/
theorem libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (hashEmplaceNewNodeSpec allocPre allocAfterNew block newStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashEmplaceRehashUniqueSpec block allocAfterNew (allocAfterRehash newBc)
            thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta) rehashStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableEmplaceUniqueSetSvSpec hashFn block allocPre allocAfterNew allocAfterRehash
        clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
        hashStack newStack bcmpStack nextPrimeStack rehashStack) := by
  let pl' := pullPlacement0 pl
    (hashAtomIdMap1 canonHashTableEmplaceUniqueSetSvId real.id)
    (hashEmplaceUniqueSymMap rehashSym)
  have hAtom : pl'.atomAddr canonHashTableEmplaceUniqueSetSvId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, hashAtomIdMap1]
  have hSymHash : pl'.symAddr "_ZNSt3__113__hash_memoryEPKvm" = pl.symAddr "_ZNSt3__113__hash_memoryEPKvm" := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap, stdHashTableDoRehashUniqueSym]
  have hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap, stdHashTableDoRehashUniqueSym]
  have hSymBcmp : pl'.symAddr "bcmp" = pl.symAddr "bcmp" := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap, stdHashTableDoRehashUniqueSym]
  have hSymNp : pl'.symAddr "_ZNSt3__112__next_primeEm" = pl.symAddr "_ZNSt3__112__next_primeEm" := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap, stdHashTableDoRehashUniqueSym]
  have hSymRehash : pl'.symAddr stdHashTableDoRehashUniqueSym = pl.symAddr rehashSym := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap]
  have hWeakRehash : pl'.undefWeak stdHashTableDoRehashUniqueSym = pl.undefWeak rehashSym := by
    simp [pl', pullPlacement0, hashEmplaceUniqueSymMap]
  rw [← hAtom]
  exact libcxx_hashTable_emplaceUnique_setSv_canon_abi_ok (pl := pl')
    hashFn block allocPre allocAfterNew allocAfterRehash
    clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
    hashStack newStack bcmpStack nextPrimeStack rehashStack
    (Entails.trans hCode (codeAtomLoaded_of_hashTableEmplaceUniqueSetSv_match hMatch))
    (Entails.trans hVenLive (hashTableEmplaceUniqueSetSvLiveVeneersLoaded_of_match hMatch))
    (by rw [hWeakRehash]; exact hNonWeak)
    (by rw [hSymHash]; exact hHash)
    (fun hN => by rw [hSymNew]; exact hNew hN)
    (fun p1 p2 dq1 dq2 bs1 bs2 => by rw [hSymBcmp]; exact hBcmp p1 p2 dq1 dq2 bs1 bs2)
    (fun hN hT h1 h2 => by rw [hSymNp]; exact hNextPrime hN hT h1 h2)
    (fun hN hT nbc hP => by rw [hSymRehash]; exact hRehash hN hT nbc hP)

/-- V2 `FnSpecAt` counterpart to `libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_emplaceUnique_setSv_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (hashEmplaceNewNodeSpec allocPre allocAfterNew block newStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashEmplaceRehashUniqueSpec block allocAfterNew (allocAfterRehash newBc)
            thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta) rehashStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableEmplaceUniqueSetSvCallSpec hashFn block allocPre allocAfterNew allocAfterRehash
        clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
        hashStack newStack bcmpStack nextPrimeStack rehashStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec _
    (libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok hashFn block
      allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
      dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      hashStack newStack bcmpStack nextPrimeStack rehashStack
      hMatch hCode hVenLive hNonWeak hHash hNew hBcmp hNextPrime hRehash)

/-- Full-`AtomVeneersLoaded` `AbiCallOk` theorem for `hashTableEmplaceUniqueSetSvSpec`. -/
theorem libcxx_hashTable_emplaceUnique_setSv_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (hashEmplaceNewNodeSpec allocPre allocAfterNew block newStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashEmplaceRehashUniqueSpec block allocAfterNew (allocAfterRehash newBc)
            thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta) rehashStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableEmplaceUniqueSetSvSpec hashFn block allocPre allocAfterNew allocAfterRehash
        clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
        hashStack newStack bcmpStack nextPrimeStack rehashStack) :=
  libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok hashFn block
    allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
    dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
    hashStack newStack bcmpStack nextPrimeStack rehashStack
    hMatch hCode (Entails.trans hVen hashTableEmplaceUniqueSetSv_liveVeneers_of_atomVeneersLoaded)
    hNonWeak hHash hNew hBcmp hNextPrime hRehash

/-- Full-`AtomVeneersLoaded` `FnSpecAt` theorem for `hashTableEmplaceUniqueSetSvCallSpec`. -/
theorem libcxx_hashTable_emplaceUnique_setSv_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (hashFn : List (BitVec 8) → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocAfterNew : SepProp) (allocAfterRehash : BitVec 64 → SepProp)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (hashStack newStack bcmpStack nextPrimeStack rehashStack : Nat)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hNew : nodes.find? (fun n => n.key == key) = none →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (hashEmplaceNewNodeSpec allocPre allocAfterNew block newStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashEmplaceRehashUniqueSpec block allocAfterNew (allocAfterRehash newBc)
            thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta) rehashStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableEmplaceUniqueSetSvCallSpec hashFn block allocPre allocAfterNew allocAfterRehash
        clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
        hashStack newStack bcmpStack nextPrimeStack rehashStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec _
    (libcxx_hashTable_emplaceUnique_setSv_abi_ok hashFn block
      allocPre allocAfterNew allocAfterRehash clPtr thisPtr keyDescPtr keyPtr
      dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      hashStack newStack bcmpStack nextPrimeStack rehashStack
      hMatch hCode hVen hNonWeak hHash hNew hBcmp hNextPrime hRehash)

end -- public section

private theorem cxxAbi_hashEmplaceNewNode_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (physAvail slotsAvail : Nat)
    (hPhys : Mallocng.Pure.mallocPhysCost 32 ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost 32 ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashEmplaceNewNodeSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 32)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))
        cxx.Block cxx.newStackNeed) := by
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  rw [AbiCallOk.def_iff] at hNew ⊢
  intro rb cap hsp hcap
  dsimp only [hashEmplaceNewNodeSpec, hashRehashNewSpec]
  refine Reaches.mono_pre (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜rb.x0 = BitVec.ofNat 64 32⌝ ∗ cxx.Heap physAvail slotsAvail)) ⊢
      (⌜rb.x0 = BitVec.ofNat 64 32⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ cxx.Heap physAvail slotsAvail))) ?_
  refine Reaches.pure_left fun h32 => ?_
  have hReq : max rb.x0.toNat 1 = 32 := by rw [h32]; decide
  have hMax : 32 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by decide
  refine Reaches.conseq ?_ ?_ (hNew rb cap hsp hcap)
  · dsimp only [cxxNewNonOomSpec]
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_intro_left ?_ Entails.rfl
    rw [hReq]
    exact ⟨hMax, hPhys, hSlots⟩
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    dsimp only [cxxNewNonOomSpec]
    rw [hReq]
    refine pure_sepConj_elim_left fun ⟨hNe, _, _, hWrap⟩ => ?_
    exact pure_sepConj_intro_left ⟨hNe, hWrap⟩ Entails.rfl

public section

/-- `CxxAbiIface` specialization (`AbiCallOk`, live-only veneers) of
    `libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_emplaceUnique_setSv_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16)
    (hPhys32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocPhysCost 32 ≤ physAvail)
    (hSlots32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocSlotsCost 32 ≤ slotsAvail)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta)
            (physAvail - Mallocng.Pure.mallocPhysCost 32)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableEmplaceUniqueSetSvCxxAbiSpec cxx hashFn clPtr thisPtr keyDescPtr keyPtr
        dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes physAvail slotsAvail
        hashStack bcmpStack nextPrimeStack) := by
  refine libcxx_hashTable_emplaceUnique_setSv_liveVeneers_abi_ok hashFn cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 32)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))
    (fun newBc =>
      let physMid := (physAvail - Mallocng.Pure.mallocPhysCost 32) -
        Mallocng.Pure.mallocPhysCost (newBc.toNat * 8)
      let slotsMid := (slotsAvail - Mallocng.Pure.mallocSlotsCost 32) -
        Mallocng.Pure.mallocSlotsCost (newBc.toNat * 8)
      let physPost :=
        if bc0 = 0#64 then physMid else physMid + Mallocng.Pure.freePhysRefund (bc0.toNat * 8)
      cxx.Heap physPost slotsMid)
    clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
    hashStack cxx.newStackNeed bcmpStack nextPrimeStack
    (48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    hMatch hCode hVenLive hNonWeak hHash
    (fun hNone => cxxAbi_hashEmplaceNewNode_ok cxx hCxx physAvail slotsAvail
      (hPhys32 hNone) (hSlots32 hNone))
    hBcmp hNextPrime ?_
  intro hNone hTrig newBc hProp
  have hRehOk := hRehash hNone hTrig newBc hProp
  rw [AbiCallOk.def_iff] at hRehOk ⊢
  intro rb cap hsp hcap
  dsimp only [hashEmplaceRehashUniqueSpec]
  refine Reaches.mono_pre (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0 = thisPtr ∧ rb.x1 = newBc ∧ newBc ≠ 0#64 ∧ newBc.toNat < 2 ^ 61 ∧
           thisPtr + 16#64 ≠ 0#64⌝ ∗
         ptsToU64 thisPtr .full bucketsPtr0 ∗
         ptsToU64 (thisPtr + 8#64) .full bc0 ∗
         CxxBucketListAt cxx.Block bucketsPtr0 bc0 buckets0 ∗
         HashChainHdrOwn .full (thisPtr + 16#64) (nodes.map HashNodeRo.toMeta) ∗
         cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 32)
           (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))) ⊢
      (⌜rb.x0 = thisPtr ∧ rb.x1 = newBc ∧ newBc ≠ 0#64 ∧ newBc.toNat < 2 ^ 61 ∧
         thisPtr + 16#64 ≠ 0#64⌝ ∗
       (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (ptsToU64 thisPtr .full bucketsPtr0 ∗
         ptsToU64 (thisPtr + 8#64) .full bc0 ∗
         CxxBucketListAt cxx.Block bucketsPtr0 bc0 buckets0 ∗
         HashChainHdrOwn .full (thisPtr + 16#64) (nodes.map HashNodeRo.toMeta) ∗
         cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 32)
           (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))))) ?_
  refine Reaches.pure_left fun ⟨h0, h1, hNewNe, hLt, hSent⟩ => ?_
  refine Reaches.conseq ?_ ?_ (hRehOk rb cap hsp hcap)
  · dsimp only [hashTableDoRehashUniqueCxxAbiSpec, hashTableDoRehashUniqueSpec]
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    exact pure_sepConj_intro_left ⟨h0, h1, hLt, hSent⟩ Entails.rfl
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
      sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
    dsimp only [hashTableDoRehashUniqueCxxAbiSpec, hashTableDoRehashUniqueSpec]
    simp only [hNewNe, ite_false]
    by_cases hbc0 : bc0 = 0#64
    · simp only [hbc0, ite_true]; exact Entails.rfl
    · simp only [hbc0, ite_false]; exact Entails.rfl

/-- `CxxAbiIface` specialization (`FnSpecAt`, live-only veneers). -/
theorem libcxx_hashTable_emplaceUnique_setSv_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16)
    (hPhys32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocPhysCost 32 ≤ physAvail)
    (hSlots32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocSlotsCost 32 ≤ slotsAvail)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta)
            (physAvail - Mallocng.Pure.mallocPhysCost 32)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableEmplaceUniqueSetSvCxxAbiCallSpec cxx hashFn clPtr thisPtr keyDescPtr keyPtr
        dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes physAvail slotsAvail
        hashStack bcmpStack nextPrimeStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec _
    (libcxx_hashTable_emplaceUnique_setSv_cxxAbi_liveVeneers_abi_ok cxx hCxx hashFn
      clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      physAvail slotsAvail hashStack bcmpStack nextPrimeStack
      hPhys32 hSlots32 hMatch hCode hVenLive hNonWeak hHash hBcmp hNextPrime hRehash)

/-- `CxxAbiIface` specialization (`AbiCallOk`, full `AtomVeneersLoaded`). -/
theorem libcxx_hashTable_emplaceUnique_setSv_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16)
    (hPhys32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocPhysCost 32 ≤ physAvail)
    (hSlots32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocSlotsCost 32 ≤ slotsAvail)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta)
            (physAvail - Mallocng.Pure.mallocPhysCost 32)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableEmplaceUniqueSetSvCxxAbiSpec cxx hashFn clPtr thisPtr keyDescPtr keyPtr
        dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes physAvail slotsAvail
        hashStack bcmpStack nextPrimeStack) :=
  libcxx_hashTable_emplaceUnique_setSv_cxxAbi_liveVeneers_abi_ok cxx hCxx hashFn
    clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
    physAvail slotsAvail hashStack bcmpStack nextPrimeStack
    hPhys32 hSlots32 hMatch hCode
    (Entails.trans hVen hashTableEmplaceUniqueSetSv_liveVeneers_of_atomVeneersLoaded)
    hNonWeak hHash hBcmp hNextPrime hRehash

/-- `CxxAbiIface` specialization (`FnSpecAt`, full `AtomVeneersLoaded`). -/
theorem libcxx_hashTable_emplaceUnique_setSv_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {rehashSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hashFn : List (BitVec 8) → BitVec 64)
    (clPtr thisPtr keyDescPtr keyPtr : BitVec 64)
    (dqCl dqDesc dqKey : Dfrac) (key : List (BitVec 8))
    (bucketsPtr0 bc0 : BitVec 64) (mlf : BitVec 32)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo)
    (physAvail slotsAvail : Nat)
    (hashStack bcmpStack nextPrimeStack : Nat := 16)
    (hPhys32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocPhysCost 32 ≤ physAvail)
    (hSlots32 : nodes.find? (fun n => n.key == key) = none →
      Mallocng.Pure.mallocSlotsCost 32 ≤ slotsAvail)
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNonWeak : pl.undefWeak rehashSym = false)
    (hHash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey key hashStack))
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (hNextPrime : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      (htRehashTarget nodes.length bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget nodes.length bc0.toNat mlf) &&&
        ((htRehashTarget nodes.length bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__112__next_primeEm") ctx
        (hashEmplaceNextPrimeSpec (htRehashTarget nodes.length bc0.toNat mlf) nextPrimeStack))
    (hRehash : nodes.find? (fun n => n.key == key) = none →
      htRehashTrigger nodes.length bc0.toNat mlf = true →
      ∀ newBc : BitVec 64,
        htRehashTargetProp nodes.length bc0.toNat mlf newBc →
        AbiCallOk onExit (pl.symAddr rehashSym) ctx
          (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr bucketsPtr0 bc0 newBc buckets0 .full
            (nodes.map HashNodeRo.toMeta)
            (physAvail - Mallocng.Pure.mallocPhysCost 32)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost 32))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableEmplaceUniqueSetSvCxxAbiCallSpec cxx hashFn clPtr thisPtr keyDescPtr keyPtr
        dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes physAvail slotsAvail
        hashStack bcmpStack nextPrimeStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec _
    (libcxx_hashTable_emplaceUnique_setSv_cxxAbi_abi_ok cxx hCxx hashFn
      clPtr thisPtr keyDescPtr keyPtr dqCl dqDesc dqKey key bucketsPtr0 bc0 mlf buckets0 nodes
      physAvail slotsAvail hashStack bcmpStack nextPrimeStack
      hPhys32 hSlots32 hMatch hCode hVen hNonWeak hHash hBcmp hNextPrime hRehash)

end -- public section

end VerifiedLibraries.Libcxx.Hash
