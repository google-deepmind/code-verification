/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.HashTableDoRehashUniqueDecomp

/-!
# LLVM 22 `libc++` `std::__1::__hash_table::__do_rehash<true>(size_t)` Proof

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proof for
`hashTableDoRehashUniqueCanonAtom` (`320` B / `80` insns, `48` B stack frame,
`isHashTableDoRehashUniqueAtom`).

Because `__do_rehash<true>` only touches the table header (`+0` buckets pointer, `+8` bucket
count, `+16` first-node sentinel) and each node's 16-byte header (`+0` next link, `+8` cached
hash), the core specification is 100% key/value-agnostic over `HashChainHdrOwn` and
`CxxBucketListAt`, parameterized over arbitrary allocator predicates `(block, allocPre, allocMid,
allocPost)` and live-only veneers (`0x2c` `_Znwm`, `0x50` `_ZdlPvm`, `0x6c` `memset`; dead
overflow throw at `0x13c` unconstrained). Convenience `AtomVeneersLoaded`, `CxxAbiIface`, and
high-level `CxxHashTableAt` specializations are exported alongside the parametric core.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashTableDoRehashUniqueDecomp

/-! ## 1. Parametric Callee & `__do_rehash<true>` Specifications -/

public section

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def hashRehashNewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr reqBytes ∗
    block ptr reqBytes ∗
    allocMid

#derive_abi_frames hashRehashNewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def hashRehashDeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames hashRehashDeleteSpec

/-- Key/value-agnostic AAPCS64 `AbiSpec` for LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<true>(size_t)` (`hashTableDoRehashUniqueCanonAtom`,
    `80` insns, `stackNeed := 48 + max newStack deleteStack`).

    Execution order matches the machine code:
    1. If `targetBc ≠ 0`, allocates `targetBc * 8` bytes via `_Znwm` (`allocPre → allocMid`).
    2. If `oldBc ≠ 0` (`oldBucketsPtr ≠ 0`), frees `oldBucketsPtr` via `_ZdlPvm`
       (`(if targetBc = 0 then allocPre else allocMid) → allocPost`).
    3. If `targetBc ≠ 0`, zeroes the new bucket array via `memset` and relinks `nodes` in-place
       into `rehashUniqueOrder targetBc nodes` establishing `HashBucketsWf`. -/
@[expose] def hashTableDoRehashUniqueSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 48 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
      targetBc.toNat < 2 ^ 61 ∧
      thisPtr + 16#64 ≠ 0#64⌝ ∗
    ptsToU64 thisPtr .full oldBucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full oldBc ∗
    CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
    HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
    allocPre
  post := fun _ _ =>
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
    if targetBc = 0#64 then
      ptsToU64 thisPtr .full 0#64 ∗
      ptsToU64 (thisPtr + 8#64) .full 0#64 ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
      allocFinal
    else
      ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
        ptsToU64 thisPtr .full newBucketsPtr ∗
        ptsToU64 (thisPtr + 8#64) .full targetBc ∗
        CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
        HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
        ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
          (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
        allocFinal

#derive_abi_frames hashTableDoRehashUniqueSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `hashTableDoRehashUniqueSpec`. -/
@[expose] def hashTableDoRehashUniqueCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (48 + Nat.max newStack deleteStack) .sysv)
    (hashTableDoRehashUniqueSpec block allocPre allocMid allocPost
      thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack)

end -- public section

/-! ## 2. Private V5 Environment & Pure/SL Helpers -/

private def rehashProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := hashTableDoRehashUnique_l2, cc := 0 }

private def rehashSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "_ZdlPvm"
  else if s == 2 then pl.symAddr "memset"
  else entry

private def rehashStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then deleteStack
  else if s == 2 then 0
  else 48 + Nat.max newStack deleteStack

private theorem rehash_cc0 :
    hashTableDoRehashUnique_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem rehash_cc1 :
    hashTableDoRehashUnique_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem rehash_cc2 :
    hashTableDoRehashUnique_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem rehash_cc3 :
    hashTableDoRehashUnique_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem rehash_cc_eq :
    hashTableDoRehashUnique_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem rehash_frame_eq :
    hashTableDoRehashUnique_hints.frameSize = 48 := by decide

private theorem rehash_noTls :
    fnUsesTlsBase hashTableDoRehashUnique_l1 = false := by decide

private theorem rehash_liveOffsets_check :
    hashTableDoRehashUniqueCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hashTableDoRehashUnique_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x2c || r.offset == 0x50 || r.offset == 0x6c
        else true
      else true) = true := by
  decide

private theorem rehash_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true) :
    HashTableDoRehashUniqueLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded hashTableDoRehashUniqueCanonAtom hashTableDoRehashUnique_hints
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  let idMap := hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id
  let symMap := hashRehashSymMap throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  refine Entails.trans (hashTableDoRehashUniqueLiveVeneersLoaded_of_match hMatch) ?_
  unfold HashTableDoRehashUniqueLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp rehash_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : hashTableDoRehashUnique_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x2c ∨ r.offset = 0x50 ∨ r.offset = 0x6c := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ hashTableDoRehashUniqueCanonAtom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x2c ∨ r0.offset = 0x50 ∨ r0.offset = 0x6c) ∧
       pl'.veneerAt hashTableDoRehashUniqueCanonAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl'.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ hashTableDoRehashUniqueCanonAtom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       (r.offset = 0x2c ∨ r.offset = 0x50 ∨ r.offset = 0x6c) ∧
       pl'.veneerAt hashTableDoRehashUniqueCanonAtom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl'.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hOff, hVen⟩)) (sepImp_mp _ _)))

private def newV4Spec (allocPre allocMid : SepProp) (block : BitVec 64 → Nat → SepProp)
    (targetBc : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] => ⌜targetBc ≠ 0#64 ∧ reqBv = BitVec.ofNat 64 (targetBc.toNat * 8)⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + targetBc.toNat * 8 ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr (targetBc.toNat * 8) ∗
        block ptr (targetBc.toNat * 8) ∗
        allocMid
      | _ => ⌜False⌝)

private def delV4Spec (allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBc oldBucketsPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun
      | [p, sz] =>
        ⌜oldBc ≠ 0#64 ∧ p = oldBucketsPtr ∧ sz = BitVec.ofNat 64 (oldBc.toNat * 8) ∧
          oldBucketsPtr ≠ 0#64⌝ ∗
        ptsToUninit oldBucketsPtr (oldBc.toNat * 8) ∗
        block oldBucketsPtr (oldBc.toNat * 8) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def memsetV4Spec (targetBc : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun
      | [dst, _, len] =>
        ⌜targetBc ≠ 0#64 ∧ dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, c, len], [ret] =>
        ptsTo dst .full (List.replicate len.toNat (c.truncate 8)) ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def rehashExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBc oldBucketsPtr targetBc : BitVec 64) : Arm64EnvCtx :=
  let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
  let e0 := Arm64EnvCtx.empty (rehashSymAddr pl entry) hashTableDoRehashUnique_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec allocPre allocMid block targetBc)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2
    (delV4Spec allocAfterNew allocPost block oldBc oldBucketsPtr)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (memsetV4Spec targetBc)

private def rehashPost (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBc targetBc : BitVec 64) (dqHash : Dfrac)
    (nodes : List HashNodeMeta) : List Val → SepProp :=
  fun rets =>
    match rets with
    | [] =>
      let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
      let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
      if targetBc = 0#64 then
        ptsToU64 thisPtr .full 0#64 ∗
        ptsToU64 (thisPtr + 8#64) .full 0#64 ∗
        HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
        allocFinal
      else
        ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
          ptsToU64 thisPtr .full newBucketsPtr ∗
          ptsToU64 (thisPtr + 8#64) .full targetBc ∗
          CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
          HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
          ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
            (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
          allocFinal
    | _ => ⌜False⌝

private abbrev rehashCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (entry : BitVec 64)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64) (dqHash : Dfrac)
    (nodes : List HashNodeMeta) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := rehashProg
    ext := rehashExt pl entry allocPre allocMid allocPost block oldBc oldBucketsPtr targetBc
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := hashTableDoRehashUnique_l2
    ab := ab
    post := rehashPost block allocPre allocMid allocPost thisPtr oldBc targetBc dqHash nodes }

/-! ### Bitvector, Array, & Hash-Chain Helpers -/

private theorem bv64_shl3_eq_mul8 {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (x <<< 3) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_lsr61_ne_zero_false {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    ((x >>> 61) != 0#64) = false := by
  suffices h : x >>> 61 = 0#64 by simp [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_add_shl3 {base idx : BitVec 64} (hidx : idx.toNat < 2 ^ 61) :
    base + (idx <<< 3) = base + BitVec.ofNat 64 (8 * idx.toNat) := by
  rw [bv64_shl3_eq_mul8 hidx, Nat.mul_comm]

private theorem replicate_mul8_zero_eq_flatMap (n : Nat) :
    List.replicate (n * 8) (0#8 : BitVec 8) =
      (List.replicate n (0#64 : BitVec 64)).flatMap Arm64.leBytes64 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hR : (List.replicate (k + 1) (0#64 : BitVec 64)).flatMap Arm64.leBytes64 =
        Arm64.leBytes64 0#64 ++ (List.replicate k (0#64 : BitVec 64)).flatMap Arm64.leBytes64 := by
      rw [List.replicate_succ, List.flatMap_cons]
    rw [hR, ← ih]
    have h8 : (k + 1) * 8 = k * 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h8]
    simp only [List.replicate_succ]
    rfl

private theorem ptsTo_replicate_zero_eq_ptsToU64Array {base : BitVec 64} {n : Nat}
    (hn : n < 2 ^ 61) :
    ptsTo base .full (List.replicate (n * 8) (0#8 : BitVec 8)) =
      PtsToU64Array base .full (List.replicate n (0#64 : BitVec 64)) := by
  rw [replicate_mul8_zero_eq_flatMap]
  exact ptsTo_flatMap_eq_PtsToArray (stride := 8) (encode := Arm64.leBytes64)
    (fun _ _ => leBytes64_len _) (by simp; omega)

private theorem ptsToU64Array_to_ptsToUninit {base : BitVec 64} {xs : List (BitVec 64)}
    (h264 : 8 * xs.length ≤ 2 ^ 64) :
    PtsToU64Array base .full xs ⊢ |==> ptsToUninit base (xs.length * 8) := by
  rw [Nat.mul_comm]
  exact PtsToArray_to_ptsToUninit (stride := 8) (encode := Arm64.leBytes64)
    (fun _ _ => leBytes64_len _) h264

private theorem hashPrefixHdrOwn_snoc (dqHash : Dfrac) (prevPtr : BitVec 64)
    (xs : List HashNodeMeta) (y : HashNodeMeta) :
    HashPrefixHdrOwn dqHash prevPtr (xs ++ [y]) =
      (HashPrefixHdrOwn dqHash prevPtr xs ∗
       ptsToU64 (hashLastPtr prevPtr xs HashNodeMeta.ptr) .full y.ptr ∗
       ptsToU64 (y.ptr + 8#64) dqHash y.hash ∗
       ⌜y.ptr ≠ 0#64⌝) := by
  rw [hashPrefixHdrOwn_append]
  simp only [hashPrefixHdrOwn_cons, hashPrefixHdrOwn_nil, sepConj_emp]

private def hashChainHdrTail (dqHash : Dfrac) : List HashNodeMeta → SepProp
  | [] => emp
  | n :: rest => ptsToU64 (n.ptr + 8#64) dqHash n.hash ∗ ⌜n.ptr ≠ 0#64⌝ ∗ HashChainHdrOwn dqHash n.ptr rest

private theorem hashChainHdrOwn_eq_head_tail (dqHash : Dfrac) (prevPtr : BitVec 64)
    (rest : List HashNodeMeta) :
    HashChainHdrOwn dqHash prevPtr rest =
      (ptsToU64 prevPtr .full (hashHeadPtr HashNodeMeta.ptr rest) ∗
       hashChainHdrTail dqHash rest) := by
  cases rest with
  | nil => simp only [hashChainHdrOwn_nil, hashHeadPtr_nil, hashChainHdrTail, sepConj_emp]
  | cons n r' => simp only [hashChainHdrOwn_cons, hashHeadPtr_cons, hashChainHdrTail]

private theorem bv64_ult_eq_decide {a b : BitVec 64} :
    BitVec.ult a b = decide (a < b) := by
  simp only [BitVec.ult, BitVec.lt_def]

private theorem evalBinOp_udiv_w64 {a b : BitVec 64} (hb : b ≠ 0#64) :
    evalBinOp BinOp.udiv W.w64 a b = a / b := by
  dsimp only [evalBinOp]
  have hnz : (b.toNat == 0) = false := beq_false_of_ne (fun hz => hb (BitVec.eq_of_toNat_eq hz))
  rw [hnz]
  rfl

private theorem getLast?_append_nonempty {α : Type} (xs : List α) {ys : List α} (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLast?_cons]
    rw [ih]
    cases h : ys.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some v => rfl

private theorem suf_ne_nil_of_last_diff {α : Type} {bc : BitVec 64}
    {preB midB sufB : List α} {lastDone : α} {hashOf : α → BitVec 64} {bC : Nat}
    (hlast : (preB ++ midB ++ sufB).getLast? = some lastDone)
    (hmidNe : midB ≠ [])
    (hmid : ∀ n ∈ midB, (constrainHash (hashOf n) bc).toNat = bC)
    (hdiff : (constrainHash (hashOf lastDone) bc).toNat ≠ bC) :
    sufB ≠ [] := by
  intro hnil
  subst hnil
  simp only [List.append_nil] at hlast
  rw [getLast?_append_nonempty preB hmidNe] at hlast
  exact hdiff (hmid lastDone (List.mem_of_getLast? hlast))

/-! ## 3. Private V5 Tier-0 (`MidProg`) Block Proofs -/

/-- Block 13 (`ret`) when `targetBc ≠ 0`: packages `(newBucketsPtr, finalBuckets)` into
    `rehashPost`. -/
private theorem rehash_blk13_nz_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes : List HashNodeMeta} {ab : AllocaId → BitVec 64}
    {finalBuckets : List (BitVec 64)}
    (hT0 : targetBc ≠ 0#64) (hTargetLt : targetBc.toNat < 2 ^ 61) (hNewNe : newBucketsPtr ≠ 0#64)
    (hWf : HashBucketsWf targetBc (thisPtr + 16#64) finalBuckets
      (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash) :
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
    (ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      PtsToU64Array newBucketsPtr .full finalBuckets ∗
      block newBucketsPtr (targetBc.toNat * 8) ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
      allocFinal) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 13 [] := by
  intro allocAfterNew allocFinal
  prog_steps_block
  dsimp only [rehashPost]
  simp only [hT0, ↓reduceIte]
  have hAF : allocFinal = if oldBc = 0#64 then allocMid else allocPost := by
    dsimp only [allocFinal, allocAfterNew]
    simp only [hT0, ↓reduceIte]
  rw [hAF]
  refine Entails.trans ?_
    (sepExists_intro (fun bp => ∃ₛ nb,
      ptsToU64 thisPtr .full bp ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      CxxBucketListAt block bp targetBc nb ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
      ⌜HashBucketsWf targetBc (thisPtr + 16#64) nb
        (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
      (if oldBc = 0#64 then allocMid else allocPost)) newBucketsPtr)
  refine Entails.trans ?_
    (sepExists_intro (fun nb =>
      ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      CxxBucketListAt block newBucketsPtr targetBc nb ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
      ⌜HashBucketsWf targetBc (thisPtr + 16#64) nb
        (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
      (if oldBc = 0#64 then allocMid else allocPost)) finalBuckets)
  unfold CxxBucketListAt
  simp only [hT0, ↓reduceIte]
  ipm enter
  ipm frame!
  exact ⟨hWf.1, hTargetLt, hNewNe⟩

/-- Block 14 (same bucket `ch_cur = ch_last`): appends `cur` to `done` and jumps to latch block 15. -/
private theorem rehash_blk14_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost F : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes done rest : List HashNodeMeta}
    {lastDone cur : HashNodeMeta} {curBuckets : List (BitVec 64)}
    {ab : AllocaId → BitVec 64}
    (hLast : done.getLast? = some lastDone)
    (hSame : constrainHash cur.hash targetBc = constrainHash lastDone.hash targetBc)
    (hCurNe : cur.ptr ≠ 0#64)
    (hWf : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets done
      HashNodeMeta.ptr HashNodeMeta.hash)
    (hLoopEq : rehashUniqueLoop HashNodeMeta.hash targetBc done (cur :: rest) =
      rehashUniqueOrder targetBc nodes)
    (hCont : ∀ (done' : List HashNodeMeta) (lastDone' : HashNodeMeta)
        (buckets' : List (BitVec 64)),
      done'.getLast? = some lastDone' →
      lastDone'.ptr ≠ 0#64 →
      HashBucketsWf targetBc (thisPtr + 16#64) buckets' done'
        HashNodeMeta.ptr HashNodeMeta.hash →
      rehashUniqueLoop HashNodeMeta.hash targetBc done' rest =
        rehashUniqueOrder targetBc nodes →
      (F ∗
        PtsToU64Array newBucketsPtr .full buckets' ∗
        HashPrefixHdrOwn dqHash (thisPtr + 16#64) done' ∗
        HashChainHdrOwn dqHash lastDone'.ptr rest) ⊢
        (rehashCtx onExit pl entry block allocPre allocMid allocPost
          thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 15
          [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 newBucketsPtr,
           .int .w64 lastDone'.ptr, .int .w64 (constrainHash lastDone'.hash targetBc)]) :
    (F ∗
      PtsToU64Array newBucketsPtr .full curBuckets ∗
      HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
      ptsToU64 lastDone.ptr .full cur.ptr ∗
      ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
      HashChainHdrOwn dqHash cur.ptr rest) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 14
        [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 newBucketsPtr,
         .int .w64 (constrainHash lastDone.hash targetBc), .int .w64 cur.ptr] := by
  prog_steps_block
  rw [← hSame]
  have hLastPtr : hashLastPtr (thisPtr + 16#64) done HashNodeMeta.ptr = lastDone.ptr :=
    hashLastPtr_of_getLast? (thisPtr + 16#64) hLast
  have hDone'Last : (done ++ [cur]).getLast? = some cur := by simp
  have hWf' : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets (done ++ [cur])
      HashNodeMeta.ptr HashNodeMeta.hash :=
    hashBucketsWf_append_same hLast hSame hWf
  have hLoop' : rehashUniqueLoop HashNodeMeta.hash targetBc (done ++ [cur]) rest =
      rehashUniqueOrder targetBc nodes := by
    rw [← rehashUniqueStep_eq_append_same hLast (congrArg BitVec.toNat hSame)]
    exact hLoopEq
  refine Entails.trans ?_ (hCont (done ++ [cur]) cur curBuckets hDone'Last hCurNe hWf' hLoop')
  rw [hashPrefixHdrOwn_snoc, hLastPtr]
  ipm enter
  ipm frame!

/-- Block 22 (`ch_cur ≠ ch_last`): either records `lastDone.ptr` into an empty bucket (block 24)
    or splices `cur` at the front of the existing bucket segment (block 23), then jumps to block 15. -/
private theorem rehash_blk22_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost F : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes done rest : List HashNodeMeta}
    {lastDone cur : HashNodeMeta} {curBuckets : List (BitVec 64)}
    {ab : AllocaId → BitVec 64}
    (hT0 : targetBc ≠ 0#64) (hTargetLt : targetBc.toNat < 2 ^ 61)
    (hLast : done.getLast? = some lastDone) (hLastNe : lastDone.ptr ≠ 0#64)
    (hDiff : constrainHash cur.hash targetBc ≠ constrainHash lastDone.hash targetBc)
    (hCurNe : cur.ptr ≠ 0#64)
    (hWf : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets done
      HashNodeMeta.ptr HashNodeMeta.hash)
    (hLoopEq : rehashUniqueLoop HashNodeMeta.hash targetBc done (cur :: rest) =
      rehashUniqueOrder targetBc nodes)
    (hCont : ∀ (done' : List HashNodeMeta) (lastDone' : HashNodeMeta)
        (buckets' : List (BitVec 64)),
      done'.getLast? = some lastDone' →
      lastDone'.ptr ≠ 0#64 →
      HashBucketsWf targetBc (thisPtr + 16#64) buckets' done'
        HashNodeMeta.ptr HashNodeMeta.hash →
      rehashUniqueLoop HashNodeMeta.hash targetBc done' rest =
        rehashUniqueOrder targetBc nodes →
      (F ∗
        PtsToU64Array newBucketsPtr .full buckets' ∗
        HashPrefixHdrOwn dqHash (thisPtr + 16#64) done' ∗
        HashChainHdrOwn dqHash lastDone'.ptr rest) ⊢
        (rehashCtx onExit pl entry block allocPre allocMid allocPost
          thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 15
          [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 newBucketsPtr,
           .int .w64 lastDone'.ptr, .int .w64 (constrainHash lastDone'.hash targetBc)]) :
    (F ∗
      PtsToU64Array newBucketsPtr .full curBuckets ∗
      HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
      ptsToU64 lastDone.ptr .full cur.ptr ∗
      ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
      HashChainHdrOwn dqHash cur.ptr rest) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 22
        [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 lastDone.ptr,
         .int .w64 newBucketsPtr, .int .w64 (constrainHash lastDone.hash targetBc),
         .int .w64 cur.ptr, .int .w64 (constrainHash cur.hash targetBc)] := by
  let chCur := constrainHash cur.hash targetBc
  have hChLt : chCur.toNat < targetBc.toNat := constrainHash_lt hT0
  have hChLtLen : chCur.toNat < curBuckets.length := by rw [hWf.1]; exact hChLt
  have hChLt61 : chCur.toNat < 2 ^ 61 := Nat.lt_trans hChLt hTargetLt
  have hSlotAddr : newBucketsPtr + (chCur <<< 3) =
      newBucketsPtr + BitVec.ofNat 64 (8 * chCur.toNat) := bv64_add_shl3 hChLt61
  let bptr := curBuckets[chCur.toNat]'hChLtLen
  have hGetD : curBuckets.getD chCur.toNat 0#64 = bptr := by
    simp [List.getD, hChLtLen, bptr]
  have hFocus := PtsToArray_focus_eq (base := newBucketsPtr)
    (addr := newBucketsPtr + (chCur <<< 3)) (dq := .full) (stride := 8)
    (encode := Arm64.leBytes64) (xs := curBuckets) (i := chCur.toNat) hChLtLen hSlotAddr
  change (F ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 curBuckets ∗ _) ⊢ _
  rw [hFocus]
  prog_steps_block
  by_cases hB0 : bptr = 0#64
  · -- Case B1: bucket `chCur` is empty (block 24)
    have hBeq : (bptr == 0#64) = true := by simp [hB0]
    rw [hBeq]; simp only [↓reduceIte]
    prog_steps_block
    have hLastPtr : hashLastPtr (thisPtr + 16#64) done HashNodeMeta.ptr = lastDone.ptr :=
      hashLastPtr_of_getLast? (thisPtr + 16#64) hLast
    have hZeroGetD : curBuckets.getD chCur.toNat 0#64 = 0#64 := hGetD.trans hB0
    have hNone : ∀ n ∈ done, (constrainHash n.hash targetBc).toNat ≠ chCur.toNat :=
      (hWf.2 chCur.toNat hChLt).1 hZeroGetD
    have hWf' : HashBucketsWf targetBc (thisPtr + 16#64)
        (curBuckets.set chCur.toNat lastDone.ptr) (done ++ [cur])
        HashNodeMeta.ptr HashNodeMeta.hash := by
      rw [← hLastPtr]
      exact hashBucketsWf_append_new hT0 (by rw [hLastPtr]; exact hLastNe) hZeroGetD hWf
    have hLoop' : rehashUniqueLoop HashNodeMeta.hash targetBc (done ++ [cur]) rest =
        rehashUniqueOrder targetBc nodes := by
      rw [← rehashUniqueStep_eq_append_new hNone]
      exact hLoopEq
    refine Entails.trans ?_
      (hCont (done ++ [cur]) cur (curBuckets.set chCur.toNat lastDone.ptr)
        (by simp) hCurNe hWf' hLoop')
    have hUnf := PtsToArray_unfocus_set (base := newBucketsPtr)
      (addr := newBucketsPtr + (chCur <<< 3)) (dq := .full) (stride := 8)
      (encode := Arm64.leBytes64) (xs := curBuckets) (i := chCur.toNat)
      (v := lastDone.ptr) (bs := Arm64.leBytes64 lastDone.ptr) hSlotAddr rfl
    rw [hashPrefixHdrOwn_snoc, hLastPtr]
    change _ ⊢ (F ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 (curBuckets.set chCur.toNat lastDone.ptr) ∗ _)
    dsimp only [Val.encodeLE, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (newBucketsPtr + (chCur <<< 3)) .full (Arm64.leBytes64 lastDone.ptr) ∗
            PtsToArrayHole (fun j => newBucketsPtr + BitVec.ofNat 64 (8 * j)) .full
              Arm64.leBytes64 0 curBuckets chCur.toNat) ∗
          (F ∗ HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
            ptsToU64 lastDone.ptr .full cur.ptr ∗
            ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
            HashChainHdrOwn dqHash cur.ptr rest)) ?_
    refine Entails.trans (sepConj_mono_left _ hUnf) ?_
    ipm enter
    ipm frame!
  · -- Case B2: bucket `chCur` is already non-empty (block 23)
    rw [beq_false_of_ne hB0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hNzGetD : curBuckets.getD chCur.toNat 0#64 ≠ 0#64 := by rw [hGetD]; exact hB0
    obtain ⟨preB, midB, sufB, hDoneEq, hMidNe, hMid, hPS, hBptrEq⟩ :=
      (hWf.2 chCur.toNat hChLt).2 hNzGetD
    have hBptr : bptr = hashLastPtr (thisPtr + 16#64) preB HashNodeMeta.ptr :=
      hGetD.symm.trans hBptrEq
    have hDiffNat : (constrainHash lastDone.hash targetBc).toNat ≠ chCur.toNat :=
      fun heq => hDiff (BitVec.eq_of_toNat_eq heq.symm)
    have hLastEq : (preB ++ midB ++ sufB).getLast? = some lastDone := by
      rw [← hDoneEq]; exact hLast
    have hSufNe : sufB ≠ [] := suf_ne_nil_of_last_diff hLastEq hMidNe hMid hDiffNat
    cases hMidCons : midB with
    | nil => exact absurd hMidCons hMidNe
    | cons firstMid midTail =>
      have hDoneEq' : done = preB ++ (firstMid :: midTail) ++ sufB := by
        rw [hDoneEq, hMidCons]
      have hHdrSplit : HashPrefixHdrOwn dqHash (thisPtr + 16#64) done =
          (HashPrefixHdrOwn dqHash (thisPtr + 16#64) preB ∗
           ptsToU64 bptr .full firstMid.ptr ∗
           ptsToU64 (firstMid.ptr + 8#64) dqHash firstMid.hash ∗
           ⌜firstMid.ptr ≠ 0#64⌝ ∗
           HashPrefixHdrOwn dqHash firstMid.ptr (midTail ++ sufB)) := by
        rw [hDoneEq', List.append_assoc, hashPrefixHdrOwn_append, List.cons_append,
          hashPrefixHdrOwn_cons, ← hBptr]
      rw [hHdrSplit, hashChainHdrOwn_eq_head_tail dqHash cur.ptr rest]
      ipm enter as [hFrame, [hSlot, hHole], [hPreHdr, hBptrPts, hMidHash, pure hMidPtrNe, hMidSufHdr],
        hLastPts, hCurHash, [hCurNext, hRestTail]]
      ipm exit
      prog_steps_block
      have hWf' : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets
          (preB ++ (cur :: firstMid :: midTail) ++ sufB)
          HashNodeMeta.ptr HashNodeMeta.hash := by
        rw [← hMidCons]
        refine hashBucketsWf_insert_nonempty_bucket hMidNe hMid hPS ?_
        rw [← hDoneEq]; exact hWf
      have hDone'Last : (preB ++ (cur :: firstMid :: midTail) ++ sufB).getLast? = some lastDone := by
        rw [getLast?_append_nonempty (preB ++ (cur :: firstMid :: midTail)) hSufNe]
        rw [getLast?_append_nonempty (preB ++ midB) hSufNe] at hLastEq
        exact hLastEq
      have hLoop' : rehashUniqueLoop HashNodeMeta.hash targetBc
          (preB ++ (cur :: firstMid :: midTail) ++ sufB) rest =
          rehashUniqueOrder targetBc nodes := by
        rw [← hMidCons]
        have hStep := rehashUniqueStep_eq_splice (hashOf := HashNodeMeta.hash)
          (targetBc := targetBc) (cur := cur) hLastEq (Ne.symm hDiffNat) hMidNe hMid
          (fun n hn => hPS n (List.mem_append_left _ hn))
        rw [← hStep, ← hDoneEq]
        exact hLoopEq
      refine Entails.trans ?_
        (hCont (preB ++ (cur :: firstMid :: midTail) ++ sufB) lastDone curBuckets
          hDone'Last hLastNe hWf' hLoop')
      have hUnf := PtsToArray_unfocus_ro (base := newBucketsPtr)
        (addr := newBucketsPtr + (chCur <<< 3)) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := curBuckets) (i := chCur.toNat)
        (bs := Arm64.leBytes64 bptr) hSlotAddr (fun _ => rfl)
      have hHdrReasm : HashPrefixHdrOwn dqHash (thisPtr + 16#64)
          (preB ++ (cur :: firstMid :: midTail) ++ sufB) =
          (HashPrefixHdrOwn dqHash (thisPtr + 16#64) preB ∗
           ptsToU64 bptr .full cur.ptr ∗
           ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
           ⌜cur.ptr ≠ 0#64⌝ ∗
           ptsToU64 cur.ptr .full firstMid.ptr ∗
           ptsToU64 (firstMid.ptr + 8#64) dqHash firstMid.hash ∗
           ⌜firstMid.ptr ≠ 0#64⌝ ∗
           HashPrefixHdrOwn dqHash firstMid.ptr (midTail ++ sufB)) := by
        rw [List.append_assoc, hashPrefixHdrOwn_append, List.cons_append, List.cons_append,
          hashPrefixHdrOwn_cons, hashPrefixHdrOwn_cons, ← hBptr]
      rw [hHdrReasm, hashChainHdrOwn_eq_head_tail dqHash lastDone.ptr rest]
      change _ ⊢ (F ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 curBuckets ∗ _)
      dsimp only [Val.encodeLE, Val.as64]
      have hBptrEqPts : ptsTo bptr .full (leBytes64 cur.ptr) = ptsToU64 bptr .full cur.ptr := rfl
      have hCurEqPts : ptsTo cur.ptr .full (leBytes64 firstMid.ptr) =
          ptsToU64 cur.ptr .full firstMid.ptr := rfl
      have hLastEqPts : ptsTo lastDone.ptr .full (leBytes64 (hashHeadPtr HashNodeMeta.ptr rest)) =
          ptsToU64 lastDone.ptr .full (hashHeadPtr HashNodeMeta.ptr rest) := rfl
      rw [hBptrEqPts, hCurEqPts, hLastEqPts]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (newBucketsPtr + (chCur <<< 3)) .full (Arm64.leBytes64 bptr) ∗
              PtsToArrayHole (fun j => newBucketsPtr + BitVec.ofNat 64 (8 * j)) .full
                Arm64.leBytes64 0 curBuckets chCur.toNat) ∗
            (F ∗ HashPrefixHdrOwn dqHash (thisPtr + 16#64) preB ∗
              ptsToU64 bptr .full cur.ptr ∗
              ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
              ptsToU64 cur.ptr .full firstMid.ptr ∗
              ptsToU64 (firstMid.ptr + 8#64) dqHash firstMid.hash ∗
              HashPrefixHdrOwn dqHash firstMid.ptr (midTail ++ sufB) ∗
              ptsToU64 lastDone.ptr .full (hashHeadPtr HashNodeMeta.ptr rest) ∗
              hashChainHdrTail dqHash rest)) ?_
      refine Entails.trans (sepConj_mono_left _ hUnf) ?_
      ipm enter
      ipm frame!

/-- Block 16 (loop body): computes `constrainHash cur.hash targetBc` via the 3-way branch and
    dispatches to block 14 (same bucket) or block 22 (different bucket). -/
private theorem rehash_blk16_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost F : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes done rest : List HashNodeMeta}
    {lastDone cur : HashNodeMeta} {curBuckets : List (BitVec 64)}
    {ab : AllocaId → BitVec 64}
    (hT0 : targetBc ≠ 0#64) (hTargetLt : targetBc.toNat < 2 ^ 61)
    (hLast : done.getLast? = some lastDone) (hLastNe : lastDone.ptr ≠ 0#64)
    (hCurNe : cur.ptr ≠ 0#64)
    (hWf : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets done
      HashNodeMeta.ptr HashNodeMeta.hash)
    (hLoopEq : rehashUniqueLoop HashNodeMeta.hash targetBc done (cur :: rest) =
      rehashUniqueOrder targetBc nodes)
    (hCont : ∀ (done' : List HashNodeMeta) (lastDone' : HashNodeMeta)
        (buckets' : List (BitVec 64)),
      done'.getLast? = some lastDone' →
      lastDone'.ptr ≠ 0#64 →
      HashBucketsWf targetBc (thisPtr + 16#64) buckets' done'
        HashNodeMeta.ptr HashNodeMeta.hash →
      rehashUniqueLoop HashNodeMeta.hash targetBc done' rest =
        rehashUniqueOrder targetBc nodes →
      (F ∗
        PtsToU64Array newBucketsPtr .full buckets' ∗
        HashPrefixHdrOwn dqHash (thisPtr + 16#64) done' ∗
        HashChainHdrOwn dqHash lastDone'.ptr rest) ⊢
        (rehashCtx onExit pl entry block allocPre allocMid allocPost
          thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 15
          [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 newBucketsPtr,
           .int .w64 lastDone'.ptr, .int .w64 (constrainHash lastDone'.hash targetBc)]) :
    (F ∗
      PtsToU64Array newBucketsPtr .full curBuckets ∗
      HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
      ptsToU64 lastDone.ptr .full cur.ptr ∗
      ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
      HashChainHdrOwn dqHash cur.ptr rest) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 16
        [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 lastDone.ptr,
         .int .w64 newBucketsPtr, .int .w64 (constrainHash lastDone.hash targetBc),
         .int .w64 cur.ptr] := by
  have hBlk19 : ∀ (chVal : BitVec 64), chVal = constrainHash cur.hash targetBc →
      (F ∗
        PtsToU64Array newBucketsPtr .full curBuckets ∗
        HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
        ptsToU64 lastDone.ptr .full cur.ptr ∗
        ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
        HashChainHdrOwn dqHash cur.ptr rest) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 19
        [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 lastDone.ptr,
         .int .w64 newBucketsPtr, .int .w64 (constrainHash lastDone.hash targetBc),
         .int .w64 cur.ptr, .int .w64 chVal] := by
    intro chVal hChEq
    subst hChEq
    prog_steps_block
    by_cases hSame : constrainHash cur.hash targetBc = constrainHash lastDone.hash targetBc
    · rw [hSame, beq_self_eq_true]; simp only [↓reduceIte]
      exact rehash_blk14_wp hLast hSame hCurNe hWf hLoopEq hCont
    · rw [beq_false_of_ne hSame]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact rehash_blk22_wp hT0 hTargetLt hLast hLastNe hSame hCurNe hWf hLoopEq hCont
  prog_steps_block
  by_cases hPow : (targetBc &&& (targetBc - 1#64)) = 0#64
  · rw [hPow, beq_self_eq_true]; simp only [↓reduceIte]
    prog_steps_block
    rw [← constrainHash_eq_and hPow]
    by_cases hSame : constrainHash cur.hash targetBc = constrainHash lastDone.hash targetBc
    · rw [hSame, beq_self_eq_true]; simp only [↓reduceIte]
      exact rehash_blk14_wp hLast hSame hCurNe hWf hLoopEq hCont
    · rw [beq_false_of_ne hSame]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact rehash_blk22_wp hT0 hTargetLt hLast hLastNe hSame hCurNe hWf hLoopEq hCont
  · rw [beq_false_of_ne hPow]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_ult_eq_decide]
    by_cases hLt : cur.hash < targetBc
    · simp only [hLt, decide_true, ↓reduceIte]
      exact hBlk19 _ (constrainHash_eq_self hPow hLt).symm
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [evalBinOp_udiv_w64 hT0]
      exact hBlk19 _ (constrainHash_eq_msub hPow hLt).symm

/-- Block 15 (loop latch): structural induction over the remaining `rest` nodes, terminating at
    block 13 (`ret`) when `rest = []` and stepping through block 16 on each remaining node. -/
private theorem rehash_blk15_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes : List HashNodeMeta} {ab : AllocaId → BitVec 64}
    (hT0 : targetBc ≠ 0#64) (hTargetLt : targetBc.toNat < 2 ^ 61) (hNewNe : newBucketsPtr ≠ 0#64)
    (rest : List HashNodeMeta) :
    ∀ (done : List HashNodeMeta) (lastDone : HashNodeMeta) (curBuckets : List (BitVec 64)),
      done.getLast? = some lastDone →
      lastDone.ptr ≠ 0#64 →
      HashBucketsWf targetBc (thisPtr + 16#64) curBuckets done
        HashNodeMeta.ptr HashNodeMeta.hash →
      rehashUniqueLoop HashNodeMeta.hash targetBc done rest =
        rehashUniqueOrder targetBc nodes →
      let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
      let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
      ((ptsToU64 thisPtr .full newBucketsPtr ∗
        ptsToU64 (thisPtr + 8#64) .full targetBc ∗
        block newBucketsPtr (targetBc.toNat * 8) ∗
        allocFinal) ∗
        PtsToU64Array newBucketsPtr .full curBuckets ∗
        HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
        HashChainHdrOwn dqHash lastDone.ptr rest) ⊢
        (rehashCtx onExit pl entry block allocPre allocMid allocPost
          thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 15
          [.int .w64 targetBc, .int .w64 (targetBc - 1#64), .int .w64 newBucketsPtr,
           .int .w64 lastDone.ptr, .int .w64 (constrainHash lastDone.hash targetBc)] := by
  induction rest with
  | nil =>
    intro done lastDone curBuckets hLast _ hWf hLoopEq allocAfterNew allocFinal
    rw [hashChainHdrOwn_nil]
    prog_steps_block
    have hDoneEq : done = rehashUniqueOrder targetBc nodes := hLoopEq
    have hLastPtr : hashLastPtr (thisPtr + 16#64) done HashNodeMeta.ptr = lastDone.ptr :=
      hashLastPtr_of_getLast? (thisPtr + 16#64) hLast
    have hWf' : HashBucketsWf targetBc (thisPtr + 16#64) curBuckets
        (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash := by
      rw [← hDoneEq]; exact hWf
    refine Entails.trans ?_
      (rehash_blk13_nz_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
        (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr)
        (oldBc := oldBc) (targetBc := targetBc) (newBucketsPtr := newBucketsPtr)
        (dqHash := dqHash) (nodes := nodes) (ab := ab) hT0 hTargetLt hNewNe hWf')
    rw [← hDoneEq]
    unfold HashChainHdrOwn
    rw [hLastPtr]
    ipm enter
    ipm frame!
  | cons cur rest' ih =>
    intro done lastDone curBuckets hLast hLastNe hWf hLoopEq allocAfterNew allocFinal
    rw [hashChainHdrOwn_cons]
    ipm enter as [hFrame, hArr, hPref, [hLastPts, hCurHash, pure hCurNe, hRestChain]]
    ipm exit
    prog_steps_block
    rw [beq_false_of_ne hCurNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 thisPtr .full newBucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full targetBc ∗
            block newBucketsPtr (targetBc.toNat * 8) ∗
            allocFinal) ∗
          PtsToU64Array newBucketsPtr .full curBuckets ∗
          HashPrefixHdrOwn dqHash (thisPtr + 16#64) done ∗
          ptsToU64 lastDone.ptr .full cur.ptr ∗
          ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
          HashChainHdrOwn dqHash cur.ptr rest') ?_
    exact rehash_blk16_wp hT0 hTargetLt hLast hLastNe hCurNe hWf hLoopEq ih

/-- Block 12 (first-node bucket store): stores `sentinel` into `buckets[ch0]`, loads `next(n0)`,
    and either returns via block 13 (`rest = []`) or enters the loop at block 16. -/
private theorem rehash_blk12_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {n0 : HashNodeMeta} {rest : List HashNodeMeta}
    {ab : AllocaId → BitVec 64}
    (hT0 : targetBc ≠ 0#64) (hTargetLt : targetBc.toNat < 2 ^ 61)
    (hSentNe : thisPtr + 16#64 ≠ 0#64) (hNewNe : newBucketsPtr ≠ 0#64)
    (hN0Ne : n0.ptr ≠ 0#64) :
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
    (ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      block newBucketsPtr (targetBc.toNat * 8) ∗
      allocFinal ∗
      PtsToU64Array newBucketsPtr .full (List.replicate targetBc.toNat 0#64) ∗
      ptsToU64 (thisPtr + 16#64) .full n0.ptr ∗
      ptsToU64 (n0.ptr + 8#64) dqHash n0.hash ∗
      HashChainHdrOwn dqHash n0.ptr rest) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash (n0 :: rest) ab).wpBlk 12
        [.int .w64 targetBc, .int .w64 (thisPtr + 16#64), .int .w64 (targetBc - 1#64),
         .int .w64 n0.ptr, .int .w64 newBucketsPtr, .int .w64 (constrainHash n0.hash targetBc)] := by
  intro allocAfterNew allocFinal
  let ch0 := constrainHash n0.hash targetBc
  have hChLt : ch0.toNat < targetBc.toNat := constrainHash_lt hT0
  have hChLtLen : ch0.toNat < (List.replicate targetBc.toNat (0#64 : BitVec 64)).length := by
    simp [hChLt]
  have hChLt61 : ch0.toNat < 2 ^ 61 := Nat.lt_trans hChLt hTargetLt
  have hSlotAddr : newBucketsPtr + (ch0 <<< 3) =
      newBucketsPtr + BitVec.ofNat 64 (8 * ch0.toNat) := bv64_add_shl3 hChLt61
  have hFocus := PtsToArray_focus_eq (base := newBucketsPtr)
    (addr := newBucketsPtr + (ch0 <<< 3)) (dq := .full) (stride := 8)
    (encode := Arm64.leBytes64) (xs := List.replicate targetBc.toNat (0#64 : BitVec 64))
    (i := ch0.toNat) hChLtLen hSlotAddr
  have hUnf := PtsToArray_unfocus_set (base := newBucketsPtr)
    (addr := newBucketsPtr + (ch0 <<< 3)) (dq := .full) (stride := 8)
    (encode := Arm64.leBytes64) (xs := List.replicate targetBc.toNat (0#64 : BitVec 64))
    (i := ch0.toNat) (v := thisPtr + 16#64) (bs := Arm64.leBytes64 (thisPtr + 16#64))
    hSlotAddr rfl
  let buckets1 := (List.replicate targetBc.toNat (0#64 : BitVec 64)).set ch0.toNat (thisPtr + 16#64)
  have hWf1 : HashBucketsWf targetBc (thisPtr + 16#64) buckets1 [n0]
      HashNodeMeta.ptr HashNodeMeta.hash :=
    hashBucketsWf_init n0 HashNodeMeta.ptr HashNodeMeta.hash hT0 hSentNe
  change (_ ∗ _ ∗ _ ∗ _ ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 _ ∗ _) ⊢ _
  rw [hFocus]
  cases rest with
  | nil =>
    rw [hashChainHdrOwn_nil]
    prog_steps_block
    have hOrder1 : rehashUniqueOrder targetBc [n0] = [n0] := by
      simp [rehashUniqueOrder, rehashUniqueOrderOn, rehashUniqueLoop]
    refine Entails.trans ?_
      (rehash_blk13_nz_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
        (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr)
        (oldBc := oldBc) (targetBc := targetBc) (newBucketsPtr := newBucketsPtr)
        (dqHash := dqHash) (nodes := [n0]) (ab := ab) (finalBuckets := buckets1)
        hT0 hTargetLt hNewNe (by rw [hOrder1]; exact hWf1))
    rw [hOrder1, hashChainHdrOwn_cons, hashChainHdrOwn_nil]
    change _ ⊢ (_ ∗ _ ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 buckets1 ∗ _)
    dsimp only [Val.encodeLE, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (newBucketsPtr + (ch0 <<< 3)) .full (Arm64.leBytes64 (thisPtr + 16#64)) ∗
            PtsToArrayHole (fun j => newBucketsPtr + BitVec.ofNat 64 (8 * j)) .full
              Arm64.leBytes64 0 (List.replicate targetBc.toNat 0#64) ch0.toNat) ∗
          (ptsToU64 thisPtr .full newBucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full targetBc ∗
            block newBucketsPtr (targetBc.toNat * 8) ∗
            allocFinal ∗
            ptsToU64 (thisPtr + 16#64) .full n0.ptr ∗
            ptsToU64 (n0.ptr + 8#64) dqHash n0.hash ∗
            ptsToU64 n0.ptr .full 0#64)) ?_
    refine Entails.trans (sepConj_mono_left _ hUnf) ?_
    ipm enter
    ipm frame!
  | cons cur rest' =>
    rw [hashChainHdrOwn_cons]
    ipm enter as [hB0, hB8, hBlk, hAF, [hSlot, hHole], hS0, hH0, [hN0Next, hCurHash, pure hCurNe, hRestChain]]
    ipm exit
    prog_steps_block
    have hNeTrue : (cur.ptr != 0#64) = true := bne_iff_ne.mpr hCurNe
    rw [hNeTrue]; simp only [↓reduceIte]
    have hLoop1 : rehashUniqueLoop HashNodeMeta.hash targetBc [n0] (cur :: rest') =
        rehashUniqueOrder targetBc (n0 :: cur :: rest') := by
      simp [rehashUniqueOrder, rehashUniqueOrderOn, hT0]
    refine Entails.trans ?_
      (rehash_blk16_wp (onExit := onExit) (pl := pl) (entry := entry)
        (block := block) (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
        (F := ptsToU64 thisPtr .full newBucketsPtr ∗
              ptsToU64 (thisPtr + 8#64) .full targetBc ∗
              block newBucketsPtr (targetBc.toNat * 8) ∗
              allocFinal)
        (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc)
        (targetBc := targetBc) (newBucketsPtr := newBucketsPtr) (dqHash := dqHash)
        (nodes := n0 :: cur :: rest') (done := [n0]) (rest := rest')
        (lastDone := n0) (cur := cur) (curBuckets := buckets1) (ab := ab)
        hT0 hTargetLt rfl hN0Ne hCurNe hWf1 hLoop1
        (rehash_blk15_wp hT0 hTargetLt hNewNe rest'))
    change _ ⊢ (_ ∗ PtsToArray newBucketsPtr .full 8 Arm64.leBytes64 buckets1 ∗ _)
    simp only [hashPrefixHdrOwn_cons, hashPrefixHdrOwn_nil, sepConj_emp]
    dsimp only [Val.encodeLE, Val.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (newBucketsPtr + (ch0 <<< 3)) .full (Arm64.leBytes64 (thisPtr + 16#64)) ∗
            PtsToArrayHole (fun j => newBucketsPtr + BitVec.ofNat 64 (8 * j)) .full
              Arm64.leBytes64 0 (List.replicate targetBc.toNat 0#64) ch0.toNat) ∗
          (ptsToU64 thisPtr .full newBucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full targetBc ∗
            block newBucketsPtr (targetBc.toNat * 8) ∗
            allocFinal ∗
            ptsToU64 (thisPtr + 16#64) .full n0.ptr ∗
            ptsToU64 (n0.ptr + 8#64) dqHash n0.hash ∗
            ptsToU64 n0.ptr .full cur.ptr ∗
            ptsToU64 (cur.ptr + 8#64) dqHash cur.hash ∗
            HashChainHdrOwn dqHash cur.ptr rest')) ?_
    refine Entails.trans (sepConj_mono_left _ hUnf) ?_
    ipm enter
    ipm frame!

/-- Block 6 (post-delete join): stores `targetBc` at `[thisPtr + 8]`, returns immediately when
    `targetBc = 0`, otherwise calls `memset` and rehashes `nodes`. -/
private theorem rehash_blk6_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {dqHash : Dfrac} {nodes : List HashNodeMeta} {ab : AllocaId → BitVec 64}
    (hTargetLt : targetBc.toNat < 2 ^ 61) (hSentNe : thisPtr + 16#64 ≠ 0#64)
    (hNewZero : targetBc = 0#64 → newBucketsPtr = 0#64)
    (hNewNz : targetBc ≠ 0#64 →
      newBucketsPtr ≠ 0#64 ∧ newBucketsPtr.toNat + targetBc.toNat * 8 ≤ 2 ^ 64) :
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
    (ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full oldBc ∗
      (if targetBc = 0#64 then emp
       else ptsToUninit newBucketsPtr (targetBc.toNat * 8) ∗
            block newBucketsPtr (targetBc.toNat * 8)) ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
      allocFinal) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 6
        [.int .w64 targetBc, .int .w64 thisPtr,
         .int .w64 (BitVec.ofNat 64 (targetBc.toNat * 8))] := by
  intro allocAfterNew allocFinal
  prog_steps_block
  by_cases hT0 : targetBc = 0#64
  · have hNew0 := hNewZero hT0
    subst hT0; subst hNew0
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    dsimp only [rehashPost]
    simp only [↓reduceIte]
    dsimp only [Val.encodeLE, Val.as64]
    have h8Eq : ptsTo (thisPtr + 8#64) .full (leBytes64 0#64) =
        ptsToU64 (thisPtr + 8#64) .full 0#64 := rfl
    rw [h8Eq]
    ipm enter
    ipm frame!
  · obtain ⟨hNewNe, hNewLe64⟩ := hNewNz hT0
    rw [beq_false_of_ne hT0]; simp only [hT0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hLenToNat : (BitVec.ofNat 64 (targetBc.toNat * 8)).toNat = targetBc.toNat * 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hMsPre : targetBc ≠ 0#64 ∧
        newBucketsPtr.toNat + (BitVec.ofNat 64 (targetBc.toNat * 8)).toNat ≤ 2 ^ 64 := by
      rw [hLenToNat]; exact ⟨hT0, hNewLe64⟩
    have hUninitEq : ptsToUninit newBucketsPtr (targetBc.toNat * 8) =
        ptsToUninit newBucketsPtr (BitVec.ofNat 64 (targetBc.toNat * 8)).toNat := by
      rw [hLenToNat]
    rw [hUninitEq]
    prog_ext_call! => _msRet
    rw [hLenToNat]
    have hTrunc0 : BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 := rfl
    rw [hTrunc0, ptsTo_replicate_zero_eq_ptsToU64Array hTargetLt]
    cases nodes with
    | nil =>
      rw [hashChainHdrOwn_nil]
      prog_steps_block
      have hOrder0 : rehashUniqueOrder targetBc [] = [] := by
        simp [rehashUniqueOrder, rehashUniqueOrderOn]
      have hWf0 : HashBucketsWf targetBc (thisPtr + 16#64) (List.replicate targetBc.toNat 0#64)
          (rehashUniqueOrder targetBc []) HashNodeMeta.ptr HashNodeMeta.hash := by
        rw [hOrder0]; exact hashBucketsWf_empty targetBc (thisPtr + 16#64) _ _
      refine Entails.trans ?_
        (rehash_blk13_nz_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
          (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr)
          (oldBc := oldBc) (targetBc := targetBc) (newBucketsPtr := newBucketsPtr)
          (dqHash := dqHash) (nodes := []) (ab := ab) hT0 hTargetLt hNewNe hWf0)
      rw [hOrder0, hashChainHdrOwn_nil]
      dsimp only [Val.encodeLE, Val.as64]
      have h8Eq : ptsTo (thisPtr + 8#64) .full (leBytes64 targetBc) =
          ptsToU64 (thisPtr + 8#64) .full targetBc := rfl
      rw [h8Eq]
      ipm enter
      ipm frame!
    | cons n0 rest =>
      rw [hashChainHdrOwn_cons]
      ipm enter as [[hArr, pure _], hB8, hB0, hBlk, [hS0, hH0, pure hN0Ne, hRestChain], hAF]
      ipm exit
      prog_steps_block
      rw [beq_false_of_ne hN0Ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hToBlk12 : ∀ (ch0Val : BitVec 64), ch0Val = constrainHash n0.hash targetBc →
          (□ emp ∗
            ((((((PtsToU64Array newBucketsPtr .full (List.replicate targetBc.toNat 0#64) ∗
                  ptsTo (thisPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 targetBc))) ∗
                ptsToU64 thisPtr .full newBucketsPtr) ∗
              block newBucketsPtr (targetBc.toNat * 8)) ∗
              ptsToU64 (thisPtr + 16#64) .full n0.ptr) ∗
            ptsToU64 (n0.ptr + 8#64) dqHash n0.hash) ∗
            HashChainHdrOwn dqHash n0.ptr rest) ∗
          allocFinal) ⊢
          (rehashCtx onExit pl entry block allocPre allocMid allocPost
            thisPtr oldBucketsPtr oldBc targetBc dqHash (n0 :: rest) ab).wpBlk 12
            [.int .w64 targetBc, .int .w64 (thisPtr + 16#64), .int .w64 (targetBc - 1#64),
             .int .w64 n0.ptr, .int .w64 newBucketsPtr, .int .w64 ch0Val] := by
        intro ch0Val hChEq
        subst hChEq
        refine Entails.trans ?_
          (rehash_blk12_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
            (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr)
            (oldBc := oldBc) (targetBc := targetBc) (newBucketsPtr := newBucketsPtr)
            (dqHash := dqHash) (n0 := n0) (rest := rest) (ab := ab)
            hT0 hTargetLt hSentNe hNewNe hN0Ne)
        dsimp only [Val.encodeLE, Val.as64]
        have h8Eq : ptsTo (thisPtr + 8#64) .full (leBytes64 targetBc) =
            ptsToU64 (thisPtr + 8#64) .full targetBc := rfl
        rw [h8Eq]
        ipm enter
        ipm frame!
      prog_steps_block
      by_cases hPow : (targetBc &&& (targetBc - 1#64)) = 0#64
      · rw [hPow, beq_self_eq_true]; simp only [↓reduceIte]
        prog_steps_block
        exact hToBlk12 _ (constrainHash_eq_and hPow).symm
      · rw [beq_false_of_ne hPow]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [bv64_ult_eq_decide]
        by_cases hLt : n0.hash < targetBc
        · simp only [hLt, decide_true, ↓reduceIte]
          exact hToBlk12 _ (constrainHash_eq_self hPow hLt).symm
        · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          rw [evalBinOp_udiv_w64 hT0]
          exact hToBlk12 _ (constrainHash_eq_msub hPow hLt).symm

/-- Block 4 (post-alloc join): swaps `[thisPtr]` with `newBucketsPtr`, conditionally frees the
    old bucket array via `_ZdlPvm`, and jumps to block 6. -/
private theorem rehash_blk4_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocMid allocPost : SepProp}
    {thisPtr oldBucketsPtr oldBc targetBc newBucketsPtr : BitVec 64}
    {oldBuckets : List (BitVec 64)} {dqHash : Dfrac} {nodes : List HashNodeMeta}
    {ab : AllocaId → BitVec 64}
    (hOldLen : oldBuckets.length = oldBc.toNat) (hOldLt : oldBc.toNat < 2 ^ 61)
    (hOldIff : oldBc = 0#64 ↔ oldBucketsPtr = 0#64)
    (hTargetLt : targetBc.toNat < 2 ^ 61) (hSentNe : thisPtr + 16#64 ≠ 0#64)
    (hNewZero : targetBc = 0#64 → newBucketsPtr = 0#64)
    (hNewNz : targetBc ≠ 0#64 →
      newBucketsPtr ≠ 0#64 ∧ newBucketsPtr.toNat + targetBc.toNat * 8 ≤ 2 ^ 64) :
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    (ptsToU64 thisPtr .full oldBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full oldBc ∗
      (if oldBc = 0#64 then emp
       else PtsToU64Array oldBucketsPtr .full oldBuckets ∗ block oldBucketsPtr (oldBc.toNat * 8)) ∗
      (if targetBc = 0#64 then emp
       else ptsToUninit newBucketsPtr (targetBc.toNat * 8) ∗
            block newBucketsPtr (targetBc.toNat * 8)) ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
      allocAfterNew) ⊢
      (rehashCtx onExit pl entry block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc dqHash nodes ab).wpBlk 4
        [.int .w64 targetBc, .int .w64 thisPtr,
         .int .w64 (BitVec.ofNat 64 (targetBc.toNat * 8)), .int .w64 newBucketsPtr] := by
  intro allocAfterNew
  prog_steps_block
  by_cases hO0 : oldBc = 0#64
  · have hOldPtr0 : oldBucketsPtr = 0#64 := hOldIff.mp hO0
    subst hO0; subst hOldPtr0
    simp only [↓reduceIte]
    refine Entails.trans ?_
      (rehash_blk6_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
        (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := 0#64) (oldBc := 0#64)
        (targetBc := targetBc) (newBucketsPtr := newBucketsPtr) (dqHash := dqHash)
        (nodes := nodes) (ab := ab) hTargetLt hSentNe hNewZero hNewNz)
    dsimp only [Val.encodeLE, Val.as64, allocAfterNew]
    simp only [↓reduceIte]
    have h0Eq : ptsTo thisPtr .full (leBytes64 newBucketsPtr) =
        ptsToU64 thisPtr .full newBucketsPtr := rfl
    rw [h0Eq]
    ipm enter
    ipm frame!
  · have hOldPtrNe : oldBucketsPtr ≠ 0#64 := fun h => hO0 (hOldIff.mpr h)
    rw [beq_false_of_ne hOldPtrNe]; simp only [hO0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_shl3_eq_mul8 hOldLt]
    have hUninitOld : PtsToU64Array oldBucketsPtr .full oldBuckets ⊢
        |==> ptsToUninit oldBucketsPtr (oldBc.toNat * 8) := by
      have h1 := ptsToU64Array_to_ptsToUninit (base := oldBucketsPtr) (xs := oldBuckets)
        (by rw [hOldLen]; omega)
      rwa [hOldLen] at h1
    ipm enter
    ipm update hOldU by hUninitOld
    ipm exit
    prog_ext_call! => _
    refine Entails.trans ?_
      (rehash_blk6_wp (block := block) (allocPre := allocPre) (allocMid := allocMid)
        (allocPost := allocPost) (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr)
        (oldBc := oldBc) (targetBc := targetBc) (newBucketsPtr := newBucketsPtr)
        (dqHash := dqHash) (nodes := nodes) (ab := ab) hTargetLt hSentNe hNewZero hNewNz)
    dsimp only [Val.encodeLE, Val.as64]
    have h0Eq : ptsTo thisPtr .full (leBytes64 newBucketsPtr) =
        ptsToU64 thisPtr .full newBucketsPtr := rfl
    rw [h0Eq]
    simp only [hO0, ↓reduceIte]
    ipm enter
    ipm frame!

/-- Whole-function V5 Tier 0 `wpProgCall` proof for `hashTableDoRehashUniqueCanonAtom`. -/
private theorem rehash_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (hTargetLt : targetBc.toNat < 2 ^ 61)
    (hSentNe : thisPtr + 16#64 ≠ 0#64) :
    (ptsToU64 thisPtr .full oldBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full oldBc ∗
      CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased rehashProg
        (rehashExt pl entry allocPre allocMid allocPost block oldBc oldBucketsPtr targetBc)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 thisPtr, .int .w64 targetBc]
        (rehashPost block allocPre allocMid allocPost thisPtr oldBc targetBc dqHash nodes) := by
  prog_inline
  intro ab _
  unfold CxxBucketListAt
  ipm enter as [hPtr, hBc, [pure hOldB, hOldArr], hChain, hAlloc]
  rcases hOldB with ⟨hOldLen, hOldLt, hOldIff⟩
  ipm exit
  prog_steps_block
  by_cases hT0 : targetBc = 0#64
  · subst hT0
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    have h0Shl : (0#64 : BitVec 64) <<< 3 = BitVec.ofNat 64 ((0#64 : BitVec 64).toNat * 8) := rfl
    rw [h0Shl]
    refine Entails.trans ?_
      (rehash_blk4_wp (onExit := onExit) (pl := pl) (entry := entry)
        (block := block) (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
        (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc) (targetBc := 0#64)
        (newBucketsPtr := 0#64) (oldBuckets := oldBuckets) (dqHash := dqHash) (nodes := nodes)
        (ab := ab) hOldLen hOldLt hOldIff hTargetLt hSentNe (fun _ => rfl)
        (fun h => (h rfl).elim))
    simp only [↓reduceIte]
    ipm enter
    ipm frame!
  · rw [beq_false_of_ne hT0]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_lsr61_ne_zero_false hTargetLt]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_shl3_eq_mul8 hTargetLt]
    prog_ext_call! => newBucketsPtr
    ipm enter as [[pure hNewB, hNewUninit, hNewBlk, hAllocMid], hRest]
    rcases hNewB with ⟨hNewNe, hNewLe64⟩
    ipm exit
    prog_steps_block
    refine Entails.trans ?_
      (rehash_blk4_wp (onExit := onExit) (pl := pl) (entry := entry)
        (block := block) (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
        (thisPtr := thisPtr) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc)
        (targetBc := targetBc) (newBucketsPtr := newBucketsPtr) (oldBuckets := oldBuckets)
        (dqHash := dqHash) (nodes := nodes) (ab := ab) hOldLen hOldLt hOldIff hTargetLt hSentNe
        (fun h => absurd h hT0) (fun _ => ⟨hNewNe, hNewLe64⟩))
    simp only [hT0, ↓reduceIte]
    ipm enter
    ipm frame!

/-! ## 4. External Environment Soundness & Live-Veneer Lowering -/

private theorem fnSpecAt_false_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {nArgs nRets sn : Nat} {ccId : CallConvId}
    {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hFalse : ∀ xs, pre xs ⊢ ⌜False⌝) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets sn .sysv)
        (mkV4GprSpec ccId nArgs nRets pre post)) := by
  refine fnSpecAt_of_abiCallOk ?_
  apply AbiCallOk.of_exact_stack; intro rb0 _
  dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, mkV4GprSpec, CallSig.c, CallSig.readArgs]
  have hPreFalse :
      matchGprList nArgs (List.map abiValToValExact (List.map (RegLoc.read rb0) (RegLoc.gprs nArgs))) pre ⊢
      ⌜False⌝ :=
    matchGprList_elim nArgs _ _ (fun _ => ⌜False⌝) (fun vs _ => hFalse vs)
  refine Reaches.conseq (P' := ⌜False⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn))
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hPreFalse)) (fun _ => Entails.rfl) ?_
  exact Reaches.pure_left fun h => h.elim

private theorem rehashExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBc oldBucketsPtr targetBc : BitVec 64) (newStack deleteStack : Nat)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec (if targetBc = 0#64 then allocPre else allocMid) allocPost block
        oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ExtSound onExit ctx
      (rehashExt pl entry allocPre allocMid allocPost block oldBc oldBucketsPtr targetBc)
      (rehashStackOf newStack deleteStack) .sysv := by
  let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (rehashSymAddr pl entry) hashTableDoRehashUnique_ccTable)
      (rehashStackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (rehashSymAddr pl entry) hashTableDoRehashUnique_ccTable
      (rehashStackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec allocPre allocMid block targetBc)) := by
    by_cases hT0 : targetBc = 0#64
    · refine fnSpecAt_false_pre fun xs => ?_
      cases xs with
      | nil => exact Entails.rfl
      | cons a tl =>
        cases tl with
        | nil => exact pure_sepConj_elim_left fun ⟨hne, _⟩ => (hne hT0).elim
        | cons _ _ => exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hnew hT0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, hashRehashNewSpec]
        exact pure_sepConj_elim_left fun ⟨_, hreq⟩ => pure_sepConj_intro_left hreq Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, hashRehashNewSpec]
        exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec allocPre allocMid block targetBc)
    rehash_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec allocAfterNew allocPost block oldBc oldBucketsPtr)) := by
    by_cases hO0 : oldBc = 0#64
    · refine fnSpecAt_false_pre fun xs => ?_
      cases xs with
      | nil => exact Entails.rfl
      | cons a tl =>
        cases tl with
        | nil => exact Entails.rfl
        | cons b tl2 =>
          cases tl2 with
          | nil => exact pure_sepConj_elim_left fun ⟨hne, _, _, _⟩ => (hne hO0).elim
          | cons _ _ => exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel hO0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, hashRehashDeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, hashRehashDeleteSpec]
        exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := delV4Spec allocAfterNew allocPost block oldBc oldBucketsPtr)
    rehash_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn
  have hMsFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memsetV4Spec targetBc)) := by
    by_cases hT0 : targetBc = 0#64
    · refine fnSpecAt_false_pre fun xs => ?_
      cases xs with
      | nil => exact Entails.rfl
      | cons a tl =>
        cases tl with
        | nil => exact Entails.rfl
        | cons b tl2 =>
          cases tl2 with
          | nil => exact Entails.rfl
          | cons c tl3 =>
            cases tl3 with
            | nil => exact pure_sepConj_elim_left fun ⟨hne, _⟩ => (hne hT0).elim
            | cons _ _ => exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hmemset hT0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, memsetV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, memsetUninitSpec]
        exact pure_sepConj_elim_left fun ⟨_, hle⟩ => pure_sepConj_intro_left hle Entails.rfl
      · intro rb rb' _
        dsimp only [V4CallSpec.toCallSpec, memsetV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, memsetUninitSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := memsetV4Spec targetBc)
    rehash_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMsFn

private theorem rehash_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwBadArraySym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDoRehashUniqueId realId)
      (hashRehashSymMap throwBadArraySym)).atomAddr
      hashTableDoRehashUniqueCanonAtom.id = pl.atomAddr realId := by
  dsimp only [pullPlacement0, hashAtomIdMap1, hashTableDoRehashUniqueCanonAtom,
    canonHashTableDoRehashUniqueId]
  simp

private theorem rehash_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwBadArraySym sym : String) (hne : sym ≠ stdHashThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDoRehashUniqueId realId)
      (hashRehashSymMap throwBadArraySym)).symAddr sym = pl.symAddr sym := by
  simp [pullPlacement0, hashRehashSymMap, hne]

private theorem rehash_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      hashTableDoRehashUnique_ccTable.lookup cId = some c →
      callConvToCallSig? c (rehashStackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (rehashSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) (48 + Nat.max newStack deleteStack) .sysv
      hashTableDoRehashUnique_l2 := by
  let idMap := hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id
  let symMap := hashRehashSymMap throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded hashTableDoRehashUniqueCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDoRehashUnique_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded hashTableDoRehashUniqueCanonAtom
      hashTableDoRehashUnique_hints pl' :=
    Entails.trans hVenLive (rehash_pull_liveVeneers hMatch)
  let stackOf := rehashStackOf newStack deleteStack
  have hStackLe : ∀ d ∈ hashTableDoRehashUnique_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [hashTableDoRehashUnique_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
    · exact Nat.zero_le _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    hashTableDoRehashUniqueCanonAtom pl' ctx
    hashTableDoRehashUnique_ccTable hashTableDoRehashUnique_cc
    hashTableDoRehashUnique_hints hashTableDoRehashUnique_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) rehash_noTls hCode' hVen'
    hashTableDoRehashUnique_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [hashTableDoRehashUnique_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact rehash_pull_symAddr_std pl real.id throwBadArraySym "_Znwm" (by decide)
        simpa [rehashSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact rehash_pull_symAddr_std pl real.id throwBadArraySym "_ZdlPvm" (by decide)
        simpa [rehashSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" := by
          change pl'.symAddr "memset" + 0#64 = pl.symAddr "memset"
          rw [BitVec.add_zero]
          exact rehash_pull_symAddr_std pl real.id throwBadArraySym "memset" (by decide)
        simpa [rehashSymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := hashTableDoRehashUnique_l2)
    (fnLo := hashTableDoRehashUnique_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers hashTableDoRehashUnique_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr hashTableDoRehashUniqueCanonAtom.id = pl.atomAddr real.id :=
    rehash_pull_atomAddr pl real.id throwBadArraySym
  simpa only [hEntryEq, rehash_cc_eq, rehash_frame_eq] using hLo2

/-! ## 5. Public Parametric Theorems (`FnSpecAt` & `AbiCallOk`, Live-Veneers & `AtomVeneersLoaded`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<true>(size_t)` atom matching
    `hashTableDoRehashUniqueCanonAtom`, requiring only live-site veneers (`0x2c`, `0x50`, `0x6c`;
    dead throw site `0x13c` unconstrained). -/
theorem libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec (if targetBc = 0#64 then allocPre else allocMid) allocPost block
        oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashUniqueCallSpec block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := rehashExt pl entry allocPre allocMid allocPost block oldBc oldBucketsPtr targetBc
  let stackOf := rehashStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    rehashExt_sound allocPre allocMid allocPost block oldBc oldBucketsPtr targetBc
      newStack deleteStack hnew hdel hmemset
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 3) .sysv hashTableDoRehashUnique_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact rehash_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0)
    (sn := 48 + Nat.max newStack deleteStack)
    (fn := hashTableDoRehashUnique_l2)
    (spec := hashTableDoRehashUniqueCallSpec block allocPre allocMid allocPost
      thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack)
    hExt rehash_cc0 rfl (by simp [stackOf, rehashStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, hashTableDoRehashUniqueCallSpec,
    CallSpec.ofAbiSpec, hashTableDoRehashUniqueSpec]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased rehashProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 2 a fun _ => matchGprList 0 rets fun _ =>
        rehashPost block allocPre allocMid allocPost thisPtr oldBc targetBc dqHash nodes []))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hTargetLt, hSentNe⟩ => ?_
  subst x0; subst x1
  dsimp only [matchGprList]
  have hPostEq : (fun rets => matchGprList 0 rets fun _ =>
        rehashPost block allocPre allocMid allocPost thisPtr oldBc targetBc dqHash nodes []) =
      rehashPost block allocPre allocMid allocPost thisPtr oldBc targetBc dqHash nodes :=
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact rehash_wp block allocPre allocMid allocPost thisPtr oldBucketsPtr oldBc targetBc
    oldBuckets dqHash nodes hTargetLt hSentNe

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for `std::__1::__hash_table::__do_rehash<true>`,
    requiring only live-site veneers (`0x2c`, `0x50`, `0x6c`). -/
theorem libcxx_hashTable_doRehash_unique_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec (if targetBc = 0#64 then allocPre else allocMid) allocPost block
        oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashUniqueSpec block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 0) (sn := 48 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt block allocPre allocMid allocPost
      thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack
      hMatch hCode hVenLive hnew hdel hmemset)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt`. -/
theorem libcxx_hashTable_doRehash_unique_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec (if targetBc = 0#64 then allocPre else allocMid) allocPost block
        oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashUniqueCallSpec block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack) :=
  libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt block allocPre allocMid allocPost
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack
    hMatch hCode (Entails.trans hVen hashTableDoRehashUnique_liveVeneers_of_atomVeneersLoaded)
    hnew hdel hmemset

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_hashTable_doRehash_unique_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_doRehash_unique_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (newStack deleteStack : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec allocPre allocMid block (targetBc.toNat * 8) newStack))
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec (if targetBc = 0#64 then allocPre else allocMid) allocPost block
        oldBucketsPtr (oldBc.toNat * 8) deleteStack))
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashUniqueSpec block allocPre allocMid allocPost
        thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack) :=
  libcxx_hashTable_doRehash_unique_liveVeneers_abi_ok block allocPre allocMid allocPost
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes newStack deleteStack
    hMatch hCode (Entails.trans hVen hashTableDoRehashUnique_liveVeneers_of_atomVeneersLoaded)
    hnew hdel hmemset

/-! ## 6. `CxxAbiIface` & `CxxHashTableAt` Specializations -/

/-- Budgeted `CxxAbiIface` specialization of `hashTableDoRehashUniqueSpec`. -/
@[expose] def hashTableDoRehashUniqueCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := targetBc.toNat * 8
  let physMid := if targetBc = 0#64 then physAvail
    else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := if targetBc = 0#64 then slotsAvail
    else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  let physPost := physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)
  hashTableDoRehashUniqueSpec cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap physPost slotsMid)
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `hashTableDoRehashUniqueCxxAbiSpec`. -/
@[expose] def hashTableDoRehashUniqueCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr oldBucketsPtr oldBc targetBc
      oldBuckets dqHash nodes physAvail slotsAvail)

end -- public section

private theorem cxxAbi_hashRehashNew_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (hashRehashNewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [hashRehashNewSpec]
  refine Reaches.conseq (P' := ⌜rb0.x0 = BitVec.ofNat 64 reqBytes⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cxx.newStackNeed ∗ cxx.Heap physAvail slotsAvail))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hReqEq : max rb0.x0.toNat 1 = reqBytes := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact Nat.max_eq_left hPos
  have hCall := hNew rb0 cxx.newStackNeed hsp (Nat.le_refl _)
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hReqEq] at hCall
  refine Reaches.conseq ?_ (fun _ => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cxx.newStackNeed ∗
          cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, _, hle64⟩ => ?_
    exact pure_sepConj_intro_left ⟨hne, hle64⟩ Entails.rfl

private theorem cxxAbi_hashRehashDelete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (oldBuf : BitVec 64) (oldBytes physMid slotsMid : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (hashRehashDeleteSpec
        (cxx.Heap physMid slotsMid)
        (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
        cxx.Block oldBuf oldBytes cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hCxx
    (cxx.delete_sized_block_ok oldBuf oldBytes physMid slotsMid)
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf oldBytes physMid slotsMid
      cxx.deleteStackNeed)
    (spec' := hashRehashDeleteSpec (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
      cxx.Block oldBuf oldBytes cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ ?_ hDel
  · intro rb
    dsimp only [hashRehashDeleteSpec, freeBlockBudgetSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
      pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
  · intro _ _; exact Entails.rfl

private theorem hashBucketsWf_entry_of_meta {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {ns : List (CxxHashEntry α)}
    (hwf : HashBucketsWf bc sentinel buckets (ns.map CxxHashEntry.toMeta)
      HashNodeMeta.ptr HashNodeMeta.hash) :
    HashBucketsWf bc sentinel buckets ns CxxHashEntry.ptr CxxHashEntry.hash := by
  refine ⟨hwf.1, fun b hb => ?_⟩
  obtain ⟨h0, hne⟩ := hwf.2 b hb
  refine ⟨fun hz x hx => h0 hz (CxxHashEntry.toMeta x) (List.mem_map_of_mem hx), fun hnz => ?_⟩
  obtain ⟨preM, midM, sufM, hmap, hmidNe, hmid, hps, hbp⟩ := hne hnz
  have hpre : preM = (ns.take preM.length).map CxxHashEntry.toMeta := by
    rw [List.map_take, hmap, List.append_assoc, List.take_left' rfl]
  have hrest1 : midM ++ sufM = (ns.drop preM.length).map CxxHashEntry.toMeta := by
    rw [List.map_drop, hmap, List.append_assoc, List.drop_left' rfl]
  let pre := ns.take preM.length
  let mid := (ns.drop preM.length).take midM.length
  let suf := (ns.drop preM.length).drop midM.length
  have hmidEq : midM = mid.map CxxHashEntry.toMeta := by
    dsimp only [mid]
    rw [List.map_take, ← hrest1, List.take_left' rfl]
  have hsufEq : sufM = suf.map CxxHashEntry.toMeta := by
    dsimp only [suf]
    rw [List.map_drop, ← hrest1, List.drop_left' rfl]
  refine ⟨pre, mid, suf, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pre, mid, suf]
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · intro hnil; rw [hnil, List.map_nil] at hmidEq; exact hmidNe hmidEq
  · intro x hx; exact hmid (CxxHashEntry.toMeta x) (hmidEq ▸ List.mem_map_of_mem hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hps (CxxHashEntry.toMeta x) (List.mem_append_left _ (hpre ▸ List.mem_map_of_mem hx1))
    · exact hps (CxxHashEntry.toMeta x) (List.mem_append_right _ (hsufEq ▸ List.mem_map_of_mem hx2))
  · rw [hbp, hpre, hashLastPtr_map]; rfl

public section

/-- `CxxAbiIface` specialization of `libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt`. -/
theorem libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashUniqueCxxAbiCallSpec cxx thisPtr oldBucketsPtr oldBc targetBc
        oldBuckets dqHash nodes physAvail slotsAvail) := by
  let reqBytes := targetBc.toNat * 8
  let physMid := if targetBc = 0#64 then physAvail
    else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := if targetBc = 0#64 then slotsAvail
    else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  let physPost := physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)
  refine libcxx_hashTable_doRehash_unique_liveVeneers_fnSpecAt cxx.Block
    (cxx.Heap physAvail slotsAvail) (cxx.Heap physMid slotsMid) (cxx.Heap physPost slotsMid)
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (fun hT0 => by
      have hPos : 1 ≤ reqBytes := by
        have hnz : targetBc.toNat ≠ 0 := fun hz => hT0 (BitVec.eq_of_toNat_eq hz)
        dsimp only [reqBytes]; omega
      have hNew := cxxAbi_hashRehashNew_ok cxx hCxx reqBytes physAvail slotsAvail
        hPos (hMax hT0) (hPhys hT0) (hSlots hT0)
      simpa only [physMid, slotsMid, hT0, ↓reduceIte] using hNew)
    (fun _ => by
      have hDel := cxxAbi_hashRehashDelete_ok cxx hCxx oldBucketsPtr (oldBc.toNat * 8)
        physMid slotsMid
      by_cases hT0 : targetBc = 0#64
      · simpa only [physMid, slotsMid, physPost, hT0, ↓reduceIte] using hDel
      · simpa only [physMid, slotsMid, physPost, hT0, ↓reduceIte] using hDel)
    hmemset

/-- `CxxAbiIface` specialization of `libcxx_hashTable_doRehash_unique_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr oldBucketsPtr oldBc targetBc
        oldBuckets dqHash nodes physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 0)
    (sn := 48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_fnSpecAt cxx hCxx
      thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes physAvail slotsAvail
      hMax hPhys hSlots hMatch hCode hVenLive hmemset)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` `FnSpecAt` wrapper. -/
theorem libcxx_hashTable_doRehash_unique_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashUniqueCxxAbiCallSpec cxx thisPtr oldBucketsPtr oldBc targetBc
        oldBuckets dqHash nodes physAvail slotsAvail) :=
  libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_fnSpecAt cxx hCxx
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes physAvail slotsAvail
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen hashTableDoRehashUnique_liveVeneers_of_atomVeneersLoaded) hmemset

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` `AbiCallOk` wrapper. -/
theorem libcxx_hashTable_doRehash_unique_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac) (nodes : List HashNodeMeta)
    (physAvail slotsAvail : Nat)
    (hMax : targetBc ≠ 0#64 → targetBc.toNat * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : targetBc ≠ 0#64 → Mallocng.Pure.mallocPhysCost (targetBc.toNat * 8) ≤ physAvail)
    (hSlots : targetBc ≠ 0#64 → Mallocng.Pure.mallocSlotsCost (targetBc.toNat * 8) ≤ slotsAvail)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashUniqueCxxAbiSpec cxx thisPtr oldBucketsPtr oldBc targetBc
        oldBuckets dqHash nodes physAvail slotsAvail) :=
  libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_abi_ok cxx hCxx
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets dqHash nodes physAvail slotsAvail
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen hashTableDoRehashUnique_liveVeneers_of_atomVeneersLoaded) hmemset

/-- Reassemble `CxxHashTableAt` after `__do_rehash<true>` relinks the node header chain into
    `rehashUniqueOrder targetBc (nodes.map CxxHashEntry.toMeta)`, framing arbitrary key/value
    payloads `elemRep` and node allocator tokens `nodeBlock`. -/
theorem cxxHashTableAt_of_rehash_unique {α : Type}
    (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → SepProp) (bucketBlock : BitVec 64 → Nat → SepProp)
    {thisPtr newBucketsPtr targetBc : BitVec 64} {newBuckets : List (BitVec 64)}
    {nodes : List (CxxHashEntry α)} {mlf : BitVec 32}
    (hne : thisPtr ≠ 0#64) (hal : thisPtr.toNat % 8 = 0)
    (hbnd : thisPtr.toNat + HASH_TABLE_OBJ_SIZE ≤ 2 ^ 64) (hlen : nodes.length < 2 ^ 64)
    (hwf : HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
      (rehashUniqueOrder targetBc (nodes.map CxxHashEntry.toMeta))
      HashNodeMeta.ptr HashNodeMeta.hash) :
    (ptsToU64 thisPtr .full newBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full targetBc ∗
      ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
      ptsToU32 (thisPtr + 32#64) .full mlf ∗
      (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad) ∗
      CxxBucketListAt bucketBlock newBucketsPtr targetBc newBuckets ∗
      HashChainHdrOwn .full (thisPtr + 16#64)
        (rehashUniqueOrder targetBc (nodes.map CxxHashEntry.toMeta)) ∗
      CxxHashPayloadsAt valOff elemRep nodeBlock nodes) ⊢
      CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr
        (rehashUniqueOrderOn CxxHashEntry.hash targetBc nodes) mlf := by
  let nodes' := rehashUniqueOrderOn CxxHashEntry.hash targetBc nodes
  have hMap : nodes'.map CxxHashEntry.toMeta =
      rehashUniqueOrder targetBc (nodes.map CxxHashEntry.toMeta) :=
    rehashUniqueOrderOn_map CxxHashEntry.hash HashNodeMeta.hash CxxHashEntry.toMeta
      targetBc nodes (fun _ _ => rfl)
  have hPerm : nodes'.Perm nodes := rehashUniqueOrderOn_perm CxxHashEntry.hash targetBc nodes
  have hLenEq : nodes'.length = nodes.length := hPerm.length_eq
  have hWfEntry : HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes'
      CxxHashEntry.ptr CxxHashEntry.hash :=
    hashBucketsWf_entry_of_meta (hMap.symm ▸ hwf)
  refine Entails.trans ?_
    (cxxHashTableAt_of_raw valOff elemRep nodeBlock bucketBlock
      thisPtr newBucketsPtr targetBc newBuckets nodes' mlf)
  unfold CxxHashTableRawAt
  refine pure_sepConj_intro_left ⟨hne, hal, hbnd, by omega, hWfEntry⟩ ?_
  rw [hLenEq, ← hMap]
  have hChain := cxxHashChainAt_of_hdr_perm_exact valOff elemRep nodeBlock (thisPtr + 16#64) hPerm
  ipm enter as [h0, h8, h24, h32, hPad, hBL, hHdr, hPay]
  ipm have hCh consuming [hHdr, hPay] by hChain
  ipm frame!

/-- High-level `CxxHashTableAt` AAPCS64 `AbiSpec` for `__do_rehash<true>(size_t)` over arbitrary
    element representation `elemRep` and `CxxAbiIface`. -/
@[expose] def hashTableDoRehashUniqueTableCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → SepProp)
    (thisPtr targetBc : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  pre := fun rb =>
    let reqBytes := targetBc.toNat * 8
    ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
      targetBc.toNat < 2 ^ 61 ∧
      (targetBc = 0#64 → nodes = []) ∧
      (targetBc ≠ 0#64 →
        reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail)⌝ ∗
    CxxHashTableAt valOff elemRep nodeBlock cxx.Block thisPtr nodes mlf ∗
    cxx.Heap physAvail slotsAvail
  post := fun _ _ =>
    let reqBytes := targetBc.toNat * 8
    let physMid := if targetBc = 0#64 then physAvail
      else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
    let slotsMid := if targetBc = 0#64 then slotsAvail
      else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
    CxxHashTableAt valOff elemRep nodeBlock cxx.Block thisPtr
      (rehashUniqueOrderOn CxxHashEntry.hash targetBc nodes) mlf ∗
    (∃ₛ phys' slots' : Nat, ⌜physMid ≤ phys' ∧ slotsMid ≤ slots'⌝ ∗ cxx.Heap phys' slots')

#derive_abi_frames hashTableDoRehashUniqueTableCxxAbiSpec

/-- V2 `CallSpec` corresponding to `hashTableDoRehashUniqueTableCxxAbiSpec`. -/
@[expose] def hashTableDoRehashUniqueTableCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → SepProp)
    (thisPtr targetBc : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (hashTableDoRehashUniqueTableCxxAbiSpec cxx valOff elemRep nodeBlock
      thisPtr targetBc nodes mlf physAvail slotsAvail)

/-- High-level `CxxHashTableAt` + `CxxAbiIface` `AbiCallOk` theorem for
    `std::__1::__hash_table::__do_rehash<true>(size_t)` (live-only veneers). -/
theorem libcxx_hashTable_doRehash_unique_table_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → SepProp)
    (thisPtr targetBc : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDoRehashUniqueTableCxxAbiSpec cxx valOff elemRep nodeBlock
        thisPtr targetBc nodes mlf physAvail slotsAvail) := by
  let sn := 48 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  let reqBytes := targetBc.toNat * 8
  let physMid := if targetBc = 0#64 then physAvail
    else physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := if targetBc = 0#64 then slotsAvail
    else slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [hashTableDoRehashUniqueTableCxxAbiSpec]
  refine Reaches.conseq
    (P' := ⌜rb0.x0 = thisPtr ∧ rb0.x1 = targetBc ∧ targetBc.toNat < 2 ^ 61 ∧
        (targetBc = 0#64 → nodes = []) ∧
        (targetBc ≠ 0#64 →
          reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗
        CxxHashTableAt valOff elemRep nodeBlock cxx.Block thisPtr nodes mlf ∗
        cxx.Heap physAvail slotsAvail))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hTargetLt, hZeroNil, hBud⟩ => ?_
  unfold CxxHashTableAt
  refine Reaches.conseq
    (P' := (∃ₛ (oldBucketsPtr oldBc : BitVec 64) (oldBuckets : List (BitVec 64)),
        CxxHashTableRawAt valOff elemRep nodeBlock cxx.Block
          thisPtr oldBucketsPtr oldBc oldBuckets nodes mlf) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗ cxx.Heap physAvail slotsAvail))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oldBucketsPtr => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oldBc => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oldBuckets => ?_
  unfold CxxHashTableRawAt
  refine Reaches.conseq
    (P' := ⌜thisPtr ≠ 0#64 ∧ thisPtr.toNat % 8 = 0 ∧
        thisPtr.toNat + HASH_TABLE_OBJ_SIZE ≤ 2 ^ 64 ∧ nodes.length < 2 ^ 64 ∧
        HashBucketsWf oldBc (thisPtr + 16#64) oldBuckets nodes
          CxxHashEntry.ptr CxxHashEntry.hash⌝ ∗
      ((ptsToU64 thisPtr .full oldBucketsPtr ∗ ptsToU64 (thisPtr + 8#64) .full oldBc ∗
        ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
        ptsToU32 (thisPtr + 32#64) .full mlf ∗
        (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad) ∗
        CxxBucketListAt cxx.Block oldBucketsPtr oldBc oldBuckets ∗
        CxxHashChainAt valOff elemRep nodeBlock (thisPtr + 16#64) nodes) ∗
       (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗ cxx.Heap physAvail slotsAvail)))
    (by sep_perm) (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hThisNe, hThisAl, hThisBnd, hNodesLen, _⟩ => ?_
  have hSentNe : thisPtr + 16#64 ≠ 0#64 := by
    intro hz
    have h1 : (thisPtr + 16#64).toNat = 0 := by rw [hz]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64)] at h1
    have hlt : thisPtr.toNat + 16 < 2 ^ 64 := by
      dsimp only [HASH_TABLE_OBJ_SIZE] at hThisBnd; omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  have hBase := libcxx_hashTable_doRehash_unique_cxxAbi_liveVeneers_abi_ok cxx hCxx
    thisPtr oldBucketsPtr oldBc targetBc oldBuckets .full (nodes.map CxxHashEntry.toMeta)
    physAvail slotsAvail (fun h => (hBud h).1) (fun h => (hBud h).2.1) (fun h => (hBud h).2.2)
    hMatch hCode hVenLive hmemset
  let Frame : SepProp :=
    ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
    ptsToU32 (thisPtr + 32#64) .full mlf ∗
    (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad) ∗
    CxxHashPayloadsAt valOff elemRep nodeBlock nodes
  have hCall := Reaches.frame Frame (hBase rb0 sn hsp (Nat.le_refl _))
  dsimp only [hashTableDoRehashUniqueCxxAbiSpec, hashTableDoRehashUniqueSpec] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by dsimp only [Frame]; sep_perm :
      (⌜rb0.x0 = thisPtr ∧ rb0.x1 = targetBc ∧ targetBc.toNat < 2 ^ 61 ∧
          thisPtr + 16#64 ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗
          ptsToU64 thisPtr .full oldBucketsPtr ∗
          ptsToU64 (thisPtr + 8#64) .full oldBc ∗
          CxxBucketListAt cxx.Block oldBucketsPtr oldBc oldBuckets ∗
          HashChainHdrOwn .full (thisPtr + 16#64) (nodes.map CxxHashEntry.toMeta) ∗
          cxx.Heap physAvail slotsAvail ∗
          Frame)) ⊢ _)
    refine pure_sepConj_intro_left ⟨hx0, hx1, hTargetLt, hSentNe⟩ ?_
    have hSplit := cxxHashChainAt_split_hdr valOff elemRep nodeBlock (thisPtr + 16#64) nodes
    dsimp only [Frame]
    ipm enter as [[h0, h8, h24, h32, hPad, hBL, hCh], [hC, hR, hSt, hHp]]
    ipm have [hHdr, hPay] consuming hCh by hSplit
    ipm frame!
  · have hHeapPack :
        (if oldBc = 0#64 then
          if targetBc = 0#64 then cxx.Heap physAvail slotsAvail else cxx.Heap physMid slotsMid
        else cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)) slotsMid) ⊢
        ∃ₛ phys' slots' : Nat, ⌜physMid ≤ phys' ∧ slotsMid ≤ slots'⌝ ∗ cxx.Heap phys' slots' := by
      by_cases hO0 : oldBc = 0#64
      · simp only [hO0, ↓reduceIte]
        have hEq : (if targetBc = 0#64 then cxx.Heap physAvail slotsAvail
            else cxx.Heap physMid slotsMid) = cxx.Heap physMid slotsMid := by
          by_cases hT0 : targetBc = 0#64 <;> simp [physMid, slotsMid, hT0]
        rw [hEq]
        refine Entails.trans
          (pure_sepConj_intro_left (⟨Nat.le_refl _, Nat.le_refl _⟩ :
            physMid ≤ physMid ∧ slotsMid ≤ slotsMid) Entails.rfl) ?_
        refine Entails.trans
          (sepExists_intro (fun s => ⌜physMid ≤ physMid ∧ slotsMid ≤ s⌝ ∗ cxx.Heap physMid s) slotsMid) ?_
        exact sepExists_intro (fun p => ∃ₛ s, ⌜physMid ≤ p ∧ slotsMid ≤ s⌝ ∗ cxx.Heap p s) physMid
      · simp only [hO0, ↓reduceIte]
        let p' := physMid + Mallocng.Pure.freePhysRefund (oldBc.toNat * 8)
        refine Entails.trans
          (pure_sepConj_intro_left (⟨Nat.le_add_right _ _, Nat.le_refl _⟩ :
            physMid ≤ p' ∧ slotsMid ≤ slotsMid) Entails.rfl) ?_
        refine Entails.trans
          (sepExists_intro (fun s => ⌜physMid ≤ p' ∧ slotsMid ≤ s⌝ ∗ cxx.Heap p' s) slotsMid) ?_
        exact sepExists_intro (fun p => ∃ₛ s, ⌜physMid ≤ p ∧ slotsMid ≤ s⌝ ∗ cxx.Heap p s) p'
    rw [sepConj_assoc]
    refine sepConj_mono_right _ ?_
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun rb' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine sepConj_mono_right _ ?_
    by_cases hT0 : targetBc = 0#64
    · have hNil := hZeroNil hT0
      subst hT0; subst hNil
      simp only [↓reduceIte, List.map_nil, hashChainHdrOwn_nil, rehashUniqueOrderOn,
        List.length_nil]
      refine Entails.trans ?_ (sepConj_mono
        (cxxHashTableAt_of_raw valOff elemRep nodeBlock cxx.Block thisPtr 0#64 0#64 [] [] mlf)
        hHeapPack)
      unfold CxxHashTableRawAt
      rw [cxxHashChainAt_nil]
      dsimp only [Frame]
      ipm enter as [[h0, h8, h16, hHp], [h24, h32, hPad, hPay]]
      ipm have hBL by (cxxBucketListAt_empty cxx.Block)
      ipm frame!
      exact ⟨hThisNe, hThisAl, hThisBnd, hashBucketsWf_zero (thisPtr + 16#64) _ _⟩
    · simp only [hT0, ↓reduceIte]
      simp only [physMid, slotsMid, hT0, ↓reduceIte] at hHeapPack
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newBucketsPtr => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newBuckets => ?_
      dsimp only [Frame]
      change _ ⊢ CxxHashTableAt valOff elemRep nodeBlock cxx.Block thisPtr
          (rehashUniqueOrderOn CxxHashEntry.hash targetBc nodes) mlf ∗ _
      ipm enter as [[h0, h8, hBL, hHdr, pure hWf, hHp], [h24, h32, hPad, hPay]]
      ipm have hTbl consuming [h0, h8, h24, h32, hPad, hBL, hHdr, hPay] by
        (cxxHashTableAt_of_rehash_unique valOff elemRep nodeBlock cxx.Block
          hThisNe hThisAl hThisBnd hNodesLen hWf)
      ipm have hHp' consuming hHp by hHeapPack
      ipm frame!

/-- Convenience V2 `FnSpecAt` wrapper for `libcxx_hashTable_doRehash_unique_table_abi_ok`. -/
theorem libcxx_hashTable_doRehash_unique_table_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (valOff : BitVec 64) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → SepProp)
    (thisPtr targetBc : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl)
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDoRehashUniqueTableCxxAbiCallSpec cxx valOff elemRep nodeBlock
        thisPtr targetBc nodes mlf physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_hashTable_doRehash_unique_table_abi_ok cxx hCxx valOff elemRep nodeBlock
      thisPtr targetBc nodes mlf physAvail slotsAvail hMatch hCode hVenLive hmemset)

end -- public section

end VerifiedLibraries.Libcxx.Hash

