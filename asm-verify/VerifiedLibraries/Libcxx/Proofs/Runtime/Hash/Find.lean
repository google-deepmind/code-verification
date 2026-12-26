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
public import ProofLib.Arm64.Sep.Array
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.HashTableFindDecomp
import VerifiedLibraries.Libcxx.Generated.HashTableFindConstDecomp

/-!
# ProofLib V5 Machine Proofs for LLVM 22 `libc++` `std::__1::__hash_table::find<std::string_view>`

Placement-generic ProofLib V5 Tier 0 (`MidProg`) verification of both non-const
(`hashTableFindCanonAtom`, `65` insns, `80` B frame) and const (`hashTableFindConstCanonAtom`,
`65` insns, `80` B frame) `std::__1::__hash_table::find(const std::string_view&)`, parameterized
over any hash function `hashFn : List (BitVec 8) → BitVec 64` and `bcmp` implementation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashTableFindDecomp
open VerifiedLibraries.Libcxx.Generated.HashTableFindConstDecomp

/-! ## 1. Public Callee & `find` Contracts -/

public section

/-- Hash-algorithm-agnostic `AbiSpec` for `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def hashMemoryAbiSpec (hashFn : List (BitVec 8) → BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo ptr dq bs
  post _ rb' := ⌜rb'.x0 = hashFn bs⌝ ∗ ptsTo ptr dq bs

/-- Equality-test `AbiSpec` for `bcmp(p1, p2, len)` returning `w0 = 0 ↔ bs1 = bs2`. -/
@[expose] def bcmpAbiSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post _ rb' := ⌜rb'.x0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

/-- Read-only spatial resources preserved by `std::__1::__hash_table::find(const string_view&)`:
    table header (`+0` bucketsPtr, `+8` bc, `+24` size), `string_view` key argument + bytes,
    and (when `bc ≠ 0 ∧ size ≠ 0`) the bucket array plus bucket-entry link and `HashChainRo` suffix. -/
@[expose] def hashTableFindRoRes (thisPtr keyArgPtr keyPtr : BitVec 64)
    (dqTbl dqArg dqKey dqLink dqRo : Dfrac) (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64) (keyBytes : List (BitVec 8))
    (suffix : List HashNodeRo) : SepProp :=
  ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
  ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
  ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
  ptsTo keyPtr dqKey keyBytes ∗
  (if bc ≠ 0#64 ∧ size ≠ 0#64 then
    PtsToU64Array bucketsPtr dqTbl buckets ∗
    (if bptr ≠ 0#64 then ptsToU64 bptr dqLink headPtr ∗ HashChainRo dqLink dqRo headPtr suffix
     else emp)
   else emp)

/-- V1 `AbiSpec` for read-only bucket-suffix `std::__1::__hash_table::find(const string_view&)`. -/
@[expose] def hashTableFindRoSpec (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16) : AbiSpec where
  stackNeed := 80 + max hashStack bcmpStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = keyArgPtr ∧ keyBytes.length < 2 ^ 64 ∧
      (bc ≠ 0#64 → size ≠ 0#64 → buckets.length = bc.toNat ∧
        bptr = buckets.getD (constrainHash (hashFn keyBytes) bc).toNat 0#64)⌝ ∗
    hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
      bucketsPtr bc size buckets bptr headPtr keyBytes suffix
  post _ rb' :=
    ⌜rb'.x0 = hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes suffix⌝ ∗
    hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
      bucketsPtr bc size buckets bptr headPtr keyBytes suffix

/-- V2 `CallSpec` for read-only bucket-suffix `std::__1::__hash_table::find(const string_view&)`. -/
@[expose] def hashTableFindRoCallSpec (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16) : CallSpec :=
  .fn2 (stackNeed := 80 + max hashStack bcmpStack)
    (pre := fun x0 x1 =>
      ⌜x0 = thisPtr ∧ x1 = keyArgPtr ∧ keyBytes.length < 2 ^ 64 ∧
        (bc ≠ 0#64 → size ≠ 0#64 → buckets.length = bc.toNat ∧
          bptr = buckets.getD (constrainHash (hashFn keyBytes) bc).toNat 0#64)⌝ ∗
      hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix)
    (post := fun _ _ r0 =>
      ⌜r0 = hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes suffix⌝ ∗
      hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix)

/-- Convenience corollary connecting `hashTableFindRoSpec`'s return value directly to
    `nodes.find? (fun n => n.key == keyBytes)` under `HashBucketsWf` and `HashConsistentWith`. -/
theorem hashTableFindRo_result_eq_find?
    {hashFn : List (BitVec 8) → BitVec 64} {bc sentinel size bptr : BitVec 64}
    {keyBytes : List (BitVec 8)} {buckets : List (BitVec 64)} {nodes suffix : List HashNodeRo}
    (hbc0 : bc = 0#64 → nodes = []) (hsz0 : size = 0#64 → nodes = [])
    (hwf : HashBucketsWf bc sentinel buckets nodes HashNodeRo.ptr HashNodeRo.hash)
    (hcons : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes)
    (hbptr : bc ≠ 0#64 → bptr = buckets.getD (constrainHash (hashFn keyBytes) bc).toNat 0#64)
    (hsuf : bc ≠ 0#64 → size ≠ 0#64 → bptr ≠ 0#64 →
      ∃ pre mid suf, nodes = pre ++ mid ++ suf ∧
        (∀ n ∈ mid, (constrainHash n.hash bc).toNat = (constrainHash (hashFn keyBytes) bc).toNat) ∧
        (∀ n ∈ pre ++ suf, (constrainHash n.hash bc).toNat ≠ (constrainHash (hashFn keyBytes) bc).toNat) ∧
        suffix = mid ++ suf) :
    hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes suffix =
      ((nodes.find? (fun n => n.key == keyBytes)).map HashNodeRo.ptr).getD 0#64 :=
  hashTableFindResultRo_eq_find? hbc0 hsz0 hwf (fun n hn hk => by rw [hcons n hn, hk]) hbptr hsuf

/-- Whole-table owned spatial resources preserved by `std::__1::__hash_table::find`,
    parameterized over `HashChainSvOwn dqRo (thisPtr + 16#64) nodes`. -/
@[expose] def hashTableFindOwnRes (thisPtr keyArgPtr keyPtr : BitVec 64)
    (dqTbl dqArg dqKey dqRo : Dfrac) (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64)) (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo) : SepProp :=
  ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
  ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
  ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
  ptsTo keyPtr dqKey keyBytes ∗ PtsToU64Array bucketsPtr dqTbl buckets ∗
  HashChainSvOwn dqRo (thisPtr + 16#64) nodes

/-- V1 `AbiSpec` for whole-table `std::__1::__hash_table::find(const string_view&)` over
    `HashChainSvOwn dqRo (thisPtr + 16#64) nodes`. -/
@[expose] def hashTableFindOwnSpec (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16) : AbiSpec where
  stackNeed := 80 + max hashStack bcmpStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = keyArgPtr ∧ keyBytes.length < 2 ^ 64 ∧
      (bc = 0#64 → nodes = []) ∧ (size = 0#64 → nodes = []) ∧
      HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
    hashTableFindOwnRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
      bucketsPtr bc size buckets keyBytes nodes
  post _ rb' :=
    ⌜rb'.x0 = ((nodes.find? (fun n => n.key == keyBytes)).map HashNodeRo.ptr).getD 0#64⌝ ∗
    hashTableFindOwnRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
      bucketsPtr bc size buckets keyBytes nodes

/-- V2 `CallSpec` for whole-table `std::__1::__hash_table::find(const string_view&)` over
    `HashChainSvOwn dqRo (thisPtr + 16#64) nodes`. -/
@[expose] def hashTableFindOwnCallSpec (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16) : CallSpec :=
  .fn2 (stackNeed := 80 + max hashStack bcmpStack)
    (pre := fun x0 x1 =>
      ⌜x0 = thisPtr ∧ x1 = keyArgPtr ∧ keyBytes.length < 2 ^ 64 ∧
        (bc = 0#64 → nodes = []) ∧ (size = 0#64 → nodes = []) ∧
        HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
      hashTableFindOwnRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes)
    (post := fun _ _ r0 =>
      ⌜r0 = ((nodes.find? (fun n => n.key == keyBytes)).map HashNodeRo.ptr).getD 0#64⌝ ∗
      hashTableFindOwnRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes)

end

/-! ## 2. Pure & Separation Logic Helpers -/

private theorem ptsTo_va_le_2_64 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo p dq bs ⊢ ⌜p.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo p dq bs := by
  cases bs with
  | nil => exact pure_sepConj_intro_left (by simp; exact Nat.le_of_lt p.isLt) (Entails.refl _)
  | cons b tl =>
    ipm enter as [hPts]
    ipm have pure hVa borrowing hPts by ptsTo_va_bound (List.cons_ne_nil b tl)
    have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left (by omega) (Entails.refl _))

private theorem bv64_shl3_eq_ofNat_8_mul (idx : BitVec 64) :
    idx <<< (3#64 : BitVec 64) = BitVec.ofNat 64 (8 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem evalBinOp_udiv_of_ne_zero {x bc : BitVec 64} (hbc : bc ≠ 0#64) :
    evalBinOp BinOp.udiv W.w64 x bc = x / bc := by
  have h : (bc.toNat == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; exact hbc (BitVec.eq_of_toNat_eq h0)
  simp only [evalBinOp, h, Bool.false_eq_true, ↓reduceIte]

private theorem hashChainRo_eq_nil_of_zero {dqLink dqRo : Dfrac} {suffix : List HashNodeRo} :
    HashChainRo dqLink dqRo 0#64 suffix ⊢ ⌜suffix = []⌝ ∗ HashChainRo dqLink dqRo 0#64 suffix := by
  cases suffix with
  | nil => exact pure_sepConj_intro_left rfl (Entails.refl _)
  | cons n rest =>
    rw [hashChainRo_cons]
    refine pure_sepConj_elim_left fun h0 => ?_
    unfold HashNodeRoFields; rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun ⟨hnz, _⟩ => absurd h0.symm hnz

private theorem hashChainRo_cons_pack {dqLink dqRo : Dfrac} {n : HashNodeRo} {nextPtr : BitVec 64}
    {rest : List HashNodeRo} (hPure : n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64) :
    (ptsToU64 n.ptr dqLink nextPtr ∗ ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
     ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
     ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
     ptsTo n.keyPtr n.dqKey n.key ∗ HashChainRo dqLink dqRo nextPtr rest) ⊢
    HashChainRo dqLink dqRo n.ptr (n :: rest) := by
  rw [hashChainRo_cons]; unfold HashNodeRoFields
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
         ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key) ∗
        (ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest)) ?_
  exact sepConj_mono (pure_sepConj_intro_left hPure (Entails.refl _))
    (sepExists_intro (fun np => ptsToU64 n.ptr dqLink np ∗ HashChainRo dqLink dqRo np rest) nextPtr)

private theorem matchGprList_one_mono {f g : List (BitVec 64) → SepProp}
    (h : ∀ r, f [r] ⊢ g [r]) (rets : List Val) :
    matchGprList 1 rets f ⊢ matchGprList 1 rets g := by
  rcases rets with _ | ⟨r0, rest⟩
  · exact pure_elim False.elim
  · cases r0 with
    | int w r =>
      cases w <;> try exact pure_elim False.elim
      cases rest with
      | nil => simpa [matchGprList] using h r
      | cons _ _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

private theorem matchGprList_one_frame_mono {R : SepProp} {f g : List (BitVec 64) → SepProp}
    (h : ∀ r, (R ∗ f [r]) ⊢ g [r]) (rets : List Val) :
    (R ∗ matchGprList 1 rets f) ⊢ matchGprList 1 rets g := by
  rcases rets with _ | ⟨r0, rest⟩
  · exact pure_sepConj_elim_right False.elim
  · cases r0 with
    | int w r =>
      cases w <;> try exact pure_sepConj_elim_right False.elim
      cases rest with
      | nil => simpa [matchGprList] using h r
      | cons _ _ => exact pure_sepConj_elim_right False.elim
    | _ => exact pure_sepConj_elim_right False.elim

/-! ## 3. Non-Const → Const `wpFnTerm` Semantic Equivalence -/

private theorem evalCorePureOp_cmp_ne_w64_comm (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (a b : Val) :
    evalCorePureOp symAddr ab tls (.cmp .ne .w64) [a, b] =
      evalCorePureOp symAddr ab tls (.cmp .ne .w64) [b, a] := by
  simp only [evalCorePureOp, evalCmpPred]; congr 1; exact bne_comm

private theorem hashTableFind_blocks_eq_of_ne_12 (b : BlockId) (hb : b ≠ 12) :
    hashTableFind_l2.blocks[b]? = hashTableFindConst_l2.blocks[b]? := by
  by_cases hlt : b < 21
  · exact (by decide : ∀ k : Fin 21, k.val ≠ 12 →
      hashTableFind_l2.blocks[k.val]? = hashTableFindConst_l2.blocks[k.val]?) ⟨b, hlt⟩ hb
  · have h1 : hashTableFind_l2.blocks.length = 21 := by decide
    have h2 : hashTableFindConst_l2.blocks.length = 21 := by decide
    have hge : 21 ≤ b := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none (by rw [h1]; exact hge), List.getElem?_eq_none (by rw [h2]; exact hge)]

private theorem wpBlockStep_hashTableFind_eq_const
    (A : V4Arch SepProp) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → SepProp) (b : BlockId) (vs : List Val) :
    wpBlockStep A .erased envCtx cfg hashTableFind_l2 ab post tailPost onExit jump b vs =
      wpBlockStep A .erased envCtx cfg hashTableFindConst_l2 ab post tailPost onExit jump b vs := by
  unfold wpBlockStep
  by_cases hb : b = 12
  · subst hb
    have h12a : hashTableFind_l2.blocks[12]? = some (hashTableFind_l2.blocks[12]'(by decide)) := by simp
    have h12b : hashTableFindConst_l2.blocks[12]? = some (hashTableFindConst_l2.blocks[12]'(by decide)) := by simp
    rw [h12a, h12b]; dsimp only
    have hOpsA : (hashTableFind_l2.blocks[12]'(by decide)).ops =
        [Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [7, 0],
         Op.load .w64 0] ++ [Op.pure (.cmp .ne .w64) [0, 5]] := by decide
    have hOpsB : (hashTableFindConst_l2.blocks[12]'(by decide)).ops =
        [Op.pure (.const .w64 8#64) [], Op.pure (.bin .add .w64) [7, 0],
         Op.load .w64 0] ++ [Op.pure (.cmp .ne .w64) [5, 0]] := by decide
    have hTerm : (hashTableFind_l2.blocks[12]'(by decide)).term =
        (hashTableFindConst_l2.blocks[12]'(by decide)).term := by decide
    rw [hTerm, hOpsA, hOpsB, wpOps_append, wpOps_append]
    congr 1; apply congrArg (wpOps A .erased envCtx cfg ab onExit _ vs.reverse)
    funext env'; simp only [wpOps, wpOp, envGetList, List.map]; rw [evalCorePureOp_cmp_ne_w64_comm]
  · rw [hashTableFind_blocks_eq_of_ne_12 b hb]

private theorem wpFnTerm_hashTableFindConst_of_hashTableFind
    (A : V4Arch SepProp) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (args : List Val) (hLogic : A.logic = arm64V4Arch.logic := by rfl) :
    wpFnTerm A .erased envCtx cfg hashTableFind_l2 ab post tailPost onExit args ⊢
      wpFnTerm A .erased envCtx cfg hashTableFindConst_l2 ab post tailPost onExit args := by
  have h := wpBlockTerm_ind A .erased envCtx cfg hashTableFind_l2 ab post tailPost onExit
    (wpBlockTerm A .erased envCtx cfg hashTableFindConst_l2 ab post tailPost onExit)
    (fun b vs => by
      rw [wpBlockStep_hashTableFind_eq_const]
      exact wpBlockTerm_unfold A .erased envCtx cfg hashTableFindConst_l2 ab post tailPost onExit b vs)
    0 args
  rw [hLogic] at h; exact h

/-! ## 4. External Environment (`__hash_memory` & `bcmp`) & Soundness -/

private def findSymAddr (hashAddr bcmpAddr entryAddr : BitVec 64) : SymId → BitVec 64
  | 0 => hashAddr | 1 => bcmpAddr | _ => entryAddr

private def findStackOf (hashStack bcmpStack : Nat) : SymId → Nat
  | 0 => hashStack | 1 => bcmpStack | _ => 80 + max hashStack bcmpStack

private def hashV4Spec (hashFn : List (BitVec 8) → BitVec 64)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs[0]! = keyPtr ∧ xs[1]! = BitVec.ofNat 64 keyBytes.length ∧
      keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧ keyBytes.length < 2 ^ 64⌝ ∗ ptsTo keyPtr dqKey keyBytes)
    (fun _ rs => ⌜rs[0]! = hashFn keyBytes⌝ ∗ ptsTo keyPtr dqKey keyBytes)

private def bcmpV4SpecFam (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    (BitVec 64 × Dfrac × List (BitVec 8)) → V4CallSpec SepProp :=
  fun ⟨p1, dq1, bs1⟩ =>
    mkV4GprSpec 2 3 1
      (fun xs => ⌜xs[0]! = p1 ∧ xs[1]! = keyPtr ∧ xs[2]!.toNat = bs1.length ∧
        bs1.length = keyBytes.length ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧
        keyPtr.toNat + keyBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo keyPtr dqKey keyBytes)
      (fun _ rs => ⌜rs[0]!.truncate 32 = 0#32 ↔ bs1 = keyBytes⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo keyPtr dqKey keyBytes)

private def findExt (hashAddr bcmpAddr entryAddr : BitVec 64)
    (hashFn : List (BitVec 8) → BitVec 64) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (findSymAddr hashAddr bcmpAddr entryAddr) hashTableFind_ccTable).withCall
      0 1 (hashV4Spec hashFn keyPtr dqKey keyBytes)).withCallFam
    1 2 (bcmpV4SpecFam keyPtr dqKey keyBytes)

private theorem findExt_sound
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (hashAddr bcmpAddr entryAddr : BitVec 64) (hashFn : List (BitVec 8) → BitVec 64)
    (hashStack bcmpStack : Nat) (keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (hHash : AbiCallOk onExit hashAddr ctx (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit bcmpAddr ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    Arm64ExtSound onExit ctx (findExt hashAddr bcmpAddr entryAddr hashFn keyPtr dqKey keyBytes)
      (findStackOf hashStack bcmpStack) .sysv :=
  arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun x : BitVec 64 × Dfrac × List (BitVec 8) =>
      bcmpAbiSpec x.1 keyPtr x.2.1 dqKey x.2.2 keyBytes bcmpStack)
    (arm64ExtSound_withCall_abiCallOk_gpr
      (abiSpec := hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack)
      (arm64ExtSound_empty _ _ _) (by simp [Arm64EnvCtx.empty]; decide) (Nat.le_refl _)
      (fun rb => by simp [aapcs64GprVals, hashMemoryAbiSpec]; exact Entails.refl _)
      (fun rb rb' => by simp [aapcs64GprVals, hashMemoryAbiSpec]; exact Entails.refl _) hHash)
    (by simp [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.empty]; decide) (fun _ => Nat.le_refl _)
    (fun ⟨p1, dq1, bs1⟩ rb => by simp [aapcs64GprVals, bcmpAbiSpec]; exact Entails.refl _)
    (fun ⟨p1, dq1, bs1⟩ rb rb' => by simp [aapcs64GprVals, bcmpAbiSpec]; exact Entails.refl _)
    (fun ⟨p1, dq1, bs1⟩ => hBcmp p1 keyPtr dq1 dqKey bs1 keyBytes)

/-! ## 5. ProofLib V5 Tier 0 (`MidProg`) Body & Loop Proof -/

private theorem wp_find_loop
    {onExit : ProcessOutcome → Prop} (prog : MidProg) (hP1 : prog.fns 1 = none)
    (hashAddr bcmpAddr entryAddr : BitVec 64) (hashFn : List (BitVec 8) → BitVec 64)
    (keyPtr : BitVec 64) (dqKey dqLink dqRo : Dfrac) (bc : BitVec 64)
    (keyBytes : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (hbc0 : bc ≠ 0#64) (hKeyLen : keyBytes.length < 2 ^ 64)
    (hKeyVa : keyPtr.toNat + keyBytes.length ≤ 2 ^ 64) :
    let ext := findExt hashAddr bcmpAddr entryAddr hashFn keyPtr dqKey keyBytes
    let A := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)
    let h := hashFn keyBytes
    ∀ (curSuffix : List HashNodeRo) (curPtr : BitVec 64),
      (⌜curPtr ≠ 0#64⌝ ∗ ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo curPtr curSuffix) ⊢
      wpBlockTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab
        (fun rets => matchGprList 1 rets (fun rs =>
          ⌜rs[0]! = hashChainFindRo bc h keyBytes curSuffix⌝ ∗
          ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo curPtr curSuffix))
        (fun rets => matchGprList 1 rets (fun rs =>
          ⌜rs[0]! = hashChainFindRo bc h keyBytes curSuffix⌝ ∗
          ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo curPtr curSuffix))
        (fun o _ => onExit o) 12
        [Val.int .w64 curPtr, Val.int .w64 bc, Val.int .w64 keyPtr,
         Val.int .w64 (BitVec.ofNat 64 keyBytes.length), Val.int .w64 h,
         Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc)] := by
  intro ext A h curSuffix
  induction curSuffix with
  | nil =>
    intro curPtr
    refine pure_sepConj_elim_left fun hCurNz => ?_
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (hashChainRo_nil dqLink dqRo curPtr))) ?_
    refine Entails.trans (by sep_perm : (ptsTo keyPtr dqKey keyBytes ∗ ⌜curPtr = 0#64⌝) ⊢
      (⌜curPtr = 0#64⌝ ∗ ptsTo keyPtr dqKey keyBytes)) ?_
    exact pure_sepConj_elim_left fun hCur0 => absurd hCur0 hCurNz
  | cons n rest ih =>
    intro curPtr
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (hashChainRo_cons dqLink dqRo curPtr n rest))) ?_
    refine Entails.trans (by unfold HashNodeRoFields; sep_perm :
      _ ⊢ ⌜curPtr = n.ptr⌝ ∗ ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
          (∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest) ∗
          (ptsTo keyPtr dqKey keyBytes ∗ ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
           ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
           ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key)) ?_
    refine pure_sepConj_elim_left fun hPtrEq => ?_
    subst hPtrEq
    refine pure_sepConj_elim_left fun ⟨hnNz, hnLen⟩ => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun nextPtr => ?_
    let NodeRes : SepProp :=
      ptsToU64 n.ptr dqLink nextPtr ∗ ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
      ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
      ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key
    let loopPost : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs =>
        ⌜rs[0]! = hashChainFindRo bc h keyBytes (n :: rest)⌝ ∗
        ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo n.ptr (n :: rest))
    have hPack : ∀ retVal, retVal = hashChainFindRo bc h keyBytes (n :: rest) →
        (ptsTo keyPtr dqKey keyBytes ∗ NodeRes ∗ HashChainRo dqLink dqRo nextPtr rest) ⊢
        loopPost [Val.int .w64 retVal] := fun retVal hRet => by
      simp only [loopPost, matchGprList, List.getElem!_cons_zero]
      refine pure_sepConj_intro_left hRet (Entails.trans (by dsimp only [NodeRes]; sep_perm)
        (sepConj_mono_right _ (hashChainRo_cons_pack (nextPtr := nextPtr) ⟨hnNz, hnLen⟩)))
    have hBlk20 : ∀ retVal, retVal = hashChainFindRo bc h keyBytes (n :: rest) →
        (ptsTo keyPtr dqKey keyBytes ∗ NodeRes ∗ HashChainRo dqLink dqRo nextPtr rest) ⊢
        wpBlockTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab loopPost loopPost
          (fun o _ => onExit o) 20 [Val.int .w64 retVal] := fun retVal hRet => by
      prog_steps_block; exact hPack retVal hRet
    have hBlk11 : hashChainFindRo bc h keyBytes (n :: rest) = hashChainFindRo bc h keyBytes rest →
        (ptsTo keyPtr dqKey keyBytes ∗ NodeRes ∗ HashChainRo dqLink dqRo nextPtr rest) ⊢
        wpBlockTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab loopPost loopPost
          (fun o _ => onExit o) 11
          [Val.int .w64 n.ptr, Val.int .w64 bc, Val.int .w64 keyPtr,
           Val.int .w64 (BitVec.ofNat 64 keyBytes.length), Val.int .w64 h,
           Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc)] := fun hStep => by
      refine Entails.trans (by dsimp only [NodeRes]; sep_perm :
        _ ⊢ ptsToU64 n.ptr dqLink nextPtr ∗ (ptsTo keyPtr dqKey keyBytes ∗
            ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
            ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
            ptsTo n.keyPtr n.dqKey n.key ∗ HashChainRo dqLink dqRo nextPtr rest)) ?_
      prog_steps_block
      by_cases hNext0 : nextPtr = 0#64
      · simp only [hNext0, beq_self_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢ HashChainRo dqLink dqRo 0#64 rest ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hashChainRo_eq_nil_of_zero) ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRestNil => ?_
        refine Entails.trans (by dsimp only [NodeRes]; rw [hNext0]; sep_perm)
          (hBlk20 0#64 (by rw [hStep, hRestNil]; rfl))
      · simp only [beq_false_of_ne hNext0, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by dsimp only [NodeRes]; sep_perm :
          _ ⊢ NodeRes ∗ (ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo nextPtr rest)) ?_
        refine Entails.trans (sepConj_mono_right NodeRes
          (Entails.trans (pure_sepConj_intro_left hNext0 (Entails.refl _)) (ih nextPtr))) ?_
        refine Entails.trans (wpBlockTerm_frame
          (A := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)) NodeRes) ?_
        refine wpBlockTerm_mono_sep (A := A) ?_ ?_ <;>
          · intro rets; dsimp only [loopPost]
            refine matchGprList_one_frame_mono (fun r => ?_) rets
            simp only [List.getElem!_cons_zero]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜r = hashChainFindRo bc h keyBytes rest⌝ ∗
              (ptsTo keyPtr dqKey keyBytes ∗ NodeRes ∗ HashChainRo dqLink dqRo nextPtr rest)) ?_
            exact pure_sepConj_elim_left fun hr => by
              have hP := hPack r (by rw [hr, hStep])
              simp only [loopPost, matchGprList, List.getElem!_cons_zero] at hP
              exact hP
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
          ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key ∗
          ptsTo keyPtr dqKey keyBytes ∗ ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest) ?_
    prog_steps_block
    by_cases hhEq : n.hash = h
    · simp only [hhEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases hLenEq : n.key.length = keyBytes.length
      · simp only [hLenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo n.keyPtr n.dqKey n.key ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ ptsTo_va_le_2_64) ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hnKeyVa => ?_
        have hBcmpCall : ext.calls 1 2 (bcmpV4SpecFam keyPtr dqKey keyBytes (n.keyPtr, n.dqKey, n.key)) :=
          Arm64EnvCtx.withCallFam_self _ _ _ _ (n.keyPtr, n.dqKey, n.key)
        unfold bcmpV4SpecFam at hBcmpCall
        refine wpProgOps_call_ext_gpr1 (xs := [n.keyPtr, keyPtr, BitVec.ofNat 64 keyBytes.length])
          hP1 hBcmpCall rfl rfl
          (F := ptsToU64 (n.ptr + 8#64) dqRo h ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
            ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
            ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest)
          (by
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsTo n.keyPtr n.dqKey n.key ∗ ptsTo keyPtr dqKey keyBytes) ∗ _)
              (sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _)))
            refine ⟨rfl, rfl, ?_, hLenEq, hnKeyVa, hKeyVa⟩
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKeyLen, hLenEq])
          (fun r0 => ?_)
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hCmpIff => ?_
        simp only [List.getElem!_cons_zero] at hCmpIff
        prog_steps_block
        by_cases hCmp0 : r0.truncate 32 = 0#32
        · simp only [hCmp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans (by dsimp only [NodeRes]; rw [hhEq, hLenEq]; sep_perm)
            (hBlk20 n.ptr (by rw [hashChainFindRo_cons]; simp [hhEq, hCmpIff.mp hCmp0]))
        · simp only [bne_iff_ne, hCmp0, ne_eq, not_false_eq_true, ↓reduceIte]
          have hkNe : n.key ≠ keyBytes := fun hk => hCmp0 (hCmpIff.mpr hk)
          refine Entails.trans (by dsimp only [NodeRes]; rw [hhEq, hLenEq]; sep_perm)
            (hBlk11 (by rw [hashChainFindRo_cons]; simp [hhEq, beq_false_of_ne hkNe]))
      · have hBvNe : BitVec.ofNat 64 n.key.length ≠ BitVec.ofNat 64 keyBytes.length := fun hEq =>
          hLenEq (by have ht := congrArg BitVec.toNat hEq; simp [Nat.mod_eq_of_lt hnLen, Nat.mod_eq_of_lt hKeyLen] at ht; exact ht)
        have hkNe : n.key ≠ keyBytes := fun hk => hLenEq (congrArg List.length hk)
        simp only [bne_iff_ne, hBvNe, ne_eq, not_false_eq_true, ↓reduceIte]
        refine Entails.trans (by dsimp only [NodeRes]; rw [hhEq]; sep_perm)
          (hBlk11 (by rw [hashChainFindRo_cons]; simp [hhEq, beq_false_of_ne hkNe]))
    · simp only [bne_iff_ne, hhEq, ne_eq, not_false_eq_true, ↓reduceIte]
      have hBlk10 : ∀ nIdx, nIdx = constrainHash n.hash bc →
          (ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
           ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
           ptsTo n.keyPtr n.dqKey n.key ∗ ptsTo keyPtr dqKey keyBytes ∗
           ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest) ⊢
          wpBlockTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab loopPost loopPost
            (fun o _ => onExit o) 10
            [Val.int .w64 n.ptr, Val.int .w64 bc, Val.int .w64 keyPtr,
             Val.int .w64 (BitVec.ofNat 64 keyBytes.length), Val.int .w64 h,
             Val.int .w64 (bc - 1#64), Val.int .w64 (constrainHash h bc), Val.int .w64 nIdx] := by
        intro nIdx hNIdx; subst hNIdx; prog_steps_block
        by_cases hChEq : constrainHash n.hash bc = constrainHash h bc
        · simp only [hChEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by dsimp only [NodeRes]; sep_perm)
            (hBlk11 (by rw [hashChainFindRo_cons]; simp [beq_false_of_ne hhEq, hChEq]))
        · simp only [bne_iff_ne, hChEq, ne_eq, not_false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans (by dsimp only [NodeRes]; sep_perm)
            (hBlk20 0#64 (by rw [hashChainFindRo_cons]; simp [beq_false_of_ne hhEq, beq_false_of_ne hChEq]))
      prog_steps_block
      by_cases hPow : (bc &&& (bc - 1#64)) = 0#64
      · simp only [hPow, beq_self_eq_true, ↓reduceIte]; prog_steps_block
        exact hBlk10 _ (constrainHash_eq_and hPow).symm
      · simp only [beq_false_of_ne hPow, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        cases hLt : n.hash.ult bc with
        | true => simp only [↓reduceIte]; exact hBlk10 _ (constrainHash_eq_self hPow (BitVec.ult_iff_lt.mp hLt)).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
          rw [evalBinOp_udiv_of_ne_zero hbc0]
          exact hBlk10 _ (constrainHash_eq_msub hPow (fun hlt => by
            have := BitVec.ult_iff_lt.mpr hlt; rw [hLt] at this; exact Bool.noConfusion this)).symm

private theorem wp_find_entry
    {onExit : ProcessOutcome → Prop} (prog : MidProg)
    (hP0 : prog.fns 0 = none) (hP1 : prog.fns 1 = none)
    (hashAddr bcmpAddr entryAddr : BitVec 64) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo) (ab : AllocaId → BitVec 64)
    (hKeyLen : keyBytes.length < 2 ^ 64)
    (hNonEmpty : bc ≠ 0#64 → size ≠ 0#64 → buckets.length = bc.toNat ∧
      bptr = buckets.getD (constrainHash (hashFn keyBytes) bc).toNat 0#64) :
    let ext := findExt hashAddr bcmpAddr entryAddr hashFn keyPtr dqKey keyBytes
    let A := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs =>
        ⌜rs[0]! = hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes suffix⌝ ∗
        hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
          bucketsPtr bc size buckets bptr headPtr keyBytes suffix)
    hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
      bucketsPtr bc size buckets bptr headPtr keyBytes suffix ⊢
      wpFnTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab post post (fun o _ => onExit o)
        [Val.int .w64 thisPtr, Val.int .w64 keyArgPtr] := by
  intro ext A post
  unfold hashTableFindRoRes; prog_steps_block
  by_cases hbc0 : bc = 0#64
  · simp only [hbc0, beq_self_eq_true, ↓reduceIte]; prog_steps_block
    simp only [post, matchGprList, hashTableFindResultRo, hashTableFindResult, hashTableFindRoRes,
      hbc0, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, sepConj_emp,
      List.getElem!_cons_zero]
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · simp only [beq_false_of_ne hbc0, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    by_cases hsz0 : size = 0#64
    · simp only [hsz0, beq_self_eq_true, ↓reduceIte]; prog_steps_block
      simp only [post, matchGprList, hashTableFindResultRo, hashTableFindResult, hashTableFindRoRes,
        hbc0, hsz0, beq_false_of_ne hbc0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        ne_eq, not_true_eq_false, and_false, sepConj_emp, List.getElem!_cons_zero]
      exact pure_sepConj_intro_left rfl (Entails.refl _)
    · simp only [beq_false_of_ne hsz0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hBucketsLen, hBptrEq⟩ := hNonEmpty hbc0 hsz0
      simp only [hbc0, hsz0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo keyPtr dqKey keyBytes ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ ptsTo_va_le_2_64) ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hKeyVa => ?_
      have hHashCall : ext.calls 0 1 (hashV4Spec hashFn keyPtr dqKey keyBytes) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)
      unfold hashV4Spec at hHashCall
      refine wpProgOps_call_ext_gpr1 (xs := [keyPtr, BitVec.ofNat 64 keyBytes.length])
        hP0 hHashCall rfl rfl
        (F := ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
          ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
          ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
          PtsToU64Array bucketsPtr dqTbl buckets ∗
          (if ¬bptr = 0#64 then ptsToU64 bptr dqLink headPtr ∗ HashChainRo dqLink dqRo headPtr suffix else emp))
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hKeyVa, hKeyLen⟩ (Entails.refl _)))
        (fun h => ?_)
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hhEq => ?_
      simp only [List.getElem!_cons_zero] at hhEq; subst hhEq
      have hBlk6 : ∀ idx, idx = constrainHash (hashFn keyBytes) bc →
          (ptsTo keyPtr dqKey keyBytes ∗ ptsToU64 thisPtr dqTbl bucketsPtr ∗
           ptsToU64 (thisPtr + 8#64) dqTbl bc ∗ ptsToU64 (thisPtr + 24#64) dqTbl size ∗
           ptsToU64 keyArgPtr dqArg keyPtr ∗ ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
           PtsToU64Array bucketsPtr dqTbl buckets ∗
           (if ¬bptr = 0#64 then ptsToU64 bptr dqLink headPtr ∗ HashChainRo dqLink dqRo headPtr suffix else emp)) ⊢
          wpBlockTerm A .erased ext { tlsBase := 0#64 } hashTableFind_l2 ab post post (fun o _ => onExit o) 6
            [Val.int .w64 bc, Val.int .w64 thisPtr, Val.int .w64 keyPtr,
             Val.int .w64 (BitVec.ofNat 64 keyBytes.length),
             Val.int .w64 (hashFn keyBytes), Val.int .w64 (bc - 1#64), Val.int .w64 idx] := by
        intro idx hIdx; subst hIdx
        have hIdxLt : (constrainHash (hashFn keyBytes) bc).toNat < buckets.length := by
          rw [hBucketsLen]; exact constrainHash_lt hbc0
        have hBptrElem : buckets[(constrainHash (hashFn keyBytes) bc).toNat]'hIdxLt = bptr := by
          rw [hBptrEq]; simp [List.getD, hIdxLt]
        have hFocus := PtsToArray_focus_eq (base := bucketsPtr) (dq := dqTbl) (stride := 8)
          (encode := Arm64.leBytes64) (xs := buckets)
          (i := (constrainHash (hashFn keyBytes) bc).toNat)
          (addr := bucketsPtr + (constrainHash (hashFn keyBytes) bc <<< 3#64))
          hIdxLt (by rw [bv64_shl3_eq_ofNat_8_mul])
        rw [hBptrElem] at hFocus
        refine Entails.trans (by dsimp only [PtsToU64Array]; rw [hFocus]; sep_perm :
          _ ⊢ ptsTo (bucketsPtr + constrainHash (hashFn keyBytes) bc <<< 3#64) dqTbl (leBytes64 bptr) ∗
              PtsToArrayHole (fun j => bucketsPtr + BitVec.ofNat 64 (8 * j)) dqTbl leBytes64 0 buckets
                (constrainHash (hashFn keyBytes) bc).toNat ∗
              ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsTo keyPtr dqKey keyBytes ∗
              ptsToU64 (thisPtr + 8#64) dqTbl bc ∗ ptsToU64 (thisPtr + 24#64) dqTbl size ∗
              ptsToU64 keyArgPtr dqArg keyPtr ∗ ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
              (if ¬bptr = 0#64 then ptsToU64 bptr dqLink headPtr ∗ HashChainRo dqLink dqRo headPtr suffix else emp)) ?_
        prog_steps_block
        refine Entails.trans (by dsimp only [PtsToU64Array]; rw [hFocus]; sep_perm :
          _ ⊢ PtsToU64Array bucketsPtr dqTbl buckets ∗ ptsToU64 thisPtr dqTbl bucketsPtr ∗
              ptsTo keyPtr dqKey keyBytes ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
              ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
              ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
              (if ¬bptr = 0#64 then ptsToU64 bptr dqLink headPtr ∗ HashChainRo dqLink dqRo headPtr suffix else emp)) ?_
        by_cases hbptr0 : bptr = 0#64
        · simp only [hbptr0, beq_self_eq_true, ↓reduceIte]; prog_steps_block; prog_steps_block
          simp only [post, matchGprList, hashTableFindResultRo, hashTableFindResult,
            hashTableFindRoRes, hbc0, hsz0, hbptr0, beq_false_of_ne hbc0, beq_false_of_ne hsz0,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
            not_true_eq_false, and_self, sepConj_emp, List.getElem!_cons_zero]
          exact pure_sepConj_intro_left rfl (by sep_perm)
        · simp only [beq_false_of_ne hbptr0, Bool.false_eq_true, ↓reduceIte, hbptr0, not_false_eq_true]
          prog_steps_block
          by_cases hHead0 : headPtr = 0#64
          · simp only [hHead0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block; prog_steps_block
            refine Entails.trans (by sep_perm : _ ⊢ HashChainRo dqLink dqRo 0#64 suffix ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hashChainRo_eq_nil_of_zero) ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hSufNil => ?_; subst hSufNil
            simp only [post, matchGprList, hashTableFindResultRo, hashTableFindResult,
              hashTableFindRoRes, hashChainFind, hbc0, hsz0, hbptr0, hHead0,
              beq_false_of_ne hbc0, beq_false_of_ne hsz0, beq_false_of_ne hbptr0,
              Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
              List.getElem!_cons_zero, Option.map_none, Option.getD_none]
            exact pure_sepConj_intro_left trivial (by sep_perm)
          · simp only [bne_iff_ne, hHead0, ne_eq, not_false_eq_true, ↓reduceIte]
            let Frame : SepProp :=
              ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
              ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
              ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
              PtsToU64Array bucketsPtr dqTbl buckets ∗ ptsToU64 bptr dqLink headPtr
            refine Entails.trans (by dsimp only [Frame]; sep_perm :
              _ ⊢ Frame ∗ (ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo headPtr suffix)) ?_
            refine Entails.trans (sepConj_mono_right Frame
              (Entails.trans (pure_sepConj_intro_left hHead0 (Entails.refl _))
                (wp_find_loop (onExit := onExit) prog hP1 hashAddr bcmpAddr entryAddr hashFn keyPtr
                  dqKey dqLink dqRo bc keyBytes ab hbc0 hKeyLen hKeyVa suffix headPtr))) ?_
            refine Entails.trans (wpBlockTerm_frame
              (A := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)) Frame) ?_
            refine wpBlockTerm_mono_sep (A := A) ?_ ?_ <;>
              · intro rets; dsimp only [post]
                refine matchGprList_one_frame_mono (fun r => by
                  simp only [List.getElem!_cons_zero, hashTableFindResultRo, hashTableFindResult,
                    hashChainFindRo, hashTableFindRoRes, hbc0, hsz0, hbptr0, beq_false_of_ne hbc0,
                    beq_false_of_ne hsz0, beq_false_of_ne hbptr0, Bool.false_eq_true, ↓reduceIte,
                    ne_eq, not_false_eq_true, and_self]
                  refine Entails.trans (by dsimp only [Frame]; sep_perm :
                    _ ⊢ ⌜r = ((hashChainFind bc (hashFn keyBytes) keyBytes HashNodeRo.key
                          HashNodeRo.hash suffix).map HashNodeRo.ptr).getD 0#64⌝ ∗
                        (Frame ∗ ptsTo keyPtr dqKey keyBytes ∗ HashChainRo dqLink dqRo headPtr suffix))
                    (pure_sepConj_elim_left fun hr => pure_sepConj_intro_left hr (by dsimp only [Frame]; sep_perm))) rets
      prog_steps_block
      by_cases hPow : (bc &&& (bc - 1#64)) = 0#64
      · simp only [hPow, beq_self_eq_true, ↓reduceIte]; prog_steps_block
        exact hBlk6 _ (constrainHash_eq_and hPow).symm
      · simp only [beq_false_of_ne hPow, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
        cases hLt : (hashFn keyBytes).ult bc with
        | true => simp only [↓reduceIte]; exact hBlk6 _ (constrainHash_eq_self hPow (BitVec.ult_iff_lt.mp hLt)).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
          rw [evalBinOp_udiv_of_ne_zero hbc0]
          exact hBlk6 _ (constrainHash_eq_msub hPow (fun hlt => by
            have := BitVec.ult_iff_lt.mpr hlt; rw [hLt] at this; exact Bool.noConfusion this)).symm

/-! ## 6. Machine-Code Linking & Public Theorems (Non-Const & Const, Ro & Own) -/

private theorem find_callSpec_wp_core
    {onExit : ProcessOutcome → Prop} (fn : V4Fn) (hAllocas : fn.allocas = [])
    (hTransfer : ∀ (A : V4Arch SepProp) (envCtx : A.EnvCtx) (cfg : A.CallCfg) ab post tailPost args,
      A.logic = arm64V4Arch.logic →
      wpFnTerm A .erased envCtx cfg hashTableFind_l2 ab post tailPost (fun o _ => onExit o) args ⊢
        wpFnTerm A .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) args)
    (hashAddr bcmpAddr entryAddr : BitVec 64) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo) (hashStack bcmpStack : Nat) :
    let spec := hashTableFindRoCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
      bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack
    let ext := findExt hashAddr bcmpAddr entryAddr hashFn keyPtr dqKey keyBytes
    ∀ args, (V4CallSpec.ofCallSpecExact 0 2 1 spec).pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 2 { fn, cc := 0 }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 args
        ((V4CallSpec.ofCallSpecExact 0 2 1 spec).post args) := by
  intro spec ext args
  dsimp only [spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, hashTableFindRoCallSpec, CallSpec.fn2]
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · exact pure_elim False.elim
  · rcases a0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> exact pure_elim False.elim
  · rcases a0 with ⟨w0, x0⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases a1 with ⟨w1, x1⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    simp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hKeyLen, hNonEmpty⟩ => ?_
    subst x0 x1; prog_inline; intro ab _
    simp only [hAllocas, midAllocaRes, midAllocaResAux]
    change (hashTableFindRoRes thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
      bucketsPtr bc size buckets bptr headPtr keyBytes suffix ∗ emp) ⊢ _
    rw [sepConj_emp]
    refine Entails.trans (wp_find_entry (onExit := onExit)
      (MidProg.add MidProg.empty 2 { fn, cc := 0 }) rfl rfl hashAddr bcmpAddr entryAddr hashFn
      thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo bucketsPtr bc size buckets bptr headPtr
      keyBytes suffix ab hKeyLen hNonEmpty) ?_
    refine Entails.trans (hTransfer _ _ _ _ _ _ _ rfl) ?_
    refine wpBlockTerm_mono_sep ?_ ?_ <;>
      · intro rets
        refine Entails.trans ?_ (IPM.IpmLogic.bupd_intro _)
        change matchGprList 1 rets _ ⊢ emp ∗ matchGprList 1 rets _
        rw [emp_sepConj]
        exact matchGprList_one_mono (fun _ => by
          simp only [List.map, CallSpec.listGetD, List.getElem!_cons_zero]; exact Entails.refl _) rets
  · rcases a0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases a1 with ⟨w1, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> exact pure_elim False.elim

private theorem find_ro_canon_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hashFn : List (BitVec 8) → BitVec 64) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (hashStack bcmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded hashTableFindCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded hashTableFindCanonAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (thisPtr keyArgPtr : BitVec 64) (dqTbl dqArg dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (suffix : List HashNodeRo) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hashTableFindCanonAtom.id)
      (hashTableFindRoCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) := by
  let ext := findExt (pl.symAddr stdHashMemorySym) (pl.symAddr "bcmp")
    (pl.atomAddr hashTableFindCanonAtom.id) hashFn keyPtr dqKey keyBytes
  let stackOf := findStackOf hashStack bcmpStack
  have hCc0 : ext.callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    simp [ext, findExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1)
    (sn := 80 + max hashStack bcmpStack) (fn := hashTableFind_l2)
    (findExt_sound _ _ _ hashFn hashStack bcmpStack keyPtr dqKey keyBytes hHash hBcmp)
    hCc0 rfl (Nat.le_refl _)
    (fun envCtx _ _ _ hCalls => by
      have hLow := hashTableFind_lowerSoundWith onExit pl ctx envCtx (max hashStack bcmpStack)
        (fun d => stackOf d.sym) hCode hVen
        (fun d hd => by
          simp only [hashTableFind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_right _ _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hLk' : ext.callConvs.lookup desc.ccId = some calleeCc := by
            simpa [ext, findExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
              Arm64EnvCtx.empty] using hLk
          simp only [hashTableFind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · refine ⟨rfl, ?_⟩; simpa [ext, findExt, findSymAddr, stdHashMemorySym,
              Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty,
              LinkPlacement.resolveTarget] using hCalls 0 1 calleeCc sig spec hLk' hSig hCall
          · refine ⟨rfl, ?_⟩; simpa [ext, findExt, findSymAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, LinkPlacement.resolveTarget] using
              hCalls 1 2 calleeCc sig spec hLk' hSig hCall)
      have hFrameEq : hashTableFind_hints.frameSize = 80 := by decide
      have hCcEq : hashTableFind_cc = aapcs64CallConv 2 1 0 0 false := by decide
      change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr hashTableFindCanonAtom.id) ctx envCtx
        (aapcs64CallConv 2 1 0 0 false) (80 + max hashStack bcmpStack) .sysv hashTableFind_l2
      rw [← hFrameEq, ← hCcEq]; exact hLow.forget)
    (find_callSpec_wp_core hashTableFind_l2 (by decide) (fun _ _ _ _ _ _ _ _ => Entails.refl _)
      _ _ _ hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo bucketsPtr bc size
      buckets bptr headPtr keyBytes suffix hashStack bcmpStack)

private theorem find_const_ro_canon_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hashFn : List (BitVec 8) → BitVec 64) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (hashStack bcmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded hashTableFindConstCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded hashTableFindConstCanonAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack))
    (thisPtr keyArgPtr : BitVec 64) (dqTbl dqArg dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (suffix : List HashNodeRo) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hashTableFindConstCanonAtom.id)
      (hashTableFindRoCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) := by
  let ext := findExt (pl.symAddr stdHashMemorySym) (pl.symAddr "bcmp")
    (pl.atomAddr hashTableFindConstCanonAtom.id) hashFn keyPtr dqKey keyBytes
  let stackOf := findStackOf hashStack bcmpStack
  have hCc0 : ext.callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    simp [ext, findExt, Arm64EnvCtx.withCallFam_callConvs, Arm64EnvCtx.withCall_callConvs,
      Arm64EnvCtx.empty]; decide
  have hCcEntriesEq : hashTableFindConst_ccEntries = hashTableFind_ccEntries := by decide
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1)
    (sn := 80 + max hashStack bcmpStack) (fn := hashTableFindConst_l2)
    (findExt_sound _ _ _ hashFn hashStack bcmpStack keyPtr dqKey keyBytes hHash hBcmp)
    hCc0 rfl (Nat.le_refl _)
    (fun envCtx _ _ _ hCalls => by
      have hLow := hashTableFindConst_lowerSoundWith onExit pl ctx envCtx (max hashStack bcmpStack)
        (fun d => stackOf d.sym) hCode hVen
        (fun d hd => by
          simp only [hashTableFindConst_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact Nat.le_max_left _ _
          · exact Nat.le_max_right _ _)
        (fun desc calleeCc sig spec hMem hLk hSig hCall => by
          have hLk' : ext.callConvs.lookup desc.ccId = some calleeCc := by
            simp only [hashTableFindConst_ccTable, hCcEntriesEq] at hLk
            simpa [ext, findExt, hashTableFind_ccTable, Arm64EnvCtx.withCallFam_callConvs,
              Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.empty] using hLk
          simp only [hashTableFindConst_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · refine ⟨rfl, ?_⟩; simpa [ext, findExt, findSymAddr, stdHashMemorySym,
              Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty,
              LinkPlacement.resolveTarget] using hCalls 0 1 calleeCc sig spec hLk' hSig hCall
          · refine ⟨rfl, ?_⟩; simpa [ext, findExt, findSymAddr, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, LinkPlacement.resolveTarget] using
              hCalls 1 2 calleeCc sig spec hLk' hSig hCall)
      have hFrameEq : hashTableFindConst_hints.frameSize = 80 := by decide
      have hCcEq : hashTableFindConst_cc = aapcs64CallConv 2 1 0 0 false := by decide
      change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr hashTableFindConstCanonAtom.id) ctx envCtx
        (aapcs64CallConv 2 1 0 0 false) (80 + max hashStack bcmpStack) .sysv hashTableFindConst_l2
      rw [← hFrameEq, ← hCcEq]; exact hLow.forget)
    (find_callSpec_wp_core hashTableFindConst_l2 (by decide)
      (fun A envCtx cfg ab post tailPost args hL =>
        wpFnTerm_hashTableFindConst_of_hashTableFind A envCtx cfg ab post tailPost _ args hL)
      _ _ _ hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo bucketsPtr bc size
      buckets bptr headPtr keyBytes suffix hashStack bcmpStack)

private theorem find_own_abi_ok_of_ro
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (hashFn : List (BitVec 8) → BitVec 64) (thisPtr keyArgPtr keyPtr : BitVec 64)
    (dqTbl dqArg dqKey dqRo : Dfrac) (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo) (hashStack bcmpStack : Nat)
    (hRo : ∀ bptr headPtr suffix, AbiCallOk onExit entry ctx
      (hashTableFindRoSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey .full dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) .sysv) :
    AbiCallOk onExit entry ctx
      (hashTableFindOwnSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack) .sysv := by
  by_cases hNonEmpty : bc ≠ 0#64 ∧ size ≠ 0#64
  · obtain ⟨hbcNe, hszNe⟩ := hNonEmpty
    by_cases hWfPre : keyBytes.length < 2 ^ 64 ∧ (bc = 0#64 → nodes = []) ∧ (size = 0#64 → nodes = []) ∧
        HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes
    · obtain ⟨hKeyLen, hbc0, hsz0, hwf, hcons⟩ := hWfPre
      let b := (constrainHash (hashFn keyBytes) bc).toNat
      have hbLt : b < bc.toNat := constrainHash_lt hbcNe
      let bptr := buckets.getD b 0#64
      by_cases hBptr0 : bptr = 0#64
      · have hResEq : hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes [] =
            ((nodes.find? (fun n => n.key == keyBytes)).map HashNodeRo.ptr).getD 0#64 :=
          hashTableFindRo_result_eq_find? hbc0 hsz0 hwf hcons (fun _ => rfl)
            (fun _ _ hnz => absurd hBptr0 hnz)
        refine AbiCallOk.conseq (Nat.le_refl (80 + max hashStack bcmpStack)) (fun rb => ?_) (fun _ rb' => ?_)
          (AbiCallOk.frame (HashChainSvOwn dqRo (thisPtr + 16#64) nodes) (hRo bptr 0#64 []))
        · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
            hashTableFindRoRes, AbiSpec.frame, hbcNe, hszNe, hBptr0, ne_eq, not_false_eq_true,
            not_true_eq_false, and_self, ↓reduceIte, sepConj_emp]
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
                 ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
                 ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
                 ptsTo keyPtr dqKey keyBytes ∗ PtsToU64Array bucketsPtr dqTbl buckets) ∗
                HashChainSvOwn dqRo (thisPtr + 16#64) nodes)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hx1, hKeyLen, fun _ _ => ⟨hwf.1, hBptr0.symm⟩⟩ (Entails.refl _)))
        · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
            hashTableFindRoRes, AbiSpec.frame, hbcNe, hszNe, hBptr0, ne_eq, not_false_eq_true,
            not_true_eq_false, and_self, ↓reduceIte, sepConj_emp]
          rw [hBptr0] at hResEq; rw [hResEq, sepConj_assoc]
          exact pure_sepConj_elim_left fun hr => pure_sepConj_intro_left hr (by sep_perm)
      · obtain ⟨pre, mid, suf, hNodes, _, hMid, hPreSuf, hBptrLast⟩ := (hwf.2 b hbLt).2 hBptr0
        have hResEq : hashTableFindResultRo bc size bptr (hashFn keyBytes) keyBytes (mid ++ suf) =
            ((nodes.find? (fun n => n.key == keyBytes)).map HashNodeRo.ptr).getD 0#64 :=
          hashTableFindRo_result_eq_find? hbc0 hsz0 hwf hcons (fun _ => rfl)
            (fun _ _ _ => ⟨pre, mid, suf, hNodes, hMid, hPreSuf, rfl⟩)
        let headPtr := hashHeadPtr HashNodeRo.ptr (mid ++ suf)
        let Wand : SepProp :=
          (ptsToU64 bptr .full headPtr ∗ HashChainRo .full dqRo headPtr (mid ++ suf)) -∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes
        have hFocusChain : HashChainSvOwn dqRo (thisPtr + 16#64) nodes ⊢
            ptsToU64 bptr .full headPtr ∗ HashChainRo .full dqRo headPtr (mid ++ suf) ∗ Wand := by
          have hSplit := hashChainSvOwn_to_ro_focus dqRo (thisPtr + 16#64) pre (mid ++ suf)
          rw [← List.append_assoc, ← hNodes, ← hBptrLast] at hSplit; exact hSplit
        let RestRes : SepProp :=
          ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
          ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
          ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
          ptsTo keyPtr dqKey keyBytes ∗ PtsToU64Array bucketsPtr dqTbl buckets
        refine AbiCallOk.conseq (Nat.le_refl (80 + max hashStack bcmpStack)) (fun rb => ?_) (fun _ rb' => ?_)
          (AbiCallOk.frame Wand (hRo bptr headPtr (mid ++ suf)))
        · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
            hashTableFindRoRes, AbiSpec.frame, hbcNe, hszNe, hBptr0, ne_eq, not_false_eq_true,
            and_self, ↓reduceIte]
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ =>
            Entails.trans (by dsimp only [RestRes]; sep_perm :
              _ ⊢ HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗ RestRes)
              (Entails.trans (sepConj_mono_left _ hFocusChain)
                (Entails.trans (by dsimp only [RestRes]; sep_perm :
                  _ ⊢ (ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
                       ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
                       ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
                       ptsTo keyPtr dqKey keyBytes ∗ PtsToU64Array bucketsPtr dqTbl buckets ∗
                       ptsToU64 bptr .full headPtr ∗ HashChainRo .full dqRo headPtr (mid ++ suf)) ∗ Wand)
                  (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hx1, hKeyLen, fun _ _ => ⟨hwf.1, rfl⟩⟩ (Entails.refl _)))))
        · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
            hashTableFindRoRes, AbiSpec.frame, hbcNe, hszNe, hBptr0, ne_eq, not_false_eq_true,
            and_self, ↓reduceIte, hResEq]
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hr => pure_sepConj_intro_left hr
            (Entails.trans (by dsimp only [RestRes]; sep_perm :
              _ ⊢ (Wand ∗ (ptsToU64 bptr .full headPtr ∗ HashChainRo .full dqRo headPtr (mid ++ suf))) ∗ RestRes)
              (Entails.trans (sepConj_mono_left _ (sepImp_elim Entails.rfl)) (by dsimp only [RestRes]; sep_perm)))
    · refine AbiCallOk.conseq (Nat.le_refl (80 + max hashStack bcmpStack)) (fun rb => ?_) (fun _ _ => ?_)
        (AbiCallOk.frame ⌜False⌝ (hRo 0#64 0#64 []))
      · simp only [hashTableFindOwnSpec]
        exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, h3, h4, h5⟩ => absurd ⟨h1, h2, h3, h4, h5⟩ hWfPre
      · simp only [AbiSpec.frame]; exact pure_sepConj_elim_right False.elim
  · have hEmptyCase : bc = 0#64 ∨ size = 0#64 :=
      if hbc : bc = 0#64 then Or.inl hbc else Or.inr (Classical.byContradiction fun hsz => hNonEmpty ⟨hbc, hsz⟩)
    by_cases hNodesNil : nodes = []
    · subst hNodesNil
      have hResEq : hashTableFindResultRo bc size 0#64 (hashFn keyBytes) keyBytes [] = 0#64 := by
        rcases hEmptyCase with rfl | rfl <;> simp [hashTableFindResultRo, hashTableFindResult]
      refine AbiCallOk.conseq (Nat.le_refl (80 + max hashStack bcmpStack)) (fun rb => ?_) (fun _ rb' => ?_)
        (AbiCallOk.frame (PtsToU64Array bucketsPtr dqTbl buckets ∗ HashChainSvOwn dqRo (thisPtr + 16#64) [])
          (hRo 0#64 0#64 []))
      · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
          hashTableFindRoRes, AbiSpec.frame, hNonEmpty, ↓reduceIte, sepConj_emp]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hKeyLen, _⟩ => Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 thisPtr dqTbl bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) dqTbl bc ∗
               ptsToU64 (thisPtr + 24#64) dqTbl size ∗ ptsToU64 keyArgPtr dqArg keyPtr ∗
               ptsToU64 (keyArgPtr + 8#64) dqArg (BitVec.ofNat 64 keyBytes.length) ∗
               ptsTo keyPtr dqKey keyBytes) ∗
              (PtsToU64Array bucketsPtr dqTbl buckets ∗ HashChainSvOwn dqRo (thisPtr + 16#64) []))
          (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨hx0, hx1, hKeyLen, fun h1 h2 => absurd ⟨h1, h2⟩ hNonEmpty⟩ (Entails.refl _)))
      · simp only [hashTableFindOwnSpec, hashTableFindRoSpec, hashTableFindOwnRes,
          hashTableFindRoRes, AbiSpec.frame, hNonEmpty, ↓reduceIte, sepConj_emp, hResEq,
          List.find?_nil, Option.map_none, Option.getD_none]
        rw [sepConj_assoc]
        exact pure_sepConj_elim_left fun hr => pure_sepConj_intro_left hr (by sep_perm)
    · refine AbiCallOk.conseq (Nat.le_refl (80 + max hashStack bcmpStack)) (fun rb => ?_) (fun _ _ => ?_)
        (AbiCallOk.frame ⌜False⌝ (hRo 0#64 0#64 []))
      · simp only [hashTableFindOwnSpec]
        exact pure_sepConj_elim_left fun ⟨_, _, _, hbc0, hsz0, _⟩ =>
          hEmptyCase.elim (fun hbc => absurd (hbc0 hbc) hNodesNil) (fun hsz => absurd (hsz0 hsz) hNodesNil)
      · simp only [AbiSpec.frame]; exact pure_sepConj_elim_right False.elim

public section

/-- Placement-generic `FnSpecAt` theorem for non-const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&)` (read-only bucket-suffix contract). -/
theorem libcxx_hashTable_find_ro_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id)
      (hashTableFindRoCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindId codeAtom.id) id
  have hEntry : pl'.atomAddr hashTableFindCanonAtom.id = pl.atomAddr codeAtom.id := by
    change pl.atomAddr (hashAtomIdMap1 canonHashTableFindId codeAtom.id canonHashTableFindId) = _
    simp only [hashAtomIdMap1, beq_self_eq_true, ↓reduceIte]
  rw [← hEntry]
  exact find_ro_canon_fnSpecAt onExit pl' ctx hashFn keyPtr dqKey keyBytes hashStack bcmpStack
    (Entails.trans hCode (codeAtomLoaded_of_hashTableFind_match hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_hashTableFind_match hMatch))
    hHash hBcmp thisPtr keyArgPtr dqTbl dqArg dqLink dqRo bucketsPtr bc size buckets bptr headPtr suffix

/-- Placement-generic `AbiCallOk` theorem for non-const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&)` (read-only bucket-suffix contract). -/
theorem libcxx_hashTable_find_ro_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (hashTableFindRoSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) .sysv :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_hashTable_find_ro_fnSpecAt onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
      dqTbl dqArg dqKey dqLink dqRo bucketsPtr bc size buckets bptr headPtr keyBytes suffix
      hashStack bcmpStack hMatch hCode hVen hHash hBcmp)

/-- Placement-generic `FnSpecAt` theorem for const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&) const` (read-only bucket-suffix contract). -/
theorem libcxx_hashTable_find_const_ro_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindConstAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id)
      (hashTableFindRoCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindConstId codeAtom.id) id
  have hEntry : pl'.atomAddr hashTableFindConstCanonAtom.id = pl.atomAddr codeAtom.id := by
    change pl.atomAddr (hashAtomIdMap1 canonHashTableFindConstId codeAtom.id canonHashTableFindConstId) = _
    simp only [hashAtomIdMap1, beq_self_eq_true, ↓reduceIte]
  rw [← hEntry]
  exact find_const_ro_canon_fnSpecAt onExit pl' ctx hashFn keyPtr dqKey keyBytes hashStack bcmpStack
    (Entails.trans hCode (codeAtomLoaded_of_hashTableFindConst_match hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_hashTableFindConst_match hMatch))
    hHash hBcmp thisPtr keyArgPtr dqTbl dqArg dqLink dqRo bucketsPtr bc size buckets bptr headPtr suffix

/-- Placement-generic `AbiCallOk` theorem for const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&) const` (read-only bucket-suffix contract). -/
theorem libcxx_hashTable_find_const_ro_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqLink dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64)) (bptr headPtr : BitVec 64)
    (keyBytes : List (BitVec 8)) (suffix : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindConstAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (hashTableFindRoSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqLink dqRo
        bucketsPtr bc size buckets bptr headPtr keyBytes suffix hashStack bcmpStack) .sysv :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_hashTable_find_const_ro_fnSpecAt onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
      dqTbl dqArg dqKey dqLink dqRo bucketsPtr bc size buckets bptr headPtr keyBytes suffix
      hashStack bcmpStack hMatch hCode hVen hHash hBcmp)

/-- Placement-generic `AbiCallOk` theorem for non-const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&)` over whole-table `HashChainSvOwn`. -/
theorem libcxx_hashTable_find_own_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (hashTableFindOwnSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack) .sysv :=
  find_own_abi_ok_of_ro hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
    bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack fun bptr headPtr suffix =>
      libcxx_hashTable_find_ro_abi_ok onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
        dqTbl dqArg dqKey .full dqRo bucketsPtr bc size buckets bptr headPtr keyBytes suffix
        hashStack bcmpStack hMatch hCode hVen hHash hBcmp

/-- Placement-generic `FnSpecAt` theorem for non-const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&)` over whole-table `HashChainSvOwn`. -/
theorem libcxx_hashTable_find_own_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id)
      (hashTableFindOwnCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_hashTable_find_own_abi_ok onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
      dqTbl dqArg dqKey dqRo bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack
      hMatch hCode hVen hHash hBcmp)

/-- Placement-generic `AbiCallOk` theorem for const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&) const` over whole-table `HashChainSvOwn`. -/
theorem libcxx_hashTable_find_const_own_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindConstAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx
      (hashTableFindOwnSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack) .sysv :=
  find_own_abi_ok_of_ro hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
    bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack fun bptr headPtr suffix =>
      libcxx_hashTable_find_const_ro_abi_ok onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
        dqTbl dqArg dqKey .full dqRo bucketsPtr bc size buckets bptr headPtr keyBytes suffix
        hashStack bcmpStack hMatch hCode hVen hHash hBcmp

/-- Placement-generic `FnSpecAt` theorem for const LLVM 22 `libc++`
    `std::__1::__hash_table::find(const string_view&) const` over whole-table `HashChainSvOwn`. -/
theorem libcxx_hashTable_find_const_own_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (hashFn : List (BitVec 8) → BitVec 64)
    (thisPtr keyArgPtr keyPtr : BitVec 64) (dqTbl dqArg dqKey dqRo : Dfrac)
    (bucketsPtr bc size : BitVec 64) (buckets : List (BitVec 64))
    (keyBytes : List (BitVec 8)) (nodes : List HashNodeRo)
    (hashStack : Nat := 32) (bcmpStack : Nat := 16)
    (hMatch : isHashTableFindConstAtom codeAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl) (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hHash : AbiCallOk onExit (pl.symAddr stdHashMemorySym) ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hBcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpAbiSpec p1 p2 dq1 dq2 bs1 bs2 bcmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id)
      (hashTableFindOwnCallSpec hashFn thisPtr keyArgPtr keyPtr dqTbl dqArg dqKey dqRo
        bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_hashTable_find_const_own_abi_ok onExit pl ctx codeAtom hashFn thisPtr keyArgPtr keyPtr
      dqTbl dqArg dqKey dqRo bucketsPtr bc size buckets keyBytes nodes hashStack bcmpStack
      hMatch hCode hVen hHash hBcmp)

end

end VerifiedLibraries.Libcxx.Hash
