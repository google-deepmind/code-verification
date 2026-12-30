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
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdInsSortIncPod16IndDecomp

/-!
# V5 Proof of `std::__1::__insertion_sort_incomplete` (16-Byte POD, Indirect Comparator)

Verifies `std::__1::__insertion_sort_incomplete<..., bool (*&)(T, T), T*>` (`199` insns,
`frameSize = 272`, `0` allocas, `2` external calls to `__sort4` / `__sort5`, `11` indirect
comparator calls) on ProofLib V5 Tier 0 (`MidProg`).

- `n ≤ 1`: returns `true` immediately.
- `n = 2`: compares and conditionally swaps `xs[0], xs[1]`, returning `true`.
- `n = 3`: inlined `__sort3` on `[xs[0], xs[1], xs[2]]`, returning `true`.
- `n = 4`, `n = 5`: delegates to external `__sort4` / `__sort5`, returning `true`.
- `n ≥ 6`: inlined `__sort3` on the prefix `[0..3)`, then guarded insertion sort with
  `limit = 8` (returning `false` with `xs'.Perm xs` if `limit` reaches `8` before `last`,
  or `true` with `SortedBy lt xs'` on completion).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdInsSortIncPod16IndDecomp

/-! ## 1. Pure BitVec, List, and `Pod16` Separation Helpers -/

private theorem bv64_and1_eq_of_getLsbD {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    (r0 &&& 1#64) = if b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero => cases b <;> simp only [BitVec.getLsbD_and, hr] <;> decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases b <;> simp [hm]

private theorem bv64_and1_eq_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) == 0#64) = !b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

private theorem bv64_and1_ne_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) != 0#64) = b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

private theorem bv64_w32_zext_and1_eq_zero_iff {r0 : BitVec 64} {b : Bool}
    (hr : r0.getLsbD 0 = b) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 r0) &&& 1#64) == 0#64) = !b := by
  apply bv64_and1_eq_zero_iff
  simp [BitVec.zeroExtend, BitVec.truncate, -BitVec.getLsbD_eq_getElem, hr]

private theorem bv64_two_slt_ofNat {n : Nat} (hn : n < 2 ^ 63) :
    (2#64).slt (BitVec.ofNat 64 n) = decide (2 < n) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (2#64).toInt = 2 := by decide
  have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    split <;> omega
  rw [h1, h2]; by_cases h : 2 < n <;> simp [h] <;> omega

private theorem bv64_two_ule_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (2#64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  rw [BitVec.ule_eq_decide]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_ofNat_eq_iff {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 m == BitVec.ofNat 64 k) = decide (m = k) := by
  by_cases h : m = k
  · subst h; simp
  · have hne : BitVec.ofNat 64 m ≠ BitVec.ofNat 64 k := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_ofNat_ne_iff {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 m != BitVec.ofNat 64 k) = decide (m ≠ k) := by
  simp only [bne, bv64_ofNat_eq_iff hm hk]
  by_cases h : m = k <;> simp [h]

private theorem bv64_add_16_mul_eq_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) == first + BitVec.ofNat 64 (16 * m)) = decide (i = m) := by
  by_cases h : i = m
  · subst h; simp
  · have hne : first + BitVec.ofNat 64 (16 * i) ≠ first + BitVec.ofNat 64 (16 * m) := by
      intro heq
      have hsub : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * m) := by bv_omega
      have ht := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem bv64_add_16_mul_ne_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) != first + BitVec.ofNat 64 (16 * m)) = decide (i ≠ m) := by
  simp only [bne, bv64_add_16_mul_eq_iff first hi hm]
  by_cases h : i = m <;> simp [h]

private theorem bv64_16_mul_sub32_eq_ge2 {i : Nat} (hi : 3 ≤ i) :
    BitVec.ofNat 64 (16 * (i - 3)) = BitVec.ofNat 64 (16 * (i - 1)) - 32#64 := by
  rw [show 16 * (i - 1) = 16 * (i - 3) + 32 by omega]; bv_omega

private theorem bv64_16_mul_sub48 (k : Nat) :
    BitVec.ofNat 64 (16 * (k + 1)) - 48#64 = BitVec.ofNat 64 (16 * k) - 32#64 := by
  rw [show 16 * (k + 1) = 16 * k + 16 by omega]; bv_omega

private theorem bv64_ptr_sub32_add32 (first : BitVec 64) (j : Nat) :
    first + (BitVec.ofNat 64 (16 * j) - 32#64) + 32#64 = first + BitVec.ofNat 64 (16 * j) := by
  bv_omega

private theorem bv64_ptr_sub32_add48 (first : BitVec 64) (j : Nat) :
    first + (BitVec.ofNat 64 (16 * j) - 32#64) + 48#64 = first + BitVec.ofNat 64 (16 * (j + 1)) := by
  rw [show 16 * (j + 1) = 16 * j + 16 by omega]; bv_omega

private theorem bv64_ptr_sub32_add16 (first : BitVec 64) (k : Nat) :
    first + (BitVec.ofNat 64 (16 * (k + 1)) - 32#64) + 16#64 = first + BitVec.ofNat 64 (16 * k) := by
  rw [show 16 * (k + 1) = 16 * k + 16 by omega]; bv_omega

private theorem bv32_trunc_ofNat64_add1 {k : Nat} (hk : k + 1 < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 k) + 1#32 = BitVec.ofNat 32 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hk]; omega

private theorem bv32_zext64_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_eq_8_iff {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k == 8#32) = decide (k = 8) := by
  by_cases h : k = 8
  · subst h; decide
  · have hne : BitVec.ofNat 32 k ≠ 8#32 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht; omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem list_set_lo_hi_eq {xs : List Pod16} {i : Nat} (hi : i < xs.length) (v : Pod16) :
    (xs.set i (v.1, (xs[i]'hi).2)).set i
      (((xs.set i (v.1, (xs[i]'hi).2))[i]'(by rw [List.length_set]; exact hi)).1, v.2) =
    xs.set i v := by
  rw [List.getElem_set_self, List.set_set]

private theorem prefixSorted_three_of_adj {lt : Pod16 → Pod16 → Bool}
    (hord : StrictWeakOrder lt) {ys : List Pod16} (h3 : 3 ≤ ys.length)
    (h01 : lt (ys[1]'(by omega)) (ys[0]'(by omega)) = false)
    (h12 : lt (ys[2]'(by omega)) (ys[1]'(by omega)) = false) :
    PrefixSorted lt ys 3 := by
  intro i j hi hj hij hj3
  have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h12
  · exact hord.le_trans h01 h12

private theorem sortedBy_three_of_adj {lt : Pod16 → Pod16 → Bool}
    (hord : StrictWeakOrder lt) {a b c : Pod16}
    (h01 : lt b a = false) (h12 : lt c b = false) :
    SortedBy lt [a, b, c] :=
  sortedBy_of_prefixSorted_ge (k := 3) (by simp)
    (prefixSorted_three_of_adj hord (ys := [a, b, c]) (by simp) h01 h12)

private theorem ptsTo_pod16List_four (base : BitVec 64) (a0 a1 a2 a3 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

private theorem ptsTo_pod16List_five (base : BitVec 64) (a0 a1 a2 a3 a4 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3, a4]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (base + 64#64) .full (pod16Bytes a4) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 + 16#64 = base + 64#64 by bv_omega,
    show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

private theorem list_swap_set_set {xs : List Pod16} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (xs.set i (xs[j]'hj)).set j (xs[i]'hi) = listSwap xs i j :=
  (listSwap_eq_set_set xs hi hj).symm

/-! ## 2. `MidProg` Program, Environment, & Core Stepping Helpers -/

private def insSortIndProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stdInsSortIncPod16Ind_l2, cc := 0 }

private abbrev insSortIndExt (symAddr : SymId → BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty symAddr stdInsSortIncPod16Ind_ccTable).withCallInd cmpFn 1
      (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)).withCallFam 0 2
      (fun t : Pod16 × Pod16 × Pod16 × Pod16 × Pod16 =>
        V4CallSpec.ofCallSpecExact 2 6 0
          (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 cmpStack))).withCallFam 1 3
      (fun t : Pod16 × Pod16 × Pod16 × Pod16 =>
        V4CallSpec.ofCallSpecExact 3 5 0
          (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn t.1 t.2.1 t.2.2.1 t.2.2.2 cmpStack))

private abbrev insSortIndPost
    (lt : Pod16 → Pod16 → Bool) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (first compSlot : BitVec 64) (xs : List Pod16) : List Val → SepProp :=
  fun rets =>
    matchGprList 1 rets fun rs =>
      ∃ₛ (xs' : List Pod16) (done : Bool),
        ⌜xs'.Perm xs ∧
          (CallSpec.a64 (List.map AbiVal.gpr rs) 0 = if done = true then 1#64 else 0#64) ∧
          (done = true → SortedBy lt xs')⌝ ∗
        ptsTo first .full (pod16ListBytes xs') ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem

private abbrev insArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) : V4Arch SepProp :=
  progArch arm64V4Arch .erased insSortIndProg ext { tlsBase := 0#64 } (fun o _ => onExit o)

private abbrev wpInsBlk
    (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (insArch ext onExit) .erased ext { tlsBase := 0#64 } stdInsSortIncPod16Ind_l2 ab post
    post (fun o _ => onExit o) bid args

private theorem ins_ldLo {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat}
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 (xs[i]'hi).1 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_lo (A := insArch ext onExit) rfl hi hBound hAddr hCont

private theorem ins_ldHi {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat}
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 (xs[i]'hi).2 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_hi (A := insArch ext onExit) rfl hi hBound hAddr hCont

private theorem ins_ld128 {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat}
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.v128 (pod16ToU128 (xs[i]'hi)) :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 addrVar :: rest) env k :=
  wpOps_load_pod16_v128 (A := insArch ext onExit) rfl hi hBound hAddr hCont

private theorem ins_st128 {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} (v : Pod16)
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_v128 (A := insArch ext onExit) rfl hi hBound hAddr hVal hCont

private theorem ins_stLo {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} (lo' : BitVec 64)
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .int .w64 lo')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i (lo', (xs[i]'hi).2))) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_lo (A := insArch ext onExit) rfl hi hBound hAddr hVal hCont

private theorem ins_stHi {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} (hi' : BitVec 64)
    {F : SepProp} (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hVal : envGet env valVar = .int .w64 hi')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i ((xs[i]'hi).1, hi'))) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_hi (A := insArch ext onExit) rfl hi hBound hAddr hVal hCont

private theorem wpOps_load_cmpFn
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {compSlot cmpFn : BitVec 64} {dqComp : Dfrac} {P1 P2 : SepProp}
    (hAddr : (envGet env addrVar).as64 = compSlot)
    (hCont : (P1 ∗ ptsToU64 compSlot dqComp cmpFn ∗ P2) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w64 cmpFn :: env) k) :
    (P1 ∗ ptsToU64 compSlot dqComp cmpFn ∗ P2) ⊢
      wpOps (insArch ext onExit) .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans (Q := ptsTo compSlot dqComp (Arm64.leBytes64 cmpFn) ∗ (P1 ∗ P2))
    (by simp only [ptsToU64]; sep_perm) ?_
  refine wpOps_load_ptsTo_pulled_erased (A := insArch ext onExit) (envCtx := ext)
    (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o) (F := P1 ∗ P2)
    rfl hAddr (by simp [Arm64.leBytes64]) ?_
  rw [val_decodeLE_leBytes64]
  exact Entails.trans (by simp only [ptsToU64]; sep_perm) hCont

private theorem wpOps_call_cmp
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {tgtVar : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a b : Pod16} {P1 P2 : SepProp}
    (hTgt : (envGet env tgtVar).as64 = cmpFn)
    (hArgs : envGetList env argVars = [.int .w64 a.1, .int .w64 a.2, .int .w64 b.1, .int .w64 b.2])
    (hValA : valid a) (hValB : valid b)
    (hCont : ∀ r0 : BitVec 64, r0.getLsbD 0 = lt a b →
      (P1 ∗ P2 ∗ cmpMem) ⊢
        wpOps (insArch (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit)
          .erased (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack)
          { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (P1 ∗ P2 ∗ cmpMem) ⊢
      wpOps (insArch (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit)
        .erased (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) (.callInd tgtVar 1 argVars :: rest) env k := by
  let ext := insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack
  have hInd : (insArch ext onExit).hasCallInd ext (envGet env tgtVar).as64 1
      (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack) := by
    rw [hTgt]; exact Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
  refine wpOps_callInd_mid (A := insArch ext onExit) (F := P1 ∗ P2) hInd ?_ ?_
  · rw [hArgs]
    dsimp only [pod16IndCmpV4Spec, V4CallSpec.ofCallSpecExact, pod16IndCmpSpec,
      CallSpec.fn4, matchGprList]
    change (P1 ∗ P2 ∗ cmpMem) ⊢ ((⌜valid a ∧ valid b⌝ ∗ cmpMem) ∗ (P1 ∗ P2))
    refine Entails.trans (Q := ⌜valid a ∧ valid b⌝ ∗ (P1 ∗ P2 ∗ cmpMem))
      (pure_sepConj_intro_left ⟨hValA, hValB⟩ (Entails.refl _)) (by sep_perm)
  · intro rets
    rw [hArgs]
    dsimp only [pod16IndCmpV4Spec, V4CallSpec.ofCallSpecExact, pod16IndCmpSpec,
      CallSpec.fn4, mkV4GprSpec, matchGprList]
    rcases rets with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
    · exact pure_sepConj_elim_left False.elim
    · cases r0 with
      | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
      | int w0 v0 =>
        cases w0 with
        | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
        | w64 =>
          change ((⌜v0.getLsbD 0 = lt a b⌝ ∗ cmpMem) ∗ (P1 ∗ P2)) ⊢ _
          refine Entails.trans (Q := ⌜v0.getLsbD 0 = lt a b⌝ ∗ (P1 ∗ P2 ∗ cmpMem))
            (by sep_perm) ?_
          exact pure_sepConj_elim_left fun hr => hCont v0 hr
    · cases r0 with
      | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
      | int w0 _ => cases w0 <;> exact pure_sepConj_elim_left False.elim

private theorem bv64_add_sub_self (a b : BitVec 64) : (a + b) - a = b := by bv_omega

private theorem false_entails {Q : SepProp} : ⌜False⌝ ⊢ Q := by
  rw [← sepConj_emp ⌜False⌝]
  exact pure_sepConj_elim_left False.elim

local macro "ld_lo " i:term "," hi:term "," hb:term : tactic =>
  `(tactic| (refine ins_ldLo (i := $i) $hi $hb ?_ ?_; (focus (simp [envGet, Val.as64] <;> try bv_omega))))
local macro "ld_hi " i:term "," hi:term "," hb:term : tactic =>
  `(tactic| (refine ins_ldHi (i := $i) $hi $hb ?_ ?_; (focus (simp [envGet, Val.as64] <;> try bv_omega))))
local macro "ld_128 " i:term "," hi:term "," hb:term : tactic =>
  `(tactic| (refine ins_ld128 (i := $i) $hi $hb ?_ ?_; (focus (simp [envGet, Val.as64] <;> try bv_omega))))
local macro "st_128 " v:term "," i:term "," hi:term "," hb:term : tactic =>
  `(tactic| (refine ins_st128 $v (i := $i) $hi $hb ?_ ?_ ?_;
             (focus (simp [envGet, Val.as64] <;> try bv_omega)); (focus (simp [envGet] <;> rfl))))
local macro "ld_cmp" : tactic =>
  `(tactic| (refine wpOps_load_cmpFn ?_ ?_; (focus simp [envGet, Val.as64])))

private theorem wpIns_B37_true
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64}
    {first compSlot : BitVec 64} {xs xs' : List Pod16}
    (hPerm : xs'.Perm xs) (hSort : SortedBy lt xs') :
    (ptsTo first .full (pod16ListBytes xs') ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk ext onExit ab (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 37 [] := by
  prog_steps
  dsimp only [insSortIndPost, matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ xs')
  refine Entails.trans ?_ (sepExists_intro _ true)
  exact pure_sepConj_intro_left ⟨hPerm, rfl, fun _ => hSort⟩ (Entails.refl _)

private theorem wpIns_B39_limit
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64}
    {first last compSlot : BitVec 64} {xs ys : List Pod16} {i : Nat}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hLen : ys.length = xs.length) (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hi : i < xs.length) (hPerm : ys.Perm xs) (hPref : PrefixSorted lt ys (i + 1)) :
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk ext onExit ab (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 39
        [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  prog_steps
  rw [bv64_16_mul_add_16, hLast, bv64_add_16_mul_ne_iff first (by omega) (by omega)]
  dsimp only [insSortIndPost, matchGprList]
  by_cases hDone : i + 1 = xs.length
  · simp only [hDone, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ true)
    exact pure_sepConj_intro_left
      ⟨hPerm, by decide, fun _ => sortedBy_of_prefixSorted_ge (by omega) hPref⟩ (Entails.refl _)
  · simp only [hDone, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ false)
    exact pure_sepConj_intro_left ⟨hPerm, by decide, fun h => by cases h⟩ (Entails.refl _)

/-! ## 3. Insertion-Sort Inner & Outer Loops (`B27`–`B36`) -/

private theorem wpIns_B30_finish_insert
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {xs ys1 : List Pod16}
    {i dstIdx lim : Nat} {v : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hLen : ys1.length = xs.length) (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hiLt : i < xs.length) (hdst : dstIdx < xs.length) (hLim : lim < 8)
    (hPerm : (ys1.set dstIdx v).Perm xs) (hPref : PrefixSorted lt (ys1.set dstIdx v) (i + 1))
    (hContB31 : lim + 1 < 8 →
      (ptsTo first .full (pod16ListBytes (ys1.set dstIdx v)) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
        wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
          (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 31
          [.int .w64 first, .int .w64 last, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
           .int .w64 (BitVec.ofNat 64 (lim + 1))]) :
    (ptsTo first .full (pod16ListBytes ys1) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 30
        [.int .w64 (first + BitVec.ofNat 64 (16 * dstIdx)),
         .int .w64 first, .int .w64 last, .int .w64 compSlot, .int .w64 v.2,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
         .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.1] := by
  have hdst' : dstIdx < ys1.length := by omega
  have hB1 : 16 * ys1.length ≤ 2 ^ 64 := by omega
  prog_enter; prog_pure_n 4
  refine ins_stLo v.1 hdst' hB1 (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
  prog_pure_n 2
  refine ins_stHi v.2 (by rw [List.length_set]; exact hdst') (by rw [List.length_set]; exact hB1)
    (by simp [envGet, Val.as64]) (by simp [envGet]) ?_
  rw [list_set_lo_hi_eq hdst' v]
  prog_pure_n 2; prog_term; prog_term
  have hAdd1 : BitVec.truncate 32 (BitVec.ofNat 64 lim) + 1#32 = BitVec.ofNat 32 (lim + 1) :=
    bv32_trunc_ofNat64_add1 (by omega)
  simp only [hAdd1, bv32_zext64_ofNat (show lim + 1 < 2 ^ 32 by omega),
    bv32_ofNat_eq_8_iff (show lim + 1 < 2 ^ 32 by omega)]
  by_cases hHit : lim + 1 = 8
  · simp only [hHit, decide_true, ↓reduceIte]
    exact wpIns_B39_limit hLast (by rw [List.length_set]; exact hLen) hBound hiLt hPerm hPref
  · simp only [hHit, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hContB31 (by omega)

private theorem wpIns_B34_inner
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {xs : List Pod16}
    {i lim : Nat} {v : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, valid x)
    (hi : 3 ≤ i) (hiLt : i < xs.length) (hLim : lim < 8) (hValV : valid v)
    (hContB31 : ∀ ys' : List Pod16,
      ys'.Perm xs → PrefixSorted lt ys' (i + 1) → lim + 1 < 8 →
      (ptsTo first .full (pod16ListBytes ys') ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
        wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
          (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 31
          [.int .w64 first, .int .w64 last, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
           .int .w64 (BitVec.ofNat 64 (lim + 1))])
    (j : Nat) (ys : List Pod16)
    (hInv : InsHoleInv lt xs ys i (j + 1) v)
    (hLt : lt v (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)) = true) :
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 34
        [.int .w64 first, .int .w64 last, .int .w64 compSlot, .int .w64 v.2,
         .int .w64 (first + BitVec.ofNat 64 (16 * i)),
         .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
         .int .w64 (BitVec.ofNat 64 lim), .int .w64 v.1,
         .int .w64 (BitVec.ofNat 64 (16 * j) - 32#64)] := by
  induction j generalizing ys with
  | zero =>
    have hLenY : ys.length = xs.length := hInv.1
    have h1 : 1 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have h0 : 0 < ys.length := by omega
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    prog_enter; prog_pure_n 7
    ld_128 0, h0, hBY
    prog_pure_n 2
    st_128 (ys[0]'h0), 1, h1, hBY
    have hInv' := insHoleInv_step_shift hInv hLt
    have hFin := insHoleInv_finish_zero hord hInv'
    prog_term; prog_term; prog_steps_block
    have hRes := wpIns_B30_finish_insert hLast (by rw [List.length_set]; exact hLenY) hBound
      hiLt (by omega) hLim hFin.1 hFin.2 (hContB31 _ hFin.1 hFin.2)
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hRes
  | succ k ih =>
    have hLenY : ys.length = xs.length := hInv.1
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hk : k < ys.length := by omega
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    prog_enter; prog_pure_n 7
    refine ins_ld128 hk1 hBY ?_ ?_; · simp [envGet, Val.as64, bv64_ptr_sub32_add32]
    prog_pure_n 2
    refine ins_st128 (ys[k + 1]'hk1) hk2 hBY ?_ ?_ ?_
    · simp [envGet, Val.as64, bv64_ptr_sub32_add48]
    · simp [envGet]
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set (k + 2) (ys[k + 1]'hk1)).length = ys.length := List.length_set
    generalize hys1 : ys.set (k + 2) (ys[k + 1]'hk1) = ys1 at hInv' hLen1 ⊢
    have hBY1 : 16 * ys1.length ≤ 2 ^ 64 := by omega
    have hk' : k < ys1.length := by omega
    prog_term; prog_term
    have hNe0 : (BitVec.ofNat 64 (16 * (k + 1)) == 0#64) = false := by
      change (BitVec.ofNat 64 (16 * (k + 1)) == BitVec.ofNat 64 0) = false
      rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 2
    refine ins_ldLo hk' hBY1 ?_ ?_; · simp [envGet, Val.as64, bv64_ptr_sub32_add16]
    prog_pure_n 2
    refine ins_ldHi hk' hBY1 ?_ ?_; · simp [envGet, Val.as64]; rw [show 16 * (k + 1) = 16 * k + 16 by omega]; bv_omega
    prog_pure_n 2
    ld_cmp
    prog_pure_n 2
    have hValK : valid (ys1[k]'hk') := by
      have hkSet : k < (ys1.set (k + 1) v).length := by rw [List.length_set]; exact hk'
      have hMem : ys1[k]'hk' ∈ ys1.set (k + 1) v := by
        rw [← List.getElem_set_ne (i := k + 1) (j := k) (a := v) (h := by omega) (hj := hkSet)]
        exact List.getElem_mem hkSet
      exact valid_of_perm hValid hInv'.2.2.2.1 _ hMem
    refine wpOps_call_cmp (a := v) (b := ys1[k]'hk') ?_ ?_ hValV hValK fun r0 hr0 => ?_
    · simp [envGet, Val.as64]
    · simp [envGetList, envGet]
    prog_pure_n 6; prog_term; prog_term
    simp only [bv64_16_mul_sub48, bv64_and1_ne_zero_iff hr0]
    cases hCmp : lt v (ys1[k]'hk') with
    | true => simp only [↓reduceIte]; exact ih ys1 hInv' hCmp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv64_ptr_sub32_add48 first k]
      have hFin := insHoleInv_finish_ge hord hInv' hCmp
      exact wpIns_B30_finish_insert hLast (by omega) hBound
        hiLt (by omega) hLim hFin.1 hFin.2 (hContB31 _ hFin.1 hFin.2)

private theorem wpIns_B32_outer
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {xs : List Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, valid x) (rem : Nat) :
    ∀ (i lim : Nat) (ys : List Pod16),
      ys.length - i = rem → 3 ≤ i → i < ys.length → lim < 8 →
      ys.Perm xs → PrefixSorted lt ys i →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
        wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
          (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 32
          [.int .w64 first, .int .w64 last, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
           .int .w64 (BitVec.ofNat 64 lim)] := by
  induction rem with
  | zero => intro i _ ys hrem _ hi; omega
  | succ rem' ih =>
    intro i lim ys hrem hi3 hiLt hLim hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hBY : 16 * ys.length ≤ 2 ^ 64 := by omega
    have hiPrev : i - 1 < ys.length := by omega
    have hContB31 : ∀ (ys' : List Pod16) (lim' : Nat),
        ys'.Perm xs → PrefixSorted lt ys' (i + 1) → lim' < 8 →
        (ptsTo first .full (pod16ListBytes ys') ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
          wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
            (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 31
            [.int .w64 first, .int .w64 last, .int .w64 compSlot,
             .int .w64 (first + BitVec.ofNat 64 (16 * i)),
             .int .w64 (BitVec.ofNat 64 (16 * (i - 3))),
             .int .w64 (BitVec.ofNat 64 lim')] := by
      intro ys' lim' hPerm' hPref' hLim'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_steps_block
      have hCond : (first + BitVec.ofNat 64 (16 * i) + 16#64 == last) = decide (i + 1 = xs.length) := by
        rw [bv64_16_mul_add_16, hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
      rw [hCond]
      by_cases hDone : i + 1 = xs.length
      · simp only [hDone, decide_true, ↓reduceIte]
        exact wpIns_B37_true hPerm' (sortedBy_of_prefixSorted_ge (by omega) hPref')
      · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [bv64_16_mul_add_16]
        have hOff : BitVec.ofNat 64 (16 * (i - 3)) + 16#64 = BitVec.ofNat 64 (16 * (i + 1 - 3)) := by
          rw [show 16 * (i + 1 - 3) = 16 * (i - 3) + 16 by omega]; bv_omega
        rw [hOff]
        simpa only [show i + 1 - 1 = i by omega] using
          ih (i + 1) lim' ys' (by omega) (by omega) (by omega) hLim' hPerm' hPref'
    prog_enter
    ld_lo i, hiLt, hBY
    prog_pure_n 2
    ld_hi i, hiLt, hBY
    ld_cmp
    ld_lo (i - 1), hiPrev, hBY
    prog_pure_n 2
    ld_hi (i - 1), hiPrev, hBY
    have hValI : valid (ys[i]'hiLt) := valid_of_perm hValid hPerm _ (List.getElem_mem hiLt)
    have hValP : valid (ys[i - 1]'hiPrev) := valid_of_perm hValid hPerm _ (List.getElem_mem hiPrev)
    refine wpOps_call_cmp (a := ys[i]'hiLt) (b := ys[i - 1]'hiPrev) ?_ ?_ hValI hValP fun r0 hr0 => ?_
    · simp [envGet, Val.as64]
    · simp [envGetList, envGet]
    prog_pure_n 4; prog_term; prog_term
    simp only [bv64_and1_eq_zero_iff hr0]
    cases hCmp : lt (ys[i]'hiLt) (ys[i - 1]'hiPrev) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact hContB31 ys lim hPerm (prefixSorted_step_no_shift hord hiLt (by omega) hPref hCmp) hLim
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      ld_lo i, hiLt, hBY
      prog_pure_n 2
      ld_hi i, hiLt, hBY
      prog_pure_n 2; prog_term; prog_term
      have hInv0 : InsHoleInv lt xs ys i ((i - 1) + 1) (ys[i]'hiLt) := by
        rw [show i - 1 + 1 = i by omega]; exact insHoleInv_init hPerm hiLt hPref
      have hRes := wpIns_B34_inner hord hLast hBound hValid hi3 (by omega) hLim hValI
        (fun ys' hP' hPr' hL' => hContB31 ys' (lim + 1) hP' hPr' hL') (i - 1) ys hInv0 hCmp
      rw [← bv64_16_mul_sub32_eq_ge2 hi3] at hRes
      exact hRes

private theorem wpIns_B27_loop_entry
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {xs ys : List Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, valid x)
    (hGe3 : 3 ≤ xs.length) (hPerm : ys.Perm xs) (hPref : PrefixSorted lt ys 3) :
    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 27
        [.int .w64 first, .int .w64 last, .int .w64 compSlot, .int .w64 (first + 32#64)] := by
  have hLen : ys.length = xs.length := hPerm.length_eq
  prog_steps_block
  have hCond : (first + 48#64 == last) = decide (3 = xs.length) := by
    rw [show first + 48#64 = first + BitVec.ofNat 64 (16 * 3) by bv_omega,
      hLast, bv64_add_16_mul_eq_iff first (by omega) (by omega)]
  rw [hCond]
  by_cases hEq3 : 3 = xs.length
  · simp only [hEq3, decide_true, ↓reduceIte]
    exact wpIns_B37_true hPerm (sortedBy_of_prefixSorted_ge (by omega) hPref)
  · simp only [hEq3, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [show first + 32#64 = first + BitVec.ofNat 64 (16 * (3 - 1)) by bv_omega,
      show first + 48#64 = first + BitVec.ofNat 64 (16 * 3) by bv_omega]
    exact wpIns_B32_outer hord hLast hBound hValid (ys.length - 3) 3 0 ys rfl
      (by omega) (by omega) (by omega) hPerm hPref

/-! ## 4. Small-Size Cases (`n = 2, 3, 4, 5`) & Prefix `sort3` (`n ≥ 6`) -/

private theorem wpIns_B3_len2
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {a0 a1 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 2))
    (hValid : ∀ x ∈ [a0, a1], valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot [a0, a1]) 3
        [.int .w64 first, .int .w64 last, .int .w64 compSlot] := by
  have hB : 16 * [a0, a1].length ≤ 2 ^ 64 := by simp
  have h1 : 1 < [a0, a1].length := by simp
  have h0 : 0 < [a0, a1].length := by simp
  have hV0 : valid a0 := hValid a0 (by simp)
  have hV1 : valid a1 := hValid a1 (by simp)
  prog_enter; prog_pure_n 2
  refine ins_ldLo h1 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
  prog_pure_n 2
  refine ins_ldHi h1 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
  ld_lo 0, h0, hB
  prog_pure_n 2
  ld_hi 0, h0, hB
  ld_cmp
  refine wpOps_call_cmp (a := a1) (b := a0) ?_ ?_ hV1 hV0 fun r0 hr0 => ?_
  · simp [envGet, Val.as64]
  · simp [envGetList, envGet]
  prog_pure_n 4; prog_term; prog_term
  simp only [bv64_and1_eq_zero_iff hr0]
  cases hCmp : lt a1 a0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact wpIns_B37_true (List.Perm.refl _) (sortedBy_two hCmp)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    refine ins_ld128 h1 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
    ld_128 0, h0, hB
    st_128 a1, 0, h0, hB
    refine ins_st128 a0 (i := 1) (by simp) (by simp) ?_ ?_ ?_
    · simp [envGet, Val.as64, hLast]; bv_omega
    · simp [envGet]
    prog_term; prog_term
    exact wpIns_B37_true (xs' := [a1, a0]) (List.Perm.swap a0 a1 [])
      (sortedBy_two (hord.le_of_lt hCmp))

private theorem wpIns_B15_len4
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {a0 a1 a2 a3 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 4))
    (hValid : ∀ x ∈ [a0, a1, a2, a3], valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2, a3]) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot [a0, a1, a2, a3]) 15
        [.int .w64 first, .int .w64 last, .int .w64 compSlot] := by
  let ext := insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack
  let sp := V4CallSpec.ofCallSpecExact 3 5 0
    (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack)
  have hCall : arm64V4Arch.hasCall ext 1 3 sp := by
    change ext.calls 1 3 sp
    exact Arm64EnvCtx.withCallFam_self _ 1 3 _ (a0, a1, a2, a3)
  have hP3 : last - 16#64 = first + 48#64 := by rw [hLast]; bv_omega
  prog_enter; prog_pure_n 10
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortIndProg) (ext := ext)
    (spec := sp) (F := emp) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort4Pod16IndSpec, CallSpec.fn5_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP3]
    rw [ptsTo_pod16List_four]
    have hV : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp), hValid a3 (by simp)⟩
    change (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3)) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ⊢ _
    refine Entails.trans (Q := (⌜valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ emp) ?_ (Entails.refl _)
    rw [sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort4Pod16IndSpec, CallSpec.fn5_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP3]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 b3 : Pod16),
        ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy lt [b0, b1, b2, b3]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ ptsTo (first + 48#64) .full (pod16Bytes b3) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 =>
        sepExists_elim fun b2 => sepExists_elim fun b3 => pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes [b0, b1, b2, b3]) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) (by rw [ptsTo_pod16List_four]; sep_perm) ?_
      prog_term; prog_term
      exact wpIns_B37_true hP hS

private theorem wpIns_B8_len5
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {a0 a1 a2 a3 a4 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 5))
    (hValid : ∀ x ∈ [a0, a1, a2, a3, a4], valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2, a3, a4]) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot [a0, a1, a2, a3, a4]) 8
        [.int .w64 first, .int .w64 last, .int .w64 compSlot] := by
  let ext := insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack
  let sp := V4CallSpec.ofCallSpecExact 2 6 0
    (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)
  have hCall : arm64V4Arch.hasCall ext 0 2 sp := by
    change ext.calls 0 2 sp
    exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 2 _ (a0, a1, a2, a3, a4))
  have hP4 : last - 16#64 = first + 64#64 := by rw [hLast]; bv_omega
  prog_enter; prog_pure_n 12
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := insSortIndProg) (ext := ext)
    (spec := sp) (F := emp) rfl hCall ?_ ?_
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort5Pod16IndSpec, CallSpec.fn6_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP4]
    rw [ptsTo_pod16List_five]
    have hV : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 ∧ valid a4 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp),
       hValid a3 (by simp), hValid a4 (by simp)⟩
    change (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (first + 64#64) .full (pod16Bytes a4)) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ⊢ _
    refine Entails.trans (Q := (⌜valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3 ∧ valid a4⌝ ∗
      ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (first + 64#64) .full (pod16Bytes a4) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ emp) ?_ (Entails.refl _)
    rw [sepConj_emp]
    exact Entails.trans (pure_sepConj_intro_left hV (Entails.refl _)) (by sep_perm)
  · intro rets
    dsimp only [sp, V4CallSpec.ofCallSpecExact, stdSort5Pod16IndSpec, CallSpec.fn6_void,
      mkV4GprSpec, matchGprList, envGetList, envGet]
    simp only [hP4]
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ (b0 b1 b2 b3 b4 : Pod16),
        ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧ SortedBy lt [b0, b1, b2, b3, b4]⌝ ∗
        ptsTo first .full (pod16Bytes b0) ∗ ptsTo (first + 16#64) .full (pod16Bytes b1) ∗
        ptsTo (first + 32#64) .full (pod16Bytes b2) ∗ ptsTo (first + 48#64) .full (pod16Bytes b3) ∗
        ptsTo (first + 64#64) .full (pod16Bytes b4) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun b0 => sepExists_elim fun b1 => sepExists_elim fun b2 =>
        sepExists_elim fun b3 => sepExists_elim fun b4 => pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
      refine Entails.trans (Q := ptsTo first .full (pod16ListBytes [b0, b1, b2, b3, b4]) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) (by rw [ptsTo_pod16List_five]; sep_perm) ?_
      prog_term; prog_term
      exact wpIns_B37_true hP hS

private theorem wpIns_B9_len3
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {a0 a1 a2 : Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * 3))
    (hValid : ∀ x ∈ [a0, a1, a2], valid x) :
    (ptsTo first .full (pod16ListBytes [a0, a1, a2]) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot [a0, a1, a2]) 9
        [.int .w64 first, .int .w64 last, .int .w64 compSlot] := by
  have hB : 16 * [a0, a1, a2].length ≤ 2 ^ 64 := by simp
  have h0 : 0 < [a0, a1, a2].length := by simp
  have h1 : 1 < [a0, a1, a2].length := by simp
  have h2 : 2 < [a0, a1, a2].length := by simp
  have hV0 : valid a0 := hValid a0 (by simp)
  have hV1 : valid a1 := hValid a1 (by simp)
  have hV2 : valid a2 := hValid a2 (by simp)
  prog_enter; prog_pure_n 2
  ld_lo 0, h0, hB; prog_pure_n 2; ld_hi 0, h0, hB
  ld_cmp; prog_pure_n 2
  ld_lo 1, h1, hB; prog_pure_n 2; ld_hi 1, h1, hB
  refine wpOps_call_cmp (a := a1) (b := a0) ?_ ?_ hV1 hV0 fun r1 hr1 => ?_
  · simp [envGet, Val.as64]
  · simp [envGetList, envGet]
  prog_pure_n 2; ld_cmp; ld_lo 1, h1, hB; prog_pure_n 2
  refine ins_ldLo h2 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
  prog_pure_n 2
  refine ins_ldHi h2 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
  prog_pure_n 2; ld_hi 1, h1, hB; prog_pure_n 6
  refine wpOps_call_cmp (a := a2) (b := a1) ?_ ?_ hV2 hV1 fun r2 hr2 => ?_
  · simp [envGet, Val.as64]
  · simp [envGetList, envGet]
  prog_pure_n 4; prog_term; prog_term
  simp only [bv64_w32_zext_and1_eq_zero_iff hr1]
  cases hC1 : lt a1 a0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    prog_steps_block
    simp only [bv64_and1_eq_zero_iff hr2]
    cases hC2 : lt a2 a1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact wpIns_B37_true (List.Perm.refl _) (sortedBy_three_of_adj hord hC1 hC2)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine ins_ld128 h2 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
      ld_128 1, h1, hB
      st_128 a2, 1, h1, hB
      refine ins_st128 a1 (i := 2) (by simp) (by simp) ?_ ?_ ?_
      · simp [envGet, Val.as64, hLast]; bv_omega
      · simp [envGet]
      prog_pure_n 2
      ld_lo 1, (by simp), (by simp); prog_pure_n 2; ld_hi 1, (by simp), (by simp)
      ld_cmp
      ld_lo 0, (by simp), (by simp); prog_pure_n 2; ld_hi 0, (by simp), (by simp)
      refine wpOps_call_cmp (a := a2) (b := a0) ?_ ?_ hV2 hV0 fun r3 hr3 => ?_
      · simp [envGet, Val.as64]
      · simp [envGetList, envGet]
      prog_pure_n 4; prog_term; prog_term
      simp only [bv64_and1_eq_zero_iff hr3]
      cases hC3 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIns_B37_true (xs' := [a0, a2, a1])
          (List.Perm.cons a0 (List.Perm.swap a1 a2 []))
          (sortedBy_three_of_adj hord hC3 (hord.le_of_lt hC2))
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        ld_128 1, (by simp), (by simp); ld_128 0, (by simp), (by simp)
        st_128 a2, 0, (by simp), (by simp); st_128 a0, 1, (by simp), (by simp)
        prog_term; prog_term
        exact wpIns_B37_true (xs' := [a2, a0, a1])
          ((List.Perm.swap a0 a2 [a1]).trans (List.Perm.cons a0 (List.Perm.swap a1 a2 [])))
          (sortedBy_three_of_adj hord (hord.le_of_lt hC3) hC1)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [bv64_and1_eq_zero_iff hr2]
    cases hC2 : lt a2 a1 with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      refine ins_ld128 h2 hB ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
      ld_128 0, h0, hB
      st_128 a2, 0, h0, hB
      refine ins_st128 a0 (i := 2) (by simp) (by simp) ?_ ?_ ?_
      · simp [envGet, Val.as64, hLast]; bv_omega
      · simp [envGet]
      prog_term; prog_term
      exact wpIns_B37_true (xs' := [a2, a1, a0])
        ((List.Perm.swap a1 a2 [a0]).trans
          ((List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans (List.Perm.swap a0 a1 [a2])))
        (sortedBy_three_of_adj hord (hord.le_of_lt hC2) (hord.le_of_lt hC1))
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      ld_128 1, h1, hB; ld_128 0, h0, hB
      st_128 a1, 0, h0, hB; st_128 a0, 1, (by simp), (by simp)
      prog_pure_n 2
      refine ins_ldLo (i := 2) (by simp) (by simp) ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
      prog_pure_n 2
      refine ins_ldHi (i := 2) (by simp) (by simp) ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
      ld_cmp; prog_pure_n 2
      ld_lo 1, (by simp), (by simp); prog_pure_n 2; ld_hi 1, (by simp), (by simp)
      refine wpOps_call_cmp (a := a2) (b := a0) ?_ ?_ hV2 hV0 fun r3 hr3 => ?_
      · simp [envGet, Val.as64]
      · simp [envGetList, envGet]
      prog_pure_n 4; prog_term; prog_term
      simp only [bv64_and1_eq_zero_iff hr3]
      cases hC3 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIns_B37_true (xs' := [a1, a0, a2]) (List.Perm.swap a0 a1 [a2])
          (sortedBy_three_of_adj hord (hord.le_of_lt hC1) hC3)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        refine ins_ld128 (i := 2) (by simp) (by simp) ?_ ?_; · simp [envGet, Val.as64, hLast]; bv_omega
        ld_128 1, (by simp), (by simp)
        st_128 a2, 1, (by simp), (by simp)
        refine ins_st128 a0 (i := 2) (by simp) (by simp) ?_ ?_ ?_
        · simp [envGet, Val.as64, hLast]; bv_omega
        · simp [envGet]
        prog_term; prog_term
        exact wpIns_B37_true (xs' := [a1, a2, a0])
          ((List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans (List.Perm.swap a0 a1 [a2]))
          (sortedBy_three_of_adj hord hC2 (hord.le_of_lt hC3))

private theorem wpIns_B12_ge6
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {first last compSlot : BitVec 64} {xs : List Pod16}
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48) (hValid : ∀ x ∈ xs, valid x) (hGe3 : 3 ≤ xs.length) :
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpInsBlk (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit ab
        (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs) 12
        [.int .w64 first, .int .w64 last, .int .w64 compSlot] := by
  have hB : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h0 : 0 < xs.length := by omega
  have h1 : 1 < xs.length := by omega
  have h2 : 2 < xs.length := by omega
  let a0 := xs[0]'h0; let a1 := xs[1]'h1; let a2 := xs[2]'h2
  have hV0 : valid a0 := hValid a0 (List.getElem_mem h0)
  have hV1 : valid a1 := hValid a1 (List.getElem_mem h1)
  have hV2 : valid a2 := hValid a2 (List.getElem_mem h2)
  prog_enter; prog_pure_n 2
  ld_lo 0, h0, hB; prog_pure_n 2; ld_hi 0, h0, hB
  ld_cmp; prog_pure_n 2
  ld_lo 1, h1, hB; prog_pure_n 2; ld_hi 1, h1, hB
  refine wpOps_call_cmp (a := a1) (b := a0) ?_ ?_ hV1 hV0 fun r1 hr1 => ?_
  · simp [envGet, Val.as64]
  · simp [envGetList, envGet, a0, a1]
  prog_pure_n 2; ld_cmp; ld_lo 1, h1, hB; prog_pure_n 2
  ld_lo 2, h2, hB; prog_pure_n 2; ld_hi 2, h2, hB; prog_pure_n 2
  ld_hi 1, h1, hB; prog_pure_n 6
  refine wpOps_call_cmp (a := a2) (b := a1) ?_ ?_ hV2 hV1 fun r2 hr2 => ?_
  · simp [envGet, Val.as64]
  · simp [envGetList, envGet, a1, a2]
  prog_pure_n 4; prog_term; prog_term
  simp only [bv64_w32_zext_and1_eq_zero_iff hr1]
  cases hC1 : lt a1 a0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    prog_steps_block
    simp only [bv64_and1_eq_zero_iff hr2]
    cases hC2 : lt a2 a1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact wpIns_B27_loop_entry hord hLast hBound hValid hGe3 (List.Perm.refl _)
        (prefixSorted_three_of_adj hord hGe3 hC1 hC2)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      ld_128 2, h2, hB; ld_128 1, h1, hB; ld_lo 0, h0, hB; prog_pure_n 2; ld_hi 0, h0, hB
      st_128 a2, 1, h1, hB
      st_128 a1, 2, (by rw [List.length_set]; exact h2), (by rw [List.length_set]; exact hB)
      rw [list_swap_set_set h1 h2]
      generalize hys1 : listSwap xs 1 2 = ys1
      have hPerm1 : ys1.Perm xs := by rw [← hys1]; exact listSwap_perm xs 1 2
      have hLen1 : ys1.length = xs.length := hPerm1.length_eq
      have hB1 : 16 * ys1.length ≤ 2 ^ 64 := by omega
      have hy0 : ys1[0]'(by omega) = a0 := by cases hys1; exact listSwap_getElem_other xs h1 h2 h0 (by omega) (by omega)
      have hy1 : ys1[1]'(by omega) = a2 := by cases hys1; exact listSwap_getElem_left xs h1 h2
      have hy2 : ys1[2]'(by omega) = a1 := by cases hys1; exact listSwap_getElem_right xs h1 h2
      prog_pure_n 2; ld_lo 1, (by omega), hB1; prog_pure_n 2; ld_hi 1, (by omega), hB1
      ld_cmp
      refine wpOps_call_cmp (a := a2) (b := a0) ?_ ?_ hV2 hV0 fun r3 hr3 => ?_
      · simp [envGet, Val.as64]
      · simp [envGetList, envGet, hy1, a0]
      prog_pure_n 4; prog_term; prog_term
      simp only [bv64_and1_eq_zero_iff hr3]
      cases hC3 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIns_B27_loop_entry hord hLast hBound hValid hGe3 hPerm1
          (prefixSorted_three_of_adj hord (by omega) (by rw [hy1, hy0]; exact hC3)
            (by rw [hy2, hy1]; exact hord.le_of_lt hC2))
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        ld_128 1, (by omega), hB1; ld_128 0, (by omega), hB1
        st_128 (ys1[1]'(by omega)), 0, (by omega), hB1
        st_128 (ys1[0]'(by omega)), 1, (by rw [List.length_set]; omega), (by rw [List.length_set]; exact hB1)
        rw [list_swap_set_set (i := 0) (j := 1) (by omega) (by omega)]
        prog_term; prog_term
        refine wpIns_B27_loop_entry hord hLast hBound hValid hGe3
          ((listSwap_perm ys1 0 1).trans hPerm1)
          (prefixSorted_three_of_adj hord (by rw [listSwap_length]; omega) ?_ ?_)
        · rw [listSwap_getElem_right ys1 (by omega) (by omega),
              listSwap_getElem_left ys1 (by omega) (by omega), hy0, hy1]
          exact hord.le_of_lt hC3
        · rw [listSwap_getElem_other ys1 (by omega) (by omega) (by omega) (by omega) (by omega),
              listSwap_getElem_right ys1 (by omega) (by omega), hy2, hy0]
          exact hC1
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [bv64_and1_eq_zero_iff hr2]
    cases hC2 : lt a2 a1 with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      ld_128 2, h2, hB; ld_128 0, h0, hB; st_128 a2, 0, h0, hB
      prog_term; prog_term; prog_enter
      st_128 a0, 2, (by rw [List.length_set]; exact h2), (by rw [List.length_set]; exact hB)
      rw [list_swap_set_set h0 h2]
      prog_term; prog_term
      refine wpIns_B27_loop_entry hord hLast hBound hValid hGe3 (listSwap_perm xs 0 2)
        (prefixSorted_three_of_adj hord (by rw [listSwap_length]; omega) ?_ ?_)
      · rw [listSwap_getElem_other xs h0 h2 h1 (by omega) (by omega), listSwap_getElem_left xs h0 h2]
        exact hord.le_of_lt hC2
      · rw [listSwap_getElem_right xs h0 h2, listSwap_getElem_other xs h0 h2 h1 (by omega) (by omega)]
        exact hord.le_of_lt hC1
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      ld_128 0, h0, hB; ld_128 1, h1, hB; prog_pure_n 2
      ld_lo 2, h2, hB; prog_pure_n 2; ld_hi 2, h2, hB
      st_128 a0, 1, h1, hB
      st_128 a1, 0, (by rw [List.length_set]; exact h0), (by rw [List.length_set]; exact hB)
      rw [list_swap_set_set h1 h0]
      generalize hys1 : listSwap xs 1 0 = ys1
      have hPerm1 : ys1.Perm xs := by rw [← hys1]; exact listSwap_perm xs 1 0
      have hLen1 : ys1.length = xs.length := hPerm1.length_eq
      have hB1 : 16 * ys1.length ≤ 2 ^ 64 := by omega
      have hy0 : ys1[0]'(by omega) = a1 := by cases hys1; exact listSwap_getElem_right xs h1 h0
      have hy1 : ys1[1]'(by omega) = a0 := by cases hys1; exact listSwap_getElem_left xs h1 h0
      have hy2 : ys1[2]'(by omega) = a2 := by cases hys1; exact listSwap_getElem_other xs h1 h0 h2 (by omega) (by omega)
      prog_pure_n 2; ld_lo 1, (by omega), hB1; prog_pure_n 2; ld_hi 1, (by omega), hB1
      ld_cmp
      refine wpOps_call_cmp (a := a2) (b := a0) ?_ ?_ hV2 hV0 fun r3 hr3 => ?_
      · simp [envGet, Val.as64]
      · simp [envGetList, envGet, hy1, a2]
      prog_pure_n 4; prog_term; prog_term
      simp only [bv64_and1_eq_zero_iff hr3]
      cases hC3 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact wpIns_B27_loop_entry hord hLast hBound hValid hGe3 hPerm1
          (prefixSorted_three_of_adj hord (by omega) (by rw [hy1, hy0]; exact hord.le_of_lt hC1)
            (by rw [hy2, hy1]; exact hC3))
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        ld_128 2, (by omega), hB1; ld_128 1, (by omega), hB1
        st_128 (ys1[2]'(by omega)), 1, (by omega), hB1
        prog_term; prog_term; prog_enter
        st_128 (ys1[1]'(by omega)), 2, (by rw [List.length_set]; omega), (by rw [List.length_set]; exact hB1)
        rw [list_swap_set_set (i := 1) (j := 2) (by omega) (by omega)]
        prog_term; prog_term
        refine wpIns_B27_loop_entry hord hLast hBound hValid hGe3
          ((listSwap_perm ys1 1 2).trans hPerm1)
          (prefixSorted_three_of_adj hord (by rw [listSwap_length]; omega) ?_ ?_)
        · rw [listSwap_getElem_left ys1 (by omega) (by omega),
              listSwap_getElem_other ys1 (by omega) (by omega) (by omega) (by omega) (by omega), hy2, hy0]
          exact hC2
        · rw [listSwap_getElem_right ys1 (by omega) (by omega),
              listSwap_getElem_left ys1 (by omega) (by omega), hy1, hy2]
          exact hord.le_of_lt hC3

/-! ## 5. Top-Level `wpProgCall` & Exported `FnSpecAt` / `AbiCallOk` Theorems -/

private theorem wpProgCall_stdInsSortIncPod16Ind
    {symAddr : SymId → BitVec 64} {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop}
    (hord : StrictWeakOrder lt)
    {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {onExit : ProcessOutcome → Prop} (xs : List Pod16) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 1
      (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack)).pre args ⊢
      wpProgCall arm64V4Arch .erased insSortIndProg
        (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 1
          (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, stdInsSortIncPod16IndSpec, CallSpec.fn3,
    mkV4GprSpec, matchGprList]
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  · exact false_entails
  · cases a0 with
    | v128 _ | bool _ => exact false_entails
    | int w0 _ => cases w0 <;> exact false_entails
  · cases a0 with
    | v128 _ | bool _ => exact false_entails
    | int w0 _ => cases w0 <;> (cases a1 with
      | v128 _ | bool _ => exact false_entails
      | int w1 _ => cases w1 <;> exact false_entails)
  · cases a0 with
    | v128 _ | bool _ => exact false_entails
    | int w0 first =>
      cases w0 with
      | w8 | w16 | w32 => exact false_entails
      | w64 =>
        cases a1 with
        | v128 _ | bool _ => exact false_entails
        | int w1 last =>
          cases w1 with
          | w8 | w16 | w32 => exact false_entails
          | w64 =>
            cases a2 with
            | v128 _ | bool _ => exact false_entails
            | int w2 compSlot =>
              cases w2 with
              | w8 | w16 | w32 => exact false_entails
              | w64 =>
                change (⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧ (∀ x ∈ xs, valid x)⌝ ∗
                  ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢ _
                refine pure_sepConj_elim_left fun ⟨hLast, hValid⟩ => ?_
                refine Entails.trans (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
                  (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_ ?_
                · ipm enter as [hArr, hComp, hMem]
                  ipm have [hB, hArr'] consuming hArr by ptsTo_pod16List_len_bound first .full xs
                  ipm frame!
                refine pure_sepConj_elim_left fun hBound => ?_
                prog_inline; intro ab _
                dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                change (ptsTo first .full (pod16ListBytes xs) ∗
                  ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
                  wpFnTerm (insArch (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) onExit)
                    .erased (insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack) { tlsBase := 0#64 }
                    stdInsSortIncPod16Ind_l2 ab
                    (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs)
                    (insSortIndPost lt cmpMem dqComp cmpFn first compSlot xs)
                    (fun o _ => onExit o) [.int .w64 first, .int .w64 last, .int .w64 compSlot]
                prog_steps_block
                have hAsr : (last - first).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
                  have hSub : last - first = BitVec.ofNat 64 (16 * xs.length) := by
                    rw [hLast]; exact bv64_add_sub_self first _
                  rw [hSub]; exact bv64_asr4_16_mul xs.length (by omega)
                rw [hAsr, bv64_two_slt_ofNat (by omega), bv64_two_ule_ofNat (by omega)]
                rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, rest⟩⟩⟩⟩⟩
                · simp only [List.length_nil]
                  change _ ⊢ if false = true then _ else _
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  exact wpIns_B37_true (List.Perm.refl _) (sortedBy_nil lt)
                · simp only [List.length_cons, List.length_nil]
                  change _ ⊢ if false = true then _ else _
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  exact wpIns_B37_true (List.Perm.refl _) (sortedBy_singleton lt x0)
                · simp only [List.length_cons, List.length_nil]
                  change _ ⊢ if false = true then _ else _
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  change _ ⊢ if true = true then _ else _
                  simp only [↓reduceIte]
                  prog_steps_block
                  exact wpIns_B3_len2 hord hLast hValid
                · simp only [List.length_cons, List.length_nil]
                  change _ ⊢ if true = true then _ else _
                  simp only [↓reduceIte]
                  prog_steps_block
                  exact wpIns_B9_len3 hord hLast hValid
                · simp only [List.length_cons, List.length_nil]
                  change _ ⊢ if true = true then _ else _
                  simp only [↓reduceIte]
                  prog_steps_block; prog_steps_block
                  exact wpIns_B15_len4 hLast hValid
                · cases rest with
                  | nil =>
                    simp only [List.length_cons, List.length_nil]
                    change _ ⊢ if true = true then _ else _
                    simp only [↓reduceIte]
                    prog_steps_block; prog_steps_block; prog_steps_block
                    exact wpIns_B8_len5 hLast hValid
                  | cons x5 tail =>
                    have hGt2 : decide (2 < (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length) = true := by
                      simp
                    simp only [hGt2, ↓reduceIte]; prog_steps_block
                    have hNe3 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length == 3#64) = false := by
                      change (BitVec.ofNat 64 _ == BitVec.ofNat 64 3) = false
                      rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp
                    simp only [hNe3, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                    have hNe4 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length == 4#64) = false := by
                      change (BitVec.ofNat 64 _ == BitVec.ofNat 64 4) = false
                      rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp
                    simp only [hNe4, Bool.false_eq_true, ↓reduceIte]; prog_steps_block
                    have hNe5 : (BitVec.ofNat 64 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: tail).length != 5#64) = true := by
                      change (BitVec.ofNat 64 _ != BitVec.ofNat 64 5) = true
                      rw [bv64_ofNat_ne_iff (by omega) (by omega)]; simp
                    simp only [hNe5, ↓reduceIte]
                    exact wpIns_B12_ge6 hord hLast hBound hValid (by simp)
  · cases a0 with
    | v128 _ | bool _ => exact false_entails
    | int w0 _ => cases w0 <;> (cases a1 with
      | v128 _ | bool _ => exact false_entails
      | int w1 _ => cases w1 <;> (cases a2 with
        | v128 _ | bool _ => exact false_entails
        | int w2 _ => cases w2 <;> exact false_entails))

private theorem pod16IndSymMap_sort4 (sort4Sym sort5Sym : String) :
    pod16IndSymMap (sort4Sym := sort4Sym) (sort5Sym := sort5Sym) (s := stdSort4Pod16IndSym) = sort4Sym := by
  unfold pod16IndSymMap
  have h1 : (stdSort4Pod16IndSym == stdIntrosortPod16IndSym) = false := by decide
  simp [h1]

private theorem pod16IndSymMap_sort5 (sort4Sym sort5Sym : String) :
    pod16IndSymMap (sort4Sym := sort4Sym) (sort5Sym := sort5Sym) (s := stdSort5Pod16IndSym) = sort5Sym := by
  unfold pod16IndSymMap
  have h1 : (stdSort5Pod16IndSym == stdIntrosortPod16IndSym) = false := by decide
  have h2 : (stdSort5Pod16IndSym == stdSort4Pod16IndSym) = false := by decide
  simp [h1, h2]

private theorem insSortInc_retag_parts {atom : CodeAtom}
    (hMatch : isStdInsSortIncPod16IndAtom atom = true) :
    atom.bytes = stdInsSortIncPod16IndCanonAtom.bytes ∧
    atom.relocs = stdInsSortIncPod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdInsSortIncPod16IndId atom.id)
        (pod16IndSymMap (sort4Sym := stdSort4Pod16IndSym) (sort5Sym := stdSort5Pod16IndSym))) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdInsSortIncPod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__insertion_sort_incomplete` on 16-byte POD
    elements with an indirect comparator, parameterized over remapped `sort4` / `sort5` symbols. -/
theorem libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt_remap
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (hBytes : real.bytes = stdInsSortIncPod16IndCanonAtom.bytes)
    (hRels : real.relocs = stdInsSortIncPod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdInsSortIncPod16IndId real.id)
        (pod16IndSymMap (sort4Sym := sort4Sym) (sort5Sym := sort5Sym))))
    (hAlign : Nat.max real.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack) := by
  let idMap := sortIdMap1 canonStdInsSortIncPod16IndId real.id
  let symMap := pod16IndSymMap (sort4Sym := sort4Sym) (sort5Sym := sort5Sym)
  let pl' := pullPlacement0 pl idMap symMap
  have hCanonId : real.id = idMap stdInsSortIncPod16IndCanonAtom.id := by
    change real.id = sortIdMap1 canonStdInsSortIncPod16IndId real.id canonStdInsSortIncPod16IndId
    simp [sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdInsSortIncPod16IndCanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hCanonId rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdInsSortIncPod16IndCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hCanonId hRels)
  have hLookup0 : stdInsSortIncPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : stdInsSortIncPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  have hLookup2 : stdInsSortIncPod16Ind_ccTable.lookup 2 = some (aapcs64CallConv 6 0 0 0 false) := by decide
  have hLookup3 : stdInsSortIncPod16Ind_ccTable.lookup 3 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr sort5Sym
    else if s == 1 then pl.symAddr sort4Sym
    else pl.atomAddr real.id
  let ext := insSortIndExt symAddr lt valid cmpMem dqComp cmpFn cmpStack
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 320 + cmpStack
    else if s == 1 then 192 + cmpStack
    else 592 + cmpStack
  have hExt0 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty symAddr stdInsSortIncPod16Ind_ccTable).withCallInd cmpFn 1
        (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)) stackOf .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hExt1 := arm64ExtSound_withCallFam_callSpec hExt0
    (α := Pod16 × Pod16 × Pod16 × Pod16 × Pod16)
    (sym := 0) (ccId := 2) (nArgs := 6) (nRets := 0) (sn := fun _ => 320 + cmpStack)
    (specFam := fun t => stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 cmpStack)
    hLookup2 (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun t => hSort5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_callSpec hExt1
      (α := Pod16 × Pod16 × Pod16 × Pod16)
      (sym := 1) (ccId := 3) (nArgs := 5) (nRets := 0) (sn := fun _ => 192 + cmpStack)
      (specFam := fun t => stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn t.1 t.2.1 t.2.2.1 t.2.2.2 cmpStack)
      hLookup3 (fun _ => rfl) (fun _ => Nat.le_refl _)
      (fun t => hSort4 t.1 t.2.1 t.2.2.1 t.2.2.2)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 2) .sysv stdInsSortIncPod16Ind_l2 := by
    intro envCtx _ hInd _ hEnvCalls
    have hLo := stdInsSortIncPod16Ind_lowerSoundWith onExit pl' ctx envCtx
      (320 + cmpStack) (fun d => stackOf d.sym) hCode' hVen'
      (by
        intro d hd
        simp only [stdInsSortIncPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp [stackOf] <;> omega)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdInsSortIncPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨?_, ?_⟩
          · change pl'.undefWeak stdSort5Pod16IndSym = false
            simpa [pl', pullPlacement0, symMap, pod16IndSymMap_sort5,
              LinkPlacement.isUndefWeakTarget] using hWeak5
          · have hSpec := hEnvCalls 0 2 calleeCc sig spec hLk hSig hCall
            have hAddr : pl'.resolveTarget (.sym stdSort5Pod16IndSym true) 0 = ext.symAddr 0 := by
              change pl'.symAddr stdSort5Pod16IndSym + 0#64 = pl.symAddr sort5Sym
              rw [BitVec.add_zero]
              simp [pl', pullPlacement0, symMap, pod16IndSymMap_sort5]
            change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort5Pod16IndSym true) 0)
              (V4CallSpec.toCallSpec sig spec)
            rw [hAddr]; exact hSpec
        · refine ⟨?_, ?_⟩
          · change pl'.undefWeak stdSort4Pod16IndSym = false
            simpa [pl', pullPlacement0, symMap, pod16IndSymMap_sort4,
              LinkPlacement.isUndefWeakTarget] using hWeak4
          · have hSpec := hEnvCalls 1 3 calleeCc sig spec hLk hSig hCall
            have hAddr : pl'.resolveTarget (.sym stdSort4Pod16IndSym true) 0 = ext.symAddr 1 := by
              change pl'.symAddr stdSort4Pod16IndSym + 0#64 = pl.symAddr sort4Sym
              rw [BitVec.add_zero]
              simp [pl', pullPlacement0, symMap, pod16IndSymMap_sort4]
            change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort4Pod16IndSym true) 0)
              (V4CallSpec.toCallSpec sig spec)
            rw [hAddr]; exact hSpec)
      (by
        intro desc calleeCc targetPc spec hMem hLk hCallInd
        have hAll : ∀ d ∈ stdInsSortIncPod16Ind_hints.indCalls,
            d.ccId = 1 ∧ d.flavor = .sysv ∧ d.isTail = false := by decide
        rcases hAll desc hMem with ⟨hCc1, hFlav, hTail⟩
        rw [hCc1] at hLk hCallInd
        rw [hLookup1] at hLk
        injection hLk with hCcEq; subst hCcEq
        rw [hInd] at hCallInd
        rcases hCallInd with ⟨rfl, _, rfl⟩ | hOld
        · refine ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, ?_, ?_, ?_⟩
          · rw [hTail]; simp
          · rw [hFlav]; exact callConvToCallSig?_aapcs64C 4 1 cmpStack .sysv (by omega) (by omega)
          · exact fnSpecAt_toCallSpec_pod16IndCmp (Nat.le_refl _) hCmp
        · cases hOld)
    have hEntryEq : pl'.atomAddr stdInsSortIncPod16IndCanonAtom.id = ext.symAddr 2 := by
      change pl.atomAddr (idMap stdInsSortIncPod16IndCanonAtom.id) = pl.atomAddr real.id
      rw [← hCanonId]
    have hCcEq : stdInsSortIncPod16Ind_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stdInsSortIncPod16Ind_hints.frameSize + (320 + cmpStack) = stackOf 2 := by
      simp [stdInsSortIncPod16Ind_hints, stackOf]; omega
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  have hMain := fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1) (sn := 592 + cmpStack)
    (fn := stdInsSortIncPod16Ind_l2)
    (spec := stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack)
    hExt hLookup0 rfl (by simp [stackOf]) hLower
    (wpProgCall_stdInsSortIncPod16Ind hord xs)
  have hSym2 : ext.symAddr 2 = pl.atomAddr real.id := rfl
  rwa [hSym2] at hMain

/-- Placement-generic `FnSpecAt` for `std::__1::__insertion_sort_incomplete` on 16-byte POD
    elements with an indirect comparator (`isStdInsSortIncPod16IndAtom real = true`). -/
theorem libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdInsSortIncPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak4 : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym stdSort5Pod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16IndSym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack) := by
  have ⟨hBytes, hRels, hAlign⟩ := insSortInc_retag_parts hMatch
  exact libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt_remap hord valid cmpMem dqComp cmpFn xs cmpStack
    stdSort4Pod16IndSym stdSort5Pod16IndSym hBytes hRels hAlign hCode hVen hWeak4 hWeak5
    hCmp hSort4 hSort5

/-- Placement-generic `AbiCallOk` for `std::__1::__insertion_sort_incomplete` on 16-byte POD
    elements with an indirect comparator. -/
theorem libcxx_std_ins_sort_inc_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdInsSortIncPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak4 : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hWeak5 : pl.isUndefWeakTarget (.sym stdSort5Pod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16IndSym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_ins_sort_inc_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn xs cmpStack
      hMatch hCode hVen hWeak4 hWeak5 hCmp hSort4 hSort5)

end

end VerifiedLibraries.Libcxx.Sort
