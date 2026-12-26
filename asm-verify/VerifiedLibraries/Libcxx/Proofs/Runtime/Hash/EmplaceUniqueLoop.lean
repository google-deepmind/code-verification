/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableInsert
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.RehashTrigger
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Find
public import VerifiedLibraries.Libcxx.Generated.HashTableEmplaceUniqueSetSvDecomp

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.NextPrime

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash.EmplaceUniqueInternal

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Hash
open VerifiedLibraries.Libcxx.Generated.HashTableEmplaceUniqueSetSvDecomp

/-!
# Internal Helpers & Block-Cluster Proofs for `__hash_table<string_view>::__emplace_unique`

Pure/spatial bridge lemmas and ProofLib V5 Tier 0 (`MidProg`) block-cluster lemmas for:
- bucket search loop (`B14..B20, B11..B13, B17, B49, B42`),
- post-rehash target computation and `__do_rehash<true>` dispatch (`B9..B27, B34..B38`), and
- node splice and size increment (`B39..B48, B41, B42`).
-/

/-! ## 1. Pure & Spatial Helpers -/

public theorem ptsTo_noWrap (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  cases bs with
  | nil =>
      refine pure_sepConj_intro_left ?_ Entails.rfl
      have h := addr.isLt
      simp only [List.length_nil, Nat.add_zero]
      omega
  | cons b rest =>
      refine Entails.trans (extract_pers (ptsTo_va_bound (by simp))) ?_
      refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ?_ Entails.rfl
      have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega

public theorem ptsToU64_pair_eq_u128 (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    (ptsToU64 addr dq a ∗ ptsToU64 (addr + 8#64) dq b) =
      ptsToU128 addr dq (BitVec.append b a) := by
  rw [ptsToU128_split64]
  have hlo : (BitVec.append b a).extractLsb' 0 64 = a := by bv_solve
  have hhi : (BitVec.append b a).extractLsb' 64 64 = b := by bv_solve
  rw [hlo, hhi]

public theorem ptsToUninit_32_split (addr : BitVec 64) :
    ptsToUninit addr 32 =
      (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 16#64) 16) := by
  have h1 : ptsToUninit addr 32 = (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 24) := by
    simpa using ptsToUninit_split addr 8 24 (by omega)
  have h2 : ptsToUninit (addr + 8#64) 24 =
      (ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 8#64 + 8#64) 16) := by
    simpa using ptsToUninit_split (addr + 8#64) 8 16 (by omega)
  have hadd : addr + 8#64 + 8#64 = addr + 16#64 := by bv_solve
  rw [h1, h2, hadd]

public theorem constrainHash_eq_and {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) = 0#64) :
    constrainHash h bc = h &&& (bc - 1#64) := by
  unfold constrainHash
  simp only [hpow, beq_self_eq_true, ↓reduceIte]

public theorem constrainHash_eq_self {h bc : BitVec 64}
    (hnpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hlt : h < bc) :
    constrainHash h bc = h := by
  unfold constrainHash
  simp only [beq_false_of_ne hnpow, Bool.false_eq_true, ↓reduceIte, hlt]

public theorem evalBinOp_udiv64 {x y : BitVec 64} (hy : y ≠ 0#64) :
    evalBinOp BinOp.udiv W.w64 x y = x / y := by
  have hne : y.toNat ≠ 0 := by
    intro h0; exact hy (BitVec.eq_of_toNat_eq h0)
  unfold evalBinOp
  simp [hne]

public theorem constrainHash_eq_msub {h bc : BitVec 64}
    (hnpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hnlt : ¬ h < bc) :
    constrainHash h bc = h - (h / bc) * bc := by
  unfold constrainHash
  simp only [beq_false_of_ne hnpow, Bool.false_eq_true, ↓reduceIte, hnlt]

public theorem constrainHash_toNat_lt {h bc : BitVec 64} (hbc : bc ≠ 0#64) :
    (constrainHash h bc).toNat < bc.toNat := by
  have hbcPos : 0 < bc.toNat := by
    rcases Nat.eq_zero_or_pos bc.toNat with h0 | hpos
    · exfalso; apply hbc; exact BitVec.eq_of_toNat_eq h0
    · exact hpos
  unfold constrainHash
  split
  · have hsub : (bc - 1#64).toNat = bc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
      simp only [BitVec.toNat_ofNat]
    have hle : (h &&& (bc - 1#64)).toNat ≤ (bc - 1#64).toNat := by
      simp only [BitVec.toNat_and]
      exact Nat.and_le_right
    omega
  · split
    · rename_i hlt
      exact BitVec.lt_def.mp hlt
    · have hmod : (h - (h / bc) * bc).toNat = h.toNat % bc.toNat := by
        have hq : (h / bc).toNat = h.toNat / bc.toNat := BitVec.toNat_udiv
        have hmul_le : (h.toNat / bc.toNat) * bc.toNat ≤ h.toNat := Nat.div_mul_le_self _ _
        have hmul_lt : (h.toNat / bc.toNat) * bc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le h.isLt
        have hmul : ((h / bc) * bc).toNat = (h.toNat / bc.toNat) * bc.toNat := by
          rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt hmul_lt]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hmul]; exact hmul_le)), hmul]
        have hdivmod := Nat.div_add_mod h.toNat bc.toNat
        rw [Nat.mul_comm] at hdivmod
        omega
      rw [hmod]
      exact Nat.mod_lt _ hbcPos

public theorem bv64_add_shl3_eq (base idx : BitVec 64) :
    base + (idx <<< 3#64) = base + BitVec.ofNat 64 (8 * idx.toNat) := by
  have hmul : idx <<< 3#64 = 8#64 * idx := by bv_solve
  have hof : 8#64 * idx = BitVec.ofNat 64 (8 * idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [hmul, hof]

public theorem htRehashTargetProp_gt_bc {sz : Nat} {bc newBc : BitVec 64} {mlf : BitVec 32}
    (hbcLt : bc.toNat < 2 ^ 63)
    (htgt : htRehashTargetProp sz bc.toNat mlf newBc) :
    bc.toNat < newBc.toNat := by
  have hgt : bc.toNat < (htRehashTarget sz bc.toNat mlf).toNat :=
    htRehashTarget_gt hbcLt
  unfold htRehashTargetProp at htgt
  dsimp only at htgt
  split at htgt
  · rename_i h1
    subst htgt
    have h1' : (htRehashTarget sz bc.toNat mlf).toNat = 1 := by simp [h1]
    simp only [BitVec.toNat_ofNat]
    omega
  · split at htgt
    · subst htgt
      exact hgt
    · unfold IsNextPrime at htgt
      omega

public theorem htRehashTargetProp_ne_zero {sz : Nat} {bc newBc : BitVec 64} {mlf : BitVec 32}
    (hbcLt : bc.toNat < 2 ^ 63)
    (htgt : htRehashTargetProp sz bc.toNat mlf newBc) :
    newBc ≠ 0#64 := by
  have hgt := htRehashTargetProp_gt_bc hbcLt htgt
  intro h0
  rw [h0] at hgt
  simp at hgt

/-- Payload-only part of `HashChainSvOwn .full` (`+16 keyPtr`, `+24 keyLen`, key bytes,
    and `key.length < 2^64`), permutation-invariant across `__do_rehash<true>`. -/
@[expose] public def HashPayloadsSvOwn : List HashNodeRo → SepProp
  | [] => emp
  | n :: rest =>
      ⌜n.key.length < 2 ^ 64⌝ ∗
      ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
      ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
      ptsTo n.keyPtr n.dqKey n.key ∗
      HashPayloadsSvOwn rest

@[simp] public theorem hashPayloadsSvOwn_nil : HashPayloadsSvOwn [] = emp := rfl

@[simp] public theorem hashPayloadsSvOwn_cons (n : HashNodeRo) (rest : List HashNodeRo) :
    HashPayloadsSvOwn (n :: rest) =
      (⌜n.key.length < 2 ^ 64⌝ ∗
       ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
       ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
       ptsTo n.keyPtr n.dqKey n.key ∗
       HashPayloadsSvOwn rest) := rfl

public theorem hashPayloadsSvOwn_perm {xs ys : List HashNodeRo} (hp : xs.Perm ys) :
    HashPayloadsSvOwn xs = HashPayloadsSvOwn ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [hashPayloadsSvOwn_cons, ih]
  | swap x y l =>
      simp only [hashPayloadsSvOwn_cons]
      apply Entails.antisymm <;> sep_perm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

public theorem hashPrefixSvOwn_eq_hdr_sep_payloads (prevPtr : BitVec 64) (ns : List HashNodeRo) :
    HashPrefixSvOwn .full prevPtr ns =
      (HashPrefixHdrOwn .full prevPtr (ns.map HashNodeRo.toMeta) ∗ HashPayloadsSvOwn ns) := by
  induction ns generalizing prevPtr with
  | nil =>
      simp only [hashPrefixSvOwn_nil, List.map_nil, hashPrefixHdrOwn_nil, hashPayloadsSvOwn_nil]
      apply Entails.antisymm <;> sep_perm
  | cons n rest ih =>
      simp only [hashPrefixSvOwn_cons, List.map_cons, hashPrefixHdrOwn_cons,
        hashPayloadsSvOwn_cons, HashNodeRoFields, HashNodeRo.toMeta]
      rw [ih n.ptr]
      apply Entails.antisymm
      · refine Entails.trans (by sep_perm : _ ⊢ ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
        refine Entails.trans (pure_sepConj_intro_left h1 (pure_sepConj_intro_left h2 Entails.rfl)) ?_
        sep_perm
      · refine Entails.trans (by sep_perm : _ ⊢ ⌜n.ptr ≠ 0#64⌝ ∗ ⌜n.key.length < 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
        refine Entails.trans (pure_sepConj_intro_left (φ := n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64) ⟨h1, h2⟩ Entails.rfl) ?_
        sep_perm

public theorem hashChainSvOwn_eq_hdr_sep_payloads (sentinel : BitVec 64) (ns : List HashNodeRo) :
    HashChainSvOwn .full sentinel ns =
      (HashChainHdrOwn .full sentinel (ns.map HashNodeRo.toMeta) ∗ HashPayloadsSvOwn ns) := by
  unfold HashChainSvOwn HashChainHdrOwn
  rw [hashPrefixSvOwn_eq_hdr_sep_payloads, hashLastPtr_map]
  have hlast : hashLastPtr sentinel ns (fun x => x.toMeta.ptr) =
      hashLastPtr sentinel ns HashNodeRo.ptr := rfl
  rw [hlast]
  apply Entails.antisymm <;> sep_perm

public theorem hashChainSvOwn_of_rehash_unique (sentinel targetBc : BitVec 64)
    (nodes : List HashNodeRo) :
    (HashChainHdrOwn .full sentinel (rehashUniqueOrder targetBc (nodes.map HashNodeRo.toMeta)) ∗
     HashPayloadsSvOwn nodes) ⊢
      HashChainSvOwn .full sentinel (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes) := by
  have hmap : (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes).map HashNodeRo.toMeta =
      rehashUniqueOrder targetBc (nodes.map HashNodeRo.toMeta) :=
    rehashUniqueOrderOn_map HashNodeRo.hash HashNodeMeta.hash HashNodeRo.toMeta targetBc nodes
      (fun _ _ => rfl)
  have hperm : (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes).Perm nodes :=
    rehashUniqueOrderOn_perm HashNodeRo.hash targetBc nodes
  rw [hashChainSvOwn_eq_hdr_sep_payloads, hmap, hashPayloadsSvOwn_perm hperm]
  exact Entails.rfl

public theorem hashBucketsWf_rehashUnique_sv {targetBc sentinel : BitVec 64}
    {newBuckets : List (BitVec 64)} {nodes : List HashNodeRo}
    (hwf : HashBucketsWf targetBc sentinel newBuckets
      (rehashUniqueOrder targetBc (nodes.map HashNodeRo.toMeta))
      HashNodeMeta.ptr HashNodeMeta.hash) :
    HashBucketsWf targetBc sentinel newBuckets
      (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes)
      HashNodeRo.ptr HashNodeRo.hash := by
  have hmap : (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes).map HashNodeRo.toMeta =
      rehashUniqueOrder targetBc (nodes.map HashNodeRo.toMeta) :=
    rehashUniqueOrderOn_map HashNodeRo.hash HashNodeMeta.hash HashNodeRo.toMeta targetBc nodes
      (fun _ _ => rfl)
  rw [← hmap] at hwf
  unfold HashBucketsWf at hwf ⊢
  refine ⟨hwf.1, fun b hb => ?_⟩
  have ⟨h0, hne⟩ := hwf.2 b hb
  refine ⟨fun hget n hn => ?_, fun hget => ?_⟩
  · exact h0 hget n.toMeta (List.mem_map_of_mem hn)
  · rcases hne hget with ⟨preM, midM, sufM, hEq, hmidNe, hmid, hps, hlast⟩
    let xs := rehashUniqueOrderOn HashNodeRo.hash targetBc nodes
    let pre := xs.take preM.length
    let mid := (xs.drop preM.length).take midM.length
    let suf := xs.drop (preM.length + midM.length)
    have hxsEq : xs = pre ++ mid ++ suf := by
      simp only [pre, mid, suf, List.append_assoc]
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hpreMap : pre.map HashNodeRo.toMeta = preM := by
      have h1 : (xs.map HashNodeRo.toMeta).take preM.length = preM := by
        rw [hEq, List.append_assoc, List.take_left]
      simpa [pre, List.map_take] using h1
    have hmidMap : mid.map HashNodeRo.toMeta = midM := by
      have h1 : ((xs.map HashNodeRo.toMeta).drop preM.length).take midM.length = midM := by
        rw [hEq, List.append_assoc, List.drop_left, List.take_left]
      simpa [mid, List.map_take, List.map_drop] using h1
    have hsufMap : suf.map HashNodeRo.toMeta = sufM := by
      have h1 : (xs.map HashNodeRo.toMeta).drop (preM.length + midM.length) = sufM := by
        rw [hEq, ← List.length_append, List.drop_left]
      simpa [suf, List.map_drop] using h1
    refine ⟨pre, mid, suf, hxsEq, ?_, ?_, ?_, ?_⟩
    · intro hnil; apply hmidNe; rw [← hmidMap, hnil]; rfl
    · intro n hn; exact hmid n.toMeta (by rw [← hmidMap]; exact List.mem_map_of_mem hn)
    · intro n hn
      apply hps n.toMeta
      rw [← hpreMap, ← hsufMap, ← List.map_append]
      exact List.mem_map_of_mem hn
    · rw [hlast, ← hpreMap, hashLastPtr_map]; rfl

public theorem hashConsistentWith_rehashUnique_sv {hashFn : List (BitVec 8) → BitVec 64}
    {targetBc : BitVec 64} {nodes : List HashNodeRo}
    (hcons : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes) :
    HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash
      (rehashUniqueOrderOn HashNodeRo.hash targetBc nodes) := by
  intro n hn
  have hperm := rehashUniqueOrderOn_perm HashNodeRo.hash targetBc nodes
  exact hcons n (hperm.subset hn)

/-! ## 2. V4 Call Specs for External Callees -/

@[expose] public def hashMemV4Spec (hashFn : List (BitVec 8) → BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs = [ptr, BitVec.ofNat 64 bs.length] ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo ptr dq bs)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = hashFn bs⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)

@[expose] public def newNodeV4Spec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜xs = [32#64]⌝ ∗ allocPre)
    (fun _ rs => match rs with
      | [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr 32 ∗ block ptr 32 ∗ allocMid
      | _ => ⌜False⌝)

@[expose] public def bcmpV4Spec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs => ⌜xs = [p1, p2, BitVec.ofNat 64 bs1.length] ∧
      bs1.length = bs2.length ∧ bs1.length < 2 ^ 64 ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (fun _ rs => match rs with
      | [r0] => ⌜r0.truncate 32 = 0#32 ↔ bs1 = bs2⌝ ∗ ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
      | _ => ⌜False⌝)

@[expose] public def nextPrimeV4Spec (n : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜xs = [n] ∧ n.toNat ≤ MAX_U64_PRIME⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜IsNextPrime n.toNat r0.toNat⌝
      | _ => ⌜False⌝)

@[expose] public def rehashUniqueV4Spec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (thisPtr oldBucketsPtr oldBc targetBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (dqHash : Dfrac)
    (nodes : List HashNodeMeta) : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 0
    (fun xs => ⌜xs = [thisPtr, targetBc] ∧ targetBc ≠ 0#64 ∧
      targetBc.toNat < 2 ^ 61 ∧ thisPtr + 16#64 ≠ 0#64⌝ ∗
      ptsToU64 thisPtr .full oldBucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full oldBc ∗
      CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
      HashChainHdrOwn dqHash (thisPtr + 16#64) nodes ∗ allocPre)
    (fun _ _ =>
      ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
        ptsToU64 thisPtr .full newBucketsPtr ∗
        ptsToU64 (thisPtr + 8#64) .full targetBc ∗
        CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
        HashChainHdrOwn dqHash (thisPtr + 16#64) (rehashUniqueOrder targetBc nodes) ∗
        ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets
          (rehashUniqueOrder targetBc nodes) HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
        allocPost)

/-! ## 3. Block-Cluster Proofs (`B39..B48` Splice, `B14..B20` Lookup Loop, `B9..B38` Rehash) -/

/-- Helper: `B41 → B42` increments `*(thisPtr + 24)` by 1 and returns `(newPtr, 1#64)`. -/
private theorem emplaceUnique_b41_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (thisPtr newPtr size : BitVec 64) (R : SepProp)
    (hPost : (ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗ R) ⊢
      post [.int .w64 newPtr, .int .w64 1#64]) :
    (ptsToU64 (thisPtr + 24#64) .full size ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 41
        [.int .w64 thisPtr, .int .w64 newPtr] := by
  prog_steps_block
  prog_steps_block
  exact hPost

/-- Helper: `B49 → B42` returns `(foundPtr, 0#64)` on a lookup hit. -/
public theorem emplaceUnique_b49_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (foundPtr : BitVec 64) (R : SepProp)
    (hPost : R ⊢ post [.int .w64 foundPtr, .int .w64 0#64]) :
    R ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 49
        [.int .w64 foundPtr] := by
  prog_steps_block
  prog_steps_block
  exact hPost

/-- Helper: unfocus one updated entry of a `PtsToU64Array`. -/
private theorem ptsToU64Array_close (bucketsPtr addr v : BitVec 64)
    (buckets : List (BitVec 64)) (idx : Nat) :
    (ptsToU64 addr .full v ∗
      (∀ₛ w, ptsToU64 addr .full w -∗
        PtsToU64Array bucketsPtr .full (buckets.set idx w))) ⊢
      PtsToU64Array bucketsPtr .full (buckets.set idx v) := by
  refine Entails.trans (sepConj_mono Entails.rfl (sepForall_elim _ v)) ?_
  rw [sepConj_comm]
  exact sepImp_elim Entails.rfl

/-- Helper: `B44..B48 → B41 → B42` loads `oldHeadHash` at `oldHead + 8`, computes
    `chOld = constrainHash oldHeadHash bc`, stores `newPtr` into `buckets[chOld]`,
    increments `size`, and returns `(newPtr, 1#64)`. -/
private theorem emplaceUnique_b44_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (thisPtr bucketsPtr bc newPtr oldHead oldHeadHash size : BitVec 64)
    (b1 : List (BitVec 64)) (R : SepProp)
    (hbc : bc ≠ 0#64) (hlen : b1.length = bc.toNat)
    (hPost :
      (ptsToU64 (oldHead + 8#64) .full oldHeadHash ∗
       ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
       PtsToU64Array bucketsPtr .full (b1.set (constrainHash oldHeadHash bc).toNat newPtr) ∗
       R) ⊢ post [.int .w64 newPtr, .int .w64 1#64]) :
    (ptsToU64 (oldHead + 8#64) .full oldHeadHash ∗
     ptsToU64 (thisPtr + 24#64) .full size ∗
     PtsToU64Array bucketsPtr .full b1 ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 44
        [.int .w64 thisPtr, .int .w64 bc, .int .w64 newPtr, .int .w64 bucketsPtr,
         .int .w64 oldHead] := by
  let chOld := constrainHash oldHeadHash bc
  have hchOldLt : chOld.toNat < bc.toNat := constrainHash_toNat_lt hbc
  have hchOldLen : chOld.toNat < b1.length := by rw [hlen]; exact hchOldLt
  have haddrOld : bucketsPtr + (chOld <<< 3#64) =
      bucketsPtr + BitVec.ofNat 64 (8 * chOld.toNat) :=
    bv64_add_shl3_eq bucketsPtr chOld
  have hFocusOld := PtsToArray_focus_rw (dq := .full) (stride := 8) (encode := leBytes64)
    hchOldLen haddrOld
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hFocusOld Entails.rfl))) ?_
  change (ptsToU64 (oldHead + 8#64) .full oldHeadHash ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    (ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full (b1[chOld.toNat]'hchOldLen) ∗
      (∀ₛ v, ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full v -∗
        PtsToU64Array bucketsPtr .full (b1.set chOld.toNat v))) ∗ R) ⊢ _
  have hFinishB41 :
      (ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full newPtr ∗
       (∀ₛ v, ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full v -∗
         PtsToU64Array bucketsPtr .full (b1.set chOld.toNat v)) ∗
       ptsToU64 (oldHead + 8#64) .full oldHeadHash ∗
       ptsToU64 (thisPtr + 24#64) .full size ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 41
        [.int .w64 thisPtr, .int .w64 newPtr] := by
    have hClose := ptsToU64Array_close bucketsPtr (bucketsPtr + (chOld <<< 3#64))
      newPtr b1 chOld.toNat
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (thisPtr + 24#64) .full size ∗
            (ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full newPtr ∗
              (∀ₛ v, ptsToU64 (bucketsPtr + (chOld <<< 3#64)) .full v -∗
                PtsToU64Array bucketsPtr .full (b1.set chOld.toNat v))) ∗
            ptsToU64 (oldHead + 8#64) .full oldHeadHash ∗ R) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hClose Entails.rfl)) ?_
    refine emplaceUnique_b41_wp P ext cfg onExit ab post tailPost thisPtr newPtr size _ ?_
    exact Entails.trans (by sep_perm) hPost
  prog_steps_block
  prog_branch
  · -- Power-of-2 bucket count → B48 → B41
    rename_i hpow
    have hpow' : (bc &&& (bc - 1#64)) = 0#64 := by bv_solve
    have hchEq : oldHeadHash &&& (bc - 1#64) = chOld := (constrainHash_eq_and hpow').symm
    prog_enter
    prog_pure_n 4
    simp only [hchEq]
    prog_steps_block
    exact Entails.trans (by sep_perm) hFinishB41
  · -- Non-power-of-2 bucket count → B45
    rename_i hnpow
    have hnpow' : (bc &&& (bc - 1#64)) ≠ 0#64 := by bv_solve
    prog_steps_block
    prog_branch
    · -- `oldHeadHash < bc` → B47 → B41
      rename_i hlt
      have hlt' : oldHeadHash < bc := by
        simpa [BitVec.ult_iff_lt] using hlt
      have hchEq : oldHeadHash = chOld := (constrainHash_eq_self hnpow' hlt').symm
      have hArg : ([.int .w64 thisPtr, .int .w64 newPtr, .int .w64 bucketsPtr,
          .int .w64 oldHeadHash] : List Val) =
          [.int .w64 thisPtr, .int .w64 newPtr, .int .w64 bucketsPtr, .int .w64 chOld] := by
        rw [hchEq]
      rw [hArg]
      prog_steps_block
      exact Entails.trans (by sep_perm) hFinishB41
    · -- `¬ oldHeadHash < bc` → B46 → B47 → B41
      rename_i hnlt
      have hnlt' : ¬ oldHeadHash < bc := by
        simpa [BitVec.ult_iff_lt] using hnlt
      have hchEq : oldHeadHash - (oldHeadHash / bc) * bc = chOld :=
        (constrainHash_eq_msub hnpow' hnlt').symm
      prog_steps_block
      have hmsub : oldHeadHash - evalBinOp BinOp.udiv W.w64 oldHeadHash bc * bc = chOld := by
        rw [evalBinOp_udiv64 hbc]
        exact hchEq
      rw [hmsub]
      prog_steps_block
      exact Entails.trans (by sep_perm) hFinishB41

/-- Node splice and size increment (`B39..B48, B41, B42`): inserts freshly initialized `newNode`
    into bucket `constrainHash newNode.hash bc`, updates `buckets` and `HashChainSvOwn`,
    increments `size`, and returns `(newNode.ptr, 1#64)`. -/
public theorem emplaceUnique_splice_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (thisPtr bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64)) (nodes : List HashNodeRo) (newNode : HashNodeRo) (R : SepProp)
    (hbc : bc ≠ 0#64)
    (hwf : HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash)
    (hPost :
      (ptsToU64 thisPtr .full bucketsPtr ∗
       ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
       PtsToU64Array bucketsPtr .full
         (emplaceUniqueBuckets bc (thisPtr + 16#64) newNode.ptr newNode.hash buckets nodes HashNodeRo.hash) ∗
       HashChainSvOwn .full (thisPtr + 16#64)
         (emplaceUniqueChain bc newNode HashNodeRo.hash nodes) ∗
       R) ⊢ post [.int .w64 newNode.ptr, .int .w64 1#64]) :
    (ptsToU64 thisPtr .full bucketsPtr ∗
     ptsToU64 (thisPtr + 24#64) .full size ∗
     PtsToU64Array bucketsPtr .full buckets ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     ptsToU64 newNode.ptr .full 0#64 ∗
     HashNodeRoFields .full newNode ∗
     R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 39
        [.int .w64 thisPtr, .int .w64 bc, .int .w64 (constrainHash newNode.hash bc),
         .int .w64 newNode.ptr] := by
  let ch := constrainHash newNode.hash bc
  have hchLt : ch.toNat < bc.toNat := constrainHash_toNat_lt hbc
  have hchLen : ch.toNat < buckets.length := by rw [hwf.1]; exact hchLt
  have haddr : bucketsPtr + (ch <<< 3#64) = bucketsPtr + BitVec.ofNat 64 (8 * ch.toNat) :=
    bv64_add_shl3_eq bucketsPtr ch
  have hFocus := PtsToArray_focus_rw (dq := .full) (stride := 8) (encode := leBytes64)
    hchLen haddr
  let pn : BitVec 64 := buckets[ch.toNat]'hchLen
  have hgetD : buckets.getD ch.toNat 0#64 = pn := by
    simp only [List.getD, List.getElem?_eq_getElem hchLen, Option.getD_some, pn]
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hFocus Entails.rfl))) ?_
  change (ptsToU64 thisPtr .full bucketsPtr ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    (ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full pn ∗
      (∀ₛ v, ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full v -∗
        PtsToU64Array bucketsPtr .full (buckets.set ch.toNat v))) ∗
    HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
    ptsToU64 newNode.ptr .full 0#64 ∗
    HashNodeRoFields .full newNode ∗ R) ⊢ _
  prog_steps_block
  prog_branch
  · -- Case `pn = 0#64` → B43 (empty bucket, prepend to chain)
    rename_i hpn0
    have hpnEq0 : pn = 0#64 := by bv_solve
    have hnone : ∀ n ∈ nodes, (constrainHash n.hash bc).toNat ≠ ch.toNat :=
      (hwf.2 ch.toNat hchLt).1 (by rw [hgetD]; exact hpnEq0)
    have hchainEq : emplaceUniqueChain bc newNode HashNodeRo.hash nodes = newNode :: nodes :=
      emplaceUniqueChain_eq_cons_of_empty hnone
    cases nodes with
    | nil =>
        have hbktsEq : emplaceUniqueBuckets bc (thisPtr + 16#64) newNode.ptr newNode.hash
            buckets ([] : List HashNodeRo) HashNodeRo.hash =
            buckets.set ch.toNat (thisPtr + 16#64) := by
          rw [← emplaceUniqueBucketsRaw_eq (ns := ([] : List HashNodeRo))
            (ptrOf := HashNodeRo.ptr) (headPtr := 0#64) (oldHeadHash := 0#64) rfl]
          unfold emplaceUniqueBucketsRaw
          have hget' : buckets[ch.toNat]?.getD 0#64 = 0#64 := by
            simp only [List.getElem?_eq_getElem hchLen, Option.getD_some]; exact hpnEq0
          simp only [ch] at hget' ⊢
          simp [hget']
        simp only [hashChainSvOwn_nil]
        prog_steps_block
        prog_branch
        have hClose := ptsToU64Array_close bucketsPtr (bucketsPtr + (ch <<< 3#64))
          (thisPtr + 16#64) buckets ch.toNat
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsToU64 (thisPtr + 24#64) .full size ∗
                (ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full (thisPtr + 16#64) ∗
                  (∀ₛ v, ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full v -∗
                    PtsToU64Array bucketsPtr .full (buckets.set ch.toNat v))) ∗
                ptsToU64 thisPtr .full bucketsPtr ∗
                ptsToU64 (thisPtr + 16#64) .full newNode.ptr ∗
                HashNodeRoFields .full newNode ∗
                ptsToU64 newNode.ptr .full 0#64 ∗ R) ?_
        refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hClose Entails.rfl)) ?_
        refine emplaceUnique_b41_wp P ext cfg onExit ab post tailPost thisPtr newNode.ptr size _ ?_
        refine Entails.trans ?_ hPost
        rw [hbktsEq, hchainEq, hashChainSvOwn_cons, hashChainSvOwn_nil]
        sep_perm
    | cons n0 rest =>
        rw [hashChainSvOwn_cons]
        have hn0Unfold : HashNodeRoFields .full n0 =
            (⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗
             ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
             ptsToU64 (n0.ptr + 16#64) .full n0.keyPtr ∗
             ptsToU64 (n0.ptr + 24#64) .full (BitVec.ofNat 64 n0.key.length) ∗
             ptsTo n0.keyPtr n0.dqKey n0.key) := rfl
        rw [hn0Unfold]
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun ⟨hn0Ne, hn0Len⟩ => ?_
        have hbktsEq : emplaceUniqueBuckets bc (thisPtr + 16#64) newNode.ptr newNode.hash
            buckets (n0 :: rest) HashNodeRo.hash =
            (buckets.set ch.toNat (thisPtr + 16#64)).set
              (constrainHash n0.hash bc).toNat newNode.ptr := by
          rw [← emplaceUniqueBucketsRaw_eq (ns := n0 :: rest)
            (ptrOf := HashNodeRo.ptr) (headPtr := n0.ptr) (oldHeadHash := n0.hash)
            ⟨rfl, hn0Ne, rfl⟩]
          unfold emplaceUniqueBucketsRaw
          have hget' : buckets[ch.toNat]?.getD 0#64 = 0#64 := by
            simp only [List.getElem?_eq_getElem hchLen, Option.getD_some]; exact hpnEq0
          simp only [ch] at hget' ⊢
          simp [hget', hn0Ne]
        prog_steps_block
        prog_branch
        -- `n0.ptr ≠ 0#64` → B44: close `b1` and delegate to `emplaceUnique_b44_wp`
        let b1 := buckets.set ch.toNat (thisPtr + 16#64)
        have hClose1 := ptsToU64Array_close bucketsPtr (bucketsPtr + (ch <<< 3#64))
          (thisPtr + 16#64) buckets ch.toNat
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
                ptsToU64 (thisPtr + 24#64) .full size ∗
                (ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full (thisPtr + 16#64) ∗
                  (∀ₛ v, ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full v -∗
                    PtsToU64Array bucketsPtr .full (buckets.set ch.toNat v))) ∗
                (ptsToU64 thisPtr .full bucketsPtr ∗
                 ptsToU64 (thisPtr + 16#64) .full newNode.ptr ∗
                 ptsToU64 newNode.ptr .full n0.ptr ∗
                 ptsToU64 (n0.ptr + 16#64) .full n0.keyPtr ∗
                 ptsToU64 (n0.ptr + 24#64) .full (BitVec.ofNat 64 n0.key.length) ∗
                 ptsTo n0.keyPtr n0.dqKey n0.key ∗
                 HashChainSvOwn .full n0.ptr rest ∗
                 HashNodeRoFields .full newNode ∗ R)) ?_
        refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono hClose1 Entails.rfl))) ?_
        refine emplaceUnique_b44_wp P ext cfg onExit ab post tailPost
          thisPtr bucketsPtr bc newNode.ptr n0.ptr n0.hash size b1 _ hbc
          (by simp only [b1, List.length_set, hwf.1]) ?_
        refine Entails.trans ?_ hPost
        rw [hbktsEq, hchainEq, hashChainSvOwn_cons, hashChainSvOwn_cons, hn0Unfold]
        refine Entails.trans (pure_sepConj_intro_left (φ := n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64)
          ⟨hn0Ne, hn0Len⟩ Entails.rfl) ?_
        sep_perm
  · -- Case `pn ≠ 0#64` → B40 (non-empty bucket, splice after `pn`)
    rename_i hpnNe
    have hpnNe' : pn ≠ 0#64 := by bv_solve
    have hClose := ptsToU64Array_close bucketsPtr (bucketsPtr + (ch <<< 3#64)) pn buckets ch.toNat
    have hSetSame : buckets.set ch.toNat pn = buckets := List.set_getElem_self hchLen
    rw [hSetSame] at hClose
    rcases (hwf.2 ch.toNat hchLt).2 (by rw [hgetD]; exact hpnNe') with
      ⟨pre, mid, suf, hNodesEq, hmidNe, hmid, hps, hpnEq⟩
    have hpnLast : pn = hashLastPtr (thisPtr + 16#64) pre HashNodeRo.ptr := by
      rw [← hgetD]; exact hpnEq
    have hchainEq : emplaceUniqueChain bc newNode HashNodeRo.hash nodes =
        pre ++ (newNode :: mid) ++ suf := by
      rw [hNodesEq]
      exact emplaceUniqueChain_eq_splice_of_split hmidNe hmid (fun n hn => hps n (List.mem_append_left _ hn))
    have hbktsEq : emplaceUniqueBuckets bc (thisPtr + 16#64) newNode.ptr newNode.hash
        buckets nodes HashNodeRo.hash = buckets := by
      unfold emplaceUniqueBuckets
      have hget' : buckets[ch.toNat]?.getD 0#64 = pn := by
        simp only [List.getElem?_eq_getElem hchLen, Option.getD_some, pn]
      simp only [ch] at hget' ⊢
      simp [hget', hpnNe']
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full pn ∗
              (∀ₛ v, ptsToU64 (bucketsPtr + (ch <<< 3#64)) .full v -∗
                PtsToU64Array bucketsPtr .full (buckets.set ch.toNat v))) ∗
            HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
            ptsToU64 newNode.ptr .full 0#64 ∗
            ptsToU64 thisPtr .full bucketsPtr ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            HashNodeRoFields .full newNode ∗ R) ?_
    refine Entails.trans (sepConj_mono (by simpa [hSetSame] using hClose) Entails.rfl) ?_
    rw [hNodesEq, List.append_assoc, hashChainSvOwn_append, hashChainSvOwn_eq_head_sep_ro, ← hpnLast]
    let oldNext := hashHeadPtr HashNodeRo.ptr (mid ++ suf)
    prog_steps_block
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (thisPtr + 24#64) .full size ∗
            ptsToU64 thisPtr .full bucketsPtr ∗
            PtsToU64Array bucketsPtr .full buckets ∗
            HashPrefixSvOwn .full (thisPtr + 16#64) pre ∗
            ptsToU64 pn .full newNode.ptr ∗
            HashNodeRoFields .full newNode ∗
            ptsToU64 newNode.ptr .full oldNext ∗
            HashChainRo .full .full oldNext (mid ++ suf) ∗ R) ?_
    refine emplaceUnique_b41_wp P ext cfg onExit ab post tailPost thisPtr newNode.ptr size _ ?_
    refine Entails.trans ?_ hPost
    rw [hbktsEq, hchainEq, List.append_assoc, List.cons_append, hashChainSvOwn_append,
      hashChainSvOwn_cons, ← hpnLast, hashChainSvOwn_eq_head_sep_ro]
    sep_perm

/-- Bucket-search loop (`B14..B20, B11..B13, B17, B49, B42`): walks `suffix` starting at `cur`
    (`HashChainRo .full .full cur suffix`). On a hit (`hashChainFindRo bc0 h key suffix ≠ 0`),
    returns `(foundPtr, 0#64)` via `B17 → B49 → B42`. On a miss (`= 0`), jumps to `B8`. -/
public theorem emplaceUnique_loop_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (thisPtr h keyDescPtr bc0 keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (hP2 : P.fns 2 = none)
    (hBcmp : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      ext.calls 2 3 (bcmpV4Spec p1 p2 dq1 dq2 bs1 bs2))
    (hbc : bc0 ≠ 0#64) (hkeyLen : key.length < 2 ^ 64)
    (suffix : List HashNodeRo) :
    ∀ (cur : BitVec 64) (R : SepProp),
      suffix ≠ [] →
      (hashChainFindRo bc0 h key suffix ≠ 0#64 →
        (ptsTo keyPtr dqKey key ∗ HashChainRo .full .full cur suffix ∗ R) ⊢
          post [.int .w64 (hashChainFindRo bc0 h key suffix), .int .w64 0#64]) →
      (hashChainFindRo bc0 h key suffix = 0#64 →
        (ptsTo keyPtr dqKey key ∗ HashChainRo .full .full cur suffix ∗ R) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 8
            [.int .w64 thisPtr, .int .w64 h, .int .w64 keyDescPtr, .int .w64 bc0,
             .int .w64 (constrainHash h bc0)]) →
      (ptsTo keyPtr dqKey key ∗ HashChainRo .full .full cur suffix ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 14
          [.int .w64 thisPtr, .int .w64 h, .int .w64 keyDescPtr, .int .w64 bc0,
           .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
           .int .w64 (constrainHash h bc0), .int .w64 (bc0 - 1#64), .int .w64 cur] := by
  induction suffix with
  | nil =>
      intro _ _ hne; exact absurd rfl hne
  | cons n rest ih =>
      intro cur R _ hHit hMiss
      let ch := constrainHash h bc0
      rw [hashChainRo_cons]
      have hnUnfold : HashNodeRoFields .full n =
          (⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
           ptsToU64 (n.ptr + 8#64) .full n.hash ∗
           ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
           ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
           ptsTo n.keyPtr n.dqKey n.key) := rfl
      rw [hnUnfold]
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜cur = n.ptr⌝ ∗ ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
              (∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr .full nextPtr ∗
                HashChainRo .full .full nextPtr rest) ∗
              ptsTo keyPtr dqKey key ∗
              ptsToU64 (n.ptr + 8#64) .full n.hash ∗
              ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
              ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
              ptsTo n.keyPtr n.dqKey n.key ∗ R) ?_
      refine pure_sepConj_elim_left fun hcurEq => pure_sepConj_elim_left fun ⟨hnNe, hnLen⟩ => ?_
      subst hcurEq
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun nextPtr => ?_
      -- Helper to rebuild `HashChainRo .full .full n.ptr (n :: rest)`
      have hRepack :
          (ptsTo keyPtr dqKey key ∗
           ptsToU64 n.ptr .full nextPtr ∗
           HashChainRo .full .full nextPtr rest ∗
           ptsToU64 (n.ptr + 8#64) .full n.hash ∗
           ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
           ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
           ptsTo n.keyPtr n.dqKey n.key ∗ R) ⊢
          (ptsTo keyPtr dqKey key ∗ HashChainRo .full .full n.ptr (n :: rest) ∗ R) := by
        rw [hashChainRo_cons, hnUnfold]
        refine Entails.trans (pure_sepConj_intro_left (φ := n.ptr = n.ptr) rfl
          (pure_sepConj_intro_left (φ := n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64) ⟨hnNe, hnLen⟩
            Entails.rfl)) ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo keyPtr dqKey key ∗
                (⌜n.ptr = n.ptr⌝ ∗
                  (⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
                    ptsToU64 (n.ptr + 8#64) .full n.hash ∗
                    ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
                    ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
                    ptsTo n.keyPtr n.dqKey n.key) ∗
                  (ptsToU64 n.ptr .full nextPtr ∗ HashChainRo .full .full nextPtr rest)) ∗ R) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepExists_intro
              (fun np => ptsToU64 n.ptr .full np ∗ HashChainRo .full .full np rest) nextPtr)))
          Entails.rfl)
      -- Helper for `B13` (advance `cur := *cur`; exit to `B8` if `nextPtr = 0`, else loop to `B14`)
      have hAdvance :
          hashChainFindRo bc0 h key (n :: rest) = hashChainFindRo bc0 h key rest →
          (ptsTo keyPtr dqKey key ∗
           ptsToU64 n.ptr .full nextPtr ∗
           HashChainRo .full .full nextPtr rest ∗
           ptsToU64 (n.ptr + 8#64) .full n.hash ∗
           ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
           ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
           ptsTo n.keyPtr n.dqKey n.key ∗ R) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 13
            [.int .w64 thisPtr, .int .w64 h, .int .w64 keyDescPtr, .int .w64 bc0,
             .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
             .int .w64 ch, .int .w64 (bc0 - 1#64), .int .w64 n.ptr] := by
        intro hFindEq
        cases rest with
        | nil =>
            rw [hashChainRo_nil]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜nextPtr = 0#64⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hnext0 => ?_
            subst hnext0
            prog_steps_block
            have hZero : hashChainFindRo bc0 h key [n] = 0#64 := by
              rw [hFindEq, hashChainFindRo_nil]
            refine Entails.trans ?_ (hMiss hZero)
            refine Entails.trans ?_ hRepack
            rw [hashChainRo_nil]
            refine Entails.trans (pure_sepConj_intro_left (φ := (0#64 : BitVec 64) = 0#64) rfl Entails.rfl) ?_
            sep_perm
        | cons n2 rest2 =>
            have hGetHeadAndNe : HashChainRo .full .full nextPtr (n2 :: rest2) ⊢
                ⌜nextPtr = n2.ptr ∧ n2.ptr ≠ 0#64⌝ ∗ HashChainRo .full .full nextPtr (n2 :: rest2) := by
              rw [hashChainRo_cons]
              have hu : HashNodeRoFields .full n2 =
                  (⌜n2.ptr ≠ 0#64 ∧ n2.key.length < 2 ^ 64⌝ ∗
                   ptsToU64 (n2.ptr + 8#64) .full n2.hash ∗
                   ptsToU64 (n2.ptr + 16#64) .full n2.keyPtr ∗
                   ptsToU64 (n2.ptr + 24#64) .full (BitVec.ofNat 64 n2.key.length) ∗
                   ptsTo n2.keyPtr n2.dqKey n2.key) := rfl
              rw [hu]
              refine Entails.trans (by sep_perm :
                  _ ⊢ ⌜nextPtr = n2.ptr⌝ ∗ ⌜n2.ptr ≠ 0#64 ∧ n2.key.length < 2 ^ 64⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun hEq => pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
              refine pure_sepConj_intro_left ⟨hEq, h1⟩ ?_
              refine Entails.trans (pure_sepConj_intro_left (φ := nextPtr = n2.ptr) hEq
                (pure_sepConj_intro_left (φ := n2.ptr ≠ 0#64 ∧ n2.key.length < 2 ^ 64)
                  ⟨h1, h2⟩ Entails.rfl)) ?_
              sep_perm
            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono hGetHeadAndNe Entails.rfl))) ?_
            refine Entails.trans (by sep_perm :
                _ ⊢ ⌜nextPtr = n2.ptr ∧ n2.ptr ≠ 0#64⌝ ∗
                    (ptsTo keyPtr dqKey key ∗
                     ptsToU64 n.ptr .full nextPtr ∗
                     HashChainRo .full .full nextPtr (n2 :: rest2) ∗
                     ptsToU64 (n.ptr + 8#64) .full n.hash ∗
                     ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
                     ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
                     ptsTo n.keyPtr n.dqKey n.key ∗ R)) ?_
            refine pure_sepConj_elim_left fun ⟨hnextEq, hn2Ne'⟩ => ?_
            have hnextNe : nextPtr ≠ 0#64 := by rw [hnextEq]; exact hn2Ne'
            prog_steps_block
            prog_branch
            refine Entails.trans (by sep_perm :
                _ ⊢ ptsTo keyPtr dqKey key ∗
                    HashChainRo .full .full nextPtr (n2 :: rest2) ∗
                    (ptsToU64 n.ptr .full nextPtr ∗
                     ptsToU64 (n.ptr + 8#64) .full n.hash ∗
                     ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
                     ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
                     ptsTo n.keyPtr n.dqKey n.key ∗ R)) ?_
            refine ih nextPtr _ (List.cons_ne_nil _ _) ?_ ?_
            · intro hne'
              rw [← hFindEq] at hne' ⊢
              exact Entails.trans (Entails.trans (by sep_perm) hRepack) (hHit hne')
            · intro hz'
              rw [← hFindEq] at hz'
              exact Entails.trans (Entails.trans (by sep_perm) hRepack) (hMiss hz')
      -- Step `B14`: load `n.hash`, compare `n.hash ≠ h`
      prog_steps_block
      prog_branch
      · -- `n.hash ≠ h` → B18: compute `constrainHash n.hash bc0`, compare to `ch` at B12
        rename_i hhNe
        have hhNe' : n.hash ≠ h := by bv_solve
        have hB12 :
            (ptsTo keyPtr dqKey key ∗
             ptsToU64 n.ptr .full nextPtr ∗
             HashChainRo .full .full nextPtr rest ∗
             ptsToU64 (n.ptr + 8#64) .full n.hash ∗
             ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
             ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
             ptsTo n.keyPtr n.dqKey n.key ∗ R) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
              hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 12
              [.int .w64 thisPtr, .int .w64 h, .int .w64 keyDescPtr, .int .w64 bc0,
               .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
               .int .w64 ch, .int .w64 (bc0 - 1#64), .int .w64 n.ptr,
               .int .w64 (constrainHash n.hash bc0)] := by
          prog_steps_block
          prog_branch
          · -- `constrainHash n.hash bc0 ≠ ch` → B8 (bucket run ended, miss!)
            rename_i hchNe
            have hchNe' : constrainHash n.hash bc0 ≠ constrainHash h bc0 := by
              dsimp only [ch] at hchNe; bv_solve
            have hZero : hashChainFindRo bc0 h key (n :: rest) = 0#64 := by
              rw [hashChainFindRo_cons]
              simp [beq_false_of_ne hhNe', hchNe']
            exact Entails.trans hRepack (hMiss hZero)
          · -- `constrainHash n.hash bc0 = ch` → B13 (advance)
            rename_i hchEq
            have hchEq' : constrainHash n.hash bc0 = constrainHash h bc0 := by
              dsimp only [ch] at hchEq; bv_solve
            have hFindEq : hashChainFindRo bc0 h key (n :: rest) = hashChainFindRo bc0 h key rest := by
              rw [hashChainFindRo_cons]
              simp [beq_false_of_ne hhNe', hchEq']
            exact hAdvance hFindEq
        prog_steps_block
        prog_branch
        · -- Power-of-2 → B11 → B12
          rename_i hpow
          have hpow' : (bc0 &&& (bc0 - 1#64)) = 0#64 := by bv_solve
          have hEq : n.hash &&& (bc0 - 1#64) = constrainHash n.hash bc0 :=
            (constrainHash_eq_and hpow').symm
          prog_steps_block
          rw [hEq]
          exact Entails.trans (by sep_perm) hB12
        · -- Non-power-of-2 → B19
          rename_i hnpow
          have hnpow' : (bc0 &&& (bc0 - 1#64)) ≠ 0#64 := by bv_solve
          prog_steps_block
          prog_branch
          · -- `n.hash < bc0` → B12
            rename_i hlt
            have hlt' : n.hash < bc0 := by simpa [BitVec.ult_iff_lt] using hlt
            have hEq : n.hash = constrainHash n.hash bc0 := (constrainHash_eq_self hnpow' hlt').symm
            have hArg := congrArg (fun x =>
                ([.int .w64 thisPtr, .int .w64 h, .int .w64 keyDescPtr, .int .w64 bc0,
                  .int .w64 keyPtr, .int .w64 (BitVec.ofNat 64 key.length),
                  .int .w64 ch, .int .w64 (bc0 - 1#64), .int .w64 n.ptr,
                  .int .w64 x] : List Val)) hEq
            rw [hArg]
            exact Entails.trans (by sep_perm) hB12
          · -- `¬ n.hash < bc0` → B20 → B12
            rename_i hnlt
            have hnlt' : ¬ n.hash < bc0 := by simpa [BitVec.ult_iff_lt] using hnlt
            have hEq : n.hash - (n.hash / bc0) * bc0 = constrainHash n.hash bc0 :=
              (constrainHash_eq_msub hnpow' hnlt').symm
            prog_steps_block
            have hmsub : n.hash - evalBinOp BinOp.udiv W.w64 n.hash bc0 * bc0 =
                constrainHash n.hash bc0 := by
              rw [evalBinOp_udiv64 hbc]; exact hEq
            rw [hmsub]
            exact Entails.trans (by sep_perm) hB12
      · -- `n.hash = h` → B15: compare lengths
        rename_i hhEq
        have hhEq' : n.hash = h := by bv_solve
        prog_steps_block
        prog_branch
        · -- `n.key.length ≠ key.length` → B13 (advance)
          rename_i hlenNe
          have hkeyNe : n.key ≠ key := by
            intro hEq; rw [hEq] at hlenNe; simp at hlenNe
          have hFindEq : hashChainFindRo bc0 h key (n :: rest) = hashChainFindRo bc0 h key rest := by
            rw [hashChainFindRo_cons]
            simp [hhEq', beq_false_of_ne hkeyNe]
          exact Entails.trans (by sep_perm) (hAdvance hFindEq)
        · -- `n.key.length = key.length` → B16: call `bcmp(n.keyPtr, keyPtr, key.length)`
          rename_i hlenEq
          have hlenEqNat : n.key.length = key.length := by
            have hbv : BitVec.ofNat 64 n.key.length = BitVec.ofNat 64 key.length := by bv_solve
            have hto := congrArg BitVec.toNat hbv
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLen, Nat.mod_eq_of_lt hkeyLen] at hto
            exact hto
          -- Extract no-wrap bounds for `n.keyPtr` and `keyPtr`
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsTo n.keyPtr n.dqKey n.key ∗ ptsTo keyPtr dqKey key ∗
                  ptsToU64 n.ptr .full nextPtr ∗
                  HashChainRo .full .full nextPtr rest ∗
                  ptsToU64 (n.ptr + 8#64) .full n.hash ∗
                  ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
                  ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗ R) ?_
          refine Entails.trans (sepConj_mono (ptsTo_noWrap n.keyPtr n.dqKey n.key)
            (sepConj_mono (ptsTo_noWrap keyPtr dqKey key) Entails.rfl)) ?_
          refine Entails.trans (by sep_perm :
              _ ⊢ ⌜n.keyPtr.toNat + n.key.length ≤ 2 ^ 64⌝ ∗
                  ⌜keyPtr.toNat + key.length ≤ 2 ^ 64⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hnWrap => pure_sepConj_elim_left fun hkWrap => ?_
          prog_steps_block
          have hCallBcmp := hBcmp n.keyPtr keyPtr n.dqKey dqKey n.key key
          prog_ext_call! hCallBcmp => bcmpRes
          · exact ⟨by simp [hlenEqNat], hlenEqNat, hnLen, hnWrap, hkWrap⟩
          refine Entails.trans (by sep_perm :
              _ ⊢ ⌜bcmpRes.truncate 32 = 0#32 ↔ n.key = key⌝ ∗
                  (ptsTo keyPtr dqKey key ∗
                   ptsToU64 n.ptr .full nextPtr ∗
                   HashChainRo .full .full nextPtr rest ∗
                   ptsToU64 (n.ptr + 8#64) .full n.hash ∗
                   ptsToU64 (n.ptr + 16#64) .full n.keyPtr ∗
                   ptsToU64 (n.ptr + 24#64) .full (BitVec.ofNat 64 n.key.length) ∗
                   ptsTo n.keyPtr n.dqKey n.key ∗ R)) ?_
          refine pure_sepConj_elim_left fun hcmpRes => ?_
          prog_steps_block
          prog_branch
          · -- `bcmpRes.truncate 32 ≠ 0#32` (`n.key ≠ key`) → B13 (advance)
            rename_i hne0
            have hkeyNe : n.key ≠ key := by
              intro hEq
              have h0 : bcmpRes.truncate 32 = 0#32 := hcmpRes.mpr hEq
              rw [h0] at hne0; simp at hne0
            have hFindEq : hashChainFindRo bc0 h key (n :: rest) = hashChainFindRo bc0 h key rest := by
              rw [hashChainFindRo_cons]
              simp [hhEq', beq_false_of_ne hkeyNe]
            exact hAdvance hFindEq
          · -- `bcmpRes.truncate 32 = 0#32` (`n.key = key`) → B17 → B49 → B42 (hit!)
            rename_i heq0
            have h0 : bcmpRes.truncate 32 = 0#32 := by bv_solve
            have hkeyEq : n.key = key := hcmpRes.mp h0
            have hFindHit : hashChainFindRo bc0 h key (n :: rest) = n.ptr := by
              rw [hashChainFindRo_cons]
              simp [hhEq', hkeyEq]
            prog_steps_block
            refine emplaceUnique_b49_wp P ext cfg onExit ab post tailPost n.ptr _ ?_
            have hHit' := hHit (by rw [hFindHit]; exact hnNe)
            rw [hFindHit] at hHit'
            exact Entails.trans hRepack hHit'

/-- Helper for `B26 → B27 → B34..B38 → B39`: given `newBc` with `bc0 < newBc`, rules out the
    shrink path `B28`, calls `__do_rehash<true>(thisPtr, newBc)`, recomputes `constrainHash h newBc`,
    and jumps to `B39`. -/
private theorem emplaceUnique_b26_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocMid : SepProp) (allocPost : BitVec 64 → SepProp)
    (thisPtr h bucketsPtr0 bc0 newBc newPtr : BitVec 64)
    (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo) (R : SepProp)
    (hP4 : P.fns 4 = none)
    (hRehash : ext.calls 4 4 (rehashUniqueV4Spec block allocMid (allocPost newBc)
      thisPtr bucketsPtr0 bc0 newBc buckets0 .full (nodes.map HashNodeRo.toMeta)))
    (hGt : bc0.toNat < newBc.toNat)
    (hNewNe : newBc ≠ 0#64)
    (hNewLt61 : newBc.toNat < 2 ^ 61)
    (hsent : thisPtr + 16#64 ≠ 0#64)
    (hCont : ∀ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
      HashBucketsWf newBc (thisPtr + 16#64) newBuckets
        (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) HashNodeRo.ptr HashNodeRo.hash →
      (ptsToU64 thisPtr .full newBucketsPtr ∗
       ptsToU64 (thisPtr + 8#64) .full newBc ∗
       CxxBucketListAt block newBucketsPtr newBc newBuckets ∗
       HashChainSvOwn .full (thisPtr + 16#64)
         (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) ∗
       allocPost newBc ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 39
          [.int .w64 thisPtr, .int .w64 newBc,
           .int .w64 (constrainHash h newBc), .int .w64 newPtr]) :
    (ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocMid ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 26
        [.int .w64 thisPtr, .int .w64 h, .int .w64 newBc, .int .w64 bc0,
         .int .w64 newPtr] := by
  have hNotUle : ¬ (newBc.ule bc0 = true) := by
    simp only [BitVec.ule, decide_eq_true_eq]
    omega
  -- B26: `newBc ≤ bc0` is false (`prog_branch` auto-prunes B28) → B27
  prog_steps_block
  prog_branch
  -- B27: call `__do_rehash<true>(thisPtr, newBc)`
  rw [hashChainSvOwn_eq_hdr_sep_payloads]
  prog_steps_block
  prog_ext_call! hRehash
  intro rets
  cases rets with
  | cons _ _ =>
    dsimp only [rehashUniqueV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
  | nil =>
    dsimp only [rehashUniqueV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
              ptsToU64 thisPtr .full newBucketsPtr ∗
              ptsToU64 (thisPtr + 8#64) .full newBc ∗
              CxxBucketListAt block newBucketsPtr newBc newBuckets ∗
              HashChainHdrOwn .full (thisPtr + 16#64)
                (rehashUniqueOrder newBc (nodes.map HashNodeRo.toMeta)) ∗
              ⌜HashBucketsWf newBc (thisPtr + 16#64) newBuckets
                (rehashUniqueOrder newBc (nodes.map HashNodeRo.toMeta))
                HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
              allocPost newBc) ∗
            (HashPayloadsSvOwn nodes ∗ R)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBucketsPtr => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBuckets => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜HashBucketsWf newBc (thisPtr + 16#64) newBuckets
              (rehashUniqueOrder newBc (nodes.map HashNodeRo.toMeta))
              HashNodeMeta.ptr HashNodeMeta.hash⌝ ∗
            ((HashChainHdrOwn .full (thisPtr + 16#64)
                (rehashUniqueOrder newBc (nodes.map HashNodeRo.toMeta)) ∗
              HashPayloadsSvOwn nodes) ∗
             ptsToU64 thisPtr .full newBucketsPtr ∗
             ptsToU64 (thisPtr + 8#64) .full newBc ∗
             CxxBucketListAt block newBucketsPtr newBc newBuckets ∗
             allocPost newBc ∗ R)) ?_
    refine pure_sepConj_elim_left fun hwfMeta => ?_
    have hwfSv := hashBucketsWf_rehashUnique_sv hwfMeta
    refine Entails.trans (sepConj_mono
      (hashChainSvOwn_of_rehash_unique (thisPtr + 16#64) newBc nodes) Entails.rfl) ?_
    -- Step out of B27 (`Term.br 34`) into B34: reload `newBc`, compute `constrainHash h newBc` → B39
    prog_steps_block
    prog_branch
    · -- Power-of-2 → B37 → B39
      rename_i hpow
      have hpow' : (newBc &&& (newBc - 1#64)) = 0#64 := by bv_solve
      have hch : h &&& (newBc - 1#64) = constrainHash h newBc :=
        (constrainHash_eq_and hpow').symm
      prog_steps_block
      rw [BitVec.and_comm, hch]
      exact Entails.trans (by sep_perm) (hCont newBucketsPtr newBuckets hwfSv)
    · -- Non-power-of-2 → B35
      rename_i hnpow
      have hnpow' : (newBc &&& (newBc - 1#64)) ≠ 0#64 := by bv_solve
      prog_steps_block
      prog_branch
      · -- `h ≥ newBc` → B38 → B39
        rename_i hge
        have hnlt' : ¬ h < newBc := by
          simp only [BitVec.ule, decide_eq_true_eq] at hge
          exact fun hlt => Nat.not_le.mpr hlt hge
        have hch : h - (h / newBc) * newBc = constrainHash h newBc :=
          (constrainHash_eq_msub hnpow' hnlt').symm
        prog_steps_block
        have hmsub : h - evalBinOp BinOp.udiv W.w64 h newBc * newBc =
            constrainHash h newBc := by
          rw [evalBinOp_udiv64 hNewNe]; exact hch
        rw [hmsub]
        exact Entails.trans (by sep_perm) (hCont newBucketsPtr newBuckets hwfSv)
      · -- `h < newBc` → B36 → B39
        rename_i hlt
        have hlt' : h < newBc := by
          simp only [BitVec.ule, decide_eq_true_eq] at hlt
          exact Nat.lt_of_not_ge hlt
        have hch : h = constrainHash h newBc := (constrainHash_eq_self hnpow' hlt').symm
        prog_steps_block
        have hArg := congrArg (fun x =>
            ([.int .w64 thisPtr, .int .w64 newBc, .int .w64 x, .int .w64 newPtr] : List Val)) hch
        rw [hArg]
        exact Entails.trans (by sep_perm) (hCont newBucketsPtr newBuckets hwfSv)

/-- Helper for `B24 → B25/B26`: given `target ≠ 1`, either takes power-of-two `target` directly
    or calls `__next_prime(target)` and jumps to `B26`. -/
private theorem emplaceUnique_b24_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocMid : SepProp)
    (thisPtr h bucketsPtr0 bc0 size newPtr target : BitVec 64)
    (mlf : BitVec 32) (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo) (R : SepProp)
    (hP3 : P.fns 3 = none)
    (hTDef : htRehashTarget size.toNat bc0.toNat mlf = target)
    (hNe1' : target ≠ 1#64)
    (hTargetLe : target.toNat ≤ MAX_U64_PRIME)
    (hNextPrime :
      (target &&& (target - 1#64)) ≠ 0#64 → ext.calls 3 2 (nextPrimeV4Spec target))
    (hB26 : ∀ newBc : BitVec 64,
      htRehashTargetProp size.toNat bc0.toNat mlf newBc →
      (ptsToU64 thisPtr .full bucketsPtr0 ∗
       ptsToU64 (thisPtr + 8#64) .full bc0 ∗
       CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
       HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
       allocMid ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 26
          [.int .w64 thisPtr, .int .w64 h, .int .w64 newBc, .int .w64 bc0,
           .int .w64 newPtr]) :
    (ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocMid ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 24
        [.int .w64 thisPtr, .int .w64 h, .int .w64 target, .int .w64 bc0,
         .int .w64 newPtr, .int .w64 (target - 1#64)] := by
  prog_steps_block
  prog_branch
  · -- `(target &&& (target - 1)) == 0#64` → B26 with `newBc = target`
    rename_i hPow2
    have hPow2' : (target &&& (target - 1#64)) = 0#64 := by simpa [beq_iff_eq] using hPow2
    have hProp : htRehashTargetProp size.toNat bc0.toNat mlf target := by
      unfold htRehashTargetProp
      rw [hTDef]
      simp [hNe1', hPow2']
    exact hB26 target hProp
  · -- Non-power-of-2 → B25: call `__next_prime(target)` → B26
    rename_i hNPow2
    have hNPow2' : (target &&& (target - 1#64)) ≠ 0#64 := by simpa [beq_iff_eq] using hNPow2
    prog_steps_block
    have hCallNp := hNextPrime hNPow2'
    prog_ext_call! hCallNp => npRes
    refine pure_sepConj_elim_left fun hIsNp => ?_
    have hProp : htRehashTargetProp size.toNat bc0.toNat mlf npRes := by
      unfold htRehashTargetProp
      rw [hTDef]
      simp [hNe1', hNPow2', hIsNp]
    prog_steps_block
    exact hB26 npRes hProp

/-- Helper for `B22 → B23/B24 → B26`: steps the `fdiv`/`fcvtpu` scalar FP island, forms
    `htRehashTarget`, and dispatches `target = 1` (`B23`) vs `target ≠ 1` (`B24`). -/
private theorem emplaceUnique_b22_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocMid : SepProp)
    (thisPtr h bucketsPtr0 bc0 size newPtr adj : BitVec 64)
    (mlf : BitVec 32) (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo) (R : SepProp)
    (hP3 : P.fns 3 = none)
    (hDoubled : ((bc0 <<< 1#64) ||| adj) = htRehashDoubled bc0)
    (hTargetLe : (htRehashTarget size.toNat bc0.toNat mlf).toNat ≤ MAX_U64_PRIME)
    (hNextPrime :
      (htRehashTarget size.toNat bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget size.toNat bc0.toNat mlf) &&&
        ((htRehashTarget size.toNat bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      ext.calls 3 2 (nextPrimeV4Spec (htRehashTarget size.toNat bc0.toNat mlf)))
    (hB26 : ∀ newBc : BitVec 64,
      htRehashTargetProp size.toNat bc0.toNat mlf newBc →
      (ptsToU64 thisPtr .full bucketsPtr0 ∗
       ptsToU64 (thisPtr + 8#64) .full bc0 ∗
       CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
       HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
       allocMid ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 26
          [.int .w64 thisPtr, .int .w64 h, .int .w64 newBc, .int .w64 bc0,
           .int .w64 newPtr]) :
    (ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocMid ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 22
        [.int .w64 thisPtr, .int .w64 h, .int .w64 bc0, .int .w64 newPtr,
         .v128 (mlf.zeroExtend 128),
         .v128 ((evalIntToFp32_64 true (size + 1#64)).zeroExtend 128),
         .int .w64 (bc0 <<< 1#64), .int .w64 adj] := by
  have hTruncZext : ∀ x : BitVec 32, (x.zeroExtend 128).truncate 32 = x := by
    intro x; bv_solve
  have hOrComm : (adj ||| bc0 <<< 1#64) = htRehashDoubled bc0 := by
    rw [BitVec.or_comm]; exact hDoubled
  have hTargetEq :
      (if (evalFpToInt64_32 true 1#2
            (evalFp2Op32 1#4 (evalIntToFp32_64 true (size + 1#64)) mlf)).ult
          (htRehashDoubled bc0) = true
       then htRehashDoubled bc0
       else evalFpToInt64_32 true 1#2
         (evalFp2Op32 1#4 (evalIntToFp32_64 true (size + 1#64)) mlf)) =
      htRehashTarget size.toNat bc0.toNat mlf := by
    unfold htRehashTarget
    rw [BitVec.ofNat_toNat, htRehashMinBuckets_toNat]
    by_cases hlt :
        evalFpToInt64_32 true 1#2
          (evalFp2Op32 1#4 (evalIntToFp32_64 true (size + 1#64)) mlf) <
        htRehashDoubled bc0
    · simp [BitVec.ult_iff_lt, hlt]
    · simp [BitVec.ult_iff_lt, hlt]
  prog_steps_block
  simp only [hTruncZext, hOrComm, ite_true, hTargetEq]
  generalize hTDef : htRehashTarget size.toNat bc0.toNat mlf = target
  prog_branch
  · -- `target ≠ 1#64` → B24
    rename_i hNe1
    have hNe1' : target ≠ 1#64 := by simpa [bne_iff_ne] using hNe1
    exact emplaceUnique_b24_wp P ext cfg onExit ab post tailPost block allocMid
      thisPtr h bucketsPtr0 bc0 size newPtr target mlf buckets0 nodes R
      hP3 hTDef hNe1' (by rw [← hTDef]; exact hTargetLe)
      (fun hnp => by rw [← hTDef]; exact hNextPrime (by rw [hTDef]; exact hNe1') (by rw [hTDef]; exact hnp))
      hB26
  · -- `target = 1#64` → B23 (`newBc = 2#64`) → B26
    rename_i hEq1
    have hEq1' : target = 1#64 := by simpa [bne_iff_ne] using hEq1
    have hProp : htRehashTargetProp size.toNat bc0.toNat mlf 2#64 := by
      unfold htRehashTargetProp
      rw [hTDef]
      simp [hEq1']
    prog_steps_block
    exact hB26 2#64 hProp

/-- `B9..B27, B34..B38 → B39`: computes the target bucket count `newBc` (via FP ceil division,
    doubling, and optional `__next_prime`), proves `bc0 < newBc` (so the shrink path `B28..B33` is
    unreachable), invokes `__do_rehash<true>(thisPtr, newBc)`, recomputes `constrainHash h newBc`,
    and jumps to `B39`. -/
public theorem emplaceUnique_rehash_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (allocMid : SepProp) (allocPost : BitVec 64 → SepProp)
    (thisPtr h bucketsPtr0 bc0 size newPtr : BitVec 64)
    (mlf : BitVec 32) (buckets0 : List (BitVec 64)) (nodes : List HashNodeRo) (R : SepProp)
    (hP3 : P.fns 3 = none) (hP4 : P.fns 4 = none)
    (hNextPrime :
      (htRehashTarget size.toNat bc0.toNat mlf) ≠ 1#64 →
      ((htRehashTarget size.toNat bc0.toNat mlf) &&&
        ((htRehashTarget size.toNat bc0.toNat mlf) - 1#64)) ≠ 0#64 →
      ext.calls 3 2 (nextPrimeV4Spec (htRehashTarget size.toNat bc0.toNat mlf)))
    (hRehash : ∀ newBc : BitVec 64,
      htRehashTargetProp size.toNat bc0.toNat mlf newBc →
      ext.calls 4 4 (rehashUniqueV4Spec block allocMid (allocPost newBc)
        thisPtr bucketsPtr0 bc0 newBc buckets0 .full (nodes.map HashNodeRo.toMeta)))
    (hbcLt : bc0.toNat < 2 ^ 63)
    (hsent : thisPtr + 16#64 ≠ 0#64)
    (hTargetLe : (htRehashTarget size.toNat bc0.toNat mlf).toNat ≤ MAX_U64_PRIME)
    (hNewBcLt : ∀ newBc : BitVec 64,
      htRehashTargetProp size.toNat bc0.toNat mlf newBc → newBc.toNat < 2 ^ 61)
    (hCont : ∀ (newBc newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
      htRehashTargetProp size.toNat bc0.toNat mlf newBc →
      newBc ≠ 0#64 →
      HashBucketsWf newBc (thisPtr + 16#64) newBuckets
        (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) HashNodeRo.ptr HashNodeRo.hash →
      (ptsToU64 thisPtr .full newBucketsPtr ∗
       ptsToU64 (thisPtr + 8#64) .full newBc ∗
       CxxBucketListAt block newBucketsPtr newBc newBuckets ∗
       HashChainSvOwn .full (thisPtr + 16#64)
         (rehashUniqueOrderOn HashNodeRo.hash newBc nodes) ∗
       allocPost newBc ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 39
          [.int .w64 thisPtr, .int .w64 newBc,
           .int .w64 (constrainHash h newBc), .int .w64 newPtr]) :
    (ptsToU64 thisPtr .full bucketsPtr0 ∗
     ptsToU64 (thisPtr + 8#64) .full bc0 ∗
     CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
     HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
     allocMid ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 9
        [.int .w64 thisPtr, .int .w64 h, .int .w64 bc0, .int .w64 newPtr,
         .v128 (mlf.zeroExtend 128),
         .v128 ((evalIntToFp32_64 true (size + 1#64)).zeroExtend 128)] := by
  have hB26 : ∀ newBc : BitVec 64,
      htRehashTargetProp size.toNat bc0.toNat mlf newBc →
      (ptsToU64 thisPtr .full bucketsPtr0 ∗
       ptsToU64 (thisPtr + 8#64) .full bc0 ∗
       CxxBucketListAt block bucketsPtr0 bc0 buckets0 ∗
       HashChainSvOwn .full (thisPtr + 16#64) nodes ∗
       allocMid ∗ R) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          hashTableEmplaceUniqueSetSv_l2 ab post tailPost onExit 26
          [.int .w64 thisPtr, .int .w64 h, .int .w64 newBc, .int .w64 bc0,
           .int .w64 newPtr] := fun newBc hProp =>
    emplaceUnique_b26_wp P ext cfg onExit ab post tailPost block allocMid allocPost
      thisPtr h bucketsPtr0 bc0 newBc newPtr buckets0 nodes R hP4 (hRehash newBc hProp)
      (htRehashTargetProp_gt_bc hbcLt hProp) (htRehashTargetProp_ne_zero hbcLt hProp)
      (hNewBcLt newBc hProp) hsent
      (fun nbp nb hwf => hCont newBc nbp nb hProp (htRehashTargetProp_ne_zero hbcLt hProp) hwf)
  -- Entry at `B9`: branch on `bc0 < 3#64`
  prog_steps_block
  prog_branch
  · -- `bc0 < 3#64` → B21 (`adj = 1#64`) → B22
    rename_i hlt3
    have hlt3' : bc0 < 3#64 := by simpa [BitVec.ult_iff_lt] using hlt3
    have hDoubled : ((bc0 <<< 1#64) ||| 1#64) = htRehashDoubled bc0 := by
      unfold htRehashDoubled htIsHashPower2
      have hNotGe : ¬ (3#64 ≤ bc0) := fun hge => Nat.not_le.mpr hlt3' hge
      simp [hNotGe]
    prog_steps_block
    exact emplaceUnique_b22_wp P ext cfg onExit ab post tailPost block allocMid
      thisPtr h bucketsPtr0 bc0 size newPtr 1#64 mlf buckets0 nodes R
      hP3 hDoubled hTargetLe hNextPrime hB26
  · -- `¬ bc0 < 3#64` (`3#64 ≤ bc0`) → B10 → B22
    rename_i hge3
    have hge3' : 3#64 ≤ bc0 := by
      simp only [BitVec.ult_iff_lt] at hge3
      exact Nat.le_of_not_lt hge3
    prog_steps_block
    have hDoubled :
        ((bc0 <<< 1#64) |||
          (if (bc0 &&& (bc0 - 1#64)) == 0#64 then 0#32 else 1#32).zeroExtend 64) =
        htRehashDoubled bc0 := by
      unfold htRehashDoubled htIsHashPower2
      simp only [decide_eq_true hge3', Bool.true_and]
      by_cases hp : ((bc0 &&& (bc0 - 1#64)) == 0#64) = true
      · simp [hp]
      · simp [hp]
    exact emplaceUnique_b22_wp P ext cfg onExit ab post tailPost block allocMid
      thisPtr h bucketsPtr0 bc0 size newPtr _ mlf buckets0 nodes R
      hP3 hDoubled hTargetLe hNextPrime hB26

end VerifiedLibraries.Libcxx.Hash.EmplaceUniqueInternal

