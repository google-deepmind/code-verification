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
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Libcxx.Generated.HashTableDoRehashMultiDecomp

/-!
# ProofLib V5 Tier 0 (`MidProg`) Loop & Entry Proofs for `__do_rehash<false>`

Internal proof module backing `VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashMulti`.
Contains pure/separation-logic chain and bucket-array helpers, the V5 `MidProg` external-call
environment and live-veneer lowering, the inner equal-key scan (`B22 → B25`), splice (`B25 → B14`),
outer rehash loop (`B14 → B27`), and entry-to-exit proof (`B0 → B27`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashTableDoRehashMultiDecomp

/-! ## 1. Pure & Separation-Logic Chain / Array Helpers -/

private theorem ptsTo_noWrap (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  cases bs with
  | nil =>
      exact pure_sepConj_intro_left (by simp; omega) (Entails.refl _)
  | cons b rest =>
      refine assert_pure_left ?_
      refine Entails.trans (ptsTo_va_bound (by simp)) (pure_elim fun h => pure_intro ?_)
      have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega

private theorem bv64_shl3_eq_ofNat_mul8 {x : BitVec 64} (_hx : x.toNat < 2 ^ 61) :
    x <<< (3 : Nat) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem bv64_shl3_eq_ofNat_8mul {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    x <<< (3 : Nat) = BitVec.ofNat 64 (8 * x.toNat) := by
  rw [bv64_shl3_eq_ofNat_mul8 hx, Nat.mul_comm]

private theorem bv64_lsr61_eq_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    x >>> (61 : Nat) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change x.toNat / 2 ^ 61 = 0
  omega

private theorem list_replicate_add_u8 (m n : Nat) (x : BitVec 8) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem leBytes64_zero_eq : Arm64.leBytes64 0#64 = List.replicate 8 0#8 := by
  decide

private theorem list_flatMap_replicate_leBytes64_zero (n : Nat) :
    (List.replicate n (0#64 : BitVec 64)).flatMap Arm64.leBytes64 = List.replicate (8 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, leBytes64_zero_eq]
    have hadd : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [hadd, list_replicate_add_u8]

private theorem ptsTo_replicate_zero_eq_u64Array (base : BitVec 64) (n : Nat)
    (h8 : 8 * n ≤ 2 ^ 64) :
    ptsTo base .full (List.replicate (8 * n) 0#8) =
      PtsToU64Array base .full (List.replicate n 0#64) := by
  rw [← list_flatMap_replicate_leBytes64_zero n]
  exact ptsTo_flatMap_eq_PtsToArray (stride := 8) (encode := Arm64.leBytes64)
    (fun _ _ => leBytes64_len _) (by simp [h8])

private theorem ptsToU64Array_to_ptsToUninit (base : BitVec 64) (xs : List (BitVec 64))
    (h8 : xs.length * 8 ≤ 2 ^ 64) :
    PtsToU64Array base .full xs ⊢ |==> ptsToUninit base (xs.length * 8) := by
  rw [Nat.mul_comm]
  exact PtsToArray_to_ptsToUninit (stride := 8) (encode := Arm64.leBytes64)
    (fun _ _ => leBytes64_len _) (by omega)

private theorem hashPrefixSvOwn_mid_split (dqRo : Dfrac) (sentinel : BitVec 64)
    (preB sufB : List HashNodeRo) (m0 : HashNodeRo) (mRest : List HashNodeRo) :
    HashPrefixSvOwn dqRo sentinel (preB ++ (m0 :: mRest) ++ sufB) =
      (HashPrefixSvOwn dqRo sentinel preB ∗
       ptsToU64 (hashLastPtr sentinel preB HashNodeRo.ptr) .full m0.ptr ∗
       HashNodeRoFields dqRo m0 ∗
       HashPrefixSvOwn dqRo m0.ptr (mRest ++ sufB)) := by
  have hlist : preB ++ (m0 :: mRest) ++ sufB = preB ++ (m0 :: (mRest ++ sufB)) := by
    simp [List.append_assoc]
  rw [hlist, hashPrefixSvOwn_append, hashPrefixSvOwn_cons]

private theorem hashPrefixSvOwn_splice_split (dqRo : Dfrac) (sentinel : BitVec 64)
    (preB sufB : List HashNodeRo) (m0 : HashNodeRo) (mRest : List HashNodeRo)
    (cur : HashNodeRo) (eqRest : List HashNodeRo) (lastEq : HashNodeRo)
    (hgl : (cur :: eqRest).getLast? = some lastEq) :
    HashPrefixSvOwn dqRo sentinel (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) =
      (HashPrefixSvOwn dqRo sentinel preB ∗
       ptsToU64 (hashLastPtr sentinel preB HashNodeRo.ptr) .full cur.ptr ∗
       HashNodeRoFields dqRo cur ∗
       HashPrefixSvOwn dqRo cur.ptr eqRest ∗
       ptsToU64 lastEq.ptr .full m0.ptr ∗
       HashNodeRoFields dqRo m0 ∗
       HashPrefixSvOwn dqRo m0.ptr (mRest ++ sufB)) := by
  have hlast : hashLastPtr cur.ptr eqRest HashNodeRo.ptr = lastEq.ptr := by
    have h1 := hashLastPtr_of_getLast? sentinel (ptrOf := HashNodeRo.ptr) hgl
    simpa [hashLastPtr_cons] using h1
  have hlist : preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB =
      preB ++ ((cur :: eqRest) ++ (m0 :: (mRest ++ sufB))) := by
    simp [List.append_assoc]
  rw [hlist, hashPrefixSvOwn_append, hashPrefixSvOwn_append, hashLastPtr_cons]
  simp only [hashPrefixSvOwn_cons, hlast]
  apply Entails.antisymm <;> sep_perm

private theorem getLast?_splice_front {α : Type} {preB midB sufB grp : List α} {last : α}
    (hmidNe : midB ≠ []) (hlast : (preB ++ midB ++ sufB).getLast? = some last) :
    (preB ++ (grp ++ midB) ++ sufB).getLast? = some last := by
  have h1 : preB ++ (grp ++ midB) ++ sufB = (preB ++ grp) ++ (midB ++ sufB) := by
    simp [List.append_assoc]
  have h2 : preB ++ midB ++ sufB = preB ++ (midB ++ sufB) := by
    simp [List.append_assoc]
  have hmsNe : midB ++ sufB ≠ [] := fun h => hmidNe (List.append_eq_nil_iff.mp h).1
  rw [h1, List.getLast?_append]
  rw [h2, List.getLast?_append] at hlast
  cases hms : (midB ++ sufB).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hms) hmsNe
  | some x => rw [hms] at hlast; exact hlast

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem ptsToU64Array_close_wand {base : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} (v : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (leBytes64 v) ∗
     (∀ₛ u, ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full u -∗
       PtsToU64Array base .full (xs.set i u))) ⊢
    PtsToU64Array base .full (xs.set i v) := by
  refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ v)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  exact sepImp_mp (ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v)
    (PtsToU64Array base .full (xs.set i v))

private theorem ptsToU64Array_close_wand_u64 {base : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} (v : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v ∗
     (∀ₛ u, ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full u -∗
       PtsToU64Array base .full (xs.set i u))) ⊢
    PtsToU64Array base .full (xs.set i v) :=
  ptsToU64Array_close_wand v

private theorem hashBucketsWf_zero_any {α : Type} (sentinel : BitVec 64) (ns : List α)
    (ptrOf hashOf : α → BitVec 64) :
    HashBucketsWf 0#64 sentinel [] ns ptrOf hashOf :=
  ⟨rfl, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩

/-! ## 2. Private V5 Environment & Live-Veneer Lowering -/

private structure BcmpCallKey where
  p1 : BitVec 64
  p2 : BitVec 64
  dq1 : Dfrac
  dq2 : Dfrac
  bs1 : List (BitVec 8)
  bs2 : List (BitVec 8)

private def doRehashMultiProg : MidProg :=
  MidProg.add MidProg.empty 4 { fn := hashTableDoRehashMulti_l2, cc := 0 }

private def doRehashMultiSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 :=
  fun s =>
    if s == 0 then pl.symAddr "_Znwm"
    else if s == 1 then pl.symAddr "_ZdlPvm"
    else if s == 2 then pl.symAddr "memset"
    else if s == 3 then pl.symAddr "bcmp"
    else entry

private def doRehashMultiStackOf (newStack deleteStack memsetStack bcmpStack : Nat) :
    SymId → Nat
  | 0 => newStack
  | 1 => deleteStack
  | 2 => memsetStack
  | 3 => bcmpStack
  | _ => 96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)

private theorem doRehashMulti_cc0 :
    hashTableDoRehashMulti_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem doRehashMulti_cc1 :
    hashTableDoRehashMulti_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem doRehashMulti_cc2 :
    hashTableDoRehashMulti_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem doRehashMulti_cc3 :
    hashTableDoRehashMulti_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem doRehashMulti_cc_eq :
    hashTableDoRehashMulti_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem doRehashMulti_frame_eq :
    hashTableDoRehashMulti_hints.frameSize = 96 := by decide

private theorem doRehashMulti_noTls :
    fnUsesTlsBase hashTableDoRehashMulti_l1 = false := by decide

private theorem doRehashMulti_liveOffsets_check :
    hashTableDoRehashMultiCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hashTableDoRehashMulti_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x38 || r.offset == 0x5c || r.offset == 0x78 || r.offset == 0x124
        else true
      else true) = true := by
  decide

private theorem doRehashMulti_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true) :
    HashTableDoRehashMultiLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded hashTableDoRehashMultiCanonAtom hashTableDoRehashMulti_hints
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashMultiId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  refine Entails.trans (hashTableDoRehashMultiLiveVeneersLoaded_of_match hMatch) ?_
  unfold HashTableDoRehashMultiLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp doRehashMulti_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : hashTableDoRehashMulti_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x38 ∨ r.offset = 0x5c ∨ r.offset = 0x78 ∨ r.offset = 0x124 := by
    rcases hAll with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  let pl' := pullPlacement0 pl
    (hashAtomIdMap1 canonHashTableDoRehashMultiId real.id)
    (hashRehashSymMap throwBadArraySym)
  have h1 := Entails.trans (sepForall_elim (fun r0 => ∀ₛ (v0 : BitVec 64),
      ⌜r0 ∈ hashTableDoRehashMultiCanonAtom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x38 ∨ r0.offset = 0x5c ∨ r0.offset = 0x78 ∨ r0.offset = 0x124) ∧
       pl'.veneerAt hashTableDoRehashMultiCanonAtom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl'.resolveTarget r0.target r0.addend))) r)
    (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hOff, hVen⟩)) (sepImp_mp _ _)))

private def newV4Spec (allocPre allocMid : SepProp) (block : BitVec 64 → Nat → SepProp)
    (targetBc : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] =>
        ⌜targetBc ≠ 0#64 ∧ reqBv = BitVec.ofNat 64 (targetBc.toNat * 8)⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + targetBc.toNat * 8 < 2 ^ 63⌝ ∗
        ptsToUninit ptr (targetBc.toNat * 8) ∗
        block ptr (targetBc.toNat * 8) ∗
        allocMid
      | _ => ⌜False⌝)

private def delV4Spec (allocAfterNew allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBucketsPtr oldBc : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun
      | [p, sz] =>
        ⌜oldBc ≠ 0#64 ∧ p = oldBucketsPtr ∧ sz = BitVec.ofNat 64 (oldBc.toNat * 8) ∧
          oldBucketsPtr ≠ 0#64⌝ ∗
        ptsToUninit oldBucketsPtr (oldBc.toNat * 8) ∗
        block oldBucketsPtr (oldBc.toNat * 8) ∗
        allocAfterNew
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
        ptsTo dst .full (List.replicate len.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def bcmpV4Spec (targetBc : BitVec 64) (k : BcmpCallKey) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun
      | [p1, p2, len] =>
        ⌜targetBc ≠ 0#64 ∧ p1 = k.p1 ∧ p2 = k.p2 ∧
          len.toNat = k.bs1.length ∧ k.bs1.length = k.bs2.length ∧
          k.p1.toNat + k.bs1.length ≤ 2 ^ 64 ∧ k.p2.toNat + k.bs2.length ≤ 2 ^ 64⌝ ∗
        ptsTo k.p1 k.dq1 k.bs1 ∗
        ptsTo k.p2 k.dq2 k.bs2
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ret] =>
        ⌜ret.truncate 32 = 0#32 ↔ k.bs1 = k.bs2⌝ ∗
        ptsTo k.p1 k.dq1 k.bs1 ∗
        ptsTo k.p2 k.dq2 k.bs2
      | _ => ⌜False⌝)

private def doRehashMultiExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBucketsPtr oldBc targetBc : BitVec 64) : Arm64EnvCtx :=
  let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
  let e0 := Arm64EnvCtx.empty (doRehashMultiSymAddr pl entry) hashTableDoRehashMulti_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec allocPre allocMid block targetBc)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2
    (delV4Spec allocAfterNew allocPost block oldBucketsPtr oldBc)
  let e3 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (memsetV4Spec targetBc)
  e3.withCallFam 3 3 (bcmpV4Spec targetBc)

/-! ## 3. Inner Equal-Key Scan Loop (`B22 → B25`) -/

private theorem doRehashMulti_inner_loop_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (htargetNz : targetBc ≠ 0#64)
    (dqRo : Dfrac) (firstNode : HashNodeRo)
    (lastDonePtr newBuckets bLast bCur : BitVec 64) :
    let mc : MidBlockCtx arm64V4Arch .erased :=
      { prog := doRehashMultiProg
        ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := hashTableDoRehashMulti_l2
        ab := ab
        post := post }
    ∀ (rest : List HashNodeRo) (curEq : HashNodeRo) (Frame : SepProp),
      (∀ (eqMore tail : List HashNodeRo) (lastEq : HashNodeRo),
        rest = eqMore ++ tail →
        (curEq :: eqMore).getLast? = some lastEq →
        (∀ n ∈ eqMore, n.key = firstNode.key) →
        (match tail with | [] => True | t :: _ => t.key ≠ firstNode.key) →
        (HashNodeRoFields dqRo firstNode ∗
         HashPrefixSvOwn dqRo curEq.ptr eqMore ∗
         HashChainSvOwn dqRo lastEq.ptr tail ∗
         Frame) ⊢
        mc.wpBlk 25
          [.int .w64 targetBc, .int .w64 firstNode.ptr, .int .w64 lastDonePtr,
           .int .w64 newBuckets, .int .w64 (targetBc - 1#64), .int .w64 bLast,
           .int .w64 bCur, .int .w64 (hashHeadPtr HashNodeRo.ptr tail), .int .w64 lastEq.ptr]) →
      (HashNodeRoFields dqRo firstNode ∗
       HashChainSvOwn dqRo curEq.ptr rest ∗
       Frame) ⊢
      mc.wpBlk 22
        [.int .w64 targetBc, .int .w64 firstNode.ptr, .int .w64 lastDonePtr,
         .int .w64 newBuckets, .int .w64 (targetBc - 1#64), .int .w64 bLast,
         .int .w64 bCur, .int .w64 curEq.ptr] := by
  intro mc rest
  induction rest with
  | nil =>
    intro curEq Frame hk
    rw [hashChainSvOwn_nil]
    prog_steps_block
    have hdone := hk [] [] curEq rfl rfl (by simp) trivial
    rw [hashPrefixSvOwn_nil, hashChainSvOwn_nil, hashHeadPtr_nil] at hdone
    exact Entails.trans (by sep_perm) hdone
  | cons nxt rest' ih =>
    intro curEq Frame hk
    rw [hashChainSvOwn_cons]
    unfold HashNodeRoFields
    ipm enter as [[pure hFirstP, hFH, hFKP, hFKL, hFK], [hCurLink, [pure hNxtP, hNH, hNKP, hNKL, hNK], hRest], hF]
    rcases hFirstP with ⟨hFirstNe, hFirstLenLt⟩
    rcases hNxtP with ⟨hNxtNe, hNxtLenLt⟩
    ipm have [pure hFBnd, hFK'] consuming hFK by (ptsTo_noWrap firstNode.keyPtr firstNode.dqKey firstNode.key)
    ipm have [pure hNBnd, hNK'] consuming hNK by (ptsTo_noWrap nxt.keyPtr nxt.dqKey nxt.key)
    ipm exit
    prog_steps_block
    rw [beq_false_of_ne hNxtNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hlen : BitVec.ofNat 64 firstNode.key.length = BitVec.ofNat 64 nxt.key.length
    · have hneFalse : (BitVec.ofNat 64 firstNode.key.length != BitVec.ofNat 64 nxt.key.length) = false := by
        simp [hlen]
      rw [hneFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLenNat : firstNode.key.length = nxt.key.length := by
        have h1 := congrArg BitVec.toNat hlen
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFirstLenLt,
          Nat.mod_eq_of_lt hNxtLenLt] at h1
        exact h1
      prog_steps_block
      let bk : BcmpCallKey :=
        ⟨firstNode.keyPtr, nxt.keyPtr, firstNode.dqKey, nxt.dqKey, firstNode.key, nxt.key⟩
      have hBcmpCall : mc.ext.calls 3 3 (bcmpV4Spec targetBc bk) :=
        Arm64EnvCtx.withCallFam_self _ 3 3 (bcmpV4Spec targetBc) bk
      have hLenToNat : (BitVec.ofNat 64 firstNode.key.length).toNat = firstNode.key.length := by
        simp [Nat.mod_eq_of_lt hFirstLenLt]
      prog_ext_call! hBcmpCall => bcmpRet
      ipm enter as [[pure hCmpIff, hFK2, hNK2], hOther]
      ipm exit
      prog_steps_block
      by_cases hEq : bcmpRet.truncate 32 = 0#32
      · rw [beq_iff_eq.mpr hEq]
        simp only [↓reduceIte]
        have hKeyEq : firstNode.key = nxt.key := hCmpIff.mp hEq
        have hrec := ih nxt
          (ptsToU64 curEq.ptr .full nxt.ptr ∗ HashNodeRoFields dqRo nxt ∗ Frame)
          (fun eqMore tail lastEq hsplit hgl hall htailNe => by
            have hgl' : (curEq :: nxt :: eqMore).getLast? = some lastEq := by
              rw [List.getLast?_cons_cons]; exact hgl
            have hall' : ∀ n ∈ nxt :: eqMore, n.key = firstNode.key := fun n hn => by
              rcases List.mem_cons.mp hn with rfl | hn'
              · exact hKeyEq.symm
              · exact hall n hn'
            have hdone := hk (nxt :: eqMore) tail lastEq (by rw [List.cons_append, ← hsplit])
              hgl' hall' htailNe
            rw [hashPrefixSvOwn_cons] at hdone
            exact Entails.trans (by sep_perm) hdone)
        refine Entails.trans ?_ hrec
        unfold HashNodeRoFields
        ipm enter; ipm frame!
      · rw [beq_false_of_ne hEq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hKeyNe : nxt.key ≠ firstNode.key := fun heq => hEq (hCmpIff.mpr heq.symm)
        have hdone := hk [] (nxt :: rest') curEq rfl rfl (by simp) hKeyNe
        rw [hashPrefixSvOwn_nil, hashChainSvOwn_cons, hashHeadPtr_cons] at hdone
        refine Entails.trans ?_ hdone
        unfold HashNodeRoFields
        ipm enter; ipm frame!
    · have hneTrue : (BitVec.ofNat 64 firstNode.key.length != BitVec.ofNat 64 nxt.key.length) = true := by
        simp [hlen]
      rw [hneTrue]
      simp only [↓reduceIte]
      have hKeyNe : nxt.key ≠ firstNode.key := fun heq => hlen (by rw [heq])
      have hdone := hk [] (nxt :: rest') curEq rfl rfl (by simp) hKeyNe
      rw [hashPrefixSvOwn_nil, hashChainSvOwn_cons, hashHeadPtr_cons] at hdone
      refine Entails.trans ?_ hdone
      unfold HashNodeRoFields
      ipm enter; ipm frame!

/-! ## 4. Outer Rehash Loop (`B14 → B27`) & Splice (`B25 → B14`) -/

private theorem evalBinOp_udiv64 {x y : BitVec 64} (hy : y ≠ 0#64) :
    evalBinOp BinOp.udiv W.w64 x y = x / y := by
  have hy0 : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq h)
  simp [evalBinOp, hy0]

private theorem doRehashMulti_b15_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (htargetNz : targetBc ≠ 0#64)
    (dqRo : Dfrac) (cur : HashNodeRo) (lastDonePtr newBuckets bLast : BitVec 64)
    (Frame : SepProp) :
    let mc : MidBlockCtx arm64V4Arch .erased :=
      { prog := doRehashMultiProg
        ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := hashTableDoRehashMulti_l2
        ab := ab
        post := post }
    let bCur := constrainHash cur.hash targetBc
    ((bCur = bLast →
        (ptsToU64 (cur.ptr + 8#64) dqRo cur.hash ∗ Frame) ⊢
        mc.wpBlk 13
          [.int .w64 targetBc, .int .w64 cur.ptr, .int .w64 newBuckets,
           .int .w64 (targetBc - 1#64), .int .w64 bLast]) →
     (bCur ≠ bLast →
        (ptsToU64 (cur.ptr + 8#64) dqRo cur.hash ∗ Frame) ⊢
        mc.wpBlk 21
          [.int .w64 targetBc, .int .w64 cur.ptr, .int .w64 lastDonePtr,
           .int .w64 newBuckets, .int .w64 (targetBc - 1#64), .int .w64 bLast,
           .int .w64 bCur]) →
     (ptsToU64 (cur.ptr + 8#64) dqRo cur.hash ∗ Frame) ⊢
     mc.wpBlk 15
       [.int .w64 targetBc, .int .w64 cur.ptr, .int .w64 lastDonePtr,
        .int .w64 newBuckets, .int .w64 (targetBc - 1#64), .int .w64 bLast]) := by
  intro mc bCur hSame hDiff
  prog_steps_block
  by_cases hpow : (targetBc &&& (targetBc - 1#64)) = 0#64
  · rw [beq_iff_eq.mpr hpow]
    simp only [↓reduceIte]
    prog_steps_block
    have hb : cur.hash &&& (targetBc - 1#64) = bCur := (constrainHash_eq_and hpow).symm
    rw [hb]
    by_cases hEq : bCur = bLast
    · rw [beq_iff_eq.mpr hEq]; simp only [↓reduceIte]; exact hSame hEq
    · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hDiff hEq
  · rw [beq_false_of_ne hpow]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hlt : cur.hash < targetBc
    · have hult : BitVec.ult cur.hash targetBc = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; exact hlt
      rw [hult]
      simp only [↓reduceIte]
      prog_steps_block
      have hb : bCur = cur.hash := constrainHash_eq_self hpow hlt
      by_cases hEq : bCur = bLast
      · rw [show (cur.hash == bLast) = true by rw [← hb, beq_iff_eq]; exact hEq]
        simp only [↓reduceIte]; exact hSame hEq
      · rw [show (cur.hash == bLast) = false by rw [← hb]; exact beq_false_of_ne hEq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [show Val.int W.w64 cur.hash = Val.int W.w64 bCur by rw [hb]]
        exact hDiff hEq
    · have hult : BitVec.ult cur.hash targetBc = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; exact hlt
      rw [hult]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [evalBinOp_udiv64 htargetNz]
      have hb : cur.hash - (cur.hash / targetBc) * targetBc = bCur :=
        (constrainHash_eq_msub hpow hlt).symm
      rw [hb]
      prog_steps_block
      by_cases hEq : bCur = bLast
      · rw [beq_iff_eq.mpr hEq]; simp only [↓reduceIte]; exact hSame hEq
      · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        exact hDiff hEq

private theorem doRehashMulti_outer_loop_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64}
    (htargetNz : targetBc ≠ 0#64) (htargetLt : targetBc.toNat < 2 ^ 61)
    (dqRo : Dfrac) (sentinel newBuckets : BitVec 64)
    (Frame : SepProp) :
    ∀ (fuel : Nat) (done todo : List HashNodeRo) (lastDone : HashNodeRo)
      (buckets : List (BitVec 64)),
      todo.length ≤ fuel →
      done.getLast? = some lastDone →
      lastDone.ptr ≠ 0#64 →
      HashConsistent HashNodeRo.key HashNodeRo.hash (done ++ todo) →
      HashBucketsWf targetBc sentinel buckets done HashNodeRo.ptr HashNodeRo.hash →
      let postExact : List Val → SepProp := fun rets =>
        match rets with
        | [] =>
          let nodes' := rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done todo
          ∃ₛ (buckets' : List (BitVec 64)),
            ⌜HashBucketsWf targetBc sentinel buckets' nodes' HashNodeRo.ptr HashNodeRo.hash⌝ ∗
            PtsToU64Array newBuckets .full buckets' ∗
            HashChainSvOwn dqRo sentinel nodes' ∗
            Frame
        | _ => ⌜False⌝
      let mc : MidBlockCtx arm64V4Arch .erased :=
        { prog := doRehashMultiProg
          ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
          cfg := { tlsBase := 0#64 }
          onExit := fun o _ => onExit o
          fn := hashTableDoRehashMulti_l2
          ab := ab
          post := postExact }
      (PtsToU64Array newBuckets .full buckets ∗
       HashPrefixSvOwn dqRo sentinel done ∗
       HashChainSvOwn dqRo lastDone.ptr todo ∗
       Frame) ⊢
      mc.wpBlk 14
        [.int .w64 targetBc, .int .w64 lastDone.ptr, .int .w64 newBuckets,
         .int .w64 (targetBc - 1#64), .int .w64 (constrainHash lastDone.hash targetBc)] := by
  intro fuel
  induction fuel with
  | zero =>
    intro done todo lastDone buckets hlen hlast _ _ hwf postExact mc
    have htodo : todo = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst htodo
    rw [hashChainSvOwn_nil]
    prog_steps_block
    prog_steps_block
    have hNodesEq : rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done [] = done := by
      rw [rehashDetLoopOn]
    dsimp only [mc, postExact]
    rw [hNodesEq]
    refine Entails.trans ?_ (sepExists_intro _ buckets)
    refine pure_sepConj_intro_left hwf ?_
    have hLastEq : hashLastPtr sentinel done HashNodeRo.ptr = lastDone.ptr :=
      hashLastPtr_of_getLast? sentinel hlast
    unfold HashChainSvOwn
    rw [hLastEq]
    sep_perm
  | succ f ih =>
    intro done todo lastDone buckets hlen hlast hlastNe hcons hwf postExact mc
    cases todo with
    | nil =>
      rw [hashChainSvOwn_nil]
      prog_steps_block
      prog_steps_block
      have hNodesEq : rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done [] = done := by
        rw [rehashDetLoopOn]
      dsimp only [mc, postExact]
      rw [hNodesEq]
      refine Entails.trans ?_ (sepExists_intro _ buckets)
      refine pure_sepConj_intro_left hwf ?_
      have hLastEq : hashLastPtr sentinel done HashNodeRo.ptr = lastDone.ptr :=
        hashLastPtr_of_getLast? sentinel hlast
      unfold HashChainSvOwn
      rw [hLastEq]
      sep_perm
    | cons cur rest =>
      rw [hashChainSvOwn_cons]
      unfold HashNodeRoFields
      ipm enter as [hArr, hPre, [hLastLink, [pure hCurP, hCurH, hCurKP, hCurKL, hCurK], hRest], hF]
      rcases hCurP with ⟨hCurNe, hCurLenLt⟩
      ipm exit
      prog_steps_block
      rw [beq_false_of_ne hCurNe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLastPtrEq : hashLastPtr sentinel done HashNodeRo.ptr = lastDone.ptr :=
        hashLastPtr_of_getLast? sentinel hlast
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (cur.ptr + 8#64) dqRo cur.hash ∗
            (PtsToU64Array newBuckets .full buckets ∗ HashPrefixSvOwn dqRo sentinel done ∗
             ptsToU64 lastDone.ptr .full cur.ptr ∗
             ptsToU64 (cur.ptr + 16#64) dqRo cur.keyPtr ∗
             ptsToU64 (cur.ptr + 24#64) dqRo (BitVec.ofNat 64 cur.key.length) ∗
             ptsTo cur.keyPtr cur.dqKey cur.key ∗
             HashChainSvOwn dqRo cur.ptr rest ∗ Frame)) ?_
      refine doRehashMulti_b15_wp htargetNz dqRo cur lastDone.ptr newBuckets
        (constrainHash lastDone.hash targetBc) _ ?_ ?_
      · -- Case 1: same bucket (`bCur = bLast`), jumps to B13 → B14
        intro hSame
        prog_steps_block
        have hStepEq : rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done (cur :: rest) =
            rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc (done ++ [cur]) rest := by
          rw [rehashDetLoopOn_cons,
            rehashMultiStep_eq_append_same hlast (congrArg BitVec.toNat hSame)]
        have hrec := ih (done ++ [cur]) rest cur buckets
          (by simp only [List.length_cons] at hlen; omega)
          (by simp) hCurNe
          (by simpa [List.append_assoc] using hcons)
          (hashBucketsWf_append_same hlast hSame hwf)
        dsimp only [mc, postExact] at hrec ⊢
        rw [hStepEq, ← hSame]
        refine Entails.trans ?_ hrec
        rw [hashPrefixSvOwn_snoc, hLastPtrEq]
        unfold HashNodeRoFields
        ipm enter; ipm frame!
      · -- Case 2: different bucket (`bCur ≠ bLast`), enters B21
        intro hDiff
        let bCur := constrainHash cur.hash targetBc
        have hbCurLt : bCur.toNat < targetBc.toNat := constrainHash_lt htargetNz
        have hbCurLen : bCur.toNat < buckets.length := by rw [hwf.1]; exact hbCurLt
        have hAddrEq : newBuckets + constrainHash cur.hash targetBc <<< 3 =
            newBuckets + BitVec.ofNat 64 (8 * bCur.toNat) := by
          rw [bv64_shl3_eq_ofNat_8mul (Nat.lt_trans hbCurLt htargetLt)]
        let bp := buckets[bCur.toNat]'hbCurLen
        have hFocus := PtsToArray_focus_rw (base := newBuckets) (dq := .full) (stride := 8)
          (encode := Arm64.leBytes64) (xs := buckets) (i := bCur.toNat) hbCurLen
          (addr := newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) rfl
        have hFocusU64 : PtsToU64Array newBuckets .full buckets ⊢
            ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full bp ∗
            (∀ₛ v, ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full v -∗
              PtsToU64Array newBuckets .full (buckets.set bCur.toNat v)) := hFocus
        ipm enter as [hCurH', [hArr', hPre', hLastLink', hCurKP', hCurKL', hCurK', hRest', hF']]
        ipm have [hBpSlot, hArrWand] consuming hArr' by hFocusU64
        ipm exit
        prog_steps_block
        by_cases hBp0 : bp = 0#64
        · -- Case 2a: empty bucket (`bp = 0`), enters B26 → B14
          rw [beq_iff_eq.mpr hBp0]
          simp only [↓reduceIte]
          prog_steps_block
          have hGetD0 : buckets.getD bCur.toNat 0#64 = 0#64 := by
            rw [list_getD_eq_getElem _ _ _ hbCurLen]; exact hBp0
          have hNone : ∀ n ∈ done, (constrainHash n.hash targetBc).toNat ≠ bCur.toNat :=
            (hwf.2 bCur.toNat hbCurLt).1 hGetD0
          have hStepEq : rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done (cur :: rest) =
              rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc (done ++ [cur]) rest := by
            rw [rehashDetLoopOn_cons, rehashMultiStep_eq_append_new hNone]
          have hwf' : HashBucketsWf targetBc sentinel (buckets.set bCur.toNat lastDone.ptr)
              (done ++ [cur]) HashNodeRo.ptr HashNodeRo.hash := by
            have h1 := hashBucketsWf_append_new (curr := cur) htargetNz
              (by rw [hLastPtrEq]; exact hlastNe) hGetD0 hwf
            rwa [hLastPtrEq] at h1
          have hrec := ih (done ++ [cur]) rest cur (buckets.set bCur.toNat lastDone.ptr)
            (by simp only [List.length_cons] at hlen; omega)
            (by simp) hCurNe
            (by simpa [List.append_assoc] using hcons) hwf'
          dsimp only [mc, postExact] at hrec ⊢
          rw [hStepEq]
          refine Entails.trans ?_ hrec
          rw [hashPrefixSvOwn_snoc, hLastPtrEq]
          unfold HashNodeRoFields
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsTo (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full (leBytes64 lastDone.ptr) ∗
                 (∀ₛ u, ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full u -∗
                   PtsToU64Array newBuckets .full (buckets.set bCur.toNat u))) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsToU64Array_close_wand lastDone.ptr)) ?_
          ipm enter; ipm frame!
        · -- Case 2b: non-empty bucket (`bp ≠ 0`), enters B22 (inner loop) → B25 (splice) → B14
          rw [beq_false_of_ne hBp0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hGetDNz : buckets.getD bCur.toNat 0#64 ≠ 0#64 := by
            rw [list_getD_eq_getElem _ _ _ hbCurLen]; exact hBp0
          obtain ⟨preB, midB, sufB, hDoneEq, hMidNe, hMidB, hPreSufB, hBpEq⟩ :=
            (hwf.2 bCur.toNat hbCurLt).2 hGetDNz
          rw [list_getD_eq_getElem _ _ _ hbCurLen] at hBpEq
          have hPreB : ∀ n ∈ preB, (constrainHash n.hash targetBc).toNat ≠ bCur.toNat :=
            fun n hn => hPreSufB n (List.mem_append_left _ hn)
          refine Entails.trans ?_
            (doRehashMulti_inner_loop_wp (pl := pl) (entry := entry)
              (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
              (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc)
              (ab := ab) (post := postExact)
              htargetNz dqRo cur lastDone.ptr newBuckets (constrainHash lastDone.hash targetBc) bCur
              rest cur
              (ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full bp ∗
               (∀ₛ v, ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full v -∗
                 PtsToU64Array newBuckets .full (buckets.set bCur.toNat v)) ∗
               HashPrefixSvOwn dqRo sentinel done ∗
               ptsToU64 lastDone.ptr .full cur.ptr ∗
               Frame)
              ?_)
          · unfold HashNodeRoFields
            ipm enter; ipm frame!
          · -- Continuation at B25 (splice):
            intro eqRest tail lastEq hRestSplit hLastEq hEqKeys hTailNe
            cases hMid : midB with
            | nil => exact absurd hMid hMidNe
            | cons m0 mRest =>
              rw [hDoneEq, hMid, hashPrefixSvOwn_mid_split, ← hBpEq]
              rw [hashChainSvOwn_eq_head_sep_ro]
              prog_steps_block
              -- Splice complete! Reassemble invariants and invoke IH on `tail`.
              have hDoneSplit : done = preB ++ (m0 :: mRest) ++ sufB := by
                rw [hDoneEq, hMid]
              have hLastSplit : (preB ++ (m0 :: mRest) ++ sufB).getLast? = some lastDone := by
                rw [← hDoneSplit]; exact hlast
              have hMidBSplit : ∀ n ∈ m0 :: mRest,
                  (constrainHash n.hash targetBc).toNat = bCur.toNat := by
                rw [← hMid]; exact hMidB
              have hWfSplit : HashBucketsWf targetBc sentinel buckets
                  (preB ++ (m0 :: mRest) ++ sufB) HashNodeRo.ptr HashNodeRo.hash := by
                rw [← hDoneSplit]; exact hwf
              have hStepEq :
                  rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc done (cur :: rest) =
                  rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc
                    (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) tail := by
                rw [hDoneSplit, hRestSplit, rehashDetLoopOn_cons]
                have hbNeNat : (constrainHash cur.hash targetBc).toNat ≠
                    (constrainHash lastDone.hash targetBc).toNat :=
                  fun h => hDiff (BitVec.eq_of_toNat_eq h)
                rw [rehashMultiStep_eq_splice hLastSplit hbNeNat
                  (List.cons_ne_nil m0 mRest) hMidBSplit hPreB
                  hEqKeys (by cases tail <;> exact hTailNe)]
              have hEqAllB : ∀ n ∈ cur :: eqRest,
                  (constrainHash n.hash targetBc).toNat = bCur.toNat := by
                intro n hn
                rcases List.mem_cons.mp hn with rfl | hn'
                · rfl
                · have hKey : n.key = cur.key := hEqKeys n hn'
                  have hNMem : n ∈ done ++ (cur :: rest) := by
                    rw [hRestSplit]; simp [hn']
                  have hCurMem : cur ∈ done ++ (cur :: rest) := by simp
                  rw [hcons n hNMem cur hCurMem hKey]
              have hwf' : HashBucketsWf targetBc sentinel buckets
                  (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB)
                  HashNodeRo.ptr HashNodeRo.hash :=
                hashBucketsWf_splice_front (List.cons_ne_nil m0 mRest) hEqAllB
                  hMidBSplit hPreSufB hWfSplit
              have hLast' : (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB).getLast? =
                  some lastDone :=
                getLast?_splice_front (List.cons_ne_nil m0 mRest) hLastSplit
              have hPermStep :
                  ((preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) ++ tail).Perm
                  (done ++ (cur :: rest)) := by
                rw [hDoneSplit, hRestSplit]
                have h1 : (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) ++ tail =
                    preB ++ ((cur :: eqRest) ++ ((m0 :: mRest) ++ sufB)) ++ tail := by
                  simp [List.append_assoc]
                have h2 : (preB ++ (m0 :: mRest) ++ sufB) ++ (cur :: (eqRest ++ tail)) =
                    preB ++ (((m0 :: mRest) ++ sufB) ++ (cur :: eqRest)) ++ tail := by
                  simp [List.append_assoc]
                rw [h1, h2]
                exact (List.perm_append_comm.append_left preB).append_right tail
              have hCons' : HashConsistent HashNodeRo.key HashNodeRo.hash
                  ((preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) ++ tail) :=
                hashConsistent_perm hPermStep hcons
              have hTailLen : tail.length ≤ f := by
                have h1 : rest.length = eqRest.length + tail.length := by
                  rw [hRestSplit, List.length_append]
                simp only [List.length_cons] at hlen; omega
              have hrec := ih (preB ++ ((cur :: eqRest) ++ (m0 :: mRest)) ++ sufB) tail
                lastDone buckets hTailLen hLast' hlastNe hCons' hwf'
              dsimp only [mc, postExact] at hrec ⊢
              rw [hStepEq]
              refine Entails.trans ?_ hrec
              have hSetSelf : buckets.set bCur.toNat bp = buckets := List.set_getElem_self hbCurLen
              rw [hashPrefixSvOwn_splice_split dqRo sentinel preB sufB m0 mRest cur eqRest lastEq hLastEq,
                ← hBpEq, hashChainSvOwn_eq_head_sep_ro]
              refine Entails.trans (by sep_perm :
                _ ⊢ (ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full bp ∗
                     (∀ₛ u, ptsToU64 (newBuckets + BitVec.ofNat 64 (8 * bCur.toNat)) .full u -∗
                       PtsToU64Array newBuckets .full (buckets.set bCur.toNat u))) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _
                (hSetSelf ▸ ptsToU64Array_close_wand_u64 (xs := buckets) (i := bCur.toNat) bp)) ?_
              dsimp only [Val.encodeLE, Val.as64]
              have hLink1 : ptsTo lastDone.ptr .full (leBytes64 (hashHeadPtr HashNodeRo.ptr tail)) =
                  ptsToU64 lastDone.ptr .full (hashHeadPtr HashNodeRo.ptr tail) := rfl
              have hLink2 : ptsTo lastEq.ptr .full (leBytes64 m0.ptr) =
                  ptsToU64 lastEq.ptr .full m0.ptr := rfl
              have hLink3 : ptsTo (buckets[bCur.toNat]'hbCurLen) .full (leBytes64 cur.ptr) =
                  ptsToU64 (buckets[bCur.toNat]'hbCurLen) .full cur.ptr := rfl
              rw [hLink1, hLink2, hLink3]
              sep_perm

/-! ## 5. Entry Blocks (`B0 → B4 → B6 → B7 → B8 → B12 → B14 / B27`) -/

private theorem doRehashMulti_b8_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (htargetNz : targetBc ≠ 0#64)
    (dqRo : Dfrac) (sentinel newBuckets : BitVec 64) (n0 : HashNodeRo) (Frame : SepProp) :
    let mc : MidBlockCtx arm64V4Arch .erased :=
      { prog := doRehashMultiProg
        ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := hashTableDoRehashMulti_l2
        ab := ab
        post := post }
    ((ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗ Frame) ⊢
      mc.wpBlk 12
        [.int .w64 targetBc, .int .w64 sentinel, .int .w64 n0.ptr,
         .int .w64 newBuckets, .int .w64 (targetBc - 1#64),
         .int .w64 (constrainHash n0.hash targetBc)]) →
    (ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗ Frame) ⊢
    mc.wpBlk 8
      [.int .w64 targetBc, .int .w64 sentinel, .int .w64 n0.ptr, .int .w64 newBuckets] := by
  intro mc hCont
  prog_steps_block
  by_cases hpow : (targetBc &&& (targetBc - 1#64)) = 0#64
  · rw [beq_iff_eq.mpr hpow]
    simp only [↓reduceIte]
    prog_steps_block
    rw [constrainHash_eq_and hpow] at hCont
    exact hCont
  · rw [beq_false_of_ne hpow]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    by_cases hlt : n0.hash < targetBc
    · have hult : BitVec.ult n0.hash targetBc = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; exact hlt
      rw [hult]
      simp only [↓reduceIte]
      rw [constrainHash_eq_self hpow hlt] at hCont
      exact hCont
    · have hult : BitVec.ult n0.hash targetBc = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; exact hlt
      rw [hult]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [evalBinOp_udiv64 htargetNz]
      rw [constrainHash_eq_msub hpow hlt] at hCont
      exact hCont

private theorem doRehashMulti_b6_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64}
    (dqRo : Dfrac) (thisPtr newBucketsPtr : BitVec 64)
    (nodes : List HashNodeRo) (allocFinal : SepProp)
    (hSentNz : thisPtr + 16#64 ≠ 0#64)
    (htargetLt : targetBc.toNat < 2 ^ 61)
    (hcons : HashConsistent HashNodeRo.key HashNodeRo.hash nodes)
    (hNewIf :
      (targetBc = 0#64 → newBucketsPtr = 0#64) ∧
      (targetBc ≠ 0#64 → newBucketsPtr ≠ 0#64 ∧ newBucketsPtr.toNat + targetBc.toNat * 8 < 2 ^ 63)) :
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [] =>
        let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
        ∃ₛ (nbPtr : BitVec 64) (newBuckets : List (BitVec 64)),
          ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
            nodes'.Perm nodes ∧
            (EqualKeysContiguous HashNodeRo.key nodes →
              EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
          ptsToU64 thisPtr .full nbPtr ∗
          ptsToU64 (thisPtr + 8#64) .full targetBc ∗
          CxxBucketListAt block nbPtr targetBc newBuckets ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
          allocFinal
      | _ => ⌜False⌝
    let mc : MidBlockCtx arm64V4Arch .erased :=
      { prog := doRehashMultiProg
        ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := hashTableDoRehashMulti_l2
        ab := ab
        post := post }
    (ptsToU64 thisPtr .full newBucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full oldBc ∗
     (if targetBc = 0#64 then emp
      else ptsToUninit newBucketsPtr (targetBc.toNat * 8) ∗ block newBucketsPtr (targetBc.toNat * 8)) ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
     allocFinal) ⊢
    mc.wpBlk 6 [.int .w64 targetBc, .int .w64 thisPtr, .int .w64 (targetBc <<< 3)] := by
  intro post mc
  have hPerm : (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes).Perm nodes :=
    rehashDetOrderOn_perm HashNodeRo.hash HashNodeRo.key targetBc nodes
  have hEqc : EqualKeysContiguous HashNodeRo.key nodes →
      EqualKeysContiguous HashNodeRo.key
        (rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes) :=
    rehashDetOrderOn_equalKeysContiguous HashNodeRo.hash HashNodeRo.key targetBc nodes hcons
  prog_steps_block
  by_cases ht0 : targetBc = 0#64
  · rw [beq_iff_eq.mpr ht0]
    simp only [↓reduceIte]
    prog_steps_block
    have hnb0 : newBucketsPtr = 0#64 := hNewIf.1 ht0
    subst ht0; subst hnb0
    dsimp only [mc, post, Val.encodeLE, Val.as64]
    have hNodes0 : rehashDetOrderOn HashNodeRo.hash HashNodeRo.key 0#64 nodes = nodes := by
      simp [rehashDetOrderOn]
    rw [hNodes0]
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ⟨hashBucketsWf_zero_any _ _ _ _, hPerm, hEqc⟩ ?_
    have hBcEq : ptsTo (thisPtr + 8#64) .full (leBytes64 0#64) =
        ptsToU64 (thisPtr + 8#64) .full 0#64 := rfl
    rw [hBcEq]
    unfold CxxBucketListAt
    simp only [↓reduceIte, List.length_nil, BitVec.toNat_zero, Nat.zero_lt_succ,
      iff_self, and_self, pure_true, emp_sepConj, sepConj_emp]
    sep_perm
  · rw [beq_false_of_ne ht0]
    simp only [Bool.false_eq_true, ↓reduceIte, ht0]
    obtain ⟨hnbNe, hnbLt63⟩ := hNewIf.2 ht0
    have hShl3 : targetBc <<< (3 : Nat) = BitVec.ofNat 64 (targetBc.toNat * 8) :=
      bv64_shl3_eq_ofNat_mul8 htargetLt
    have hShl3ToNat : (targetBc <<< (3 : Nat)).toNat = targetBc.toNat * 8 := by
      rw [hShl3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    prog_steps_block
    have hMemsetCall : mc.ext.calls 2 3 (memsetV4Spec targetBc) := by
      dsimp only [mc, doRehashMultiExt]
      exact Or.inr (Arm64EnvCtx.withCall_self _ 2 3 _)
    have hUninitEq : ptsToUninit newBucketsPtr (targetBc.toNat * 8) =
        ptsToUninit newBucketsPtr (targetBc <<< (3 : Nat)).toNat := by
      rw [hShl3ToNat]
    rw [hUninitEq]
    have hMemsetGuard : targetBc ≠ 0#64 ∧ newBucketsPtr.toNat + (targetBc <<< (3 : Nat)).toNat ≤ 2 ^ 64 := by
      rw [hShl3ToNat]; exact ⟨ht0, by omega⟩
    prog_ext_call! hMemsetCall => _msRet
    rw [hShl3ToNat]
    have hZeroArr : ptsTo newBucketsPtr .full (List.replicate (targetBc.toNat * 8) (BitVec.truncate 8 0#64)) =
        PtsToU64Array newBucketsPtr .full (List.replicate targetBc.toNat 0#64) := by
      have hT : BitVec.truncate 8 0#64 = 0#8 := rfl
      rw [hT, Nat.mul_comm]
      exact ptsTo_replicate_zero_eq_u64Array newBucketsPtr targetBc.toNat (by omega)
    rw [hZeroArr]
    cases nodes with
    | nil =>
      rw [hashChainSvOwn_nil]
      prog_steps_block
      prog_steps_block
      dsimp only [mc, post, Val.encodeLE, Val.as64]
      have hNodesNil : rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc [] = [] := by
        simp [rehashDetOrderOn, ht0]
      rw [hNodesNil, hashChainSvOwn_nil]
      refine Entails.trans ?_ (sepExists_intro _ newBucketsPtr)
      refine Entails.trans ?_ (sepExists_intro _ (List.replicate targetBc.toNat 0#64))
      refine pure_sepConj_intro_left ⟨hashBucketsWf_empty _ _ _ _, List.Perm.refl _, fun h => h⟩ ?_
      have hBcEq : ptsTo (thisPtr + 8#64) .full (leBytes64 targetBc) =
          ptsToU64 (thisPtr + 8#64) .full targetBc := rfl
      rw [hBcEq]
      unfold CxxBucketListAt
      simp only [ht0, ↓reduceIte, List.length_replicate, hnbNe, iff_self, and_true]
      ipm enter; ipm frame!
    | cons n0 rest =>
      rw [hashChainSvOwn_cons]
      unfold HashNodeRoFields
      ipm enter as [[hZeroA, pure hMsRet], [hThis8, hThis0, hBlk, [hN0Link, [pure hN0P, hN0H, hN0KP, hN0KL, hN0K], hRest], hAlloc]]
      rcases hN0P with ⟨hN0Ne, hN0LenLt⟩
      ipm exit
      prog_steps_block
      rw [beq_false_of_ne hN0Ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hB0Lt : (constrainHash n0.hash targetBc).toNat < targetBc.toNat := constrainHash_lt ht0
      have hB0Addr : newBucketsPtr + constrainHash n0.hash targetBc <<< 3 =
          newBucketsPtr + BitVec.ofNat 64 (8 * (constrainHash n0.hash targetBc).toNat) := by
        rw [bv64_shl3_eq_ofNat_8mul (Nat.lt_trans hB0Lt htargetLt)]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
            (PtsToU64Array newBucketsPtr .full (List.replicate targetBc.toNat 0#64) ∗
             ptsToU64 (thisPtr + 16#64) .full n0.ptr ∗
             ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
             ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
             ptsTo n0.keyPtr n0.dqKey n0.key ∗
             HashChainSvOwn dqRo n0.ptr rest ∗
             ptsToU64 thisPtr .full newBucketsPtr ∗
             ptsTo (thisPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 targetBc)) ∗
             block newBucketsPtr (targetBc.toNat * 8) ∗
             allocFinal)) ?_
      refine doRehashMulti_b8_wp ht0 dqRo (thisPtr + 16#64) newBucketsPtr n0 _ ?_
      -- Now at B12: store sentinel into `newBucketsPtr[b0]` and enter outer loop B14!
      let b0 := (constrainHash n0.hash targetBc).toNat
      have hb0Len : b0 < (List.replicate targetBc.toNat (0#64 : BitVec 64)).length := by
        simp [b0, hB0Lt]
      have hFocus0 : PtsToU64Array newBucketsPtr .full (List.replicate targetBc.toNat 0#64) ⊢
          ptsToU64 (newBucketsPtr + BitVec.ofNat 64 (8 * b0)) .full 0#64 ∗
          (∀ₛ v, ptsToU64 (newBucketsPtr + BitVec.ofNat 64 (8 * b0)) .full v -∗
            PtsToU64Array newBucketsPtr .full ((List.replicate targetBc.toNat 0#64).set b0 v)) := by
        have h := PtsToArray_focus_rw (base := newBucketsPtr) (dq := .full) (stride := 8)
          (encode := Arm64.leBytes64) (xs := List.replicate targetBc.toNat (0#64 : BitVec 64))
          (i := b0) hb0Len (addr := newBucketsPtr + BitVec.ofNat 64 (8 * b0)) rfl
        rw [List.getElem_replicate] at h
        exact h
      ipm enter as [hN0H', [hArr0, hN0Link', hN0KP', hN0KL', hN0K', hRest', hThis0', hThis8', hBlk', hAlloc']]
      ipm have [hSlot0, hWand0] consuming hArr0 by hFocus0
      ipm exit
      prog_steps_block
      let Frame : SepProp :=
        ptsToU64 thisPtr .full newBucketsPtr ∗
        ptsToU64 (thisPtr + 8#64) .full targetBc ∗
        block newBucketsPtr (targetBc.toNat * 8) ∗
        allocFinal
      have hOuter := doRehashMulti_outer_loop_wp (onExit := onExit) (pl := pl) (entry := entry)
        (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
        (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc)
        (ab := ab) ht0 htargetLt dqRo (thisPtr + 16#64) newBucketsPtr Frame
        rest.length [n0] rest n0
        ((List.replicate targetBc.toNat 0#64).set b0 (thisPtr + 16#64))
        (Nat.le_refl _) rfl hN0Ne (by simpa using hcons)
        (hashBucketsWf_init n0 HashNodeRo.ptr HashNodeRo.hash ht0 hSentNz)
      have hPostImp : ∀ rets : List Val,
          (match rets with
           | [] =>
             let nodes' := rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc [n0] rest
             ∃ₛ (buckets' : List (BitVec 64)),
               ⌜HashBucketsWf targetBc (thisPtr + 16#64) buckets' nodes' HashNodeRo.ptr HashNodeRo.hash⌝ ∗
               PtsToU64Array newBucketsPtr .full buckets' ∗
               HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
               Frame
           | _ => ⌜False⌝) ⊢ post rets := by
        intro rets
        cases rets with
        | nil =>
          dsimp only [post]
          have hDetEq : rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc (n0 :: rest) =
              rehashDetLoopOn HashNodeRo.hash HashNodeRo.key targetBc [n0] rest := by
            simp [rehashDetOrderOn, ht0]
          rw [hDetEq]
          refine sepExists_elim fun buckets' => pure_sepConj_elim_left fun hwf' => ?_
          refine Entails.trans ?_ (sepExists_intro _ newBucketsPtr)
          refine Entails.trans ?_ (sepExists_intro _ buckets')
          refine pure_sepConj_intro_left ⟨hwf', hDetEq ▸ hPerm, hDetEq ▸ hEqc⟩ ?_
          dsimp only [Frame]
          unfold CxxBucketListAt
          simp only [ht0, ↓reduceIte, hnbNe, iff_self, and_true]
          have hBktLen : buckets'.length = targetBc.toNat := hwf'.1
          ipm enter; ipm frame!
        | cons _ _ => exact Entails.rfl
      have hOuterMono :
          (PtsToU64Array newBucketsPtr .full
              ((List.replicate targetBc.toNat 0#64).set b0 (thisPtr + 16#64)) ∗
           HashPrefixSvOwn dqRo (thisPtr + 16#64) [n0] ∗
           HashChainSvOwn dqRo n0.ptr rest ∗
           Frame) ⊢
          mc.wpBlk 14
            [.int .w64 targetBc, .int .w64 n0.ptr, .int .w64 newBucketsPtr,
             .int .w64 (targetBc - 1#64), .int .w64 (constrainHash n0.hash targetBc)] :=
        Entails.trans hOuter (wpBlockTerm_mono_sep hPostImp hPostImp)
      refine Entails.trans ?_ hOuterMono
      dsimp only [Val.encodeLE, Val.as64, Frame]
      have hBcEq : ptsTo (thisPtr + 8#64) .full (leBytes64 targetBc) =
          ptsToU64 (thisPtr + 8#64) .full targetBc := rfl
      rw [hBcEq, hashPrefixSvOwn_cons, hashPrefixSvOwn_nil, sepConj_emp]
      unfold HashNodeRoFields
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (newBucketsPtr + BitVec.ofNat 64 (8 * b0)) .full (leBytes64 (thisPtr + 16#64)) ∗
             (∀ₛ u, ptsToU64 (newBucketsPtr + BitVec.ofNat 64 (8 * b0)) .full u -∗
               PtsToU64Array newBucketsPtr .full ((List.replicate targetBc.toNat 0#64).set b0 u))) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToU64Array_close_wand (thisPtr + 16#64))) ?_
      ipm enter; ipm frame!

private theorem doRehashMulti_b4_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {allocPre allocMid allocPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldBucketsPtr oldBc targetBc : BitVec 64}
    {ab : AllocaId → BitVec 64}
    (dqRo : Dfrac) (thisPtr newBucketsPtr : BitVec 64)
    (oldBuckets : List (BitVec 64)) (nodes : List HashNodeRo)
    (hSentNz : thisPtr + 16#64 ≠ 0#64)
    (htargetLt : targetBc.toNat < 2 ^ 61)
    (hcons : HashConsistent HashNodeRo.key HashNodeRo.hash nodes)
    (hNewIf :
      (targetBc = 0#64 → newBucketsPtr = 0#64) ∧
      (targetBc ≠ 0#64 → newBucketsPtr ≠ 0#64 ∧ newBucketsPtr.toNat + targetBc.toNat * 8 < 2 ^ 63)) :
    let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
    let allocFinal := if oldBc = 0#64 then allocAfterNew else allocPost
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [] =>
        let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
        ∃ₛ (nbPtr : BitVec 64) (newBuckets : List (BitVec 64)),
          ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
            nodes'.Perm nodes ∧
            (EqualKeysContiguous HashNodeRo.key nodes →
              EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
          ptsToU64 thisPtr .full nbPtr ∗
          ptsToU64 (thisPtr + 8#64) .full targetBc ∗
          CxxBucketListAt block nbPtr targetBc newBuckets ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
          allocFinal
      | _ => ⌜False⌝
    let mc : MidBlockCtx arm64V4Arch .erased :=
      { prog := doRehashMultiProg
        ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := hashTableDoRehashMulti_l2
        ab := ab
        post := post }
    (ptsToU64 thisPtr .full oldBucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full oldBc ∗
     CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
     (if targetBc = 0#64 then emp
      else ptsToUninit newBucketsPtr (targetBc.toNat * 8) ∗ block newBucketsPtr (targetBc.toNat * 8)) ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
     allocAfterNew) ⊢
    mc.wpBlk 4
      [.int .w64 targetBc, .int .w64 thisPtr, .int .w64 (targetBc <<< 3),
       .int .w64 newBucketsPtr] := by
  intro allocAfterNew allocFinal post mc
  unfold CxxBucketListAt
  ipm enter as [hThis0, hThis8, [pure hOldBktP, hOldBkt], hNewRes, hChain, hAlloc]
  rcases hOldBktP with ⟨hOldLen, hOldLt, hOldIff⟩
  ipm exit
  prog_steps_block
  by_cases ho0 : oldBc = 0#64
  · have hop0 : oldBucketsPtr = 0#64 := hOldIff.mp ho0
    rw [hop0, beq_self_eq_true]
    simp only [↓reduceIte, ho0]
    have hb6 := doRehashMulti_b6_wp (onExit := onExit) (pl := pl) (entry := entry)
      (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
      (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc) (targetBc := targetBc)
      (ab := ab) dqRo thisPtr newBucketsPtr nodes allocFinal hSentNz htargetLt hcons hNewIf
    refine Entails.trans ?_ hb6
    dsimp only [allocFinal, Val.encodeLE, Val.as64]
    simp only [ho0, ↓reduceIte]
    have hT0 : ptsTo thisPtr .full (leBytes64 newBucketsPtr) =
        ptsToU64 thisPtr .full newBucketsPtr := rfl
    rw [hT0]
    sep_perm
  · have hopNe : oldBucketsPtr ≠ 0#64 := fun h => ho0 (hOldIff.mpr h)
    rw [beq_false_of_ne hopNe]
    simp only [Bool.false_eq_true, ↓reduceIte, ho0]
    prog_steps_block
    have hOldShl : oldBc <<< (3 : Nat) = BitVec.ofNat 64 (oldBc.toNat * 8) :=
      bv64_shl3_eq_ofNat_mul8 hOldLt
    rw [hOldShl]
    have hToUninit : PtsToU64Array oldBucketsPtr .full oldBuckets ⊢
        |==> ptsToUninit oldBucketsPtr (oldBc.toNat * 8) := by
      rw [← hOldLen]
      exact ptsToU64Array_to_ptsToUninit oldBucketsPtr oldBuckets (by omega)
    have hDelCall : mc.ext.calls 1 2 (delV4Spec allocAfterNew allocPost block oldBucketsPtr oldBc) := by
      dsimp only [mc, doRehashMultiExt, allocAfterNew]
      exact Or.inr (Or.inr (Arm64EnvCtx.withCall_self _ 1 2 _))
    ipm enter
    ipm update hOldUninit by hToUninit
    ipm exit
    prog_ext_call! hDelCall => _
    have hb6 := doRehashMulti_b6_wp (onExit := onExit) (pl := pl) (entry := entry)
      (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
      (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc) (targetBc := targetBc)
      (ab := ab) dqRo thisPtr newBucketsPtr nodes allocFinal hSentNz htargetLt hcons hNewIf
    refine Entails.trans ?_ hb6
    dsimp only [allocFinal, Val.encodeLE, Val.as64]
    simp only [ho0, ↓reduceIte]
    have hT0 : ptsTo thisPtr .full (leBytes64 newBucketsPtr) =
        ptsToU64 thisPtr .full newBucketsPtr := rfl
    rw [hT0]
    sep_perm

private theorem doRehashMulti_entry_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqRo : Dfrac) (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64)) (nodes : List HashNodeRo) (targetBc : BitVec 64)
    (hSentNz : thisPtr + 16#64 ≠ 0#64)
    (htargetLt : targetBc.toNat < 2 ^ 61)
    (hcons : HashConsistent HashNodeRo.key HashNodeRo.hash nodes) :
    (ptsToU64 thisPtr .full oldBucketsPtr ∗
     ptsToU64 (thisPtr + 8#64) .full oldBc ∗
     CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
     HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
     allocPre) ⊢
    wpProgCall arm64V4Arch .erased doRehashMultiProg
      (doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc)
      { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 [.int .w64 thisPtr, .int .w64 targetBc]
      (fun rets =>
        match rets with
        | [] =>
          let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
          let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
          ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
            ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
              nodes'.Perm nodes ∧
              (EqualKeysContiguous HashNodeRo.key nodes →
                EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
            ptsToU64 thisPtr .full newBucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full targetBc ∗
            CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
            HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
            (if oldBc = 0#64 then allocAfterNew else allocPost)
        | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  prog_steps_block
  by_cases ht0 : targetBc = 0#64
  · rw [beq_iff_eq.mpr ht0]
    simp only [↓reduceIte]
    prog_steps_block
    have hb4 := doRehashMulti_b4_wp (onExit := onExit) (pl := pl) (entry := entry)
      (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
      (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc) (targetBc := targetBc)
      (ab := ab) dqRo thisPtr 0#64 oldBuckets nodes hSentNz htargetLt hcons
      ⟨fun _ => rfl, fun h => (h ht0).elim⟩
    refine Entails.trans ?_ hb4
    simp only [ht0, ↓reduceIte]
    sep_perm
  · rw [beq_false_of_ne ht0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_lsr61_eq_zero htargetLt]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hNewCall : (doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc).calls
        0 1 (newV4Spec allocPre allocMid block targetBc) := by
      dsimp only [doRehashMultiExt]
      exact Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCall_self _ 0 1 _)))
    have hShl3 : targetBc <<< (3 : Nat) = BitVec.ofNat 64 (targetBc.toNat * 8) :=
      bv64_shl3_eq_ofNat_mul8 htargetLt
    prog_ext_call! hNewCall => newBucketsPtr
    ipm enter as [[pure hNbP, hNbUninit, hNbBlk, hAllocMid], hRest]
    rcases hNbP with ⟨hNbNe, hNbLt63⟩
    ipm exit
    prog_steps_block
    have hb4 := doRehashMulti_b4_wp (onExit := onExit) (pl := pl) (entry := entry)
      (allocPre := allocPre) (allocMid := allocMid) (allocPost := allocPost)
      (block := block) (oldBucketsPtr := oldBucketsPtr) (oldBc := oldBc) (targetBc := targetBc)
      (ab := ab) dqRo thisPtr newBucketsPtr oldBuckets nodes hSentNz htargetLt hcons
      ⟨fun h => (ht0 h).elim, fun _ => ⟨hNbNe, hNbLt63⟩⟩
    refine Entails.trans ?_ hb4
    simp only [ht0, ↓reduceIte]
    sep_perm

/-! ## 6. External Soundness, Live-Veneer Lowering, & Exported Core Theorem -/

private theorem doRehashMultiExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldBucketsPtr oldBc targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      { stackNeed := newStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (targetBc.toNat * 8)⌝ ∗ allocPre
        post := fun _ rb' =>
          let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat + targetBc.toNat * 8 < 2 ^ 63⌝ ∗
          ptsToUninit ptr (targetBc.toNat * 8) ∗
          block ptr (targetBc.toNat * 8) ∗
          allocMid })
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      { stackNeed := deleteStack
        pre := fun rb =>
          ⌜rb.x0 = oldBucketsPtr ∧ rb.x1 = BitVec.ofNat 64 (oldBc.toNat * 8) ∧
            oldBucketsPtr ≠ 0#64⌝ ∗
          ptsToUninit oldBucketsPtr (oldBc.toNat * 8) ∗
          block oldBucketsPtr (oldBc.toNat * 8) ∗
          (if targetBc = 0#64 then allocPre else allocMid)
        post := fun _ _ => allocPost })
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      { VerifiedLibraries.MuslRust.memsetUninitSpec with stackNeed := memsetStack })
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          { VerifiedLibraries.MuslRust.bcmpSpec p1 p2 dq1 dq2 bs1 bs2 with stackNeed := bcmpStack }) :
    Arm64ExtSound onExit ctx
      (doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc)
      (doRehashMultiStackOf newStack deleteStack memsetStack bcmpStack) .sysv := by
  let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
  let stackOf := doRehashMultiStackOf newStack deleteStack memsetStack bcmpStack
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (doRehashMultiSymAddr pl entry) hashTableDoRehashMulti_ccTable)
      stackOf .sysv :=
    arm64ExtSound_empty (doRehashMultiSymAddr pl entry) hashTableDoRehashMulti_ccTable stackOf
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec allocPre allocMid block targetBc)) := by
    by_cases ht0 : targetBc = 0#64
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _⟩
      exact (hne ht0).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hnew ht0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList]
        exact pure_sepConj_elim_left fun ⟨_, hreq⟩ => pure_sepConj_intro_left hreq Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList]
        exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec allocPre allocMid block targetBc)
    doRehashMulti_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec allocAfterNew allocPost block oldBucketsPtr oldBc)) := by
    by_cases ho0 : oldBc = 0#64
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne ho0).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel ho0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, allocAfterNew]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList]
        exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := delV4Spec allocAfterNew allocPost block oldBucketsPtr oldBc)
    doRehashMulti_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn
  have hMemsetFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 memsetStack .sysv) (memsetV4Spec targetBc)) := by
    by_cases ht0 : targetBc = 0#64
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, memsetV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 3 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _⟩
      exact (hne ht0).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hmemset ht0)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, memsetV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, memsetUninitSpec]
        exact pure_sepConj_elim_left fun ⟨_, hbnd⟩ => pure_sepConj_intro_left hbnd Entails.rfl
      · intro rb rb' _
        dsimp only [V4CallSpec.toCallSpec, memsetV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, memsetUninitSpec]
        exact Entails.rfl
  have h3 := arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := memsetV4Spec targetBc)
    doRehashMulti_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 memsetStack .sysv (by omega) (by omega))
    hMemsetFn
  have hBcmpFn : ∀ k : BcmpCallKey, ctx ⊢ FnSpecAt onExit (pl.symAddr "bcmp")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 bcmpStack .sysv) (bcmpV4Spec targetBc k)) := by
    intro k
    by_cases ht0 : targetBc = 0#64
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, bcmpV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 3 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _⟩
      exact (hne ht0).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_
        (hbcmp ht0 k.p1 k.p2 k.dq1 k.dq2 k.bs1 k.bs2)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, bcmpV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, bcmpSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, bcmpV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, bcmpSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCallFam h3 (sym := 3) (ccId := 3)
    (specFam := bcmpV4Spec targetBc)
    doRehashMulti_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 bcmpStack .sysv (by omega) (by omega))
    hBcmpFn

private theorem doRehashMulti_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwBadArraySym : String) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDoRehashMultiId realId)
      (hashRehashSymMap throwBadArraySym)).atomAddr
      hashTableDoRehashMultiCanonAtom.id = pl.atomAddr realId := by
  have hId : hashTableDoRehashMultiCanonAtom.id = canonHashTableDoRehashMultiId := rfl
  simp only [pullPlacement0, hId, hashAtomIdMap1, beq_self_eq_true, ↓reduceIte]

private theorem doRehashMulti_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwBadArraySym : String) (sym : String)
    (hne : sym ≠ stdHashThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDoRehashMultiId realId)
      (hashRehashSymMap throwBadArraySym)).symAddr sym = pl.symAddr sym := by
  simp [pullPlacement0, hashRehashSymMap, hne]

private theorem doRehashMulti_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      hashTableDoRehashMulti_ccTable.lookup cId = some c →
      callConvToCallSig? c (doRehashMultiStackOf newStack deleteStack memsetStack bcmpStack s)
        .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (doRehashMultiSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false)
      (96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)) .sysv
      hashTableDoRehashMulti_l2 := by
  let idMap := hashAtomIdMap1 canonHashTableDoRehashMultiId real.id
  let symMap := hashRehashSymMap throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded hashTableDoRehashMultiCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDoRehashMulti_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded hashTableDoRehashMultiCanonAtom
      hashTableDoRehashMulti_hints pl' :=
    Entails.trans hVenLive (doRehashMulti_pull_liveVeneers hMatch)
  let stackOf := doRehashMultiStackOf newStack deleteStack memsetStack bcmpStack
  let maxCallee := Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)
  have hStackLe : ∀ d ∈ hashTableDoRehashMulti_hints.callees, stackOf d.sym ≤ maxCallee := by
    intro d hd
    simp only [hashTableDoRehashMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    hashTableDoRehashMultiCanonAtom pl' ctx
    hashTableDoRehashMulti_ccTable hashTableDoRehashMulti_cc
    hashTableDoRehashMulti_hints hashTableDoRehashMulti_l1 envCtx
    maxCallee (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) doRehashMulti_noTls hCode' hVen'
    hashTableDoRehashMulti_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [hashTableDoRehashMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact doRehashMulti_pull_symAddr_std pl real.id throwBadArraySym "_Znwm" (by decide)
        simpa [doRehashMultiSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact doRehashMulti_pull_symAddr_std pl real.id throwBadArraySym "_ZdlPvm" (by decide)
        simpa [doRehashMultiSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" := by
          change pl'.symAddr "memset" + 0#64 = pl.symAddr "memset"
          rw [BitVec.add_zero]
          exact doRehashMulti_pull_symAddr_std pl real.id throwBadArraySym "memset" (by decide)
        simpa [doRehashMultiSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 3 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "bcmp" false) 0 = pl.symAddr "bcmp" := by
          change pl'.symAddr "bcmp" + 0#64 = pl.symAddr "bcmp"
          rw [BitVec.add_zero]
          exact doRehashMulti_pull_symAddr_std pl real.id throwBadArraySym "bcmp" (by decide)
        simpa [doRehashMultiSymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := hashTableDoRehashMulti_l2) (fnLo := hashTableDoRehashMulti_l1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers hashTableDoRehashMulti_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr hashTableDoRehashMultiCanonAtom.id = pl.atomAddr real.id :=
    doRehashMulti_pull_atomAddr pl real.id throwBadArraySym
  simpa only [hEntryEq, doRehashMulti_cc_eq, doRehashMulti_frame_eq] using hLo2

public theorem doRehashMulti_liveVeneers_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (dqRo : Dfrac)
    (thisPtr oldBucketsPtr oldBc : BitVec 64)
    (oldBuckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (targetBc : BitVec 64)
    (newStack deleteStack memsetStack bcmpStack : Nat)
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl)
    (hnew : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      { stackNeed := newStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (targetBc.toNat * 8)⌝ ∗ allocPre
        post := fun _ rb' =>
          let ptr := rb'.x0
          ⌜ptr ≠ 0#64 ∧ ptr.toNat + targetBc.toNat * 8 < 2 ^ 63⌝ ∗
          ptsToUninit ptr (targetBc.toNat * 8) ∗
          block ptr (targetBc.toNat * 8) ∗
          allocMid })
    (hdel : oldBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      { stackNeed := deleteStack
        pre := fun rb =>
          ⌜rb.x0 = oldBucketsPtr ∧ rb.x1 = BitVec.ofNat 64 (oldBc.toNat * 8) ∧
            oldBucketsPtr ≠ 0#64⌝ ∗
          ptsToUninit oldBucketsPtr (oldBc.toNat * 8) ∗
          block oldBucketsPtr (oldBc.toNat * 8) ∗
          (if targetBc = 0#64 then allocPre else allocMid)
        post := fun _ _ => allocPost })
    (hmemset : targetBc ≠ 0#64 → AbiCallOk onExit (pl.symAddr "memset") ctx
      { VerifiedLibraries.MuslRust.memsetUninitSpec with stackNeed := memsetStack })
    (hbcmp : targetBc ≠ 0#64 →
      ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "bcmp") ctx
          { VerifiedLibraries.MuslRust.bcmpSpec p1 p2 dq1 dq2 bs1 bs2 with stackNeed := bcmpStack }) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (CallSpec.ofAbiSpec
        (CallSig.c 2 0 (96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)) .sysv)
        { stackNeed := 96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)
          pre := fun rb =>
            ⌜rb.x0 = thisPtr ∧ rb.x1 = targetBc ∧
              thisPtr + 16#64 ≠ 0#64 ∧
              targetBc.toNat < 2 ^ 61 ∧
              HashConsistent HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
            ptsToU64 thisPtr .full oldBucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full oldBc ∗
            CxxBucketListAt block oldBucketsPtr oldBc oldBuckets ∗
            HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
            allocPre
          post := fun _ _ =>
            let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
            let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
            ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
              ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
                nodes'.Perm nodes ∧
                (EqualKeysContiguous HashNodeRo.key nodes →
                  EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
              ptsToU64 thisPtr .full newBucketsPtr ∗
              ptsToU64 (thisPtr + 8#64) .full targetBc ∗
              CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
              HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
              (if oldBc = 0#64 then allocAfterNew else allocPost) }) := by
  let entry := pl.atomAddr real.id
  let ext := doRehashMultiExt pl entry allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
  let stackOf := doRehashMultiStackOf newStack deleteStack memsetStack bcmpStack
  let sn := 96 + Nat.max (Nat.max newStack deleteStack) (Nat.max memsetStack bcmpStack)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    doRehashMultiExt_sound allocPre allocMid allocPost block oldBucketsPtr oldBc targetBc
      newStack deleteStack memsetStack bcmpStack hnew hdel hmemset hbcmp
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 4) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 4) .sysv hashTableDoRehashMulti_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact doRehashMulti_lower_liveVeneers envCtx newStack deleteStack memsetStack bcmpStack
      hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := sn)
    (fn := hashTableDoRehashMulti_l2)
    hExt doRehashMulti_cc0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.ofAbiSpec]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased doRehashMultiProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 4 0 a
      (fun rets => matchGprList 2 a fun _ => matchGprList 0 rets fun _ =>
        let nodes' := rehashDetOrderOn HashNodeRo.hash HashNodeRo.key targetBc nodes
        let allocAfterNew := if targetBc = 0#64 then allocPre else allocMid
        ∃ₛ (newBucketsPtr : BitVec 64) (newBuckets : List (BitVec 64)),
          ⌜HashBucketsWf targetBc (thisPtr + 16#64) newBuckets nodes' HashNodeRo.ptr HashNodeRo.hash ∧
            nodes'.Perm nodes ∧
            (EqualKeysContiguous HashNodeRo.key nodes →
              EqualKeysContiguous HashNodeRo.key nodes')⌝ ∗
          ptsToU64 thisPtr .full newBucketsPtr ∗
          ptsToU64 (thisPtr + 8#64) .full targetBc ∗
          CxxBucketListAt block newBucketsPtr targetBc newBuckets ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes' ∗
          (if oldBc = 0#64 then allocAfterNew else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hSentNz, htargetLt, hcons⟩ => ?_
  subst x0; subst x1
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact doRehashMulti_entry_wp allocPre allocMid allocPost block dqRo thisPtr oldBucketsPtr oldBc
    oldBuckets nodes targetBc hSentNz htargetLt hcons

end VerifiedLibraries.Libcxx.Hash
