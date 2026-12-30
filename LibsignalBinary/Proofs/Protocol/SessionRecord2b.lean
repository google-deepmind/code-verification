/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Address-Independent `Vec<u8>` Slice Serialization (`Protocol.SessionRecord2b`)

Proves address-independent `VecU8SlicePayloads` relocation across `realloc` and
`rawVecGrowOne24Cap_gt` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2b

open Arm64
open AtomSep (
  Dfrac SepProp Entails
  emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_nil
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left
  emp_sepConj sepConj_emp sepConj_mono_right
)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp pack_rustVecU8Src)

/-! ## 1. Address-Independent `Vec<u8>` Slice Serialization Across `realloc` -/

/-- Backing heap buffers of `vs` serialized into `24 * vs.length` header bytes `raw`, independent
of the slice's outer array address so `realloc` can move `raw` to any fresh `newPtr`. -/
@[expose] def VecU8SlicePayloads (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) : List (List (BitVec 8)) → List (BitVec 8) → SepProp
  | [], raw => ⌜raw = []⌝
  | v :: rest, raw =>
    ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ rawRest : List (BitVec 8),
      ⌜raw = (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
          leBytes64 (BitVec.ofNat 64 v.length)) ++ rawRest ∧
        rawRest.length = 24 * rest.length ∧
        v.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (if cap = 0 then emp
       else ptsTo bufPtr dq v ∗
         if dq = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
         else emp) ∗
      VecU8SlicePayloads block dq rest rawRest

theorem vecU8Slice_to_raw (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vs : List (List (BitVec 8))) (src : BitVec 64),
      src.toNat + 24 * vs.length ≤ 2 ^ 64 →
      RustVecU8SliceOwn block src dq vs ⊢
        ∃ₛ raw : List (BitVec 8),
          ⌜raw.length = 24 * vs.length⌝ ∗
          ptsTo src dq raw ∗
          VecU8SlicePayloads block dq vs raw
  | [], src, _ => by
    dsimp only [RustVecU8SliceOwn, VecU8SlicePayloads, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    change (emp : SepProp) ⊢ ⌜0 = 0⌝ ∗ ptsTo src dq [] ∗ ⌜([] : List (BitVec 8)) = []⌝
    rw [pure_eq_emp rfl, pure_eq_emp rfl, emp_sepConj, sepConj_emp, ptsTo_nil]
    exact Entails.rfl
  | v :: rest, src, hsrc => by
    dsimp only [RustVecU8SliceOwn, VecU8SlicePayloads]
    have hrest : (src + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 := by
      by_cases hr0 : rest = []
      · subst hr0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact Nat.le_of_lt (src + 24#64).isLt
      · have hr_pos : 1 ≤ rest.length := Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hr0)
        simp only [List.length_cons] at hsrc
        rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have ih := vecU8Slice_to_raw block dq rest (src + 24#64) hrest
    sep_rw [ih]; dsimp only [RustVecU8Own]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun rawRest => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun bufPtr => ?_
    have hp : ((⌜rawRest.length = 24 * rest.length⌝ ∗ ptsTo (src + 24#64) dq rawRest ∗
          VecU8SlicePayloads block dq rest rawRest) ∗
        (⌜src.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗
        ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 v.length) ∗
        if cap = 0 then emp
        else ptsTo bufPtr dq v ∗
          if dq = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
          else emp)) =
        (⌜src.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ⌜rawRest.length = 24 * rest.length⌝ ∗
          ((ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗
              ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 v.length) ∗
              ptsTo (src + 24#64) dq rawRest) ∗
            (if cap = 0 then emp
             else ptsTo bufPtr dq v ∗
               if dq = .full then
                 ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
               else emp) ∗
            VecU8SlicePayloads block dq rest rawRest)) := by sep_perm
    rw [hp]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ =>
      pure_sepConj_elim_left fun hraw_len => ?_
    let hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
      leBytes64 (BitVec.ofNat 64 v.length)
    have hhdr_len : hdr24.length = 24 := by simp [hdr24]
    have ha1 := (ptsTo_append (addr := src) (dq := dq)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := leBytes64 bufPtr) (by simp)).symm
    have ha2 := (ptsTo_append (addr := src) (dq := dq)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)
      (bs2 := leBytes64 (BitVec.ofNat 64 v.length)) (by simp)).symm
    have ha3 := (ptsTo_append (addr := src) (dq := dq) (bs1 := hdr24) (bs2 := rawRest)
      (by simp only [List.length_cons] at hsrc; omega)).symm
    simp only [AtomSep.length_leBytes64, List.length_append, Nat.reduceAdd, hhdr_len] at ha1 ha2 ha3
    have hlen_cons : (hdr24 ++ rawRest).length = 24 * (v :: rest).length := by
      rw [List.length_append, List.length_cons, hhdr_len, hraw_len]; omega
    refine Entails.trans ?_ (sepExists_intro _ (hdr24 ++ rawRest))
    rw [pure_eq_emp hlen_cons, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro (fun c => ∃ₛ b, ∃ₛ r, _) cap))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro (fun b => ∃ₛ r, _) bufPtr))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ rawRest))
    have hp2 : hdr24 ++ rawRest =
        leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
          leBytes64 (BitVec.ofNat 64 v.length) ++ rawRest ∧
        rawRest.length = 24 * rest.length ∧
        v.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
      ⟨rfl, hraw_len, hle, hc63, hne, hbnd⟩
    rw [pure_eq_emp hp2, emp_sepConj, ← ha3]
    dsimp only [hdr24]; rw [← ha2, ← ha1]
    sep_frame

theorem vecU8Slice_of_raw (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vs : List (List (BitVec 8))) (dst : BitVec 64) (raw : List (BitVec 8)),
      dst.toNat + 24 * vs.length ≤ 2 ^ 64 →
      (ptsTo dst dq raw ∗ VecU8SlicePayloads block dq vs raw) ⊢
        RustVecU8SliceOwn block dst dq vs
  | [], dst, raw, _ => by
    dsimp only [VecU8SlicePayloads, RustVecU8SliceOwn]
    have hp : (ptsTo dst dq raw ∗ ⌜raw = []⌝) = (⌜raw = []⌝ ∗ ptsTo dst dq raw) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hr => ?_; subst hr; rw [ptsTo_nil]; exact Entails.rfl
  | v :: rest, dst, raw, hdst => by
    dsimp only [VecU8SlicePayloads, RustVecU8SliceOwn]
    rw [sepExists_sepConj_right]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun bufPtr => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun rawRest => ?_
    have hp : (ptsTo dst dq raw ∗
        ⌜raw = (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
            leBytes64 (BitVec.ofNat 64 v.length)) ++ rawRest ∧
          rawRest.length = 24 * rest.length ∧
          v.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq v ∗
           if dq = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
           else emp) ∗
        VecU8SlicePayloads block dq rest rawRest) =
        (⌜raw = (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++
            leBytes64 (BitVec.ofNat 64 v.length)) ++ rawRest ∧
          rawRest.length = 24 * rest.length ∧
          v.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsTo dst dq raw ∗
          (if cap = 0 then emp
           else ptsTo bufPtr dq v ∗
             if dq = .full then
               ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap
             else emp) ∗
          VecU8SlicePayloads block dq rest rawRest) := by sep_perm
    rw [hp]
    refine pure_sepConj_elim_left fun ⟨hraw_eq, hraw_len, hle, hc63, hne, hbnd⟩ => ?_
    subst hraw_eq
    have hdst24 : dst.toNat + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at hdst; omega
    have hrest : (dst + 24#64).toNat + 24 * rest.length ≤ 2 ^ 64 := by
      by_cases hr0 : rest = []
      · subst hr0; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact Nat.le_of_lt (dst + 24#64).isLt
      · have hr_pos : 1 ≤ rest.length := Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hr0)
        simp only [List.length_cons] at hdst
        rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have ha3 := ptsTo_append (addr := dst) (dq := dq)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 v.length))
      (bs2 := rawRest) (by simp [hraw_len]; simp only [List.length_cons] at hdst; omega)
    have ha2 := ptsTo_append (addr := dst) (dq := dq)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr)
      (bs2 := leBytes64 (BitVec.ofNat 64 v.length)) (by simp)
    have ha1 := ptsTo_append (addr := dst) (dq := dq)
      (bs1 := leBytes64 (BitVec.ofNat 64 cap)) (bs2 := leBytes64 bufPtr) (by simp)
    simp only [AtomSep.length_leBytes64, List.length_append, Nat.reduceAdd] at ha1 ha2 ha3
    rw [ha3, ha2, ha1]
    have hpack_v := pack_rustVecU8Src (block := block) (ptr := dst) (bufPtr := bufPtr)
      (dq := dq) (cap := cap) (bs := v) ⟨hdst24, hle, hc63, hne, hbnd⟩
    have ih := vecU8Slice_of_raw block dq rest (dst + 24#64) rawRest hrest
    sep_rw [hpack_v]; sep_rw [ih]; sep_frame

theorem rawVecGrowOne24Cap_gt {oldCap : Nat} (hle : oldCap ≤ 39) :
    oldCap < rawVecGrowOne24Cap oldCap ∧
    rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧
    24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 := by
  match oldCap with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37
  | 38 | 39 => decide
  | n + 40 => omega

end LibsignalBinary.Proofs.Protocol.SessionRecord2b
