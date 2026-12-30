/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes
import VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
import VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
import VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
import VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
import VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
import VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp

/-!
# ProofLib V5 Tier-0 (`MidProg`) Proofs for `basic_string<char>` Constructors & C-String Assign

Proves complete placement-generic `AbiCallOk` theorems (0 TCB, zero `sorry`, zero `bv_decide`) on
ProofLib V5 Tier 0 (`MidProg`) against the generated L2 CFGs for all 6 `string.cpp` atoms in
`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor`:
1. `std_1_basic_string_init_copy_ctor_externalAtom` (`initCopyCtorExt_l2`)
2. `string_std_1_basic_string_basic_string_s46Atom` (`copyCtor_l2`)
3. `string_std_1_basic_string_basic_string_s48Atom` (`copyCtorAlt_l2 = copyCtor_l2`)
4. `string_std_1_basic_string_init_s3Atom` (`initPtrLen_l2`)
5. `string_std_1_basic_string_assign_s49Atom` (`assignCstr_l2`)
6. `std_1_basic_string_assign_externalAtom` (`assignExternal_l2`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
open VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
open VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
open VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp

/-! ## 1. Internal Arithmetic, Veneer, & Separation-Logic Helpers -/

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem pure_sep_assoc_elim {φ : Prop} {P R Q : SepProp}
    (h : φ → (P ∗ R) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem pure_sep_mid_elim {φ : Prop} {A P R Q : SepProp}
    (h : φ → (A ∗ P ∗ R) ⊢ Q) : (A ∗ (⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Q := ⌜φ⌝ ∗ (A ∗ P ∗ R)) (by sep_perm) (pure_sepConj_elim_left h)

private theorem ptsTo_va_extract {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ USER_VA_LIMIT → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsTo_va_bound hne))) ?_
  exact pure_sep_assoc_elim h

private theorem ptsTo_len_64_extract {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp}
    (h : addr.toNat + bs.length ≤ 2 ^ 64 → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  by_cases hnil : bs = []
  · refine h ?_
    have : bs.length = 0 := by simp [hnil]
    have hlt := BitVec.isLt addr; omega
  · exact ptsTo_va_extract hnil (fun hva => h (user_va_le_2_64 hva))

private theorem ptsToUninit_va_extract {addr : BitVec 64} {n : Nat} {R Q : SepProp}
    (hpos : 0 < n)
    (h : addr.toNat + n ≤ USER_VA_LIMIT → (ptsToUninit addr n ∗ R) ⊢ Q) :
    (ptsToUninit addr n ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsToUninit_va_bound hpos))) ?_
  exact pure_sep_assoc_elim h

private theorem atomVeneersLoaded_of_single_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hRel : atom.relocs.all (fun r => r.offset == off) = true := by decide)
    (hven : pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      have hEq : r.offset = off := beq_iff_eq.mp (List.all_eq_true.mp hRel r hr)
      rw [hEq]; exact hven
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem atomVeneersLoaded_of_pair_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off1 off2 : Nat)
    (hRel : atom.relocs.all (fun r => r.offset == off1 || r.offset == off2) = true := by decide)
    (hven1 : pl.veneerAt atom.id off1 = none) (hven2 : pl.veneerAt atom.id off2 = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      have hOr : r.offset = off1 ∨ r.offset = off2 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hRel r hr
      rcases hOr with h1 | h2
      · rw [h1]; exact hven1
      · rw [h2]; exact hven2
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem atomLiveVeneersLoaded_of_pair_none {ctx : SepProp}
    (atom : CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (off1 off2 : Nat)
    (hRel : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == off1 || r.offset == off2
        else true
      else true) = true := by decide)
    (hven1 : pl.veneerAt atom.id off1 = none) (hven2 : pl.veneerAt atom.id off2 = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded atom hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr hKind hLive => by
      have hAll := List.all_eq_true.mp hRel r hr
      have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hKind with h | h <;> simp [h]
      have hl : hints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
        rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
        exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
      rcases hAll with h1 | h2
      · rw [h1]; exact hven1
      · rw [h2]; exact hven2
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem abiCallOk_memmoveUninit_of_memmove {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs)) :
    AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [memmoveUninitSpec, memcpyUninitSpec]
  refine Reaches.mono_pre (P' := ⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hlen, hd, hs⟩ => ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdstLen => ?_
  have hCall := hmemmove dstBs rb 0 hsp (Nat.le_refl 0)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
  · dsimp only [memmoveSpec, memcpySpec]
    refine Entails.trans (Q := (ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) (by sep_perm) ?_
    refine Entails.trans (Q := (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) ?_ (by sep_perm)
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hdstLen, hlen, hd, hs⟩ (Entails.refl _))
  · intro pc'
    dsimp only [memmoveSpec, memcpySpec]
    exact Entails.refl _

private theorem alignAllocSize_bv_eq {n : BitVec 64}
    (hsmall : n.toNat + 9 < 2 ^ 64) :
    (if ((n &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true then 0x1a#64
     else (n &&& 0xfffffffffffffff8#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignAllocSize n.toNat) := by
  have hmask : (n &&& 0xfffffffffffffff8#64).toNat = (n.toNat / 8) * 8 := by
    have h2 : n &&& 0xfffffffffffffff8#64 = (n >>> 3) <<< 3 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases hlt : i < 3
      · have hbi : (0xfffffffffffffff8#64).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        simp only [hbi, Bool.and_false, hlt, decide_true, Bool.not_true, Bool.false_and]
      · have hbit : (0xfffffffffffffff8#64).getLsbD i = true := by
          have hnot : (0xfffffffffffffff8#64) = ~~~(7#64) := by decide
          have h7 : (7#64).getLsbD i = false := by
            simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
            have hp : 8 ≤ 2 ^ i := by
              calc 8 = 2 ^ 3 := rfl
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.testBit_lt_two_pow (by omega)
          rw [hnot, BitVec.getLsbD_not, h7]
          simp [hi]
        simp [hbit, show ¬(i < 3) by omega, show 3 + (i - 3) = i by omega, hi]
    rw [h2]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have hdiv : n.toNat / 2 ^ 3 * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
  have hadd : ((n &&& 0xfffffffffffffff8#64) + 8#64).toNat = Pure.alignUp8 (n.toNat + 1) := by
    simp only [BitVec.toNat_add, hmask, BitVec.toNat_ofNat, Pure.alignUp8]
    have hlt : n.toNat / 8 * 8 + 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  unfold Pure.alignAllocSize
  by_cases h24 : Pure.alignUp8 (n.toNat + 1) = 24
  · have hEq : ((n &&& 0xfffffffffffffff8#64) + 8#64) = 0x18#64 :=
      BitVec.eq_of_toNat_eq (by rw [hadd, h24]; rfl)
    simp [hEq, h24]
  · have hNe : ((n &&& 0xfffffffffffffff8#64) + 8#64) ≠ 0x18#64 := by
      intro hEq
      have := congrArg BitVec.toNat hEq
      rw [hadd] at this
      exact h24 this
    have hBeq : (((n &&& 0xfffffffffffffff8#64) + 8#64) == 0x18#64) = false := beq_false_of_ne hNe
    simp only [hBeq, h24, ↓reduceIte, Bool.false_eq_true]
    apply BitVec.eq_of_toNat_eq
    rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hadd]; exact BitVec.isLt _)]

private theorem sso_lsl1_byte {n : BitVec 64} (_hle : n.toNat ≤ 22) :
    ((n.truncate 32) <<< 1).truncate 8 = BitVec.ofNat 8 (n.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

private theorem uninit24_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega)

private theorem uninit24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  rw [h1, h2]

private theorem uninit24_split_sso (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := n + 1) (n := 22 - n) (by omega)
  have h23 : n + 1 + (22 - n) = 23 := by omega
  have haddr : p + 1#64 + BitVec.ofNat 64 (n + 1) = p + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [h23, haddr] at h2
  rw [h1, h2]

private theorem uninit24_split_sso_init (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) n ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have hbase := uninit24_split_sso p hn
  have hmid := ptsToUninit_add (addr := p + 1#64) (m := n) (n := 1) (by omega)
  have haddr : p + 1#64 + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (n + 1) := by bv_omega
  rw [haddr] at hmid
  rw [hbase, hmid]
  simp only [sepConj_assoc]

private theorem uninit_cap_split_copy (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p (len + 1) ∗ ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h := ptsToUninit_add (addr := p) (m := len + 1) (n := cap - (len + 1)) (by omega)
  rwa [show len + 1 + (cap - (len + 1)) = cap by omega] at h

private theorem uninit_cap_split_init (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have hbase := uninit_cap_split_copy p hle h64
  have hmid := ptsToUninit_add (addr := p) (m := len) (n := 1) (by omega)
  rw [hbase, hmid, sepConj_assoc]

private def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoBytes24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoBytes24 bs slack).length = 24 := by
  simp only [ssoBytes24, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem sso_bytes24_eq_parts {p : BitVec 64} {dq : Dfrac}
    {bs slack : List (BitVec 8)} (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo p dq (ssoBytes24 bs slack) =
      (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (p + 1#64) dq bs ∗
       ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
       ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) := by
  have h1 := ptsTo_append (addr := p) (dq := dq)
    (bs1 := [BitVec.ofNat 8 (bs.length * 2)]) (bs2 := bs ++ [0#8] ++ slack) (by simp; omega)
  have h2 := ptsTo_append (addr := p + 1#64) (dq := dq)
    (bs1 := bs) (bs2 := [0#8] ++ slack) (by simp; omega)
  have h3 := ptsTo_append (addr := p + BitVec.ofNat 64 (bs.length + 1)) (dq := dq)
    (bs1 := [0#8]) (bs2 := slack) (by simp; omega)
  have ha1 : p + 1#64 + BitVec.ofNat 64 bs.length = p + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have ha2 : p + BitVec.ofNat 64 (bs.length + 1) + 1#64 = p + BitVec.ofNat 64 (bs.length + 2) := by bv_omega
  have hlist : ssoBytes24 bs slack = [BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ ([0#8] ++ slack)) := by
    simp [ssoBytes24, List.append_assoc]
  rw [hlist]
  have h1' : ptsTo p dq ([BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ ([0#8] ++ slack))) =
      (ptsTo p dq [BitVec.ofNat 8 (bs.length * 2)] ∗ ptsTo (p + 1#64) dq (bs ++ ([0#8] ++ slack))) := by
    simpa [List.append_assoc] using h1
  have h2' : ptsTo (p + 1#64) dq (bs ++ ([0#8] ++ slack)) =
      (ptsTo (p + 1#64) dq bs ∗ ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq ([0#8] ++ slack)) := by
    simpa [ha1] using h2
  have h3' : ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq ([0#8] ++ slack) =
      (ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq [0#8] ∗ ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) := by
    simpa [ha2] using h3
  rw [h1', h2', h3']
  simp only [ptsToU8]

private theorem sso_tag_bit0_false {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64 != 0#64) = false := by
  have hzero : (BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have : (n * 2) % 256 % 2 ^ 64 = n * 2 := by omega
    rw [this, Nat.and_one_is_mod]
    omega
  simp [hzero]

private theorem long_tag_bit0_true (cap : Nat) :
    (((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64 &&& 1#64 != 0#64) = true := by
  have hone : ((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64 &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or]
    cases i with
    | zero => simp
    | succ k =>
        have h1 : (1#64).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_succ]
          simp
        simp [h1]
  rw [hone]
  decide

/-! ## 2. Shared Cost & Copy-RO Definitions (Definitionally Equal to `Runtime/StringCtor.lean`) -/

public section

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitPhysCost`). -/
@[expose] def v5StringInitPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitSlotsCost`). -/
@[expose] def v5StringInitSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`
    (definitionally equal to `LibcxxStringCopyRoAt`). -/
@[expose] def V5StringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

end -- public section

/-! ## 3. Shared External Callee Pre/Post Adapters -/

private def cxxNewPreFn (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → SepProp
  | [sz] =>
      let req := max sz.toNat 1
      ⌜req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private def cxxNewPostFn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz], [ptr] =>
      let req := max sz.toNat 1
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost req)
           (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
  | _, _ => ⌜False⌝

private def memmoveVoidPreFn (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
      ⌜srcBs.length = len.toNat ∧
        dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len.toNat ∗
      ptsTo src dq srcBs
  | _ => ⌜False⌝

private def memmoveVoidPostFn (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
  | _, _ => ⌜False⌝

/-! ## 4. `initCopyCtorExt_l2` (`__init_copy_ctor_external`) V5 Proof -/

public theorem v5_init_copy_ctor_external_exact_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
           else ∃ₛ dataPtr : BitVec 64,
             LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
          ptsTo rb.x1 dq (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } := by
  have hmemU := abiCallOk_memmoveUninit_of_memmove hmemmove
  let callees : List (Arm64ExtCallee onExit ctx initCopyCtorExt_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "_Znwm")
        (cxxNewPreFn heap physAvail slotsAvail)
        (cxxNewPostFn heap block physAvail slotsAvail)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hnew,
      Arm64ExtCallee.ofAbiCallOk 1 2 3 0 (pl.symAddr "memmove")
        (memmoveVoidPreFn dq (bs ++ [0#8]))
        (memmoveVoidPostFn dq (bs ++ [0#8]))
        (fun _ => Entails.refl _)
        (fun rb rb' => by
          change (ptsTo rb.x0 .full (bs ++ [0#8]) ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            (ptsTo rb.x0 .full (bs ++ [0#8]) ∗ ptsTo rb.x1 dq (bs ++ [0#8]))
          exact sepConj_mono_right _ (sepConj_elim_left _ _))
        hmemU ]
  refine abiCallOk_of_midFn_ext 2 0 3 0 initCopyCtorExt_l2 callees (48 + newStack)
    (fun
      | [dst, src, len] =>
          ⌜bs.length = len.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [] =>
          (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt dst bs
           else ∃ₛ dataPtr : BitVec 64,
             LibcxxStringLongAt block dst bs (Pure.alignAllocSize bs.length) dataPtr) ∗
          ptsTo src dq (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls =>
      initCopyCtorExt_lowerSoundWith_liveVeneers onExit pl ctx envCtx newStack
        (Arm64ExtCallee.stackOf 2 (48 + newStack) callees ·.sym) hcode
        (atomLiveVeneersLoaded_of_pair_none _ initCopyCtorExt_hints pl 0x50 0x74 (by decide) hvenNew hvenMemmove)
        (by
          intro d hd
          simp only [initCopyCtorExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
              cxxNewNonOomSpec, memmoveUninitSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [initCopyCtorExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase])))
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src, len], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left fun ⟨hlen, hmax, hphys, hslots⟩ => ?_
          have hge := Pure.alignAllocSize_ge bs.length
          have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
          have hlen_small : len.toNat + 9 < 2 ^ 64 := by omega
          refine ptsToUninit_va_extract (by omega) fun hdst_va => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo src dq (bs ++ [0#8]) ∗
              (ptsToUninit dst 24 ∗ heap physAvail slotsAvail))
            (ptsTo_va_extract (by simp) fun hsrc_va => ?_)
          simp only [List.length_append, List.length_cons, List.length_nil] at hsrc_va
          have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
          have hsrc_64 : src.toNat + (bs.length + 1) ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
          have hLen1Nat : (len + 1#64).toNat = bs.length + 1 := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, hlen,
              Nat.mod_eq_of_lt (show len.toNat + 1 < 2 ^ 64 by omega)]
          prog_inline
          intro ab _
          prog_steps_block
          prog_branch
          · exfalso
            rename_i hOvf
            have : 2 ^ 64 ≤ len.toNat + 9 := of_decide_eq_true hOvf
            omega
          · prog_steps_block
            prog_branch
            · -- Long path (`22 < bs.length`)
              rename_i hCmp
              have hgt : Pure.SSO_MAX_LEN < bs.length := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                have : 22 < len.toNat := of_decide_eq_true hCmp
                unfold Pure.SSO_MAX_LEN; omega
              have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
              have hcap_ge : bs.length + 1 ≤ Pure.alignAllocSize bs.length := hge
              have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
              have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hgt
              have hcap_lt64 : Pure.alignAllocSize bs.length < 2 ^ 64 := by omega
              have hphys' : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail := by
                simpa [v5StringInitPhysCost, hnotle] using hphys
              have hslots' : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail := by
                simpa [v5StringInitSlotsCost, hnotle] using hslots
              have hCapEq :
                  (if ((len &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true
                    then 0x1a#64
                    else (len &&& 0xfffffffffffffff8#64) + 8#64) =
                    BitVec.ofNat 64 (Pure.alignAllocSize bs.length) := by
                rw [hlen]; exact alignAllocSize_bv_eq hlen_small
              have hCapToNat : (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat =
                  Pure.alignAllocSize bs.length := by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
              prog_steps_block
              prog_ext_call! => dataPtr
              · simp only [hCapEq, hCapToNat,
                  show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                exact ⟨hmax, hphys', hslots'⟩
              · simp only [hCapEq, hCapToNat,
                  show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                refine pure_sep_assoc_elim fun ⟨hdNe, _hdAl, hdVa, hd64⟩ => ?_
                rw [uninit24_split_8_8_8 dst, uninit_cap_split_copy dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
                prog_steps
                rw [← hLen1Nat]
                prog_ext_call! => _
                · rw [hLen1Nat]; exact ⟨by simp, by omega, hsrc_64⟩
                · dsimp only [matchGprList]
                  rw [hLen1Nat]
                  simp only [hnotle, ↓reduceIte, v5StringInitPhysCost, v5StringInitSlotsCost]
                  have hLenBv : len = BitVec.ofNat 64 bs.length := by
                    apply BitVec.eq_of_toNat_eq; simp [hlen]
                  rw [hLenBv]
                  have hLong := libcxxStringLongAt_of_alloc (block := block) (strPtr := dst)
                    (bs := bs) (cap := Pure.alignAllocSize bs.length) (dataPtr := dataPtr)
                    hcap_even (by omega) (by omega) hdNe hdVa
                  refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                      ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (dst + 16#64) .full dataPtr ∗
                      ptsTo dataPtr .full (bs ++ [0#8]) ∗
                      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                        (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                      block dataPtr (Pure.alignAllocSize bs.length)) ∗
                      (ptsTo src dq (bs ++ [0#8]) ∗
                       heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                            (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))))
                    (by simp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm) ?_
                  exact Entails.trans (sepConj_mono_left _ (Entails.trans hLong (sepExists_intro _ dataPtr)))
                    (by sep_perm)
            · -- SSO path (`bs.length ≤ 22`)
              rename_i hCmp
              have hsso : bs.length ≤ Pure.SSO_MAX_LEN := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                unfold Pure.SSO_MAX_LEN
                have : ¬(22 < len.toNat) := fun h => hCmp (decide_eq_true h)
                omega
              have hsso22 : bs.length ≤ 22 := hsso
              have hHdrByte : ((len.truncate 32) <<< 1).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
                rw [hlen]; exact sso_lsl1_byte (by omega)
              have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dst.toNat + 1 < 2 ^ 64 by omega)]
              rw [uninit24_split_sso dst hsso22]
              prog_steps
              rw [← hLen1Nat]
              prog_ext_call! => _
              · rw [hLen1Nat]; exact ⟨by simp, by rw [hDst1Nat]; omega, hsrc_64⟩
              · dsimp only [matchGprList]
                simp only [hsso, ↓reduceIte, ↓reduceDIte, v5StringInitPhysCost, v5StringInitSlotsCost, Nat.sub_zero,
                  Val.encodeLE, Val.asInt, hHdrByte]
                have happ := ptsTo_append (addr := dst + 1#64) (dq := .full)
                  (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
                have ha : dst + 1#64 + BitVec.ofNat 64 bs.length = dst + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
                rw [ha] at happ
                rw [happ]
                unfold LibcxxStringSsoAt ptsToU8
                exact Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ _)
                  (pure_sepConj_intro_left hsso22 (Entails.refl _)) (by sep_perm))
    (hStack := by dsimp; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

/-! ## 5. `copyCtor_l2` (`s46` & `s48` Copy Constructors) V5 Proofs -/

private theorem copyCtorAlt_l2_eq : copyCtorAlt_l2 = copyCtor_l2 := by
  unfold copyCtorAlt_l2 copyCtor_l2
  rw [show copyCtorAlt_l1 = copyCtor_l1 by decide]

private def copyCtorInitPreFn
    (heap : Nat → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
      ⌜bs.length = len.toNat ∧
        Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        v5StringInitPhysCost bs.length ≤ physAvail ∧
        v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
      ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def copyCtorInitPostFn
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [] =>
      LibcxxStringAt block dst bs ∗ ptsTo src dq (bs ++ [0#8]) ∗
      heap (physAvail - v5StringInitPhysCost bs.length)
           (slotsAvail - v5StringInitSlotsCost bs.length)
  | _, _ => ⌜False⌝

private def copyCtorProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := copyCtor_l2, cc := 0 }

private theorem copyCtor_sso_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {dq : Dfrac} {bs slack : List (BitVec 8)} {dst src : BitVec 64} {Q : SepProp}
    (hslack : slack.length = 22 - bs.length)
    (hPost : bs.length ≤ 22 →
      (LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src dq bs ∗
        ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ⊢ |==> Q) :
    (ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src dq bs ∗
      ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ⊢
      wpProgCall arm64V4Arch .erased copyCtorProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 1 0 [.int .w64 dst, .int .w64 src]
        (fun rets => matchGprList 0 rets fun _ => Q) := by
  unfold LibcxxStringSsoRoAt
  refine pure_sep_mid_elim fun hlen => ?_
  have h24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have hsrc24 := sso_bytes24_eq_parts (p := src) (dq := dq) hlen hslack
  have hF := sso_tag_bit0_false hlen
  refine wpProgCall_enter (A := arm64V4Arch) (P := copyCtorProg)
    (mf := { fn := copyCtor_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change (ptsToUninit dst 24 ∗
      (ptsToU8 src dq (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (src + 1#64) dq bs ∗
       ptsToU8 (src + BitVec.ofNat 64 (bs.length + 1)) dq 0#8) ∗
      ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  prog_branch
  let w2 : BitVec 64 := AsmCore.word64OfBytesLE (ssoBytes24 bs slack) 16
  let q0 : BitVec 128 := AsmCore.word128OfBytesLE (ssoBytes24 bs slack) 0
  have hw2 : AtomSep.Pure.readSlice (ssoBytes24 bs slack) 16 8 = Arm64.leBytes64 w2 :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
  have hq0 : AtomSep.Pure.readSlice (ssoBytes24 bs slack) 0 16 = AsmCore.leBytes128 q0 :=
    (AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by omega)).symm
  have hcat : AsmCore.leBytes128 q0 ++ Arm64.leBytes64 w2 = ssoBytes24 bs slack := by
    rw [← hq0, ← hw2]
    simp only [AtomSep.Pure.readSlice, List.drop_zero]
    have hdrop : ((ssoBytes24 bs slack).drop 16).take 8 = (ssoBytes24 bs slack).drop 16 :=
      List.take_of_length_le (by simp [h24])
    rw [hdrop, List.take_append_drop]
  have hlen16 : (AsmCore.leBytes128 q0).length = 16 := AtomSep.Pure.leBytes128_length q0
  have hsrcSplit : (ptsTo src dq (AsmCore.leBytes128 q0) ∗ ptsToU64 (src + 16#64) dq w2) =
      ptsTo src dq (ssoBytes24 bs slack) := by
    have happ := ptsTo_append (addr := src) (dq := dq)
      (bs1 := AsmCore.leBytes128 q0) (bs2 := Arm64.leBytes64 w2)
      (by rw [hlen16, AtomSep.Pure.leBytes64_length]; omega)
    rw [hlen16, hcat] at happ
    exact happ.symm
  have hdst24 : (ptsTo dst .full (AsmCore.leBytes128 q0) ∗ ptsToU64 (dst + 16#64) .full w2) =
      ptsTo dst .full (ssoBytes24 bs slack) := by
    have happ := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := AsmCore.leBytes128 q0) (bs2 := Arm64.leBytes64 w2)
      (by rw [hlen16, AtomSep.Pure.leBytes64_length]; omega)
    rw [hlen16, hcat] at happ
    exact happ.symm
  refine Entails.trans (Q := ptsTo src dq (AsmCore.leBytes128 q0) ∗ ptsToU64 (src + 16#64) dq w2 ∗
      ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 8)
    (by
      rw [uninit24_split_16_8 dst]
      conv => rhs; rw [← sepConj_assoc, hsrcSplit, hsrc24]
      sep_perm) ?_
  prog_steps
  dsimp only [matchGprList, midAllocaRes]
  change _ ⊢ |==> (emp ∗ Q)
  rw [emp_sepConj]
  have hdec128 :
      (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 (AsmCore.leBytes128 q0)))).as128 = q0 := by
    simp only [List.drop_zero, MemW.bytes, List.take_of_length_le (Nat.le_of_eq hlen16),
      Val.decodeLE, Val.as128]
    exact AtomSep.Pure.word128OfBytesLE_leBytes128 q0
  have hdstParts := sso_bytes24_eq_parts (p := dst) (dq := .full) hlen hslack
  refine Entails.trans (Q := ptsTo dst .full (ssoBytes24 bs slack) ∗
      ptsTo src dq (ssoBytes24 bs slack))
    (by rw [← hdst24, ← hsrcSplit]; simp only [ptsToU64, Val.encodeLE, Val.as64, hdec128]; sep_perm) ?_
  rw [hdstParts, hsrc24]
  refine Entails.trans (Q := ptsTo (dst + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
      (ptsToU8 dst .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (dst + 1#64) .full bs ∗
       ptsToU8 (dst + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToU8 src dq (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (src + 1#64) dq bs ∗
       ptsToU8 (src + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
       ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ slack)) ?_
  rw [hslack]
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
  refine Entails.trans ?_ (hPost hlen)
  unfold LibcxxStringSsoAt LibcxxStringSsoRoAt
  exact Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ ⌜bs.length ≤ 22⌝ ∗ _)
    (pure_sepConj_intro_left hlen (pure_sepConj_intro_left hlen (Entails.refl _))) (by sep_perm)

private theorem copyCtor_long_wp
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail cap : Nat}
    {dst src dataPtr : BitVec 64}
    (hInit : arm64V4Arch.hasCall ext 0 1
      (mkV4GprSpec 1 3 0
        (copyCtorInitPreFn heap dq bs physAvail slotsAvail)
        (copyCtorInitPostFn heap block dq bs physAvail slotsAvail)))
    (hmax : Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : v5StringInitPhysCost bs.length ≤ physAvail)
    (hslots : v5StringInitSlotsCost bs.length ≤ slotsAvail) :
    (ptsToUninit dst 24 ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
      heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased copyCtorProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 1 0 [.int .w64 dst, .int .w64 src]
        (fun rets => matchGprList 0 rets fun _ =>
          LibcxxStringAt block dst bs ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length)) := by
  unfold LibcxxStringLongRoAt
  refine pure_sep_mid_elim fun ⟨heven, hcap24, hlenCap, hdNe, hdVa⟩ => ?_
  have hlen_lt64 : bs.length < 2 ^ 64 := by
    have := user_va_le_2_64 hdVa; omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64]
  have hT := long_tag_bit0_true cap
  prog_inline
  intro ab _
  prog_steps_block
  prog_branch
  prog_steps
  prog_ext_call! hInit => _
  dsimp only [matchGprList]
  exact Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
      dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _)
    (pure_sepConj_intro_left ⟨heven, hcap24, hlenCap, hdNe, hdVa⟩ (Entails.refl _)) (by sep_perm)

private theorem copyCtor_ro_of_lower
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) })
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (fun s => if s == 0 then
        pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
        else entryAddr) →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = copyCtor_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        copyCtor_ccTable.lookup cId = some c →
        callConvToCallSig? c (newStack + 48) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (envCtx.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit entryAddr ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (newStack + 48) .sysv copyCtor_l2) :
    AbiCallOk onExit entryAddr ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ V5StringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ V5StringCopyRoAt rb.x1 dq bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } := by
  let initSym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
  let symAddr : SymId → BitVec 64 := fun s => if s == 0 then pl.symAddr initSym else entryAddr
  let stackOf : SymId → Nat := fun _ => newStack + 48
  let initV4Spec := mkV4GprSpec 1 3 0
    (copyCtorInitPreFn heap dq bs physAvail slotsAvail)
    (copyCtorInitPostFn heap block dq bs physAvail slotsAvail)
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty symAddr copyCtor_ccTable) 0 1 initV4Spec
  have hLookup0 : copyCtor_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hLookup1 : copyCtor_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 1) .sysv =
      some (.c 2 0 (newStack + 48) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr copyCtor_ccTable stackOf)
      hLookup1 (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hinit
  have hLower' : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 1) .sysv copyCtor_l2 := by
    intro envCtx hS hI hC hEnvCalls
    exact hLower envCtx hS hI hC (fun s cId c sig sp hLk hSig hCall => by
      rw [hS]; exact hEnvCalls s cId c sig sp hLk hSig hCall)
  let topSpec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun
        | [dst, src] =>
            ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              v5StringInitPhysCost bs.length ≤ physAvail ∧
              v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
            ptsToUninit dst 24 ∗ V5StringCopyRoAt src dq bs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun args _ =>
        match args with
        | [dst, src] =>
            LibcxxStringAt block dst bs ∗ V5StringCopyRoAt src dq bs ∗
            heap (physAvail - v5StringInitPhysCost bs.length)
                 (slotsAvail - v5StringInitSlotsCost bs.length)
        | _ => ⌜False⌝)
  refine abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (fn := copyCtor_l2)
    (spec := topSpec) hExt hLookup0 hSig0 hLower' fun args => ?_
  dsimp only [topSpec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased copyCtorProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          match xs with
          | [dst, src] =>
              LibcxxStringAt block dst bs ∗ V5StringCopyRoAt src dq bs ∗
              heap (physAvail - v5StringInitPhysCost bs.length)
                   (slotsAvail - v5StringInitSlotsCost bs.length)
          | _ => ⌜False⌝))
    fun dst src => ?_
  dsimp only [matchGprList]
  refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
  unfold V5StringCopyRoAt
  refine Entails.trans (Q := ((∃ₛ slack : List (BitVec 8),
      ⌜slack.length = 22 - bs.length⌝ ∗ LibcxxStringSsoRoAt src dq bs ∗
      ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongRoAt src dq bs cap dataPtr)) ∗
      (ptsToUninit dst 24 ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]; refine sepExists_elim fun slack => ?_
    refine pure_sep_assoc_elim fun hslack => ?_
    have hSso := copyCtor_sso_wp (onExit := onExit) (ext := ext) (dq := dq)
      (bs := bs) (slack := slack) (dst := dst) (src := src)
      (Q := LibcxxStringAt block dst bs ∗ V5StringCopyRoAt src dq bs) hslack
      (fun _ => by
        refine Entails.trans ?_ (bupd_intro _)
        have hPackSrc : (LibcxxStringSsoRoAt src dq bs ∗
            ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ⊢ V5StringCopyRoAt src dq bs := by
          unfold V5StringCopyRoAt
          refine Entails.trans ?_ (sepOr_intro_left _ _)
          refine Entails.trans ?_ (sepExists_intro
            (fun s : List (BitVec 8) => ⌜s.length = 22 - bs.length⌝ ∗
              LibcxxStringSsoRoAt src dq bs ∗
              ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq s) slack)
          exact pure_sepConj_intro_left hslack (Entails.refl _)
        exact sepConj_mono (libcxxStringAt_of_sso block dst bs) hPackSrc)
    refine Entails.trans (Q := LibcxxStringSsoRoAt src dq bs ∗
        (ptsToUninit dst 24 ∗ ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
         heap physAvail slotsAvail)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (assert_pure_left
      (by unfold LibcxxStringSsoRoAt; exact pure_sepConj_elim_left fun h => pure_intro h))) ?_
    refine pure_sep_assoc_elim fun hlen => ?_
    have hsso22 : bs.length ≤ Pure.SSO_MAX_LEN := hlen
    simp only [v5StringInitPhysCost, v5StringInitSlotsCost, hsso22, ↓reduceIte, Nat.sub_zero]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src dq bs ∗
        ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∗ heap physAvail slotsAvail) ?_
    refine Entails.trans (sepConj_mono_left _ hSso) ?_
    refine Entails.trans (wpProgCall_frame_r (heap physAvail slotsAvail)) ?_
    refine wpProgCall_mono_sep fun rets => ?_
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil => dsimp only [matchGprList]; unfold V5StringCopyRoAt; sep_perm
  · rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun dataPtr => ?_
    have hInitCall : arm64V4Arch.hasCall ext 0 1 initV4Spec := Or.inl ⟨rfl, rfl, rfl⟩
    have hLong := copyCtor_long_wp (onExit := onExit) (ext := ext)
      (heap := heap) (block := block) (dq := dq) (bs := bs)
      (physAvail := physAvail) (slotsAvail := slotsAvail)
      (cap := cap) (dst := dst) (src := src) (dataPtr := dataPtr) hInitCall hmax hphys hslots
    refine Entails.trans (by sep_perm) (Entails.trans hLong (wpProgCall_mono_sep fun rets => ?_))
    cases rets with
    | cons _ _ => exact Entails.refl _
    | nil =>
        dsimp only [matchGprList]
        have hPackSrc : LibcxxStringLongRoAt src dq bs cap dataPtr ⊢ V5StringCopyRoAt src dq bs := by
          unfold V5StringCopyRoAt
          refine Entails.trans ?_ (sepOr_intro_right _ _)
          refine Entails.trans ?_ (sepExists_intro
            (fun c : Nat => ∃ₛ dp : BitVec 64, LibcxxStringLongRoAt src dq bs c dp) cap)
          exact sepExists_intro (fun dp : BitVec 64 => LibcxxStringLongRoAt src dq bs cap dp) dataPtr
        refine Entails.trans (Q := LibcxxStringLongRoAt src dq bs cap dataPtr ∗ _) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_left _ hPackSrc) (by unfold V5StringCopyRoAt; sep_perm)

private theorem copyCtor_owning_of_lower
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entryAddr : BitVec 64}
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) })
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = (fun s => if s == 0 then
        pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
        else entryAddr) →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = copyCtor_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        copyCtor_ccTable.lookup cId = some c →
        callConvToCallSig? c (newStack + 48) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (envCtx.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit entryAddr ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (newStack + 48) .sysv copyCtor_l2) :
    AbiCallOk onExit entryAddr ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } := by
  let initSym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
  let symAddr : SymId → BitVec 64 := fun s => if s == 0 then pl.symAddr initSym else entryAddr
  let stackOf : SymId → Nat := fun _ => newStack + 48
  let initV4Spec := mkV4GprSpec 1 3 0
    (copyCtorInitPreFn heap .full bs physAvail slotsAvail)
    (copyCtorInitPostFn heap dstBlock .full bs physAvail slotsAvail)
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty symAddr copyCtor_ccTable) 0 1 initV4Spec
  have hLookup0 : copyCtor_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
  have hLookup1 : copyCtor_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) (stackOf 1) .sysv =
      some (.c 2 0 (newStack + 48) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr copyCtor_ccTable stackOf)
      hLookup1 (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hinit
  have hLower' : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 1) .sysv copyCtor_l2 := by
    intro envCtx hS hI hC hEnvCalls
    exact hLower envCtx hS hI hC (fun s cId c sig sp hLk hSig hCall => by
      rw [hS]; exact hEnvCalls s cId c sig sp hLk hSig hCall)
  let topSpec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun
        | [dst, src] =>
            ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              v5StringInitPhysCost bs.length ≤ physAvail ∧
              v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
            ptsToUninit dst 24 ∗ LibcxxStringAt srcBlock src bs ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun args _ =>
        match args with
        | [dst, src] =>
            LibcxxStringAt dstBlock dst bs ∗ LibcxxStringAt srcBlock src bs ∗
            heap (physAvail - v5StringInitPhysCost bs.length)
                 (slotsAvail - v5StringInitSlotsCost bs.length)
        | _ => ⌜False⌝)
  refine abiCallOk_of_singleMidFn_noTpidr (sym := 1) (ccId := 0) (fn := copyCtor_l2)
    (spec := topSpec) hExt hLookup0 hSig0 hLower' fun args => ?_
  dsimp only [topSpec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun a =>
      wpProgCall arm64V4Arch .erased copyCtorProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          match xs with
          | [dst, src] =>
              LibcxxStringAt dstBlock dst bs ∗ LibcxxStringAt srcBlock src bs ∗
              heap (physAvail - v5StringInitPhysCost bs.length)
                   (slotsAvail - v5StringInitSlotsCost bs.length)
          | _ => ⌜False⌝))
    fun dst src => ?_
  dsimp only [matchGprList]
  refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
  have hAtEq : LibcxxStringAt srcBlock src bs =
      (LibcxxStringSsoAt src bs ∨ₛ
       (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt srcBlock src bs cap dataPtr)) := rfl
  refine Entails.trans (Q := (LibcxxStringSsoAt src bs ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt srcBlock src bs cap dataPtr)) ∗
      (ptsToUninit dst 24 ∗ heap physAvail slotsAvail)) (by rw [← hAtEq]; sep_perm) ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · -- SSO branch: materialize slack inside `wpProgCall` and repack inside `|==>`
    rw [libcxxStringSsoAt_eq_ro_sep]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (src + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
            (LibcxxStringSsoRoAt src .full bs ∗ ptsToUninit dst 24 ∗ heap physAvail slotsAvail)) ?_
    refine wpProgCall_materialize_uninit arm64V4Arch _ _ _ _ _ _ _ _ _ _ _ _ fun slack hslack => ?_
    change (ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (LibcxxStringSsoRoAt src .full bs ∗ ptsToUninit dst 24 ∗ heap physAvail slotsAvail)) ⊢ _
    refine Entails.trans (Q := LibcxxStringSsoRoAt src .full bs ∗
        (ptsToUninit dst 24 ∗ ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
         heap physAvail slotsAvail)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (assert_pure_left
      (by unfold LibcxxStringSsoRoAt; exact pure_sepConj_elim_left fun h => pure_intro h))) ?_
    refine pure_sep_assoc_elim fun hlen => ?_
    have hsso22 : bs.length ≤ Pure.SSO_MAX_LEN := hlen
    simp only [v5StringInitPhysCost, v5StringInitSlotsCost, hsso22, ↓reduceIte, Nat.sub_zero]
    have hSso := copyCtor_sso_wp (onExit := onExit) (ext := ext) (dq := .full)
      (bs := bs) (slack := slack) (dst := dst) (src := src)
      (Q := LibcxxStringAt dstBlock dst bs ∗ LibcxxStringAt srcBlock src bs) hslack
      (fun _ => by
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
                (LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src .full bs)) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ slack)) ?_
        rw [hslack]
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hSrcSso : (ptsToUninit (src + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
            LibcxxStringSsoRoAt src .full bs) ⊢ LibcxxStringSsoAt src bs := by
          rw [libcxxStringSsoAt_eq_ro_sep]; sep_perm
        refine Entails.trans (Q := LibcxxStringSsoAt dst bs ∗
            (ptsToUninit (src + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
             LibcxxStringSsoRoAt src .full bs)) (by sep_perm) ?_
        exact sepConj_mono (libcxxStringAt_of_sso dstBlock dst bs)
          (Entails.trans hSrcSso (libcxxStringAt_of_sso srcBlock src bs)))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src .full bs ∗
        ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ heap physAvail slotsAvail) ?_
    refine Entails.trans (sepConj_mono_left _ hSso) ?_
    refine Entails.trans (wpProgCall_frame_r (heap physAvail slotsAvail)) ?_
    refine wpProgCall_mono_sep fun rets => ?_
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil => dsimp only [matchGprList]; sep_perm
  · -- Long branch: split tail + srcBlock into frame around `copyCtor_long_wp`
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun dataPtr => ?_
    have hLongSplit : LibcxxStringLongAt srcBlock src bs cap dataPtr ⊢
        (LibcxxStringLongRoAt src .full bs cap dataPtr ∗
          (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           srcBlock dataPtr cap)) := by
      unfold LibcxxStringLongAt LibcxxStringLongRoAt
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans (Q := (⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
          dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _) ∗ _)
        (sepConj_mono_left _ (pure_sepConj_intro_left hP (Entails.refl _))) (by sep_perm)
    have hLongPack : (LibcxxStringLongRoAt src .full bs cap dataPtr ∗
        (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         srcBlock dataPtr cap)) ⊢ LibcxxStringAt srcBlock src bs := by
      refine Entails.trans ?_ (libcxxStringAt_of_long srcBlock src bs cap dataPtr)
      unfold LibcxxStringLongRoAt LibcxxStringLongAt
      refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
          dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _) (by sep_perm) ?_
      exact pure_sepConj_elim_left fun hP => pure_sepConj_intro_left hP (by sep_perm)
    have hInitCall : arm64V4Arch.hasCall ext 0 1 initV4Spec := Or.inl ⟨rfl, rfl, rfl⟩
    have hLong := copyCtor_long_wp (onExit := onExit) (ext := ext)
      (heap := heap) (block := dstBlock) (dq := .full) (bs := bs)
      (physAvail := physAvail) (slotsAvail := slotsAvail)
      (cap := cap) (dst := dst) (src := src) (dataPtr := dataPtr) hInitCall hmax hphys hslots
    let F : SepProp :=
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      srcBlock dataPtr cap
    refine Entails.trans (sepConj_mono_left _ hLongSplit) ?_
    refine Entails.trans (by dsimp only [F]; sep_perm :
        _ ⊢ (ptsToUninit dst 24 ∗ LibcxxStringLongRoAt src .full bs cap dataPtr ∗
             heap physAvail slotsAvail) ∗ F) ?_
    refine Entails.trans (sepConj_mono_left _ hLong) ?_
    refine Entails.trans (wpProgCall_frame_r F) ?_
    refine wpProgCall_mono_sep fun rets => ?_
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
        dsimp only [matchGprList]
        refine Entails.trans (Q := (LibcxxStringLongRoAt src .full bs cap dataPtr ∗ F) ∗ _) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_left _ hLongPack) (by sep_perm)

private theorem copyCtor_s46_lower {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (envCtx : Arm64EnvCtx)
    (hS : envCtx.symAddr = (fun s => if s == 0 then
      pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
      else pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id))
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
      copyCtor_ccTable.lookup cId = some c →
      callConvToCallSig? c (newStack + 48) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (envCtx.symAddr s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) (newStack + 48) .sysv copyCtor_l2 := by
  have hLower := (copyCtor_lowerSoundWith onExit pl ctx envCtx (newStack + 48) (fun _ => newStack + 48)
    hcode (atomVeneersLoaded_of_single_none _ pl 0x24 (by decide) hven) (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [copyCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef, ?_⟩
      have hSpec := hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
      simpa [hS, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec)).forget
  have hCcEq : copyCtor_cc = aapcs64CallConv 2 0 0 0 false := by decide
  have hSnEq : copyCtor_hints.frameSize + (newStack + 48) = newStack + 48 := by
    change 0 + (newStack + 48) = newStack + 48; omega
  simpa [hCcEq, hSnEq] using hLower

private theorem copyCtor_s48_lower {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (envCtx : Arm64EnvCtx)
    (hS : envCtx.symAddr = (fun s => if s == 0 then
      pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"
      else pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id))
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
      copyCtor_ccTable.lookup cId = some c →
      callConvToCallSig? c (newStack + 48) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (envCtx.symAddr s) (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) (newStack + 48) .sysv copyCtor_l2 := by
  have hTabEq : copyCtorAlt_ccTable = copyCtor_ccTable := by
    cases h1 : copyCtorAlt_ccTable; cases h2 : copyCtor_ccTable
    congr 1; funext k
    have : copyCtorAlt_ccTable.lookup k = copyCtor_ccTable.lookup k := by
      unfold copyCtorAlt_ccTable copyCtor_ccTable
      rcases k with _ | _ | k' <;> rfl
    simpa [h1, h2] using this
  have hLower := (copyCtorAlt_lowerSoundWith onExit pl ctx envCtx (newStack + 48) (fun _ => newStack + 48)
    hcode (atomVeneersLoaded_of_single_none _ pl 0x24 (by decide) hven) (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [copyCtorAlt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      refine ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hdef, ?_⟩
      rw [hTabEq] at hCc
      have hSpec := hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
      simpa [hS, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec)).forget
  rw [copyCtorAlt_l2_eq] at hLower
  have hCcEq : copyCtorAlt_cc = aapcs64CallConv 2 0 0 0 false := by decide
  have hSnEq : copyCtorAlt_hints.frameSize + (newStack + 48) = newStack + 48 := by
    change 0 + (newStack + 48) = newStack + 48; omega
  simpa [hCcEq, hSnEq] using hLower

public theorem v5_copy_ctor_ro_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) }) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ V5StringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ V5StringCopyRoAt rb.x1 dq bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } :=
  copyCtor_ro_of_lower heap block dq bs physAvail slotsAvail newStack hinit
    (fun envCtx hS _ _ hEnvCalls => copyCtor_s46_lower newStack hcode hven hdef envCtx hS hEnvCalls)

public theorem v5_copy_ctor_owning_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) }) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } :=
  copyCtor_owning_of_lower heap dstBlock srcBlock bs physAvail slotsAvail newStack hinit
    (fun envCtx hS _ _ hEnvCalls => copyCtor_s46_lower newStack hcode hven hdef envCtx hS hEnvCalls)

public theorem v5_copy_ctor_alloc_ro_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) }) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ V5StringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ V5StringCopyRoAt rb.x1 dq bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } :=
  copyCtor_ro_of_lower heap block dq bs physAvail slotsAvail newStack hinit
    (fun envCtx hS _ _ hEnvCalls => copyCtor_s48_lower newStack hcode hven hdef envCtx hS hEnvCalls)

public theorem v5_copy_ctor_alloc_owning_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ ptsTo rb.x1 .full (bs ++ [0#8]) ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) }) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } :=
  copyCtor_owning_of_lower heap dstBlock srcBlock bs physAvail slotsAvail newStack hinit
    (fun envCtx hS _ _ hEnvCalls => copyCtor_s48_lower newStack hcode hven hdef envCtx hS hEnvCalls)

/-! ## 6. `initPtrLen_l2` (`__init(const char*, size_t)`) V5 Proof -/

public theorem v5_init_ptr_len_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id) ctx
      { stackNeed := newStack + 48
        pre := fun rb =>
          ⌜bs.length = rb.x2.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq bs ∗ heap physAvail slotsAvail
        post := fun rb _ =>
          LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length) } := by
  have hmemU := abiCallOk_memmoveUninit_of_memmove hmemmove
  let callees : List (Arm64ExtCallee onExit ctx initPtrLen_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "_Znwm")
        (cxxNewPreFn heap physAvail slotsAvail)
        (cxxNewPostFn heap block physAvail slotsAvail)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hnew,
      Arm64ExtCallee.ofAbiCallOk 1 2 3 0 (pl.symAddr "memmove")
        (memmoveVoidPreFn dq bs) (memmoveVoidPostFn dq bs)
        (fun _ => Entails.refl _)
        (fun rb rb' => by
          change (ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
            (ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs)
          exact sepConj_mono_right _ (sepConj_elim_left _ _))
        hmemU ]
  refine abiCallOk_of_midFn_ext 2 0 3 0 initPtrLen_l2 callees (48 + newStack)
    (fun
      | [dst, src, len] =>
          ⌜bs.length = len.toNat ∧
            Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            v5StringInitPhysCost bs.length ≤ physAvail ∧
            v5StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit dst 24 ∗ ptsTo src dq bs ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [] =>
          LibcxxStringAt block dst bs ∗ ptsTo src dq bs ∗
          heap (physAvail - v5StringInitPhysCost bs.length)
               (slotsAvail - v5StringInitSlotsCost bs.length)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls =>
      initPtrLen_lowerSoundWith_liveVeneers onExit pl ctx envCtx newStack
        (Arm64ExtCallee.stackOf 2 (48 + newStack) callees ·.sym) hcode
        (atomLiveVeneersLoaded_of_pair_none _ initPtrLen_hints pl 0x50 0x70 (by decide) hvenNew hvenMemmove)
        (by
          intro d hd
          simp only [initPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
              cxxNewNonOomSpec, memmoveUninitSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [initPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase])))
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src, len], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left fun ⟨hlen, hmax, hphys, hslots⟩ => ?_
          have hge := Pure.alignAllocSize_ge bs.length
          have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
          have hlen_small : len.toNat + 9 < 2 ^ 64 := by omega
          have hLenBv : len = BitVec.ofNat 64 bs.length := by
            apply BitVec.eq_of_toNat_eq; simp [hlen]
          refine ptsToUninit_va_extract (by omega) fun hdst_va => ?_
          have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo src dq bs ∗
              (ptsToUninit dst 24 ∗ heap physAvail slotsAvail))
            (ptsTo_len_64_extract fun hsrc_64 => ?_)
          prog_inline
          intro ab _
          prog_steps_block
          prog_branch
          · exfalso
            rename_i hOvf
            have : 2 ^ 64 ≤ len.toNat + 9 := of_decide_eq_true hOvf
            omega
          · prog_steps_block
            prog_branch
            · -- Long path (`22 < bs.length`)
              rename_i hCmp
              have hgt : Pure.SSO_MAX_LEN < bs.length := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                have : 22 < len.toNat := of_decide_eq_true hCmp
                unfold Pure.SSO_MAX_LEN; omega
              have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
              have hcap_ge : bs.length + 1 ≤ Pure.alignAllocSize bs.length := hge
              have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
              have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hgt
              have hcap_lt64 : Pure.alignAllocSize bs.length < 2 ^ 64 := by omega
              have hphys' : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail := by
                simpa [v5StringInitPhysCost, hnotle] using hphys
              have hslots' : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail := by
                simpa [v5StringInitSlotsCost, hnotle] using hslots
              have hCapEq :
                  (if ((len &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true
                    then 0x1a#64
                    else (len &&& 0xfffffffffffffff8#64) + 8#64) =
                    BitVec.ofNat 64 (Pure.alignAllocSize bs.length) := by
                rw [hlen]; exact alignAllocSize_bv_eq hlen_small
              have hCapToNat : (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat =
                  Pure.alignAllocSize bs.length := by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
              prog_steps_block
              prog_ext_call! => dataPtr
              · simp only [hCapEq, hCapToNat,
                  show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                exact ⟨hmax, hphys', hslots'⟩
              · simp only [hCapEq, hCapToNat,
                  show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                refine pure_sep_assoc_elim fun ⟨hdNe, _hdAl, hdVa, hd64⟩ => ?_
                rw [uninit24_split_8_8_8 dst, uninit_cap_split_init dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
                prog_steps
                rw [hlen]
                prog_ext_call! => _
                rw [← hlen]
                have hNul : dataPtr + BitVec.ofNat 64 bs.length = dataPtr + len := by
                  rw [hLenBv]
                rw [hNul]
                prog_steps
                dsimp only [matchGprList]
                simp only [hnotle, ↓reduceIte, ↓reduceDIte, v5StringInitPhysCost, v5StringInitSlotsCost,
                  Val.encodeLE, Val.asInt, Val.as64]
                rw [← hNul, hLenBv]
                have happ := ptsTo_append (addr := dataPtr) (dq := .full)
                  (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
                have hLong : (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                    ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                    ptsToU64 (dst + 16#64) .full dataPtr ∗
                    ptsTo dataPtr .full (bs ++ [0#8]) ∗
                    ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                      (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                    block dataPtr (Pure.alignAllocSize bs.length)) ⊢ LibcxxStringAt block dst bs :=
                  Entails.trans (libcxxStringLongAt_of_alloc hcap_even (by omega) (by omega) hdNe hdVa)
                    (libcxxStringAt_of_long block dst bs (Pure.alignAllocSize bs.length) dataPtr)
                refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                    ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                    ptsToU64 (dst + 16#64) .full dataPtr ∗
                    ptsTo dataPtr .full (bs ++ [0#8]) ∗
                    ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                      (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                    block dataPtr (Pure.alignAllocSize bs.length)) ∗
                    (ptsTo src dq bs ∗
                     heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                          (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))))
                  (by rw [happ]; simp only [ptsToU64]; sep_perm) ?_
                exact Entails.trans (sepConj_mono_left _ hLong) (by sep_perm)
            · -- SSO path (`bs.length ≤ 22`)
              rename_i hCmp
              have hsso : bs.length ≤ Pure.SSO_MAX_LEN := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                unfold Pure.SSO_MAX_LEN
                have : ¬(22 < len.toNat) := fun h => hCmp (decide_eq_true h)
                omega
              have hsso22 : bs.length ≤ 22 := hsso
              have hHdrByte : ((len.truncate 32) <<< 1).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
                rw [hlen]; exact sso_lsl1_byte (by omega)
              have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dst.toNat + 1 < 2 ^ 64 by omega)]
              rw [uninit24_split_sso_init dst hsso22]
              prog_steps
              rw [hlen]
              prog_ext_call! => _
              rw [← hlen]
              have hNul : dst + BitVec.ofNat 64 (bs.length + 1) = (dst + 1#64) + len := by
                rw [hLenBv]; bv_omega
              rw [hNul]
              prog_steps
              dsimp only [matchGprList]
              simp only [hsso, ↓reduceIte, ↓reduceDIte, v5StringInitPhysCost, v5StringInitSlotsCost, Nat.sub_zero,
                Val.encodeLE, Val.asInt, hHdrByte]
              rw [← hNul]
              have hSso : (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                  ptsTo (dst + 1#64) .full bs ∗
                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
                  LibcxxStringAt block dst bs := by
                refine Entails.trans ?_ (libcxxStringAt_of_sso block dst bs)
                unfold LibcxxStringSsoAt ptsToU8
                exact pure_sepConj_intro_left hsso22 (by sep_perm)
              refine Entails.trans (Q := (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                  ptsTo (dst + 1#64) .full bs ∗
                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                  (ptsTo src dq bs ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
              exact Entails.trans (sepConj_mono_left _ hSso) (by sep_perm))
    (hStack := by dsimp; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

/-! ## 7. `assignCstr_l2` & `assignExternal_l2` V5 Proofs -/

private def assignCstrPreFn (heapPre : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src] =>
      ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
      LibcxxStringAt block dst oldBs ∗ ptsTo src dq (newBs ++ [0#8]) ∗ heapPre
  | _ => ⌜False⌝

private def assignCstrPostFn (heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (newBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src], [rv] =>
      ⌜rv = dst⌝ ∗ LibcxxStringAt block dst newBs ∗ ptsTo src dq (newBs ++ [0#8]) ∗ heapPost
  | _, _ => ⌜False⌝

public theorem v5_assign_cstr_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx
      { stackNeed := stackNeed
        pre := fun rb =>
          ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
          LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗
          LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost }) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx
      { stackNeed := stackNeed
        pre := fun rb =>
          ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
          LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗
          LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost } := by
  let extSym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc"
  let callees : List (Arm64ExtCallee onExit ctx assignCstr_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr extSym)
        (assignCstrPreFn heapPre block dq oldBs newBs)
        (assignCstrPostFn heapPost block dq newBs)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcallee ]
  refine abiCallOk_of_midFn_ext 1 0 2 1 assignCstr_l2 callees stackNeed
    (assignCstrPreFn heapPre block dq oldBs newBs)
    (assignCstrPostFn heapPost block dq newBs)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLo := assignCstr_lowerSoundWith onExit pl ctx envCtx stackNeed
        (Arm64ExtCallee.stackOf 1 stackNeed callees ·.sym) hcode
        (atomVeneersLoaded_of_single_none _ pl 0 (by decide) hven)
        (by
          intro d hd
          simp only [assignCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [assignCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          simp [callees, extSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hdef]))
      have hSn : assignCstr_hints.frameSize + stackNeed = stackNeed := by
        change 0 + stackNeed = stackNeed; omega
      have hCc : assignCstr_cc = aapcs64CallConv 2 1 0 0 false := by decide
      simpa [hSn, hCc] using hLo)
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          dsimp only [assignCstrPreFn]
          refine pure_sepConj_elim_left fun hnonul => ?_
          prog_inline
          intro ab _
          prog_steps
          prog_ext_call! => r0
          dsimp only [matchGprList, assignCstrPostFn]
          sep_perm)
    (hStack := by dsimp; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

private def strlenPreFn (dq : Dfrac) (s : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [p] =>
      ⌜(∀ c ∈ s, c ≠ 0#8) ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗ ptsTo p dq (s ++ [0#8])
  | _ => ⌜False⌝

private def strlenPostFn (dq : Dfrac) (s : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [p], [rv] => ⌜rv = BitVec.ofNat 64 s.length⌝ ∗ ptsTo p dq (s ++ [0#8])
  | _, _ => ⌜False⌝

private def assignExtPtrLenPreFn (heapPre : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
      ⌜len = BitVec.ofNat 64 newBs.length⌝ ∗
      LibcxxStringAt block dst oldBs ∗ ptsTo src dq newBs ∗ heapPre
  | _ => ⌜False⌝

private def assignExtPtrLenPostFn (heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (newBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [rv] =>
      ⌜rv = dst⌝ ∗ LibcxxStringAt block dst newBs ∗ ptsTo src dq newBs ∗ heapPost
  | _, _ => ⌜False⌝

public theorem v5_assign_external_cstr_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := strlenStack
        pre := fun rb =>
          ⌜(∀ c ∈ newBs, c ≠ 0#8) ∧ rb.x0.toNat + newBs.length + 1 ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 dq (newBs ++ [0#8])
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 newBs.length⌝ ∗ ptsTo rb.x0 dq (newBs ++ [0#8]) })
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx
      { stackNeed := assignStack
        pre := fun rb =>
          ⌜rb.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
          LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq newBs ∗ heapPre
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq newBs ∗ heapPost }) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id) ctx
      { stackNeed := Nat.max (strlenStack + 32) assignStack
        pre := fun rb =>
          ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
          LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0⌝ ∗
          LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost } := by
  let assignSym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm"
  let entryStack := Nat.max (strlenStack + 32) assignStack
  let callees : List (Arm64ExtCallee onExit ctx assignExternal_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "strlen")
        (strlenPreFn dq newBs) (strlenPostFn dq newBs)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hstrlen,
      Arm64ExtCallee.ofAbiCallOk 1 2 3 1 (pl.symAddr assignSym)
        (assignExtPtrLenPreFn heapPre block dq oldBs newBs)
        (assignExtPtrLenPostFn heapPost block dq newBs)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hassign ]
  refine abiCallOk_of_midFn_ext 2 0 2 1 assignExternal_l2 callees entryStack
    (assignCstrPreFn heapPre block dq oldBs newBs)
    (assignCstrPostFn heapPost block dq newBs)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      let maxCallee' : Nat := Nat.max strlenStack (assignStack - 32)
      let f : Arm64AtomCalleeDesc → Nat := fun d => Arm64ExtCallee.stackOf 2 entryStack callees d.sym
      have hChk : checkArm64Atom std_1_basic_string_assign_externalAtom
          assignExternal_ccTable assignExternal_hints assignExternal_l1 = true :=
        ((Bool.and_eq_true _ _).mp assignExternal_atom_no_tpidr_ok).1
      have hNoTls : fnUsesTlsBase assignExternal_l1 = false := by decide
      have hVen : ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_assign_externalAtom
          assignExternal_hints pl :=
        Entails.trans (atomVeneersLoaded_of_pair_none _ pl 0x18 0x30 (by decide) hvenStrlen hvenAssign)
          atomLiveVeneersLoaded_of_atomVeneersLoaded
      have hCallLe : ∀ d ∈ assignExternal_hints.callees,
          d.stackNeed ≤ assignExternal_hints.maxCalleeStack → f d ≤ maxCallee' := by
        intro d hd hle
        simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd hle
        rcases hd with rfl | rfl
        · dsimp only [f, maxCallee', callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]
          exact Nat.le_max_left _ _
        · exact absurd hle (by decide)
      have hTailLe : ∀ d ∈ assignExternal_hints.callees,
          d.stackNeed ≤ assignExternal_hints.frameSize + assignExternal_hints.maxCalleeStack →
          f d ≤ assignExternal_hints.frameSize + maxCallee' := by
        intro d hd _
        simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        change f d ≤ 32 + maxCallee'
        rcases hd with rfl | rfl
        · dsimp only [f, maxCallee', callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]
          simp only [beq_self_eq_true, ↓reduceIte, Nat.max_def]; split <;> omega
        · dsimp only [f, maxCallee', callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, List.foldr]
          simp only [beq_self_eq_true, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, Nat.max_def]; split <;> omega
      have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
        std_1_basic_string_assign_externalAtom pl ctx
        assignExternal_ccTable assignExternal_cc assignExternal_hints assignExternal_l1 envCtx
        maxCallee' f rfl (fun _ h => h) hNoTls hcode hVen hChk hCallLe hTailLe
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [assignExternal_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, assignSym, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              hdefAssign]))
      have hLower2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := assignExternal_l2)
        (fnLo := assignExternal_l1) (hPers := hPers) rfl (Entails.refl ctx)
        (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers assignExternal_l1
          ProofLib.V4.L2.L2Hints.default
          (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
          (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
        hLower1
      have hStackEq : assignExternal_hints.frameSize + maxCallee' = entryStack := by
        change 32 + Nat.max strlenStack (assignStack - 32) = Nat.max (strlenStack + 32) assignStack
        simp only [Nat.max_def]; split <;> split <;> omega
      have hCcEq : assignExternal_cc = aapcs64CallConv 2 1 0 0 false := by decide
      simpa [hStackEq, hCcEq] using hLower2)
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          dsimp only [assignCstrPreFn]
          refine pure_sepConj_elim_left fun hnonul => ?_
          refine Entails.trans (by sep_perm :
              _ ⊢ ptsTo src dq (newBs ++ [0#8]) ∗ (LibcxxStringAt block dst oldBs ∗ heapPre))
            (ptsTo_va_extract (by simp) fun hsrc_va => ?_)
          simp only [List.length_append, List.length_cons, List.length_nil] at hsrc_va
          have hsrc_64 : src.toNat + newBs.length + 1 ≤ 2 ^ 64 := by
            have := user_va_le_2_64 hsrc_va; omega
          have happ := ptsTo_append (addr := src) (dq := dq)
            (bs1 := newBs) (bs2 := [0#8]) (by simp; omega)
          prog_inline
          intro ab _
          prog_steps
          prog_ext_call! => rv
          refine pure_sep_assoc_elim fun hrv => ?_
          prog_steps
          rw [happ]
          prog_ext_call! => r0
          dsimp only [matchGprList, assignCstrPostFn]
          rw [happ]
          sep_perm)
    (hStack := by dsimp; omega)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

end VerifiedLibraries.Libcxx
