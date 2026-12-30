/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp

import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp

/-! ## Private BitVec, List, & MidProg Helpers -/

local macro "env_eval" : tactic =>
  `(tactic| simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
    Val.as64, Val.asBool])

section Helpers
variable {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {d : Nat}

private theorem wpOps_load_u16List
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (2 * i)) (hi : i < xs.length)
    (hCont : (ptsTo base dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit rest
        (.int .w16 xs[i] :: env) k) :
    (ptsTo base dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
    (w := .w16) (off := 2 * i) hAddr ?_ ?_
  · rw [u16ListBytes_length]; change 2 * i + 2 ≤ 2 * xs.length; omega
  · rw [show MemW.w16.bytes = 2 from rfl, u16ListBytes_drop_take_two xs hi,
      val_decodeLE_w16_leBytes16]
    exact hCont

private theorem wpOps_store_u16List
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 16)} {i : Nat} {v : BitVec 16} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (2 * i))
    (hVal : envGet env valVar = .int .w16 v)
    (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (u16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit rest env k) :
    (ptsTo base .full (u16ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.store .w16 addrVar valVar :: rest) env k := by
  rw [u16Array_split3 base .full xs i hi hBound]
  refine wpOps_store_full_pulled_erased (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
    (w := .w16) (oldBs := Arm64.leBytes16 xs[i])
    (F := ptsTo base .full (u16ListBytes (xs.take i)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (u16ListBytes (xs.drop (i + 1))) ∗ F)
    ?_ hAddr hVal (by simp [Arm64.leBytes16, AsmCore.leBytes16, MemW.bytes]) ?_
  · change _ = ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 xs[i]) ∗ _; sep_perm
  · change (ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Val.encodeLE .w16 (.int .w16 v)) ∗ _) ⊢ _
    rw [val_encodeLE_w16]
    have hRecomb :
        (ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v) ∗
          (ptsTo base .full (u16ListBytes (xs.take i)) ∗
            ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (u16ListBytes (xs.drop (i + 1))) ∗ F)) =
        (ptsTo base .full (u16ListBytes (xs.set i v)) ∗ F) := by
      rw [u16Array_split3 base .full (xs.set i v) i (by simp [hi]) (by simp [hBound])]
      have hTake : (xs.set i v).take i = xs.take i := by
        refine List.ext_getElem (by simp) fun j hj1 _ => ?_
        simp only [List.getElem_take]
        have : j < i := by simp at hj1; omega
        exact List.getElem_set_ne (by omega : i ≠ j) ..
      have hDrop : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        simp only [List.getElem_drop]
        exact List.getElem_set_ne (by omega : i ≠ i + 1 + j) ..
      rw [hTake, hDrop, List.getElem_set_self]
      sep_perm
    rw [hRecomb]; exact hCont

private theorem wpOps_load_u16_slot
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {v : BitVec 16} {S F : SepProp}
    (hPull : S = ptsTo a dq (Arm64.leBytes16 v) ∗ F) (hAddr : (envGet env addrVar).as64 = a)
    (hCont : S ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit rest
        (.int .w16 v :: env) k) :
    S ⊢ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  refine wpOps_load_ptsTo_pulled_erased (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
    (w := .w16) (a := a) (dq := dq) (bs := Arm64.leBytes16 v) (F := F)
    hPull hAddr (by simp [Arm64.leBytes16, AsmCore.leBytes16, MemW.bytes]) ?_
  rw [val_decodeLE_w16_leBytes16]; exact hCont

private theorem wpOps_store_u16_uninit_slot
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {v : BitVec 16} {S F : SepProp}
    (hPull : S = ptsToUninit a 2 ∗ F) (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w16 v)
    (hCont : (ptsTo a .full (Arm64.leBytes16 v) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit rest env k) :
    S ⊢ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.store .w16 addrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_exact_pulled_erased
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
    (w := .w16) (a := a) (v := .int .w16 v) (F := F) hPull hAddr hVal ?_
  change (ptsTo a .full (Val.encodeLE .w16 (.int .w16 v)) ∗ F) ⊢ _
  rw [val_encodeLE_w16]; exact hCont

private theorem wpOps_store_reclaim_u16_slot
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {v : BitVec 16} {R1 R2 : SepProp}
    (hCont : (R1 ∗ ptsToUninit a 2 ∗ R2) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.store w addrVar valVar :: rest) env k) :
    (R1 ∗ ptsTo a .full (Arm64.leBytes16 v) ∗ R2) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.store w addrVar valVar :: rest) env k := by
  have hu : ptsTo a .full (Arm64.leBytes16 v) ⊢ |==> ptsToUninit a 2 := by
    simpa [Arm64.leBytes16, AsmCore.leBytes16] using
      AtomSep.IPM.ptsTo_to_uninit (L := arm64V4Arch.logic) a (Arm64.leBytes16 v)
  have h1 : (ptsTo a .full (Arm64.leBytes16 v) ∗ R2) ⊢ |==> (ptsToUninit a 2 ∗ R2) :=
    AtomSep.Entails.trans (sepConj_mono hu (AtomSep.Entails.refl _)) (bupd_frame_r _ _)
  have hBupd : (R1 ∗ ptsTo a .full (Arm64.leBytes16 v) ∗ R2) ⊢ |==> (R1 ∗ ptsToUninit a 2 ∗ R2) :=
    AtomSep.Entails.trans (sepConj_mono (AtomSep.Entails.refl _) h1) (bupd_frame_l _ _)
  have hElim : (|==> wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
    (@instElimBupdWpOpsStore SepProp
      (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit w addrVar valVar rest env k).elim_bupd
  exact AtomSep.Entails.trans hBupd (AtomSep.Entails.trans (bupd_mono hCont) hElim)

private theorem wpOps_nil_condBr_true
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : VarId} {tVars fVars : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cVar).asBool = true) (hNext : Pre ⊢ jump tTgt (envGetList env tVars)) :
    Pre ⊢ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
        jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env') := by
  dsimp only [wpOps, wpTerm]; rw [hCond]
  change Pre ⊢ (emp ∗ if true = true then jump tTgt (envGetList env tVars) else jump fTgt (envGetList env fVars))
  rw [emp_sepConj]; simp only [↓reduceIte]; exact hNext

private theorem wpOps_nil_condBr_false
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : VarId} {tVars fVars : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cVar).asBool = false) (hNext : Pre ⊢ jump fTgt (envGetList env fVars)) :
    Pre ⊢ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
        jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env') := by
  dsimp only [wpOps, wpTerm]; rw [hCond]
  change Pre ⊢ (emp ∗ if false = true then jump tTgt (envGetList env tVars) else jump fTgt (envGetList env fVars))
  rw [emp_sepConj]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hNext

private theorem wpOps_nil_br
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {vars : List VarId} {env : List Val} {Pre : SepProp}
    (hNext : Pre ⊢ jump tgt (envGetList env vars)) :
    Pre ⊢ wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
        jump post tailPost (.br tgt vars) env') := by
  dsimp only [wpOps, wpTerm]; exact hNext

end Helpers

private theorem entails_u16List_va_bound {ptr : BitVec 64} {xs : List (BitVec 16)} {R Q : SepProp}
    (hne : 0 < xs.length)
    (h : ptr.toNat + 2 * xs.length ≤ 2 ^ 48 → (ptsTo ptr .full (u16ListBytes xs) ∗ R) ⊢ Q) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ R) ⊢ Q := by
  have hneBs : u16ListBytes xs ≠ [] := by
    intro heq; have := congrArg List.length heq; simp [u16ListBytes_length] at this; omega
  have hv : ptsTo ptr .full (u16ListBytes xs) ⊢ ⌜ptr.toNat + 2 * xs.length ≤ 2 ^ 48⌝ := by
    have := AtomSep.ptsTo_va_bound (addr := ptr) (dq := .full) hneBs
    rwa [u16ListBytes_length] at this
  ipm enter as [hS, hR]
  ipm have hB borrowing hS by hv
  ipm exit
  rw [pers_emp, emp_sepConj]; exact h hB

private theorem bv64_and_mask_len {n : Nat} (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n &&& 0x3ffffffffffffff8#64) = BitVec.ofNat 64 (2 * (4 * (n / 8))) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  have hmask : (0x3ffffffffffffff8#64)[i]'hi = decide (3 ≤ i ∧ i < 62) := by revert i hi; decide
  rw [hmask, BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (4 * (n / 8)) < 2 ^ 64)]
  by_cases hi3 : i < 3
  · have hnot : ¬(3 ≤ i ∧ i < 62) := by omega
    simp only [hnot, decide_false, Bool.and_false]
    have hmod : (2 * (4 * (n / 8))) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hmod]
  · by_cases hi62 : i < 62
    · have hok : 3 ≤ i ∧ i < 62 := by omega
      rw [decide_eq_true hok, Bool.and_true]
      have hdiv : 2 * (4 * (n / 8)) / 2 ^ i = n / 2 ^ i := by
        have hp : 2 ^ i = 8 * 2 ^ (i - 3) := by
          rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp, show 2 * (4 * (n / 8)) = 8 * (n / 8) by omega,
          Nat.mul_div_mul_left _ _ (by omega : 0 < 8), ← Nat.div_div_eq_div_mul]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    · have hnot : ¬(3 ≤ i ∧ i < 62) := by omega
      simp only [hnot, decide_false, Bool.and_false]
      have hpow : 2 ^ 60 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h0 : 2 * (4 * (n / 8)) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]

private theorem bv64_lshr3 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n >>> (3 : Nat) = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 8 < 2 ^ 64)]
  rw [Nat.shiftRight_eq_div_pow]

private theorem bv64_lshr3_mul14 {n : Nat} (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n >>> (3 : Nat)) * 14#64 = BitVec.ofNat 64 (2 * (7 * (n / 8))) := by
  rw [bv64_lshr3 hn]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n / 8 < 2 ^ 64), show (14 : Nat) % 2 ^ 64 = 14 by decide,
      Nat.mod_eq_of_lt (by omega : n / 8 * 14 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * (7 * (n / 8)) < 2 ^ 64)]
  omega

private theorem bv64_ptr_add_lt_iff {ptr : BitVec 64} {a b : Nat}
    (ha : ptr.toNat + a < 2 ^ 64) (hb : ptr.toNat + b < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a < ptr + BitVec.ofNat 64 b) ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega

private theorem bv64_ptr_add_eq_iff {ptr : BitVec 64} {a b : Nat}
    (ha : ptr.toNat + a < 2 ^ 64) (hb : ptr.toNat + b < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a = ptr + BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
  · intro h; subst h; rfl

private theorem bv64_ule_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hlt : b < a) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false := by
  cases hc : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b)
  · rfl
  · exfalso; have hle := BitVec.ule_iff_le.mp hc
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hle
    omega

private theorem bv64_ult_ptr_eq {ptr : BitVec 64} {a b : Nat}
    (ha : ptr.toNat + a < 2 ^ 64) (hb : ptr.toNat + b < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 a).ult (ptr + BitVec.ofNat 64 b) = decide (a < b) := by
  by_cases h : a < b
  · rw [decide_eq_true h, BitVec.ult_iff_lt]; exact (bv64_ptr_add_lt_iff ha hb).mpr h
  · rw [decide_eq_false h]
    cases hc : (ptr + BitVec.ofNat 64 a).ult (ptr + BitVec.ofNat 64 b)
    · rfl
    · exact absurd ((bv64_ptr_add_lt_iff ha hb).mp (BitVec.ult_iff_lt.mp hc)) h

private theorem bv64_add_stride2 (ptr : BitVec 64) (i k : Nat) :
    (ptr + BitVec.ofNat 64 (2 * i)) + BitVec.ofNat 64 (2 * k) =
      ptr + BitVec.ofNat 64 (2 * (i + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

private theorem bv64_add_neg2 (ptr : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (ptr + BitVec.ofNat 64 (2 * i)) + 0xfffffffffffffffe#64 =
      ptr + BitVec.ofNat 64 (2 * (i - 1)) := by
  have hEq : BitVec.ofNat 64 (2 * i) + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (2 * (i - 1)) := by
    have h2 : BitVec.ofNat 64 (2 * i) = BitVec.ofNat 64 (2 * (i - 1)) + 2#64 := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [h2, BitVec.add_assoc, show (2#64 : BitVec 64) + 0xfffffffffffffffe#64 = 0#64 by decide,
      BitVec.add_zero]
  rw [BitVec.add_assoc, hEq]

private theorem bv64_sub_2 (ptr : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (ptr + BitVec.ofNat 64 (2 * i)) - 2#64 = ptr + BitVec.ofNat 64 (2 * (i - 1)) := by
  rw [BitVec.sub_eq_add_neg, show (-2#64 : BitVec 64) = 0xfffffffffffffffe#64 by decide]
  exact bv64_add_neg2 ptr hi

private theorem bv64_ptr2_add_shl1 (ptr : BitVec 64) {lt : Nat} (hlt : 2 * lt < 2 ^ 64) :
    (ptr + 2#64) + (BitVec.ofNat 64 lt <<< (1 : Nat)) =
      ptr + BitVec.ofNat 64 (2 * (1 + lt)) := by
  rw [bv64_ofNat_shl1 hlt, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

private theorem bv64_init_not_ule {ptr : BitVec 64} {n : Nat}
    (hLen : 33 ≤ n) (hva : ptr.toNat + 2 * n ≤ 2 ^ 48) :
    (ptr + BitVec.ofNat 64 (2 * n) - 2#64).ule (ptr + 4#64) = false := by
  rw [bv64_sub_2 ptr (by omega)]
  cases hc : (ptr + BitVec.ofNat 64 (2 * (n - 1))).ule (ptr + 4#64)
  · rfl
  · exfalso; have hle := BitVec.ule_iff_le.mp hc
    have hlt := (bv64_ptr_add_lt_iff (ptr := ptr) (a := 4) (b := 2 * (n - 1)) (by omega) (by omega)).mpr (by omega)
    simp [BitVec.lt_def, BitVec.le_def] at hle hlt; omega

private theorem bv64_eq_anc_cinc (piv elem : BitVec 16) (lt : Nat) :
    (if (BitVec.truncate 32 (BitVec.zeroExtend 64 piv)).ult (BitVec.zeroExtend 32 elem) = true
      then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
    BitVec.ofNat 64 (lt + if decide (elem.toNat ≤ piv.toNat) then 1 else 0) := by
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 piv) = BitVec.zeroExtend 32 piv := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 32)]
  rw [htr]
  have hult : (BitVec.zeroExtend 32 piv).ult (BitVec.zeroExtend 32 elem) =
      decide (piv.toNat < elem.toNat) := by
    simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := elem.isLt; omega : elem.toNat < 2 ^ 32)]
  rw [hult]
  by_cases h : elem.toNat ≤ piv.toNat
  · have hnot : ¬(piv.toNat < elem.toNat) := by omega
    simp only [hnot, h, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · have hpos : piv.toNat < elem.toNat := by omega
    simp only [hpos, h, decide_true, decide_false, ↓reduceIte]; simp

private theorem bv64_norm_cinc (piv elem : BitVec 16) (lt : Nat) :
    (if (BitVec.truncate 32 (BitVec.zeroExtend 64 piv)).ule (BitVec.zeroExtend 32 elem) = true
      then BitVec.ofNat 64 lt else BitVec.ofNat 64 lt + 1#64) =
    BitVec.ofNat 64 (lt + if decide (elem.toNat < piv.toNat) then 1 else 0) := by
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 piv) = BitVec.zeroExtend 32 piv := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 32)]
  rw [htr]
  have hule : (BitVec.zeroExtend 32 piv).ule (BitVec.zeroExtend 32 elem) =
      decide (piv.toNat ≤ elem.toNat) := by
    simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := piv.isLt; omega : piv.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := elem.isLt; omega : elem.toNat < 2 ^ 32)]
  rw [hule]
  by_cases h : elem.toNat < piv.toNat
  · have hnot : ¬(piv.toNat ≤ elem.toNat) := by omega
    simp only [hnot, h, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · have hpos : piv.toNat ≤ elem.toNat := by omega
    simp only [hpos, h, decide_true, decide_false, ↓reduceIte]; simp

private theorem listSwap_zero_eq_set_set {α : Type} (xs : List α) {i : Nat}
    (h0 : 0 < xs.length) (hi : i < xs.length) :
    (xs.set 0 (xs[i]'hi)).set i (xs[0]'h0) = listSwap xs 0 i := by
  refine List.ext_getElem (by simp [listSwap_length]) fun k _ hk2 => ?_
  have hk : k < xs.length := by rw [listSwap_length] at hk2; exact hk2
  rw [listSwap_getElem xs h0 hi hk]
  by_cases hki : k = i
  · subst hki; simp
  · rw [List.getElem_set_ne (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp [hki]
    · simp [hki, hk0, List.getElem_set_ne (by omega : 0 ≠ k)]

/-! ## 1. `choose_pivot` (Blocks 25 → 26 / 27 → 28) -/

/-- `choose_pivot` for `quicksort::<u16>` (block 25 to pivot-join block 28):
    uses inline median-of-3 on `[0, 4*(len/8), 7*(len/8)]` when `len < 64` (block 26)
    or calls `median3_rec` (`sym = 1, cc = 21`, block 27) when `len ≥ 64`, leaving the
    slice unmodified and returning `ptr + 2 * pivIdx` with `pivIdx < xs.length`. -/
public theorem quicksortU16_choose_pivot_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22 x23 : BitVec 64} {xs : List (BitVec 16)} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u16ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets => ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (2 * idx))]⌝ ∗
            ptsTo ptr .full (u16ListBytes xs)))
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u16ListBytes xs) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 28
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * pivIdx)),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22, .int .w64 x23,
           .int .w64 14#64, .int .w64 (ab 0)]) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)] := by
  have hArg1 : ptr + (BitVec.ofNat 64 xs.length &&& 0x3ffffffffffffff8#64) =
      ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8))) := by rw [bv64_and_mask_len hLenBound]
  have hArg2 : ptr + (BitVec.ofNat 64 xs.length >>> (3 : Nat)) * 14#64 =
      ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8))) := by rw [bv64_lshr3_mul14 hLenBound]
  have hArg3 : BitVec.ofNat 64 xs.length >>> (3 : Nat) = BitVec.ofNat 64 (xs.length / 8) :=
    bv64_lshr3 hLenBound
  prog_steps_block
  by_cases h64 : 64 ≤ xs.length
  · prog_branch
    prog_steps_block
    refine wpProgOps_call_depth_lemma (A := arm64V4Arch) (F := F)
      (P_callee := ptsTo ptr .full (u16ListBytes xs))
      (Q_callee := fun rets => ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (2 * idx))]⌝ ∗
        ptsTo ptr .full (u16ListBytes xs))
      ?_ (AtomSep.Entails.refl _) ?_
    · env_eval; rw [hArg2, hArg1, hArg3]; exact hMed3 h64
    · intro rets
      change (sepExists (fun idx => ⌜idx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (2 * idx))]⌝ ∗
        ptsTo ptr .full (u16ListBytes xs)) ∗ F) ⊢ _
      rw [sepExists_sepConj_left]; refine sepExists_elim fun idx => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hidx, hrets⟩ => ?_
      subst hrets; refine wpOps_nil_br ?_; env_eval; exact hCont idx hidx
  · prog_branch
    prog_enter
    refine wpOps_load_u16List (i := 0) (by env_eval; simp) (by omega) ?_
    refine wpOps_load_u16List (i := 4 * (xs.length / 8)) (by env_eval; exact hArg1) (by omega) ?_
    refine wpOps_load_u16List (i := 7 * (xs.length / 8)) (by env_eval; exact hArg2) (by omega) ?_
    prog_pure_n 26
    refine wpOps_nil_br ?_; env_eval; rw [hArg1, hArg2]
    have hSel : ∀ (b1 b2 b3 : Bool), ∃ pivIdx, pivIdx < xs.length ∧
        (if (((if b1 = true then 0#32 else 1#32) ^^^ (if b2 = true then 0#32 else 1#32)) != 0#32) = true
          then ptr
          else if (((if b1 = true then 0#32 else 1#32) ^^^ (if b3 = true then 0#32 else 1#32)) != 0#32) = true
            then ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8)))
            else ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8)))) =
        ptr + BitVec.ofNat 64 (2 * pivIdx) := by
      intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3
      all_goals
        simp only [Bool.false_eq_true, ite_true, ite_false,
          show ((0#32 ^^^ 0#32) != 0#32) = false from rfl,
          show ((0#32 ^^^ 1#32) != 0#32) = true from rfl,
          show ((1#32 ^^^ 0#32) != 0#32) = true from rfl,
          show ((1#32 ^^^ 1#32) != 0#32) = false from rfl]
        first
        | exact ⟨7 * (xs.length / 8), by omega, rfl⟩
        | exact ⟨4 * (xs.length / 8), by omega, rfl⟩
        | exact ⟨0, by omega, by simp⟩
    obtain ⟨pivIdx, hpiv, hEq⟩ := hSel
      ((BitVec.zeroExtend 32 xs[4 * (xs.length / 8)]).ule (BitVec.zeroExtend 32 xs[0]))
      ((BitVec.zeroExtend 32 xs[7 * (xs.length / 8)]).ule (BitVec.zeroExtend 32 xs[0]))
      ((BitVec.zeroExtend 32 xs[7 * (xs.length / 8)]).ule (BitVec.zeroExtend 32 xs[4 * (xs.length / 8)]))
    rw [hEq]; exact hCont pivIdx hpiv

/-! ## 2. Equal-Ancestor Partition (Blocks 30 → 31 → 32 → 42 → 43 → 44 → 23) -/

section EqAncPart
variable {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {d : Nat}

private theorem quicksortU16_eq_anc_loop42_wp
    {ptr isLess x22' : BitVec 64} {xs0 : List (BitVec 16)} {pivVal gapVal : BitVec 16} {F : SepProp}
    (hLen : 33 ≤ xs0.length) (hva : ptr.toNat + 2 * xs0.length ≤ 2 ^ 48)
    (hCont : ∀ (ys : List (BitVec 16)) (splitIdx : Nat),
      ys.length = xs0.length → ys.Perm xs0 → 0 < splitIdx → splitIdx ≤ ys.length →
      (∀ i (hi : i < ys.length), i < splitIdx → (ys[i]'hi).toNat ≤ pivVal.toNat) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → pivVal.toNat < (ys[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs0.length - splitIdx)),
           .int .w64 isLess, .int .w64 x22', .int .w64 0#64, .int .w64 14#64, .int .w64 (ab 0)]) :
    ∀ (n : Nat) (xsCur : List (BitVec 16)) (lt r : Nat), n = xs0.length - r →
      LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat ≤ pivVal.toNat)) xs0 xsCur pivVal gapVal lt r →
      (ptsTo ptr .full (u16ListBytes xsCur) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 gapVal) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 42
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * xs0.length)), .int .w64 (ptr + 2#64),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * r)), .int .w64 (BitVec.zeroExtend 64 pivVal),
           .int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (2 * (r - 1))),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 14#64, .int .w64 (ab 0)] := by
  let pred : BitVec 16 → Bool := fun x => decide (x.toNat ≤ pivVal.toNat)
  intro n; refine Nat.strongRecOn n fun n ih => ?_; intro xsCur lt r hn hinv
  have hCurLen := hinv.1; have hr2 := hinv.2.1; have hrle := hinv.2.2.1; have hltle := hinv.2.2.2.1
  have hBound : 2 * xsCur.length ≤ 2 ^ 64 := by omega
  have hLtAddr := bv64_ptr2_add_shl1 ptr (lt := lt) (by omega)
  prog_enter; prog_pure_n 7
  by_cases hEq : r = xs0.length
  · subst hEq
    refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr) (by omega) ?_
    refine wpOps_load_u16_slot (a := ab 0) (dq := .full) (v := gapVal)
      (F := ptsTo ptr .full (u16ListBytes xsCur) ∗ F) (by sep_perm) (by env_eval; simp) ?_
    refine wpOps_store_u16List (i := xs0.length - 1) (v := xsCur[1 + lt]'(by omega))
      (by env_eval) (by env_eval) (by omega) hBound ?_
    prog_pure_n 2
    refine wpOps_load_u16_slot (a := ab 0) (dq := .full) (v := gapVal)
      (F := ptsTo ptr .full (u16ListBytes (xsCur.set (xs0.length - 1) (xsCur[1 + lt]'(by omega)))) ∗ F)
      (by sep_perm) (by env_eval; simp) ?_
    prog_pure_n 9; refine wpOps_store_reclaim_u16_slot ?_
    refine wpOps_store_u16List (i := 1 + lt) (v := gapVal)
      (by env_eval; exact hLtAddr) (by env_eval) (by simp; omega) (by simp; omega) ?_
    prog_pure_n 3
    have hFin := lomutoCyclic_finish_swap pred (hCurLen ▸ hinv); dsimp only at hFin
    let disp := xsCur[1 + lt]'(by omega)
    let xs1 := (xsCur.set (xsCur.length - 1) disp).set (1 + lt) gapVal
    let mid := lt + if pred gapVal then 1 else 0
    let xs2 := listSwap xs1 0 mid
    have hXs1Len : xs1.length = xs0.length := by simp [xs1, hCurLen]
    have hMidLt : mid < xs0.length := by rw [← hCurLen]; exact hFin.1
    rw [show (xsCur.set (xs0.length - 1) (xsCur[1 + lt]'(by omega))).set (1 + lt) gapVal = xs1 by
      simp [xs1, disp, hCurLen]]
    refine wpOps_nil_condBr_false (by env_eval; simp) ?_
    env_eval; rw [bv64_eq_anc_cinc pivVal gapVal lt]
    prog_enter; prog_pure_n 1
    refine wpOps_nil_condBr_false (by env_eval; exact bv64_ule_ofNat_false (by omega) (by change mid < 2 ^ 64; omega) hMidLt) ?_
    env_eval; prog_enter; prog_pure_n 3
    have hMidAddr : ptr + (BitVec.ofNat 64 mid <<< (1 : Nat)) = ptr + BitVec.ofNat 64 (2 * mid) := by
      rw [bv64_ofNat_shl1 (by omega)]
    refine wpOps_load_u16List (i := mid) (by env_eval; exact hMidAddr) (by rw [hXs1Len]; omega) ?_
    refine wpOps_load_u16List (i := 0) (by env_eval; simp) (by rw [hXs1Len]; omega) ?_
    prog_pure_n 4
    refine wpOps_store_u16List (i := 0) (v := xs1[mid]'(by rw [hXs1Len]; omega))
      (by env_eval; simp) (by rfl) (by rw [hXs1Len]; omega) (by rw [hXs1Len]; omega) ?_
    prog_pure_n 3
    refine wpOps_store_u16List (i := mid) (v := xs1[0]'(by rw [hXs1Len]; omega))
      (by env_eval; exact hMidAddr) (by rfl) (by simp [hXs1Len]; omega) (by simp [hXs1Len]; omega) ?_
    prog_pure_n 3; refine wpOps_nil_br ?_; env_eval
    have hSplitAddr : ptr + ((BitVec.ofNat 64 mid + 1#64) <<< (1 : Nat)) =
        ptr + BitVec.ofNat 64 (2 * (mid + 1)) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        bv64_ofNat_shl1 (by omega)]
    have hRemLen : BitVec.ofNat 64 xs0.length - (BitVec.ofNat 64 mid + 1#64) =
        BitVec.ofNat 64 (xs0.length - (mid + 1)) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : mid + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : xs0.length - (mid + 1) < 2 ^ 64)]; omega
    rw [listSwap_zero_eq_set_set xs1 (by rw [hXs1Len]; omega) (by rw [hXs1Len]; omega),
      hSplitAddr, hRemLen]
    refine hCont xs2 (mid + 1) hFin.2.1 hFin.2.2.1 (by omega) (by rw [hFin.2.1]; omega) ?_ ?_
    · intro i hi hilt
      by_cases him : i = mid
      · subst him; rw [hFin.2.2.2.1]; exact Nat.le_refl _
      · exact of_decide_eq_true (hFin.2.2.2.2.1 i hi (by omega))
    · intro i hi hge
      have hnot : ¬(xs2[i]'hi).toNat ≤ pivVal.toNat := of_decide_eq_false (hFin.2.2.2.2.2 i hi (by omega))
      omega
  · have hNe : ptr + BitVec.ofNat 64 (2 * r) ≠ ptr + BitVec.ofNat 64 (2 * xs0.length) := by
      intro h; have := (bv64_ptr_add_eq_iff (by omega) (by omega)).mp h; omega
    have hSelNe : (ptr + BitVec.ofNat 64 (2 * r) == ptr + BitVec.ofNat 64 (2 * xs0.length)) = false := by simp [hNe]
    have hBne : (ptr + BitVec.ofNat 64 (2 * r) != ptr + BitVec.ofNat 64 (2 * xs0.length)) = true := by simp [hNe]
    refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr) (by omega) ?_
    refine wpOps_load_u16List (i := r) (by env_eval; simp [hSelNe]) (by omega) ?_
    refine wpOps_store_u16List (i := r - 1) (v := xsCur[1 + lt]'(by omega))
      (by env_eval) (by env_eval) (by omega) hBound ?_
    prog_pure_n 2
    refine wpOps_load_u16List (i := r) (by env_eval; simp [hSelNe]) (by simp; omega) ?_
    prog_pure_n 9
    refine wpOps_store_u16List (i := 1 + lt)
      (v := (xsCur.set (r - 1) (xsCur[1 + lt]'(by omega)))[r]'(by simp; omega))
      (by env_eval; exact hLtAddr) (by env_eval) (by simp; omega) (by simp; omega) ?_
    prog_pure_n 3
    have hStep := lomutoCyclic_step pred hinv (by omega); dsimp only at hStep
    refine wpOps_nil_condBr_true (by env_eval; exact hBne) ?_; env_eval
    rw [List.getElem_set_ne (by omega : r - 1 ≠ r), bv64_eq_anc_cinc pivVal _ lt,
      bv64_add_stride2 ptr r 1, show ptr + BitVec.ofNat 64 (2 * r) = ptr + BitVec.ofNat 64 (2 * (r + 1 - 1)) by simp]
    exact ih (xs0.length - (r + 1)) (by omega) _ _ (r + 1) rfl hStep

private theorem quicksortU16_eq_anc_loop31_wp
    {ptr isLess x22' : BitVec 64} {xs0 : List (BitVec 16)} {pivVal gapVal : BitVec 16} {F : SepProp}
    (hLen : 33 ≤ xs0.length) (hva : ptr.toNat + 2 * xs0.length ≤ 2 ^ 48)
    (hCont : ∀ (ys : List (BitVec 16)) (splitIdx : Nat),
      ys.length = xs0.length → ys.Perm xs0 → 0 < splitIdx → splitIdx ≤ ys.length →
      (∀ i (hi : i < ys.length), i < splitIdx → (ys[i]'hi).toNat ≤ pivVal.toNat) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → pivVal.toNat < (ys[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs0.length - splitIdx)),
           .int .w64 isLess, .int .w64 x22', .int .w64 0#64, .int .w64 14#64, .int .w64 (ab 0)]) :
    ∀ (n : Nat) (xsCur : List (BitVec 16)) (lt r : Nat), n = xs0.length - r → r < xs0.length - 1 →
      LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat ≤ pivVal.toNat)) xs0 xsCur pivVal gapVal lt r →
      (ptsTo ptr .full (u16ListBytes xsCur) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 gapVal) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 31
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * xs0.length)), .int .w64 (ptr + 2#64),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * r)), .int .w64 (BitVec.zeroExtend 64 pivVal),
           .int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (2 * (xs0.length - 1))),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 14#64, .int .w64 (ab 0)] := by
  let pred : BitVec 16 → Bool := fun x => decide (x.toNat ≤ pivVal.toNat)
  intro n; refine Nat.strongRecOn n fun n ih => ?_; intro xsCur lt r hn hrLt hinv
  have hCurLen := hinv.1; have hr2 := hinv.2.1; have hltle := hinv.2.2.2.1
  have hBound : 2 * xsCur.length ≤ 2 ^ 64 := by omega
  have hLtAddr1 := bv64_ptr2_add_shl1 ptr (lt := lt) (by omega)
  have hRm1Addr := bv64_add_neg2 ptr (i := r) (by omega)
  prog_enter
  refine wpOps_load_u16List (i := r) (by env_eval) (by omega) ?_; prog_pure_n 3
  refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr1) (by omega) ?_; prog_pure_n 4
  refine wpOps_store_u16List (i := r - 1) (v := xsCur[1 + lt]'(by omega))
    (by env_eval; exact hRm1Addr) (by env_eval) (by omega) hBound ?_; prog_pure_n 3
  refine wpOps_store_u16List (i := 1 + lt) (v := xsCur[r]'(by omega))
    (by env_eval; exact hLtAddr1) (by env_eval) (by simp; omega) (by simp; omega) ?_; prog_pure_n 6
  have hStep1 := lomutoCyclic_step pred hinv (by omega); dsimp only at hStep1
  let xs1 := (xsCur.set (r - 1) (xsCur[1 + lt]'(by omega))).set (1 + lt) (xsCur[r]'(by omega))
  let lt1 := lt + if pred (xsCur[r]'(by omega)) then 1 else 0
  have hLt1Eq := bv64_eq_anc_cinc pivVal (xsCur[r]'(by omega)) lt
  have hLt1Len := hStep1.2.2.2.1
  have hLtAddr2 := bv64_ptr2_add_shl1 ptr (lt := lt1) (by omega)
  refine wpOps_load_u16List (i := r + 1) (by env_eval; exact bv64_add_stride2 ptr r 1) (by simp; omega) ?_
  prog_pure_n 3
  refine wpOps_load_u16List (i := 1 + lt1) (by env_eval; rw [hLt1Eq, hLtAddr2]) (by simp; omega) ?_
  prog_pure_n 4
  refine wpOps_store_u16List (i := r) (v := xs1[1 + lt1]'(by simp [xs1]; omega))
    (by rfl) (by rfl) (by simp; omega) (by simp; omega) ?_; prog_pure_n 7
  refine wpOps_store_u16List (i := 1 + lt1) (v := xs1[r + 1]'(by simp [xs1]; omega))
    (by env_eval; rw [hLt1Eq, hLtAddr2]) (by rfl) (by simp; omega) (by simp; omega) ?_; prog_pure_n 1
  have hStep2 := lomutoCyclic_step pred hStep1 (by simp; omega); dsimp only at hStep2
  let xs2 := (xs1.set r (xs1[1 + lt1]'(by simp [xs1]; omega))).set (1 + lt1) (xs1[r + 1]'(by simp [xs1]; omega))
  let lt2 := lt1 + if pred (xs1[r + 1]'(by simp [xs1]; omega)) then 1 else 0
  have hLt2Eq := bv64_eq_anc_cinc pivVal (xs1[r + 1]'(by simp [xs1]; omega)) lt1
  have hRp2Addr := bv64_add_stride2 ptr r 2
  by_cases hMore : r + 2 < xs0.length - 1
  · refine wpOps_nil_condBr_true (by env_eval; rw [hRp2Addr, bv64_ult_ptr_eq (by omega) (by omega)]; exact decide_eq_true (by omega)) ?_
    env_eval; rw [hLt1Eq, hLt2Eq, hRp2Addr]
    exact ih (xs0.length - (r + 2)) (by omega) xs2 lt2 (r + 2) rfl hMore hStep2
  · refine wpOps_nil_condBr_false (by env_eval; rw [hRp2Addr, bv64_ult_ptr_eq (by omega) (by omega)]; exact decide_eq_false (by omega)) ?_
    env_eval; rw [hLt1Eq, hLt2Eq, hRp2Addr]
    prog_enter; prog_pure_n 2; refine wpOps_nil_br ?_; env_eval; rw [bv64_sub_2 ptr (by omega)]
    exact quicksortU16_eq_anc_loop42_wp hLen hva hCont (xs0.length - (r + 2)) xs2 lt2 (r + 2) rfl hStep2

end EqAncPart

/-- Equal-ancestor partition for `quicksort::<u16>` (block 30 to main loop header block 23):
    partitions `xs` around `pivVal = xs[pivIdx]` with predicate `x ≤ pivVal`, restoring
    `ptsToUninit (ab 0) 2` and jumping to block 23 with `anc := 0#64`. -/
public theorem quicksortU16_eq_anc_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22' : BitVec 64} {xs : List (BitVec 16)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60) (hpiv : pivIdx < xs.length)
    (hCont : ∀ (ys : List (BitVec 16)) (splitIdx : Nat),
      ys.length = xs.length → ys.Perm xs → 0 < splitIdx → splitIdx ≤ ys.length →
      (∀ i (hi : i < ys.length), i < splitIdx → (ys[i]'hi).toNat ≤ (xs[pivIdx]'hpiv).toNat) →
      (∀ i (hi : i < ys.length), splitIdx ≤ i → (xs[pivIdx]'hpiv).toNat < (ys[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess, .int .w64 x22', .int .w64 0#64, .int .w64 14#64, .int .w64 (ab 0)]) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 30
        [.int .w64 (ptr + BitVec.ofNat 64 (2 * xs.length)),
         .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hpiv)),
         .int .w64 (BitVec.ofNat 64 (2 * pivIdx)),
         .int .w64 (BitVec.zeroExtend 64 (xs[0]'(by omega))),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22', .int .w64 14#64, .int .w64 (ab 0)] := by
  refine entails_u16List_va_bound (by omega) fun hva => ?_
  have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
  prog_enter; prog_pure_n 1
  refine wpOps_store_u16List (i := 0) (v := xs[pivIdx]'hpiv) (by simp [envGet]) (by simp [envGet]) (by omega) hBound ?_
  prog_pure_n 6
  refine wpOps_store_u16List (i := pivIdx) (v := xs[0]'(by omega)) (by simp [envGet]) (by simp [envGet]) (by simp; omega) (by simp; omega) ?_
  prog_pure_n 4
  rw [listSwap_zero_eq_set_set xs (by omega) hpiv]
  generalize hxsInit : listSwap xs 0 pivIdx = xsInit
  have hInitLen : xsInit.length = xs.length := by rw [← hxsInit]; exact listSwap_length ..
  have hInit0 : xsInit[0]'(by omega) = xs[pivIdx]'hpiv := by
    have h0 : (listSwap xs 0 pivIdx)[0]'(by rw [listSwap_length]; omega) = xs[pivIdx]'hpiv := by
      rw [listSwap_getElem xs (by omega) hpiv (by omega)]
      by_cases h : pivIdx = 0; · subst h; simp
      · simp [Ne.symm h]
    simpa [hxsInit] using h0
  refine wpOps_load_u16List (i := 1) (by simp [envGet]) (by omega) ?_
  refine wpOps_load_u16List (i := 0) (by simp [envGet]) (by omega) ?_
  prog_pure_n 3
  refine wpOps_store_u16_uninit_slot (a := ab 0) (v := xsInit[1]'(by omega))
    (F := ptsTo ptr .full (u16ListBytes xsInit) ∗ F) (by sep_perm) (by simp [envGet]) (by simp [envGet]) ?_
  prog_pure_n 1
  refine wpOps_nil_condBr_false (by env_eval; exact bv64_init_not_ule hLen hva) ?_
  env_eval; rw [bv64_sub_2 ptr (by omega), hInit0]
  have hPerm : (ptsTo (ab 0) .full (Arm64.leBytes16 (xsInit[1]'(by omega))) ∗
      (ptsTo ptr .full (u16ListBytes xsInit) ∗ F)) =
      (ptsTo ptr .full (u16ListBytes xsInit) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 (xsInit[1]'(by omega))) ∗ F) := by sep_perm
  rw [hPerm]
  have hInvInit : LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat ≤ (xs[pivIdx]'hpiv).toNat))
      xs xsInit (xs[pivIdx]'hpiv) (xsInit[1]'(by omega)) 0 2 := by
    have hi := lomutoCyclic_init (fun x : BitVec 16 => decide (x.toNat ≤ (xs[pivIdx]'hpiv).toNat))
      (hxsInit ▸ listSwap_perm xs 0 pivIdx) (by omega)
    rwa [hInit0] at hi
  exact quicksortU16_eq_anc_loop31_wp hLen hva hCont (xs.length - 2) xsInit 0 2 rfl (by omega) hInvInit

/-! ## 3. Normal Partition (Blocks 34 → 35 → 36 → 38 → 39 → 40) -/

section NormPart
variable {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {d : Nat}

private theorem quicksortU16_norm_loop38_wp
    {ptr isLess x22' x23 : BitVec 64} {xs0 : List (BitVec 16)} {pivVal gapVal : BitVec 16} {F : SepProp}
    (hLen : 33 ≤ xs0.length) (hva : ptr.toNat + 2 * xs0.length ≤ 2 ^ 48)
    (hCont : ∀ (xs1 : List (BitVec 16)) (mid : Nat)
      (hxs1Len : xs1.length = xs0.length) (hMid : mid < xs0.length),
      let xs2 := listSwap xs1 0 mid
      xs2.Perm xs0 ∧ xs2[mid]'(by rw [listSwap_length]; omega) = pivVal ∧
      (∀ i (hi : i < xs2.length), i < mid → (xs2[i]'hi).toNat < pivVal.toNat) ∧
      (∀ i (hi : i < xs2.length), mid < i → pivVal.toNat ≤ (xs2[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes xs1) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 40
          [.int .w64 (BitVec.ofNat 64 mid), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)]) :
    ∀ (n : Nat) (xsCur : List (BitVec 16)) (lt r : Nat), n = xs0.length - r →
      LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat < pivVal.toNat)) xs0 xsCur pivVal gapVal lt r →
      (ptsTo ptr .full (u16ListBytes xsCur) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 gapVal) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 38
          [.int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (2 * xs0.length)),
           .int .w64 (ptr + 2#64), .int .w64 (ptr + BitVec.ofNat 64 (2 * r)),
           .int .w64 (BitVec.zeroExtend 64 pivVal), .int .w64 (ptr + BitVec.ofNat 64 (2 * (r - 1))),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
  let pred : BitVec 16 → Bool := fun x => decide (x.toNat < pivVal.toNat)
  intro n; refine Nat.strongRecOn n fun n ih => ?_; intro xsCur lt r hn hinv
  have hCurLen := hinv.1; have hr2 := hinv.2.1; have hrle := hinv.2.2.1; have hltle := hinv.2.2.2.1
  have hBound : 2 * xsCur.length ≤ 2 ^ 64 := by omega
  have hLtAddr := bv64_ptr2_add_shl1 ptr (lt := lt) (by omega)
  prog_enter; prog_pure_n 4
  by_cases hEq : r = xs0.length
  · subst hEq
    refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr) (by omega) ?_
    prog_pure_n 3
    refine wpOps_load_u16_slot (a := ab 0) (dq := .full) (v := gapVal)
      (F := ptsTo ptr .full (u16ListBytes xsCur) ∗ F) (by sep_perm) (by env_eval; simp) ?_
    refine wpOps_store_u16List (i := xs0.length - 1) (v := xsCur[1 + lt]'(by omega))
      (by env_eval) (by env_eval) (by omega) hBound ?_
    refine wpOps_load_u16_slot (a := ab 0) (dq := .full) (v := gapVal)
      (F := ptsTo ptr .full (u16ListBytes (xsCur.set (xs0.length - 1) (xsCur[1 + lt]'(by omega)))) ∗ F)
      (by sep_perm) (by env_eval; simp) ?_
    prog_pure_n 8; refine wpOps_store_reclaim_u16_slot ?_
    refine wpOps_store_u16List (i := 1 + lt) (v := gapVal)
      (by env_eval; exact hLtAddr) (by env_eval) (by simp; omega) (by simp; omega) ?_
    prog_pure_n 6
    have hFin := lomutoCyclic_finish_swap pred (hCurLen ▸ hinv); dsimp only at hFin
    let disp := xsCur[1 + lt]'(by omega)
    let xs1 := (xsCur.set (xsCur.length - 1) disp).set (1 + lt) gapVal
    let mid := lt + if pred gapVal then 1 else 0
    have hXs1Len : xs1.length = xs0.length := by simp [xs1, hCurLen]
    have hMidLt : mid < xs0.length := by rw [← hCurLen]; exact hFin.1
    rw [show (xsCur.set (xs0.length - 1) (xsCur[1 + lt]'(by omega))).set (1 + lt) gapVal = xs1 by
      simp [xs1, disp, hCurLen]]
    refine wpOps_nil_condBr_false (by env_eval; simp) ?_
    env_eval; rw [bv64_norm_cinc pivVal gapVal lt]
    prog_enter; prog_pure_n 1
    refine wpOps_nil_condBr_false (by env_eval; exact bv64_ule_ofNat_false (by omega) (by change mid < 2 ^ 64; omega) hMidLt) ?_
    env_eval
    refine hCont xs1 mid hXs1Len hMidLt ⟨hFin.2.2.1, hFin.2.2.2.1, ?_, ?_⟩
    · intro i hi hltm; exact of_decide_eq_true (hFin.2.2.2.2.1 i hi hltm)
    · intro i hi hgtm
      have hnot : ¬(listSwap xs1 0 mid)[i].toNat < pivVal.toNat :=
        of_decide_eq_false (hFin.2.2.2.2.2 i hi hgtm)
      omega
  · have hNe : ptr + BitVec.ofNat 64 (2 * r) ≠ ptr + BitVec.ofNat 64 (2 * xs0.length) := by
      intro h; have := (bv64_ptr_add_eq_iff (by omega) (by omega)).mp h; omega
    have hSelNe : (ptr + BitVec.ofNat 64 (2 * r) == ptr + BitVec.ofNat 64 (2 * xs0.length)) = false := by simp [hNe]
    have hBne : (ptr + BitVec.ofNat 64 (2 * r) != ptr + BitVec.ofNat 64 (2 * xs0.length)) = true := by simp [hNe]
    refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr) (by omega) ?_
    prog_pure_n 3
    refine wpOps_load_u16List (i := r) (by env_eval; simp [hSelNe]) (by omega) ?_
    refine wpOps_store_u16List (i := r - 1) (v := xsCur[1 + lt]'(by omega))
      (by env_eval) (by env_eval) (by omega) hBound ?_
    refine wpOps_load_u16List (i := r) (by env_eval; simp [hSelNe]) (by simp; omega) ?_
    prog_pure_n 8
    refine wpOps_store_u16List (i := 1 + lt)
      (v := (xsCur.set (r - 1) (xsCur[1 + lt]'(by omega)))[r]'(by simp; omega))
      (by env_eval; exact hLtAddr) (by env_eval) (by simp; omega) (by simp; omega) ?_
    prog_pure_n 6
    have hStep := lomutoCyclic_step pred hinv (by omega); dsimp only at hStep
    refine wpOps_nil_condBr_true (by env_eval; exact hBne) ?_; env_eval
    rw [List.getElem_set_ne (by omega : r - 1 ≠ r), bv64_norm_cinc pivVal _ lt,
      bv64_add_stride2 ptr r 1, show ptr + BitVec.ofNat 64 (2 * r) = ptr + BitVec.ofNat 64 (2 * (r + 1 - 1)) by simp]
    exact ih (xs0.length - (r + 1)) (by omega) _ _ (r + 1) rfl hStep

private theorem quicksortU16_norm_loop35_wp
    {ptr isLess x22' x23 : BitVec 64} {xs0 : List (BitVec 16)} {pivVal gapVal : BitVec 16} {F : SepProp}
    (hLen : 33 ≤ xs0.length) (hva : ptr.toNat + 2 * xs0.length ≤ 2 ^ 48)
    (hCont : ∀ (xs1 : List (BitVec 16)) (mid : Nat)
      (hxs1Len : xs1.length = xs0.length) (hMid : mid < xs0.length),
      let xs2 := listSwap xs1 0 mid
      xs2.Perm xs0 ∧ xs2[mid]'(by rw [listSwap_length]; omega) = pivVal ∧
      (∀ i (hi : i < xs2.length), i < mid → (xs2[i]'hi).toNat < pivVal.toNat) ∧
      (∀ i (hi : i < xs2.length), mid < i → pivVal.toNat ≤ (xs2[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes xs1) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 40
          [.int .w64 (BitVec.ofNat 64 mid), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)]) :
    ∀ (n : Nat) (xsCur : List (BitVec 16)) (lt r : Nat), n = xs0.length - r → r < xs0.length - 1 →
      LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat < pivVal.toNat)) xs0 xsCur pivVal gapVal lt r →
      (ptsTo ptr .full (u16ListBytes xsCur) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 gapVal) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 35
          [.int .w64 (BitVec.ofNat 64 lt), .int .w64 (ptr + BitVec.ofNat 64 (2 * xs0.length)),
           .int .w64 (ptr + 2#64), .int .w64 (ptr + BitVec.ofNat 64 (2 * r)),
           .int .w64 (BitVec.zeroExtend 64 pivVal), .int .w64 (ptr + BitVec.ofNat 64 (2 * (xs0.length - 1))),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
  let pred : BitVec 16 → Bool := fun x => decide (x.toNat < pivVal.toNat)
  intro n; refine Nat.strongRecOn n fun n ih => ?_; intro xsCur lt r hn hrLt hinv
  have hCurLen := hinv.1; have hr2 := hinv.2.1; have hltle := hinv.2.2.2.1
  have hBound : 2 * xsCur.length ≤ 2 ^ 64 := by omega
  have hLtAddr1 := bv64_ptr2_add_shl1 ptr (lt := lt) (by omega)
  have hRm1Addr := bv64_add_neg2 ptr (i := r) (by omega)
  prog_enter
  refine wpOps_load_u16List (i := r) (by env_eval) (by omega) ?_; prog_pure_n 3
  refine wpOps_load_u16List (i := 1 + lt) (by env_eval; exact hLtAddr1) (by omega) ?_; prog_pure_n 5
  refine wpOps_store_u16List (i := r - 1) (v := xsCur[1 + lt]'(by omega))
    (by env_eval; exact hRm1Addr) (by env_eval) (by omega) hBound ?_; prog_pure_n 3
  refine wpOps_store_u16List (i := 1 + lt) (v := xsCur[r]'(by omega))
    (by env_eval; exact hLtAddr1) (by env_eval) (by simp; omega) (by simp; omega) ?_; prog_pure_n 5
  have hStep1 := lomutoCyclic_step pred hinv (by omega); dsimp only at hStep1
  let xs1 := (xsCur.set (r - 1) (xsCur[1 + lt]'(by omega))).set (1 + lt) (xsCur[r]'(by omega))
  let lt1 := lt + if pred (xsCur[r]'(by omega)) then 1 else 0
  have hLt1Eq := bv64_norm_cinc pivVal (xsCur[r]'(by omega)) lt
  have hLt1Len := hStep1.2.2.2.1
  have hLtAddr2 := bv64_ptr2_add_shl1 ptr (lt := lt1) (by omega)
  refine wpOps_load_u16List (i := r + 1) (by env_eval; exact bv64_add_stride2 ptr r 1) (by simp; omega) ?_
  prog_pure_n 3
  refine wpOps_load_u16List (i := 1 + lt1) (by env_eval; rw [hLt1Eq, hLtAddr2]) (by simp; omega) ?_
  prog_pure_n 5
  refine wpOps_store_u16List (i := r) (v := xs1[1 + lt1]'(by simp [xs1]; omega))
    (by rfl) (by rfl) (by simp; omega) (by simp; omega) ?_; prog_pure_n 6
  refine wpOps_store_u16List (i := 1 + lt1) (v := xs1[r + 1]'(by simp [xs1]; omega))
    (by env_eval; rw [hLt1Eq, hLtAddr2]) (by rfl) (by simp; omega) (by simp; omega) ?_; prog_pure_n 1
  have hStep2 := lomutoCyclic_step pred hStep1 (by simp; omega); dsimp only at hStep2
  let xs2 := (xs1.set r (xs1[1 + lt1]'(by simp [xs1]; omega))).set (1 + lt1) (xs1[r + 1]'(by simp [xs1]; omega))
  let lt2 := lt1 + if pred (xs1[r + 1]'(by simp [xs1]; omega)) then 1 else 0
  have hLt2Eq := bv64_norm_cinc pivVal (xs1[r + 1]'(by simp [xs1]; omega)) lt1
  have hRp2Addr := bv64_add_stride2 ptr r 2
  by_cases hMore : r + 2 < xs0.length - 1
  · refine wpOps_nil_condBr_true (by env_eval; rw [hRp2Addr, bv64_ult_ptr_eq (by omega) (by omega)]; exact decide_eq_true (by omega)) ?_
    env_eval; rw [hLt1Eq, hLt2Eq, hRp2Addr]
    exact ih (xs0.length - (r + 2)) (by omega) xs2 lt2 (r + 2) rfl hMore hStep2
  · refine wpOps_nil_condBr_false (by env_eval; rw [hRp2Addr, bv64_ult_ptr_eq (by omega) (by omega)]; exact decide_eq_false (by omega)) ?_
    env_eval; rw [hLt1Eq, hLt2Eq, hRp2Addr]
    prog_enter; prog_pure_n 2; refine wpOps_nil_br ?_; env_eval; rw [bv64_sub_2 ptr (by omega)]
    exact quicksortU16_norm_loop38_wp hLen hva hCont (xs0.length - (r + 2)) xs2 lt2 (r + 2) rfl hStep2

end NormPart

/-- Normal partition for `quicksort::<u16>` (block 34 to recursive-call block 40):
    partitions `xs` around `pivVal = xs[pivIdx]` with predicate `x < pivVal`, restoring
    `ptsToUninit (ab 0) 2` and reaching block 40 with `xs1` and `mid < xs.length` such that
    `xs2 := listSwap xs1 0 mid` is a valid partition around `pivVal`. -/
public theorem quicksortU16_normal_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22' x23 : BitVec 64} {xs : List (BitVec 16)} {pivIdx : Nat} {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60) (hpiv : pivIdx < xs.length)
    (hCont : ∀ (xs1 : List (BitVec 16)) (mid : Nat)
      (hxs1Len : xs1.length = xs.length) (hMid : mid < xs.length),
      let xs2 := listSwap xs1 0 mid
      xs2.Perm xs ∧ xs2[mid]'(by rw [listSwap_length]; omega) = xs[pivIdx]'hpiv ∧
      (∀ i (hi : i < xs2.length), i < mid → (xs2[i]'hi).toNat < (xs[pivIdx]'hpiv).toNat) ∧
      (∀ i (hi : i < xs2.length), mid < i → (xs[pivIdx]'hpiv).toNat ≤ (xs2[i]'hi).toNat) →
      (ptsTo ptr .full (u16ListBytes xs1) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 40
          [.int .w64 (BitVec.ofNat 64 mid), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)]) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 34
        [.int .w64 (ptr + BitVec.ofNat 64 (2 * xs.length)),
         .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hpiv)),
         .int .w64 (BitVec.ofNat 64 (2 * pivIdx)),
         .int .w64 (BitVec.zeroExtend 64 (xs[0]'(by omega))),
         .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
  refine entails_u16List_va_bound (by omega) fun hva => ?_
  have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
  prog_enter; prog_pure_n 1
  refine wpOps_store_u16List (i := 0) (v := xs[pivIdx]'hpiv) (by simp [envGet]) (by simp [envGet]) (by omega) hBound ?_
  prog_pure_n 6
  refine wpOps_store_u16List (i := pivIdx) (v := xs[0]'(by omega)) (by simp [envGet]) (by simp [envGet]) (by simp; omega) (by simp; omega) ?_
  prog_pure_n 5
  rw [listSwap_zero_eq_set_set xs (by omega) hpiv]
  generalize hxsInit : listSwap xs 0 pivIdx = xsInit
  have hInitLen : xsInit.length = xs.length := by rw [← hxsInit]; exact listSwap_length ..
  have hInit0 : xsInit[0]'(by omega) = xs[pivIdx]'hpiv := by
    have h0 : (listSwap xs 0 pivIdx)[0]'(by rw [listSwap_length]; omega) = xs[pivIdx]'hpiv := by
      rw [listSwap_getElem xs (by omega) hpiv (by omega)]
      by_cases h : pivIdx = 0; · subst h; simp
      · simp [Ne.symm h]
    simpa [hxsInit] using h0
  refine wpOps_load_u16List (i := 1) (by simp [envGet]) (by omega) ?_
  refine wpOps_load_u16List (i := 0) (by simp [envGet]) (by omega) ?_
  prog_pure_n 3
  refine wpOps_store_u16_uninit_slot (a := ab 0) (v := xsInit[1]'(by omega))
    (F := ptsTo ptr .full (u16ListBytes xsInit) ∗ F) (by sep_perm) (by simp [envGet]) (by simp [envGet]) ?_
  refine wpOps_nil_condBr_false (by env_eval; exact bv64_init_not_ule hLen hva) ?_
  env_eval; rw [bv64_sub_2 ptr (by omega), hInit0]
  have hPerm : (ptsTo (ab 0) .full (Arm64.leBytes16 (xsInit[1]'(by omega))) ∗
      (ptsTo ptr .full (u16ListBytes xsInit) ∗ F)) =
      (ptsTo ptr .full (u16ListBytes xsInit) ∗ ptsTo (ab 0) .full (Arm64.leBytes16 (xsInit[1]'(by omega))) ∗ F) := by sep_perm
  rw [hPerm]
  have hInvInit : LomutoCyclicInv (fun x : BitVec 16 => decide (x.toNat < (xs[pivIdx]'hpiv).toNat))
      xs xsInit (xs[pivIdx]'hpiv) (xsInit[1]'(by omega)) 0 2 := by
    have hi := lomutoCyclic_init (fun x : BitVec 16 => decide (x.toNat < (xs[pivIdx]'hpiv).toNat))
      (hxsInit ▸ listSwap_perm xs 0 pivIdx) (by omega)
    rwa [hInit0] at hi
  exact quicksortU16_norm_loop35_wp hLen hva hCont (xs.length - 2) xsInit 0 2 rfl (by omega) hInvInit

/-! ## 4. Recursive-Call Block 40 & Combined Partition Step (Blocks 25 → 23) -/

/-- Recursive-call block 40 for normal partition (`quicksort::<u16>`):
    swaps `xs1[0]` and `xs1[mid]` into `xs2 := listSwap xs1 0 mid`, invokes the recursive
    `quicksort` call (`sym = 0, cc = 25`) on `[0..mid)`, and jumps to block 23 on `[mid+1..len)`
    with `x23 := ptr + 2 * mid`. -/
public theorem quicksortU16_normal_part_rec_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22' x23 : BitVec 64} {xs1 : List (BitVec 16)} {mid : Nat}
    {Fleft Frest Qleft : SepProp}
    (hLenBound : xs1.length < 2 ^ 60) (hMidLt : mid < xs1.length)
    (hRec :
      let xs2 := listSwap xs1 0 mid
      (ptsTo ptr .full (u16ListBytes (xs2.take mid)) ∗ Fleft) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 mid),
           .int .w64 x23, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x22')),
           .int .w64 isLess]
          (fun rets => ⌜rets = []⌝ ∗ Qleft))
    (hCont :
      let xs2 := listSwap xs1 0 mid
      (Qleft ∗ ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs2[mid]'(by rw [listSwap_length]; exact hMidLt))) ∗
        ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗ Frest) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + 1))),
           .int .w64 (BitVec.ofNat 64 (xs1.length - mid - 1)),
           .int .w64 isLess, .int .w64 x22', .int .w64 (ptr + BitVec.ofNat 64 (2 * mid)),
           .int .w64 14#64, .int .w64 (ab 0)]) :
    (ptsTo ptr .full (u16ListBytes xs1) ∗ Fleft ∗ Frest) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 40
        [.int .w64 (BitVec.ofNat 64 mid), .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 xs1.length), .int .w64 isLess,
         .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
  have hBound : 2 * xs1.length ≤ 2 ^ 64 := by omega
  have hMidAddr : ptr + (BitVec.ofNat 64 mid <<< (1 : Nat)) = ptr + BitVec.ofNat 64 (2 * mid) := by
    rw [bv64_ofNat_shl1 (by omega)]
  prog_enter; prog_pure_n 3
  refine wpOps_load_u16List (i := 0) (by env_eval; simp) (by omega) ?_; prog_pure_n 12
  refine wpOps_load_u16List (i := mid) (by env_eval; exact hMidAddr) hMidLt ?_; prog_pure_n 7
  refine wpOps_store_u16List (i := 0) (v := xs1[mid]'hMidLt) (by env_eval; simp) (by env_eval) (by omega) hBound ?_
  prog_pure_n 3
  refine wpOps_store_u16List (i := mid) (v := xs1[0]'(by omega))
    (by env_eval; exact hMidAddr) (by env_eval) (by simp; omega) (by simp; omega) ?_
  rw [listSwap_zero_eq_set_set xs1 (by omega) hMidLt]
  let xs2 := listSwap xs1 0 mid
  have hXs2Len : xs2.length = xs1.length := listSwap_length ..
  have hRemLen : BitVec.ofNat 64 xs1.length + ~~~(BitVec.ofNat 64 mid) =
      BitVec.ofNat 64 (xs1.length - mid - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : xs1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mid < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : xs1.length - mid - 1 < 2 ^ 64)]
    have hsum : xs1.length + (2 ^ 64 - 1 - mid) = 2 ^ 64 + (xs1.length - mid - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hSplit :
      (ptsTo ptr .full (u16ListBytes xs2) ∗ Fleft ∗ Frest) =
      ((ptsTo ptr .full (u16ListBytes (xs2.take mid)) ∗ Fleft) ∗
        (ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs2[mid]'(by omega))) ∗
          ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗ Frest)) := by
    rw [u16Array_split3 ptr .full xs2 mid (by omega) (by omega)]; sep_perm
  rw [hSplit]
  refine wpProgOps_call_depth_lemma (A := arm64V4Arch)
    (P_callee := ptsTo ptr .full (u16ListBytes (xs2.take mid)) ∗ Fleft)
    (Q_callee := fun rets => ⌜rets = []⌝ ∗ Qleft)
    (F := ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs2[mid]'(by omega))) ∗
      ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗ Frest)
    ?_ (AtomSep.Entails.refl _) ?_
  · env_eval; exact hRec
  · intro rets
    change ((⌜rets = []⌝ ∗ Qleft) ∗ _) ⊢ _
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrets => ?_; subst hrets
    dsimp only [List.reverse_nil, List.nil_append]; prog_pure_n 4
    refine wpOps_nil_br ?_; env_eval
    rw [hMidAddr, bv64_add_stride2 ptr mid 1, hRemLen]
    exact hCont

/-- Combined partition step for `quicksort::<u16>` (block 25 → block 23):
    runs `choose_pivot` (blocks 25–27), decrements `w22`, checks `ancPivotU16Res` (blocks 28–29/33),
    and executes either equal-ancestor partition (blocks 30–32, 42–44 → 23) or normal partition
    plus recursive left-half call (blocks 34–40 → 23). -/
public theorem quicksortU16_partition_step_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {d : Nat} {ptr isLess x22 x23 : BitVec 64} {xs : List (BitVec 16)} {anc : AncPivot 16}
    {F : SepProp}
    (hLen : 33 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hMed3 : 64 ≤ xs.length →
      ptsTo ptr .full (u16ListBytes xs) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21
          [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (4 * (xs.length / 8)))),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (7 * (xs.length / 8)))),
           .int .w64 (BitVec.ofNat 64 (xs.length / 8))]
          (fun rets => ∃ₛ idx : Nat,
            ⌜idx < xs.length ∧ rets = [.int .w64 (ptr + BitVec.ofNat 64 (2 * idx))]⌝ ∗
            ptsTo ptr .full (u16ListBytes xs)))
    (hRec : ∀ (ls : List (BitVec 16)),
      ls.length < xs.length → (∀ x ∈ ls, x ∈ xs) →
      (ptsTo ptr .full (u16ListBytes ls) ∗ ancPivotU16Res anc ls x23) ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 25
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 ls.length),
           .int .w64 x23, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)),
           .int .w64 isLess]
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ls' : List (BitVec 16),
            ⌜UnstableSortedByKey BitVec.toNat ls ls'⌝ ∗
            ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc ls x23))
    (hContEq : ∀ (p : BitVec 64) (dq : Dfrac) (ancVal : BitVec 16)
      (ys : List (BitVec 16)) (splitIdx : Nat),
      anc = some (p, dq, ancVal) → ys.length = xs.length → ys.Perm xs →
      0 < splitIdx → splitIdx ≤ ys.length →
      (∀ x ∈ ys.take splitIdx, x.toNat = ancVal.toNat) →
      (∀ x ∈ ys.drop splitIdx, ancVal.toNat < x.toNat) →
      (ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * splitIdx)),
           .int .w64 (BitVec.ofNat 64 (xs.length - splitIdx)),
           .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)),
           .int .w64 0#64, .int .w64 14#64, .int .w64 (ab 0)])
    (hContNorm : ∀ (ls ls' rs : List (BitVec 16)) (pivVal : BitVec 16),
      (ls ++ pivVal :: rs).Perm xs →
      UnstableSortedByKey BitVec.toNat ls ls' →
      (∀ x ∈ ls, x.toNat < pivVal.toNat) →
      (∀ x ∈ rs, pivVal.toNat ≤ x.toNat) →
      (ptsTo ptr .full (u16ListBytes ls') ∗
        ptsTo (ptr + BitVec.ofNat 64 (2 * ls.length)) .full (Arm64.leBytes16 pivVal) ∗
        ptsTo (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))) .full (u16ListBytes rs) ∗
        ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 23
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * (ls.length + 1))),
           .int .w64 (BitVec.ofNat 64 rs.length),
           .int .w64 isLess, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * ls.length)),
           .int .w64 14#64, .int .w64 (ab 0)]) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 25
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 isLess, .int .w64 x22, .int .w64 x23,
         .int .w64 14#64, .int .w64 (ab 0)] := by
  refine quicksortU16_choose_pivot_wp hLen hLenBound hMed3 fun pivIdx hpiv => ?_
  -- Block 28: endPtr, x22', pivOff, cbz x23
  let x22' := BitVec.zeroExtend 64 (BitVec.truncate 32 x22 - 1#32)
  have hEndAddr : ptr + (BitVec.ofNat 64 xs.length <<< (1 : Nat)) =
      ptr + BitVec.ofNat 64 (2 * xs.length) := by rw [bv64_ofNat_shl1 (by omega)]
  have hPivOff : (ptr + BitVec.ofNat 64 (2 * pivIdx)) - ptr = BitVec.ofNat 64 (2 * pivIdx) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hTr22 : BitVec.truncate 32 x22' = BitVec.truncate 32 x22 - 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [x22', BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt := (BitVec.setWidth 32 x22 - 1#32).isLt
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  have hNormFrom34
      (hAncPure : ∀ p dq v, anc = some (p, dq, v) → x23 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat) :
      (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ (ancPivotU16Res anc xs x23 ∗ F)) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit 34
          [.int .w64 (ptr + BitVec.ofNat 64 (2 * xs.length)),
           .int .w64 (BitVec.zeroExtend 64 (xs[pivIdx]'hpiv)),
           .int .w64 (BitVec.ofNat 64 (2 * pivIdx)),
           .int .w64 (BitVec.zeroExtend 64 (xs[0]'(by omega))),
           .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 isLess, .int .w64 x22', .int .w64 x23, .int .w64 14#64, .int .w64 (ab 0)] := by
    refine quicksortU16_normal_part_wp hLen hLenBound hpiv fun xs1 mid hxs1Len hMid ⟨hPerm, hAtMid, hLt, hGe⟩ => ?_
    let xs2 := listSwap xs1 0 mid
    have hXs2Len : xs2.length = xs.length := by rw [listSwap_length, hxs1Len]
    have hSub : ∀ x ∈ xs2.take mid, x ∈ xs := fun x hx =>
      hPerm.mem_iff.mp (List.mem_of_mem_take hx)
    have hAncWeaken : ancPivotU16Res anc xs x23 ⊢ ancPivotU16Res anc (xs2.take mid) x23 := by
      cases anc with
      | none => exact AtomSep.Entails.refl _
      | some t =>
        rcases t with ⟨p, dq, v⟩
        simp only [ancPivotU16Res]
        refine pure_sepConj_elim_left fun ⟨hx, hne, hall⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx, hne, fun x hx' => hall x (hSub x hx')⟩ (AtomSep.Entails.refl _)
    have hPermSep :
        (ptsTo ptr .full (u16ListBytes xs1) ∗ ptsToUninit (ab 0) 2 ∗ (ancPivotU16Res anc xs x23 ∗ F)) ⊢
        (ptsTo ptr .full (u16ListBytes xs1) ∗ ancPivotU16Res anc (xs2.take mid) x23 ∗
          (ptsToUninit (ab 0) 2 ∗ F)) := by
      have h1 : (ptsTo ptr .full (u16ListBytes xs1) ∗ ptsToUninit (ab 0) 2 ∗ (ancPivotU16Res anc xs x23 ∗ F)) =
          (ptsTo ptr .full (u16ListBytes xs1) ∗ ancPivotU16Res anc xs x23 ∗ (ptsToUninit (ab 0) 2 ∗ F)) := by sep_perm
      rw [h1]
      exact sepConj_mono (AtomSep.Entails.refl _) (sepConj_mono hAncWeaken (AtomSep.Entails.refl _))
    refine AtomSep.Entails.trans hPermSep ?_
    have hMid1 : mid < xs1.length := by omega
    rw [← hxs1Len]
    refine quicksortU16_normal_part_rec_wp (by omega) hMid1
      (Qleft := ∃ₛ ls' : List (BitVec 16), ⌜UnstableSortedByKey BitVec.toNat (xs2.take mid) ls'⌝ ∗
        ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc (xs2.take mid) x23) ?_ ?_
    · have hTkLen : (xs2.take mid).length = mid := by simp [hXs2Len]; omega
      have hCall := hRec (xs2.take mid) (by omega) hSub
      simpa [hTkLen, hTr22] using hCall
    · change (sepExists (fun ls' => ⌜UnstableSortedByKey BitVec.toNat (xs2.take mid) ls'⌝ ∗
        ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc (xs2.take mid) x23) ∗ _) ⊢ _
      rw [sepExists_sepConj_left]; refine sepExists_elim fun ls' => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hSort => ?_
      have hAncRestore : ancPivotU16Res anc (xs2.take mid) x23 ⊢ ancPivotU16Res anc xs x23 := by
        cases hAnc' : anc with
        | none => exact AtomSep.Entails.refl _
        | some t =>
          rcases t with ⟨p, dq, v⟩
          simp only [ancPivotU16Res]
          refine pure_sepConj_elim_left fun _ => ?_
          exact pure_sepConj_intro_left (hAncPure p dq v hAnc') (AtomSep.Entails.refl _)
      have hLsLen : (xs2.take mid).length = mid := by simp [hXs2Len]; omega
      have hRsLen : (xs2.drop (mid + 1)).length = xs1.length - mid - 1 := by simp [hXs2Len, hxs1Len]; omega
      have hPermSplit : (xs2.take mid ++ (xs[pivIdx]'hpiv) :: xs2.drop (mid + 1)).Perm xs := by
        rw [← hAtMid, ← List.drop_eq_getElem_cons (by omega : mid < xs2.length), List.take_append_drop]
        exact hPerm
      have hLsLt : ∀ x ∈ xs2.take mid, x.toNat < (xs[pivIdx]'hpiv).toNat := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.getElem_take]
        exact hLt i (by simp [hXs2Len, xs2] at hi ⊢; omega) (by simp at hi; omega)
      have hRsGe : ∀ x ∈ xs2.drop (mid + 1), (xs[pivIdx]'hpiv).toNat ≤ x.toNat := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.getElem_drop]
        exact hGe (mid + 1 + i) (by simp [hXs2Len, xs2] at hi ⊢; omega) (by omega)
      have hLhs :
          ((ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc (xs2.take mid) x23) ∗
            (ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs2[mid]'(by rw [listSwap_length]; exact hMid1))) ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
              (ptsToUninit (ab 0) 2 ∗ F))) ⊢
          (ptsTo ptr .full (u16ListBytes ls') ∗
            ptsTo (ptr + BitVec.ofNat 64 (2 * (xs2.take mid).length)) .full (Arm64.leBytes16 (xs[pivIdx]'hpiv)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (2 * ((xs2.take mid).length + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
            ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗ F) := by
        rw [hAtMid, hLsLen]
        have h1 :
            ((ptsTo ptr .full (u16ListBytes ls') ∗ ancPivotU16Res anc (xs2.take mid) x23) ∗
              (ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs[pivIdx]'hpiv)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
                (ptsToUninit (ab 0) 2 ∗ F))) =
            (ancPivotU16Res anc (xs2.take mid) x23 ∗
              (ptsTo ptr .full (u16ListBytes ls') ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs[pivIdx]'hpiv)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
                ptsToUninit (ab 0) 2 ∗ F)) := by sep_perm
        have h2 :
            (ancPivotU16Res anc xs x23 ∗
              (ptsTo ptr .full (u16ListBytes ls') ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs[pivIdx]'hpiv)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
                ptsToUninit (ab 0) 2 ∗ F)) =
            (ptsTo ptr .full (u16ListBytes ls') ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 (xs[pivIdx]'hpiv)) ∗
              ptsTo (ptr + BitVec.ofNat 64 (2 * (mid + 1))) .full (u16ListBytes (xs2.drop (mid + 1))) ∗
              ancPivotU16Res anc xs x23 ∗ ptsToUninit (ab 0) 2 ∗ F) := by sep_perm
        rw [h1, ← h2]
        exact sepConj_mono hAncRestore (AtomSep.Entails.refl _)
      refine AtomSep.Entails.trans hLhs ?_
      have hCall := hContNorm (xs2.take mid) ls' (xs2.drop (mid + 1)) (xs[pivIdx]'hpiv)
        hPermSplit hSort hLsLt hRsGe
      simpa [hLsLen, hRsLen] using hCall
  cases hAnc : anc with
  | none =>
    simp only [ancPivotU16Res]
    have hSwap : (ptsTo ptr .full (u16ListBytes xs) ∗ ⌜x23 = 0#64⌝ ∗ ptsToUninit (ab 0) 2 ∗ F) =
        (⌜x23 = 0#64⌝ ∗ (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F)) := by sep_perm
    rw [hSwap]; refine pure_sepConj_elim_left fun hx23 => ?_; subst hx23
    prog_enter; prog_pure_n 10
    refine wpOps_nil_condBr_true (by env_eval) ?_; env_eval; rw [hEndAddr, hPivOff]
    prog_enter
    refine wpOps_load_u16List (i := 0) (by env_eval; simp) (by omega) ?_; prog_pure_n 2
    refine wpOps_load_u16List (i := pivIdx) (by env_eval) hpiv ?_; prog_pure_n 1
    refine wpOps_nil_br ?_; env_eval
    have hRestore : (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
        (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ (ancPivotU16Res none xs 0#64 ∗ F)) := by
      dsimp only [ancPivotU16Res]
      rw [show (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ (⌜(0#64 : BitVec 64) = 0#64⌝ ∗ F)) =
        (⌜(0#64 : BitVec 64) = 0#64⌝ ∗ (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F)) by sep_perm]
      exact pure_sepConj_intro_left rfl (AtomSep.Entails.refl _)
    exact AtomSep.Entails.trans hRestore (by simpa [hAnc] using hNormFrom34 (by simp [hAnc]))
  | some t =>
    rcases t with ⟨p, dq, ancVal⟩
    simp only [ancPivotU16Res]
    have hPull : (ptsTo ptr .full (u16ListBytes xs) ∗
        (⌜x23 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes16 ancVal)) ∗
        ptsToUninit (ab 0) 2 ∗ F) =
        (⌜x23 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
          (ptsTo ptr .full (u16ListBytes xs) ∗ ptsTo p dq (Arm64.leBytes16 ancVal) ∗ ptsToUninit (ab 0) 2 ∗ F)) := by sep_perm
    rw [hPull]; refine pure_sepConj_elim_left fun ⟨hx23, hpNe, hAncAll⟩ => ?_; subst x23
    prog_enter; prog_pure_n 10
    have hBeqFalse : (p == 0#64) = false := by simp [hpNe]
    refine wpOps_nil_condBr_false (by env_eval; exact hBeqFalse) ?_; env_eval; rw [hEndAddr, hPivOff]
    -- Block 29: load ancVal, xs[pivIdx], xs[0], compare ancVal < xs[pivIdx]
    prog_enter
    refine wpOps_load_u16_slot (a := p) (dq := dq) (v := ancVal)
      (F := ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ F) (by sep_perm) (by env_eval) ?_
    prog_pure_n 1
    refine wpOps_load_u16List (i := pivIdx) (by env_eval) hpiv ?_; prog_pure_n 1
    refine wpOps_load_u16List (i := 0) (by env_eval; simp) (by omega) ?_; prog_pure_n 4
    have hCmpEq : (BitVec.zeroExtend 32 ancVal).ult (BitVec.zeroExtend 32 (xs[pivIdx]'hpiv)) =
        decide (ancVal.toNat < (xs[pivIdx]'hpiv).toNat) := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := ancVal.isLt; omega : ancVal.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by have := (xs[pivIdx]'hpiv).isLt; omega : (xs[pivIdx]'hpiv).toNat < 2 ^ 32)]
    by_cases hLtPiv : ancVal.toNat < (xs[pivIdx]'hpiv).toNat
    · refine wpOps_nil_condBr_true (by env_eval; rw [hCmpEq]; exact decide_eq_true hLtPiv) ?_; env_eval
      have hRestore : (ptsTo ptr .full (u16ListBytes xs) ∗ ptsTo p dq (Arm64.leBytes16 ancVal) ∗ ptsToUninit (ab 0) 2 ∗ F) ⊢
          (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ (ancPivotU16Res (some (p, dq, ancVal)) xs p ∗ F)) := by
        dsimp only [ancPivotU16Res]
        rw [show (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗
            ((⌜p = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes16 ancVal)) ∗ F)) =
          (⌜p = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
            (ptsTo ptr .full (u16ListBytes xs) ∗ ptsTo p dq (Arm64.leBytes16 ancVal) ∗ ptsToUninit (ab 0) 2 ∗ F)) by sep_perm]
        exact pure_sepConj_intro_left ⟨rfl, hpNe, hAncAll⟩ (AtomSep.Entails.refl _)
      exact AtomSep.Entails.trans hRestore
        (by simpa [hAnc] using hNormFrom34 (by intro p' dq' v' h'; rw [hAnc] at h'; cases h'; exact ⟨rfl, hpNe, hAncAll⟩))
    · refine wpOps_nil_condBr_false (by env_eval; rw [hCmpEq]; exact decide_eq_false hLtPiv) ?_; env_eval
      have hPivGe : ancVal.toNat ≤ (xs[pivIdx]'hpiv).toNat := hAncAll _ (List.getElem_mem hpiv)
      have hPivEq : (xs[pivIdx]'hpiv).toNat = ancVal.toNat := by omega
      have hSepEq : (ptsTo ptr .full (u16ListBytes xs) ∗ ptsTo p dq (Arm64.leBytes16 ancVal) ∗ ptsToUninit (ab 0) 2 ∗ F) =
          (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 2 ∗ (ptsTo p dq (Arm64.leBytes16 ancVal) ∗ F)) := by sep_perm
      rw [hSepEq]
      refine quicksortU16_eq_anc_part_wp hLen hLenBound hpiv fun ys splitIdx hYsLen hYsPerm hSpPos hSpLe hLePiv hGtPiv => ?_
      have hRestore : (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 2 ∗ (ptsTo p dq (Arm64.leBytes16 ancVal) ∗ F)) ⊢
          (ptsTo ptr .full (u16ListBytes ys) ∗ ancPivotU16Res anc xs p ∗ ptsToUninit (ab 0) 2 ∗ F) := by
        subst hAnc; dsimp only [ancPivotU16Res]
        rw [show (ptsTo ptr .full (u16ListBytes ys) ∗
            (⌜p = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗ ptsTo p dq (Arm64.leBytes16 ancVal)) ∗
            ptsToUninit (ab 0) 2 ∗ F) =
          (⌜p = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, ancVal.toNat ≤ x.toNat⌝ ∗
            (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 2 ∗ (ptsTo p dq (Arm64.leBytes16 ancVal) ∗ F))) by sep_perm]
        exact pure_sepConj_intro_left ⟨rfl, hpNe, hAncAll⟩ (AtomSep.Entails.refl _)
      refine AtomSep.Entails.trans hRestore ?_
      refine hContEq p dq ancVal ys splitIdx hAnc hYsLen hYsPerm hSpPos hSpLe ?_ ?_
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.getElem_take]
        have hiYs : i < ys.length := by simp at hi; omega
        have hiSp : i < splitIdx := by simp at hi; omega
        have hle := hLePiv i hiYs hiSp
        have hge := hAncAll _ (hYsPerm.mem_iff.mp (List.getElem_mem hiYs))
        omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.getElem_drop]
        have hiYs : splitIdx + i < ys.length := by simp at hi; omega
        have hgt := hGtPiv (splitIdx + i) hiYs (by omega)
        omega

end VerifiedLibraries.RustStd.Sort
