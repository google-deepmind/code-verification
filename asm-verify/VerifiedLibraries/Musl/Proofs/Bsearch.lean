/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Bsearch
public import VerifiedLibraries.Musl.Proofs.BsearchAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.BsearchV4

/-!
# ProofLib V5 `bsearch` Proof (`VerifiedLibraries.Musl.Proofs.Bsearch`)

Canonical zero-relocation ProofLib V5 Tier-0 `MidProg` proof for stock Zig/musl `bsearch`
(`stackNeed = 96 + cmpStack`, `0` relocations, indirect comparator call via `BLR`) backed by
the out-of-source generated `NoTpidr` certificate (`Generated/BsearchV4`):
- `bsearchCmpSpec`: higher-order comparator ABI specification (`compar(key, base + idx * size)`)
- `bsearchSpec`: full `bsearch(key, base, nmemb, size, compar)` ABI specification
- `bsearch_codeAtom_ok`, `bsearch_atom_ok`, `bsearch_codeAtom_sym_ok`, `bsearch_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.BsearchV4

public section

/-- Higher-order comparator ABI specification for `compar(key, base + idx * size)`. -/
@[expose] def bsearchCmpSpec (key base : BitVec 64) (size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (idx : Nat) : AbiSpec where
  stackNeed := cmpStack
  pre := fun rb => ⌜rb.x0 = key ∧ rb.x1 = base + BitVec.ofNat 64 (idx * size)⌝ ∗ Inv
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
      (rb'.x0.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv

/-- ABI specification for `bsearch(key, base, nmemb, size, compar)`. -/
@[expose] def bsearchSpec (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) : AbiSpec where
  stackNeed := 96 + cmpStack
  pre := fun rb =>
    ⌜rb.x0 = key ∧ rb.x1 = base ∧ rb.x2.toNat = nmemb ∧ rb.x3.toNat = size ∧
      rb.x4 = compar⌝ ∗ Inv
  post := fun _ rb' =>
    ⌜rb'.x0 = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv

#derive_abi_frames bsearchCmpSpec
#derive_abi_frames bsearchSpec

end

/-! ## 1. Comparator `V4CallSpec`, `MidProg`, & Bitvector Identities -/

private def cmpV4Spec (key base : BitVec 64) (size : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (idx : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs[0]! = key ∧ xs[1]! = base + BitVec.ofNat 64 (idx * size)⌝ ∗ Inv)
    (fun _ rs =>
      ⌜(rs[0]!.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
        (rs[0]!.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝ ∗ Inv)

private theorem cmp_fnSpecAt
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (key base compar : BitVec 64) (size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (idx : Nat)
    (hCmp : AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx)) :
    ctx ⊢ FnSpecAt onExit compar
      (V4CallSpec.toCallSpec (CallSig.c 2 1 cmpStack .sysv)
        (cmpV4Spec key base size Inv cmpOrd idx)) := by
  refine fnSpecAt_of_abiCallOk_gpr (Nat.le_refl cmpStack) ?_ ?_ hCmp
  · intro rb; simp [aapcs64GprVals, bsearchCmpSpec]; exact Entails.refl _
  · intro rb rb'; simp [aapcs64GprVals, bsearchCmpSpec]; exact Entails.refl _

private def bsearchProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := bsearch_l1, cc := 0 }

private theorem bv64_sub_ofNat_le {lo hi : Nat} (hle : lo ≤ hi) :
    BitVec.ofNat 64 hi - BitVec.ofNat 64 lo = BitVec.ofNat 64 (hi - lo) := by
  have h : hi = (hi - lo) + lo := by omega
  conv => lhs; lhs; rw [h, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_ushiftRight_one_ofNat {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem bv64_mid_eq {lo hi : Nat} (hle : lo ≤ hi) (hhi : hi < 2 ^ 64) :
    BitVec.ofNat 64 lo + ((BitVec.ofNat 64 hi - BitVec.ofNat 64 lo) >>> 1) =
      BitVec.ofNat 64 (lo + (hi - lo) / 2) := by
  rw [bv64_sub_ofNat_le hle, bv64_ushiftRight_one_ofNat (by omega), ← BitVec.ofNat_add]

private theorem bv64_mul_size_eq (mid : Nat) {x3 : BitVec 64} {size : Nat} (hx3 : x3.toNat = size) :
    BitVec.ofNat 64 mid * x3 = BitVec.ofNat 64 (mid * size) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, hx3]

private theorem bv64_ule_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = decide (b ≤ a) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv32_zext64_trunc32 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem matches_bsearchAtomOf (id : AtomId) :
    matchesNoRelocAtom bsearchCanonAtom (bsearchAtomOf id) = true := by
  simp [matchesNoRelocAtom, bsearchCanonAtom, bsearchAtomOf]

/-! ## 2. ProofLib V5 Tier-0 `MidProg` Proof of `bsearch_l1` -/

private def bsearchExt (entry key base compar : BitVec 64) (nmemb size : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) : Arm64EnvCtx where
  symAddr := fun _ => entry
  calls := fun _ _ _ => False
  callsInd := fun tgt ccId sp =>
    tgt = compar ∧ ccId = 1 ∧ ∃ idx, idx < nmemb ∧ sp = cmpV4Spec key base size Inv cmpOrd idx
  callConvs := bsearch_ccTable

private theorem bsearch_loop_wp
    {onExit : ProcessOutcome → Prop} (entry key base compar x3 : BitVec 64)
    (nmemb size : Nat) (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hnm_lt : nmemb < 2 ^ 64) (hx3 : x3.toNat = size)
    (ab : AllocaId → BitVec 64) :
    let ext := bsearchExt entry key base compar nmemb size Inv cmpOrd
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs =>
        ⌜rs[0]! = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv)
    ∀ (m : Nat) (args : List Val),
      (∃ₛ lo hi : Nat, ⌜lo < hi ∧ hi ≤ nmemb ∧ hi - lo = m ∧
        pureBsearchOrd cmpOrd lo hi = pureBsearchOrd cmpOrd 0 nmemb ∧
        args = [.int .w64 compar, .int .w64 x3, .int .w64 base, .int .w64 key,
                .int .w64 (BitVec.ofNat 64 hi), .int .w64 (BitVec.ofNat 64 lo),
                .int .w64 2#64]⌝ ∗ Inv) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } bsearch_l1 ab post post (fun o _ => onExit o) 4 args := by
  intro ext post
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    4 _ (fun m args ih => ?_)
  refine sepExists_elim fun lo => sepExists_elim fun hi => ?_
  refine pure_sepConj_elim_left fun ⟨hlt, hhi, hmEq, hResEq, hArgs⟩ => ?_
  subst hArgs
  let mid := lo + (hi - lo) / 2
  have hmid_lt : mid < nmemb := by omega
  have hmid_bv : BitVec.ofNat 64 lo +
      ((BitVec.ofNat 64 hi - BitVec.ofNat 64 lo) >>> 1) =
      BitVec.ofNat 64 mid := bv64_mid_eq (by omega) (by omega)
  have helem_bv : base + BitVec.ofNat 64 mid * x3 = base + BitVec.ofNat 64 (mid * size) := by
    rw [bv64_mul_size_eq mid hx3]
  prog_steps_block
  have hIndMid : (progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).hasCallInd
      ext compar 1 (cmpV4Spec key base size Inv cmpOrd mid) :=
    ⟨rfl, rfl, mid, hmid_lt, rfl⟩
  prog_ind_call! hIndMid => ret
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, hmid_bv, helem_bv, and_self]
  · rw [sepConj_emp]
    refine pure_sepConj_elim_left fun ⟨hEq, hLt⟩ => ?_
    simp only [List.getElem!_cons_zero] at hEq hLt
    have hShift := bv32_ushiftRight31_eq_slt (ret.truncate 32)
    prog_steps_block
    rcases hOrd : cmpOrd mid with _ | _ | _
    · -- Case `.lt`: recurse on `[lo, mid)` via block 5 → block 3 → (block 7 | block 4)
      rw [hOrd] at hEq hLt
      have hEqF : (ret.truncate 32 == 0#32) = false := by simpa using hEq
      have hLtT : (ret.truncate 32).slt 0#32 = true := by simpa using hLt
      have hResNext : pureBsearchOrd cmpOrd lo mid = pureBsearchOrd cmpOrd 0 nmemb := by
        rw [← hResEq, pureBsearchOrd_step_lt cmpOrd hlt hOrd]
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hShift, hLtT]
      rw [ite_eq_right (by decide)]
      prog_steps_block
      prog_steps_block
      rw [hmid_bv, bv64_ule_ofNat_eq (by omega) (by omega)]
      by_cases hNext : lo < mid
      · rw [ite_eq_right (by simp [show ¬(mid ≤ lo) by omega])]
        refine Entails.trans ?_ (ih (mid - lo) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ lo)
        refine Entails.trans ?_ (sepExists_intro _ mid)
        exact pure_sepConj_intro_left ⟨hNext, by omega, rfl, hResNext, rfl⟩ (Entails.refl _)
      · rw [ite_eq_left (by simp [show mid ≤ lo by omega])]
        prog_steps
        have hNone : pureBsearchOrd cmpOrd 0 nmemb = none := by
          rw [← hResNext, pureBsearchOrd_of_ge cmpOrd (by omega)]
        simp only [post, matchGprList, hNone, bsearchResPtr, List.getElem!_cons_zero]
        exact pure_sepConj_intro_left trivial (Entails.refl _)
    · -- Case `.eq`: found at `mid` via block 5 → block 6 → block 8
      rw [hOrd] at hEq
      have hEqT : (ret.truncate 32 == 0#32) = true := by simpa using hEq
      have hResHit : pureBsearchOrd cmpOrd 0 nmemb = some mid := by
        rw [← hResEq, pureBsearchOrd_step_eq cmpOrd hlt hOrd]
      simp only [hEqT, ↓reduceIte]
      rw [ite_eq_right (by decide)]
      prog_steps_block
      prog_steps
      simp only [post, matchGprList, hResHit, bsearchResPtr, List.getElem!_cons_zero]
      rw [hmid_bv, helem_bv]
      exact pure_sepConj_intro_left rfl (Entails.refl _)
    · -- Case `.gt`: recurse on `[mid + 1, hi)` via block 2 → block 3 → (block 7 | block 4)
      rw [hOrd] at hEq hLt
      have hEqF : (ret.truncate 32 == 0#32) = false := by simpa using hEq
      have hLtF : (ret.truncate 32).slt 0#32 = false := by simpa using hLt
      have hResNext : pureBsearchOrd cmpOrd (mid + 1) hi = pureBsearchOrd cmpOrd 0 nmemb := by
        rw [← hResEq, pureBsearchOrd_step_gt cmpOrd hlt hOrd]
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hShift, hLtF]
      rw [ite_eq_left (by decide)]
      prog_steps_block
      prog_steps_block
      have hmid1 : BitVec.ofNat 64 mid + 1#64 = BitVec.ofNat 64 (mid + 1) :=
        (BitVec.ofNat_add mid 1).symm
      rw [hmid_bv, hmid1, bv64_ule_ofNat_eq (by omega) (by omega)]
      by_cases hNext : mid + 1 < hi
      · rw [ite_eq_right (by simp [show ¬(hi ≤ mid + 1) by omega])]
        refine Entails.trans ?_ (ih (hi - (mid + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (mid + 1))
        refine Entails.trans ?_ (sepExists_intro _ hi)
        exact pure_sepConj_intro_left ⟨hNext, hhi, rfl, hResNext, rfl⟩ (Entails.refl _)
      · rw [ite_eq_left (by simp [show hi ≤ mid + 1 by omega])]
        prog_steps
        have hNone : pureBsearchOrd cmpOrd 0 nmemb = none := by
          rw [← hResNext, pureBsearchOrd_of_ge cmpOrd (by omega)]
        simp only [post, matchGprList, hNone, bsearchResPtr, List.getElem!_cons_zero]
        exact pure_sepConj_intro_left trivial (Entails.refl _)

private theorem bsearch_wp
    {onExit : ProcessOutcome → Prop} (entry key base compar : BitVec 64)
    (nmemb size : Nat) (Inv : SepProp) (cmpOrd : Nat → Ordering) :
    let ext := bsearchExt entry key base compar nmemb size Inv cmpOrd
    ∀ xs : List (BitVec 64), xs.length = 5 →
      (⌜xs[0]! = key ∧ xs[1]! = base ∧ xs[2]!.toNat = nmemb ∧ xs[3]!.toNat = size ∧
        xs[4]! = compar⌝ ∗ Inv) ⊢
      wpProgCall arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 (xs.map (Val.int .w64))
        (fun rets => matchGprList 1 rets (fun rs =>
          ⌜rs[0]! = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv)) := by
  intro ext xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    simp at hLen
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hx0 hx1 hx2 hx3 hx4
  subst x0 x1 x4
  have hnm_lt : nmemb < 2 ^ 64 := by rw [← hx2]; exact x2.isLt
  prog_inline
  intro ab _
  prog_steps_block
  by_cases hz : x2 = 0#64
  · subst hz
    rw [ite_eq_left (by decide)]
    prog_steps
    have hnm0 : nmemb = 0 := by simpa using hx2.symm
    have hNone : pureBsearchOrd cmpOrd 0 nmemb = none := by
      rw [hnm0, pureBsearchOrd_of_ge cmpOrd (Nat.le_refl 0)]
    simp only [matchGprList, hNone, bsearchResPtr, List.getElem!_cons_zero]
    exact pure_sepConj_intro_left trivial (Entails.refl _)
  · have hcond : (x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
    have hpos : 0 < nmemb := by
      rcases Nat.eq_zero_or_pos nmemb with h0 | hp
      · exfalso; apply hz; apply BitVec.eq_of_toNat_eq; simp [hx2, h0]
      · exact hp
    have hx2_eq : x2 = BitVec.ofNat 64 nmemb := by
      apply BitVec.eq_of_toNat_eq; simp [hx2, Nat.mod_eq_of_lt hnm_lt]
    rw [ite_eq_right (by simp [hcond])]
    prog_steps_block
    refine Entails.trans ?_
      (bsearch_loop_wp entry key base compar x3 nmemb size Inv cmpOrd hnm_lt hx3 ab nmemb _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ nmemb)
    exact pure_sepConj_intro_left ⟨hpos, Nat.le_refl _, by omega, rfl, by simp [hx2_eq]⟩
      (Entails.refl _)

/-! ## 3. Public Template Theorems -/

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `bsearch` (`0` relocations, `NoTpidr`,
    symbolic comparator stack `cmpStack` with total `stackNeed := 96 + cmpStack`). -/
theorem bsearch_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) := by
  let ext := bsearchExt (pl.atomAddr atom.id) key base compar nmemb size Inv cmpOrd
  have hCc0 : bsearch_ccTable.lookup 0 = some bsearch_cc := by decide
  have hCc0' : bsearch_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide
  have hLinked : Arm64ProgLinked onExit ctx bsearchProg ext (fun _ => 96 + cmpStack) .sysv :=
    arm64ProgLinked_single
      (by intro _ _ _ _ _ hCall; cases hCall)
      hCc0
      (fun envCtx _ hInd _ _ =>
        (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bsearchCanonAtom
          (constAtomAddrPlacement atom.id pl) ctx bsearch_ccTable bsearch_cc bsearch_hints bsearch_l1
          envCtx cmpStack (fun _ => 0)
          (by decide)
          (by intro l hl; exact hl)
          (Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch))
          (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
          bsearch_atom_ok
          bsearch_no_tpidr
          (by intro _ h; cases h)
          (by intro _ _ _ _ h; cases h)
          (hIndCalls := fun desc calleeCc targetPc spec hDesc hLookup hCall => by
            simp only [bsearch_hints, List.mem_singleton] at hDesc
            subst hDesc
            have hCc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
              have : bsearch_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
              rw [this] at hLookup; exact (Option.some.inj hLookup).symm
            subst hCc
            rw [hInd] at hCall
            rcases hCall with ⟨hTgt, _, idx, hIdx, rfl⟩
            subst hTgt
            exact ⟨cmpStack, CallSig.c 2 1 cmpStack .sysv, Nat.le_refl _,
              callConvToCallSig?_aapcs64C 2 1 cmpStack .sysv (by omega) (by omega),
              cmp_fnSpecAt key base targetPc size cmpStack Inv cmpOrd idx (hcmp idx hIdx)⟩)).forget)
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked
    hCc0'
    (Nat.le_refl _)
    (fun xs => ⌜xs[0]! = key ∧ xs[1]! = base ∧ xs[2]!.toNat = nmemb ∧ xs[3]!.toNat = size ∧
      xs[4]! = compar⌝ ∗ Inv)
    (fun _ rs => ⌜rs[0]! = bsearchResPtr base size (pureBsearchOrd cmpOrd 0 nmemb)⌝ ∗ Inv)
    (fun rb => by simp [aapcs64GprVals, bsearchSpec]; exact Entails.refl _)
    (fun rb rb' => by simp [aapcs64GprVals, bsearchSpec]; exact Entails.refl _)
    (fun xs hLen => Entails.trans (by sep_cancel)
      (bsearch_wp (pl.atomAddr atom.id) key base compar nmemb size Inv cmpOrd xs hLen))

/-- `AtomId`-parametric ProofLib V5 proof for `bsearch` over `bsearchAtomOf id`. -/
theorem bsearch_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) :=
  bsearch_codeAtom_ok hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp
    (matches_bsearchAtomOf id)

/-- Symbol-address ProofLib V5 proof for `bsearch` over any matching `CodeAtom`. -/
theorem bsearch_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "bsearch" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) := by
  rw [hsym]
  exact bsearch_codeAtom_ok hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp hMatch

/-- Symbol-address ProofLib V5 proof for `bsearch` over `bsearchAtomOf id`. -/
theorem bsearch_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "bsearch" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (key base compar : BitVec 64) (nmemb size cmpStack : Nat)
    (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (hcmp : ∀ idx < nmemb,
      AbiCallOk onExit compar ctx (bsearchCmpSpec key base size cmpStack Inv cmpOrd idx)) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec key base compar nmemb size cmpStack Inv cmpOrd) :=
  bsearch_codeAtom_sym_ok hsym hcode key base compar nmemb size cmpStack Inv cmpOrd hcmp
    (matches_bsearchAtomOf id)

end

end VerifiedLibraries.Musl
