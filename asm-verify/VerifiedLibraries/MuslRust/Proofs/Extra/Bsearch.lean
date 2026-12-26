/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.MuslRust.Proofs.Extra.BsearchAtoms
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Pure.Bsearch
import ProofLib.Arm64.V5
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraBsearchDecomp

/-!
# ProofLib V5 `bsearch` Proof (`VerifiedLibraries.MuslRust.Proofs.Extra.Bsearch`)

Canonical zero-relocation ProofLib V5 Tier-0 `MidProg` proof for stock Rust 1.98.1
`self-contained/libc.a` `bsearch(keyPtr, base, nel, size, cmpPtr)` (`34` insns, `0` relocs,
`stackNeed = 80 + cmpStack`, indirect comparator call via `BLR x25`) backed by
`VerifiedLibraries.MuslRust.Generated.ExtraBsearchDecomp`:
- `bsearchCmpSpec`: higher-order comparator ABI specification (`cmp(keyPtr, base + idx * size)`)
- `bsearchSpec`: full `bsearch` ABI specification (`pureBsearch cmpOrd 0 nel`)
- `bsearch_codeAtom_ok`, `bsearch_atom_ok`, `bsearch_codeAtom_sym_ok`, `bsearch_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5 ProofLib.Core.V5
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.ExtraBsearchDecomp

public section

/-- Higher-order comparator ABI specification for `cmp(keyPtr, base + idx * size)`. -/
@[expose] def bsearchCmpSpec (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size : BitVec 64) (nel : Nat) : AbiSpec where
  stackNeed := cmpStack
  pre rb :=
    Inv ∗ ⌜rb.x0 = keyPtr ∧ ∃ idx : Nat, idx < nel ∧ rb.x1 = base + BitVec.ofNat 64 idx * size⌝
  post rb rb' :=
    Inv ∗ ⌜∀ idx : Nat, idx < nel → rb.x1 = base + BitVec.ofNat 64 idx * size →
      (rb'.x0.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
      (rb'.x0.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝

/-- ABI specification for stock Rust 1.98.1 musl `bsearch(keyPtr, base, nel, size, cmpPtr)`. -/
@[expose] def bsearchSpec (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat) : AbiSpec where
  stackNeed := 80 + cmpStack
  pre rb :=
    Inv ∗ ⌜rb.x0 = keyPtr ∧ rb.x1 = base ∧ rb.x2 = BitVec.ofNat 64 nel ∧
      rb.x3 = size ∧ rb.x4 = cmpPtr ∧ nel < 2 ^ 64⌝
  post _ rb' :=
    Inv ∗ ⌜rb'.x0 = bsearchResPtr base size (pureBsearch cmpOrd 0 nel)⌝

end

private def bsearchCmpV4Spec (Inv : SepProp) (cmpOrd : Nat → Ordering)
    (keyPtr base size : BitVec 64) (nel : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs =>
      Inv ∗ ⌜xs[0]! = keyPtr ∧ ∃ idx : Nat, idx < nel ∧ xs[1]! = base + BitVec.ofNat 64 idx * size⌝)
    (fun xs rs =>
      Inv ∗ ⌜∀ idx : Nat, idx < nel → xs[1]! = base + BitVec.ofNat 64 idx * size →
        (rs[0]!.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
        (rs[0]!.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝)

private theorem bsearchCmp_fnSpecAt
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel)) :
    ctx ⊢ FnSpecAt onExit cmpPtr
      (V4CallSpec.toCallSpec (CallSig.c 2 1 cmpStack .sysv)
        (bsearchCmpV4Spec Inv cmpOrd keyPtr base size nel)) := by
  refine fnSpecAt_of_abiCallOk_gpr (Nat.le_refl cmpStack) ?_ ?_ hCmp
  · intro rb; simp [aapcs64GprVals, bsearchCmpSpec]; exact Entails.refl _
  · intro rb rb'; simp [aapcs64GprVals, bsearchCmpSpec]; exact Entails.refl _

private theorem extraBsearch_lower_l1
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (cmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded bsearchCanonAtom pl)
    (hInd : ∀ targetPc spec, envCtx.callsInd targetPc 1 spec →
      ctx ⊢ FnSpecAt onExit targetPc
        (V4CallSpec.toCallSpec (CallSig.c 2 1 cmpStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr bsearchCanonAtom.id) ctx envCtx
      extraBsearch_cc (80 + cmpStack) .sysv extraBsearch_l1 := by
  have hVen : ctx ⊢ AtomVeneersLoaded bsearchCanonAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)
  exact (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bsearchCanonAtom pl ctx
      extraBsearch_ccTable extraBsearch_cc extraBsearch_hints extraBsearch_l1 envCtx
      cmpStack (fun _ => 0)
      (by decide)
      (fun l hl => by simpa [extraBsearch_cc] using hl)
      hCode hVen extraBsearch_atom_ok extraBsearch_no_tpidr
      (by intro _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hMem hCc hCallInd => by
        simp only [extraBsearch_hints, List.mem_singleton] at hMem
        subst hMem
        have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := by
          have : extraBsearch_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        exact ⟨cmpStack, CallSig.c 2 1 cmpStack .sysv, Nat.le_refl _,
          callConvToCallSig?_aapcs64C 2 1 cmpStack .sysv (by omega) (by omega),
          hInd targetPc spec hCallInd⟩)).forget

private def bsearchProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := extraBsearch_l1, cc := 0 }

private theorem bv64_ushr1_ofNat (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> 1) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem evalOvfPred_subS_zero_w32 (w : BitVec 32) :
    evalOvfPred OvfPred.subS W.w32 w 0#32 = false := by
  simp only [evalOvfPred, W.bits, BitVec.toInt_zero, Int.sub_zero, decide_eq_false_iff_not]
  have hMin : -(2 ^ 31 : Int) ≤ w.toInt := by simpa using BitVec.le_toInt w
  have hMax : w.toInt < 2 ^ 31 := by simpa using @BitVec.toInt_lt 32 w
  omega

private theorem bv64_sub1_sub_half (k : Nat) (hCurLt : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - 1#64 - (BitVec.ofNat 64 (k + 1) >>> 1) =
      BitVec.ofNat 64 (k - (k + 1) / 2) := by
  rw [bv64_ushr1_ofNat (k + 1) hCurLt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bsearch_loop_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hNel : nel < 2 ^ 64) (ab : AllocaId → BitVec 64) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) extraBsearch_ccTable).withCallInd
      cmpPtr 1 (bsearchCmpV4Spec Inv cmpOrd keyPtr base size nel)
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs =>
        Inv ∗ ⌜rs[0]! = bsearchResPtr base size (pureBsearch cmpOrd 0 nel)⌝)
    ∀ (curNel : Nat) (args : List Val),
      (∃ₛ lo : Nat, Inv ∗ ⌜lo + curNel ≤ nel ∧
        args = [Val.int .w64 (BitVec.ofNat 64 curNel),
                Val.int .w64 (base + BitVec.ofNat 64 lo * size),
                Val.int .w64 size, Val.int .w64 keyPtr, Val.int .w64 cmpPtr] ∧
        pureBsearch cmpOrd lo curNel = pureBsearch cmpOrd 0 nel⌝) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } extraBsearch_l1 ab post post (fun o _ => onExit o) 2 args := by
  intro ext post
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    2 _ (fun curNel args ih => ?_)
  refine sepExists_elim fun lo => ?_
  refine pure_sepConj_elim_right fun ⟨hBound, hArgs, hPure⟩ => ?_
  subst hArgs
  prog_steps_block
  cases curNel with
  | zero =>
    have hZero : (BitVec.ofNat 64 0 == 0#64) = true := rfl
    simp only [hZero, ↓reduceIte]
    prog_steps
    have hRes : pureBsearch cmpOrd 0 nel = none := by
      rw [← hPure, pureBsearch_zero]
    simp only [post, matchGprList, hRes, bsearchResPtr, List.getElem!_cons_zero]
    exact pure_sepConj_intro_right trivial (Entails.refl _)
  | succ k =>
    have hCurLt : k + 1 < 2 ^ 64 := by omega
    have hNe : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hToNat := congrArg BitVec.toNat hEq
      simp [Nat.mod_eq_of_lt hCurLt] at hToNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    let half := (k + 1) / 2
    let mid := lo + half
    have hHalfBv : (BitVec.ofNat 64 (k + 1) >>> 1) = BitVec.ofNat 64 half :=
      bv64_ushr1_ofNat (k + 1) hCurLt
    have hMidPtr :
        base + BitVec.ofNat 64 lo * size + (BitVec.ofNat 64 (k + 1) >>> 1) * size =
          base + BitVec.ofNat 64 mid * size := by
      rw [hHalfBv, BitVec.add_assoc, ← BitVec.add_mul, ← BitVec.ofNat_add]
    have hMidLt : mid < nel := by omega
    refine wpOps_callInd_erased_rule_args
      (A := progArch arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (tgt := cmpPtr) (spec := bsearchCmpV4Spec Inv cmpOrd keyPtr base size nel) (F := emp)
      rfl rfl (Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _) ?_ ?_
    · dsimp only [bsearchCmpV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet,
        List.getElem!_cons_zero, List.getElem!_cons_succ]
      change Inv ⊢ (Inv ∗ ⌜keyPtr = keyPtr ∧ ∃ idx, idx < nel ∧
        base + BitVec.ofNat 64 lo * size + (BitVec.ofNat 64 (k + 1) >>> 1) * size =
          base + BitVec.ofNat 64 idx * size⌝) ∗ emp
      rw [sepConj_emp]
      exact pure_sepConj_intro_right ⟨rfl, mid, hMidLt, hMidPtr⟩ (Entails.refl _)
    · intro rets
      dsimp only [bsearchCmpV4Spec, mkV4GprSpec, matchGprList]
      cases rets with
      | nil =>
        change (⌜False⌝ ∗ emp) ⊢ _
        exact pure_sepConj_elim_left False.elim
      | cons r0 rest =>
        cases r0 with
        | v128 _ | bool _ =>
          change (⌜False⌝ ∗ emp) ⊢ _
          exact pure_sepConj_elim_left False.elim
        | int w0 v0 =>
          cases w0 with
          | w8 | w16 | w32 =>
            change (⌜False⌝ ∗ emp) ⊢ _
            exact pure_sepConj_elim_left False.elim
          | w64 =>
            cases rest with
            | cons _ _ =>
              change (⌜False⌝ ∗ emp) ⊢ _
              exact pure_sepConj_elim_left False.elim
            | nil =>
              dsimp only [matchGprList, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ]
              change ((Inv ∗ ⌜∀ idx, idx < nel →
                base + BitVec.ofNat 64 lo * size + (BitVec.ofNat 64 (k + 1) >>> 1) * size =
                  base + BitVec.ofNat 64 idx * size →
                (v0.truncate 32 == 0#32) = decide (cmpOrd idx = .eq) ∧
                (v0.truncate 32).slt 0#32 = decide (cmpOrd idx = .lt)⌝) ∗ emp) ⊢ _
              rw [sepConj_emp]
              refine pure_sepConj_elim_right fun hCmpPost => ?_
              obtain ⟨hEqFlag, hLtFlag⟩ := hCmpPost mid hMidLt hMidPtr
              prog_steps_block
              rw [evalOvfPred_subS_zero_w32, Bool.bne_false, hLtFlag]
              cases hOrd : cmpOrd mid with
              | lt =>
                simp only [decide_true, ↓reduceIte]
                prog_steps_block
                have hPure' : pureBsearch cmpOrd lo half = pureBsearch cmpOrd 0 nel := by
                  rw [← hPure]; simp [pureBsearch, half, mid, hOrd]
                refine Entails.trans ?_ (ih half _ (by omega))
                refine Entails.trans ?_ (sepExists_intro _ lo)
                refine pure_sepConj_intro_right ?_ (Entails.refl _)
                exact ⟨by omega, by simp [hHalfBv], hPure'⟩
              | eq =>
                simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                simp only [hEqFlag, hOrd, decide_true, ↓reduceIte]
                prog_steps
                have hRes : pureBsearch cmpOrd 0 nel = some mid := by
                  rw [← hPure]; simp [pureBsearch, half, mid, hOrd]
                simp only [post, matchGprList, hRes, bsearchResPtr, List.getElem!_cons_zero]
                exact pure_sepConj_intro_right hMidPtr (Entails.refl _)
              | gt =>
                simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                simp only [hEqFlag, hOrd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                have hPure' : pureBsearch cmpOrd (mid + 1) (k - half) = pureBsearch cmpOrd 0 nel := by
                  rw [← hPure]; simp [pureBsearch, half, mid, hOrd]
                have hBase' :
                    base + BitVec.ofNat 64 lo * size + (BitVec.ofNat 64 (k + 1) >>> 1) * size + size =
                      base + BitVec.ofNat 64 (mid + 1) * size := by
                  rw [hMidPtr, BitVec.add_assoc]
                  congr 1
                  rw [BitVec.ofNat_add (x := mid) (y := 1), BitVec.add_mul]
                  change _ = BitVec.ofNat 64 mid * size + 1#64 * size
                  rw [BitVec.one_mul]
                have hNel' :
                    BitVec.ofNat 64 (k + 1) - 1#64 - (BitVec.ofNat 64 (k + 1) >>> 1) =
                      BitVec.ofNat 64 (k - half) :=
                  bv64_sub1_sub_half k hCurLt
                refine Entails.trans ?_ (ih (k - half) _ (by omega))
                refine Entails.trans ?_ (sepExists_intro _ (mid + 1))
                refine pure_sepConj_intro_right ?_ (Entails.refl _)
                exact ⟨by omega, by simp [hBase', hNel'], hPure'⟩

private theorem bsearch_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (Inv : SepProp) (cmpOrd : Nat → Ordering) (keyPtr base size cmpPtr : BitVec 64) (nel : Nat) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) extraBsearch_ccTable).withCallInd
      cmpPtr 1 (bsearchCmpV4Spec Inv cmpOrd keyPtr base size nel)
    ∀ xs : List (BitVec 64), xs.length = 5 →
      (Inv ∗ ⌜xs[0]! = keyPtr ∧ xs[1]! = base ∧ xs[2]! = BitVec.ofNat 64 nel ∧
        xs[3]! = size ∧ xs[4]! = cmpPtr ∧ nel < 2 ^ 64⌝) ⊢
      wpProgCall arm64V4Arch .erased bsearchProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 (xs.map (Val.int .w64))
        (fun rets => matchGprList 1 rets (fun rs =>
          Inv ∗ ⌜rs[0]! = bsearchResPtr base size (pureBsearch cmpOrd 0 nel)⌝)) := by
  intro ext xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    simp at hLen
  refine pure_sepConj_elim_right fun ⟨hx0, hx1, hx2, hx3, hx4, hNel⟩ => ?_
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hx0 hx1 hx2 hx3 hx4
  subst x0 x1 x2 x3 x4
  prog_inline
  intro ab _
  prog_enter
  prog_enter
  prog_pure_n 11
  prog_term
  refine Entails.trans ?_ (wpTerm_br_erased (A := progArch arm64V4Arch .erased bsearchProg ext
    { tlsBase := 0#64 } (fun o _ => onExit o)) (Entails.refl _))
  dsimp only [envGetList, envGet]
  refine Entails.trans ?_ (bsearch_loop_wp entry Inv cmpOrd keyPtr base size cmpPtr nel hNel ab nel _)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine pure_sepConj_intro_right ?_ (Entails.refl _)
  exact ⟨by omega, by simp, rfl⟩

private theorem bsearch_canon_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded bsearchCanonAtom pl)
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel)) :
    AbiCallOk onExit (pl.atomAddr bsearchCanonAtom.id) ctx
      (bsearchSpec Inv cmpStack cmpOrd keyPtr base size cmpPtr nel) := by
  let ext := (Arm64EnvCtx.empty (fun _ => pl.atomAddr bsearchCanonAtom.id)
    extraBsearch_ccTable).withCallInd cmpPtr 1 (bsearchCmpV4Spec Inv cmpOrd keyPtr base size nel)
  have hCmpFn := bsearchCmp_fnSpecAt Inv cmpStack cmpOrd keyPtr base size cmpPtr nel hCmp
  have hCc0 : extraBsearch_ccTable.lookup 0 = some extraBsearch_cc := by decide
  have hCc0' : extraBsearch_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide
  have hLinked : Arm64ProgLinked onExit ctx bsearchProg ext (fun _ => 80 + cmpStack) .sysv :=
    arm64ProgLinked_single
      (by intro _ _ _ _ _ hCall; cases hCall)
      hCc0
      (fun envCtx _ hInd _ _ =>
        extraBsearch_lower_l1 envCtx cmpStack hCode (fun targetPc spec hC => by
          rw [hInd] at hC
          rcases hC with ⟨rfl, _, rfl⟩ | hOld
          · exact hCmpFn
          · cases hOld))
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked
    hCc0'
    (Nat.le_refl _)
    (fun xs => Inv ∗ ⌜xs[0]! = keyPtr ∧ xs[1]! = base ∧ xs[2]! = BitVec.ofNat 64 nel ∧
      xs[3]! = size ∧ xs[4]! = cmpPtr ∧ nel < 2 ^ 64⌝)
    (fun _ rs => Inv ∗ ⌜rs[0]! = bsearchResPtr base size (pureBsearch cmpOrd 0 nel)⌝)
    (fun rb => by simp [aapcs64GprVals, bsearchSpec]; exact Entails.refl _)
    (fun rb rb' => by simp [aapcs64GprVals, bsearchSpec]; exact Entails.refl _)
    (fun xs hLen => Entails.trans (by sep_cancel) (bsearch_wp (pl.atomAddr bsearchCanonAtom.id)
      Inv cmpOrd keyPtr base size cmpPtr nel xs hLen))

public section

/-- Any `CodeAtom` matching `bsearchCanonAtom` satisfies `bsearchSpec`. -/
theorem bsearch_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (bsearchSpec Inv cmpStack cmpOrd keyPtr base size cmpPtr nel) := by
  have hCanon : ctx ⊢ CodeAtomLoaded bsearchCanonAtom (constAtomAddrPlacement atom.id pl) :=
    Entails.trans hcode (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
  exact bsearch_canon_ok (pl := constAtomAddrPlacement atom.id pl) hCanon
    Inv cmpStack cmpOrd keyPtr base size cmpPtr nel hCmp

/-- Canonical `AtomId`-parametric `bsearch` atom satisfies `bsearchSpec`. -/
theorem bsearch_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {id : AtomId} (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (bsearchSpec Inv cmpStack cmpOrd keyPtr base size cmpPtr nel) :=
  bsearch_codeAtom_ok hcode Inv cmpStack cmpOrd keyPtr base size cmpPtr nel hCmp
    (by simp only [bsearchAtomOf, matchesNoRelocAtom]; decide)

/-- Symbol-addressed `bsearch` specification for any matching `CodeAtom`. -/
theorem bsearch_codeAtom_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (hsym : pl.symAddr "bsearch" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel))
    (hMatch : matchesNoRelocAtom bsearchCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec Inv cmpStack cmpOrd keyPtr base size cmpPtr nel) := by
  rw [hsym]
  exact bsearch_codeAtom_ok hcode Inv cmpStack cmpOrd keyPtr base size cmpPtr nel hCmp hMatch

/-- Symbol-addressed `bsearch` specification for `bsearchAtomOf id`. -/
theorem bsearch_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {id : AtomId} (hsym : pl.symAddr "bsearch" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (bsearchAtomOf id) pl)
    (Inv : SepProp) (cmpStack : Nat) (cmpOrd : Nat → Ordering)
    (keyPtr base size cmpPtr : BitVec 64) (nel : Nat)
    (hCmp : AbiCallOk onExit cmpPtr ctx (bsearchCmpSpec Inv cmpStack cmpOrd keyPtr base size nel)) :
    AbiCallOk onExit (pl.symAddr "bsearch") ctx
      (bsearchSpec Inv cmpStack cmpOrd keyPtr base size cmpPtr nel) := by
  rw [hsym]
  exact bsearch_atom_ok hcode Inv cmpStack cmpOrd keyPtr base size cmpPtr nel hCmp

end

end VerifiedLibraries.MuslRust.Extra
