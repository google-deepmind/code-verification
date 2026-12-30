/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp

/-!
# MuslRust `getauxval` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval`)

Verifies `getauxvalAtom` (`100` B, `32`-byte stack frame) against
`getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs` via ProofLib V5
(`MidProg`, `NoTpidr` + `wpBlockTerm_loop_gen` + `wpOps_load_slice_erased`):
- Rejects `AT_SECURE = 23` branch via `rb.x0 ≠ 23#64`.
- Loads `auxvPtr` from `[__libc + 8]`.
- Scans `(tag, val)` pairs directly over `ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)`:
  - Returns `val` on first matching `tag`.
  - Calls `___errno_location` and writes `ENOENT = 2#32` into `ErrnoOwn`, returning `0#64`,
    upon hitting the `(0, 0)` terminator.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, length_leBytes64, List.length_cons, ih]
    omega

private theorem encodeAuxvPairs_drop_16 (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i ≤ pairs.length) :
    (encodeAuxvPairs pairs).drop (16 * i) = encodeAuxvPairs (pairs.drop i) := by
  induction pairs generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    cases i with
    | zero => simp
    | succ j =>
      have hj : j ≤ rest.length := by simpa using hi
      have hlen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
      have h16 : 16 * (j + 1) = 16 + 16 * j := by omega
      change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest).drop (16 * (j + 1)) =
        encodeAuxvPairs (rest.drop j)
      rw [h16, List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; omega),
        List.nil_append, hlen, Nat.add_sub_cancel_left]
      exact ih j hj

private theorem encodeAuxvPairs_slice_tag (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i)).take 8 = leBytes64 (pairs[i]'hi).1 := by
  rw [encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).take 8 = leBytes64 k
  rw [List.append_assoc]
  exact List.take_left' (AtomSep.Pure.leBytes64_length k)

private theorem encodeAuxvPairs_slice_val (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i + 8)).take 8 = leBytes64 (pairs[i]'hi).2 := by
  rw [← List.drop_drop,
    encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change (((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).drop 8).take 8 =
    leBytes64 v
  rw [List.append_assoc, List.drop_append_of_le_length (by simp),
    List.drop_eq_nil_of_le (by simp), List.nil_append]
  exact List.take_left' (AtomSep.Pure.leBytes64_length v)

private theorem encodeAuxvPairs_slice_end (pairs : List (BitVec 64 × BitVec 64)) :
    ((encodeAuxvPairs pairs).drop (16 * pairs.length)).take 8 = leBytes64 0#64 := by
  rw [encodeAuxvPairs_drop_16 pairs pairs.length (Nat.le_refl _), List.drop_length]
  change (leBytes64 0#64 ++ leBytes64 0#64).take 8 = leBytes64 0#64
  exact List.take_left' (AtomSep.Pure.leBytes64_length 0#64)

private theorem lookupAuxvFirst_drop_step (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) (tag : BitVec 64) :
    lookupAuxvFirst (pairs.drop i) tag =
      if (pairs[i]'hi).1 == tag then (pairs[i]'hi).2 else lookupAuxvFirst (pairs.drop (i + 1)) tag := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem lookupAuxvFirst_drop_end (pairs : List (BitVec 64 × BitVec 64)) (tag : BitVec 64) :
    lookupAuxvFirst (pairs.drop pairs.length) tag = 0#64 := by
  rw [List.drop_length]
  rfl

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private def errnoCallV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets => tpidrOwn .discarded tp ∗ ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝

private def getauxvalEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.symAddr "__libc"
    else if s = 1 then pl.symAddr "___errno_location"
    else if s = 2 then pl.atomAddr getauxvalAtom.id
    else 0#64
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧ ∃ tp : BitVec 64, spec = errnoCallV4Spec tp
  callsInd := fun _ _ _ => False
  callConvs := getauxval_ccTable

private def getauxvalProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := getauxval_l2, cc := 0 }

private def getauxvalV4Spec (pl : LinkPlacement) (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 tag] =>
      ⌜tag ≠ 23#64 ∧ tag ≠ 0#64 ∧ (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 tag] =>
      ⌜rets = [.int .w64 (lookupAuxvFirst pairs tag)]⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    | _ => ⌜False⌝

private theorem decodeLE_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

private theorem wp_getauxval_ret (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rv : BitVec 64) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (P : SepProp)
    (hRet : P ⊢ post [.int .w64 rv]) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased getauxvalProg (getauxvalEnvCtx pl) { tlsBase := 0#64 }
            (fun out _ => onExit out))
          .erased (getauxvalEnvCtx pl) { tlsBase := 0#64 } getauxval_l2 ab
          post tailPost (fun out _ => onExit out) 8 [.int .w64 rv] := by
  prog_steps
  simpa [BitVec.zero_or] using hRet

private theorem wp_getauxval_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (tag : BitVec 64) (ab : AllocaId → BitVec 64)
    (hnz : ∀ p ∈ pairs, p.1 ≠ 0#64) :
    let A := progArch arm64V4Arch .erased getauxvalProg (getauxvalEnvCtx pl) { tlsBase := 0#64 }
      (fun out _ => onExit out)
    let post := (getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post [.int .w64 tag]
    ∀ (rem : Nat) (args : List Val),
      (∃ₛ idx : Nat,
        ⌜idx ≤ pairs.length ∧ pairs.length - idx = rem ∧
          args = [.int .w64 tag, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * idx))] ∧
          lookupAuxvFirst pairs tag = lookupAuxvFirst (pairs.drop idx) tag⌝ ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ErrnoOwn) ⊢
      wpBlockTerm A .erased (getauxvalEnvCtx pl) { tlsBase := 0#64 } getauxval_l2 ab
        post post (fun out _ => onExit out) 2 args := by
  intro A post
  have hLenAuxv : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 :=
    encodeAuxvPairs_length pairs
  refine wpBlockTerm_loop_gen (A := A) 2 _ (fun rem args ih => ?_)
  refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨hIdxLe, hRem, hArgs, hLookEq⟩ => ?_
  subst hArgs
  prog_enter
  by_cases hEnd : idx = pairs.length
  · subst hEnd
    refine Entails.trans (by sep_perm :
        (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗ ErrnoOwn) ⊢
        (ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ErrnoOwn))) ?_
    refine wpOps_load_slice_erased (A := A) (w := .w64) (off := 16 * pairs.length)
      rfl (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
    rw [encodeAuxvPairs_slice_end, decodeLE_leBytes64]
    prog_steps_block
    -- Block 7: call `___errno_location`, store `2#32`, branch to Block 8 returning `0#64`
    prog_enter
    refine Entails.trans (by sep_perm :
        (ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ErrnoOwn) ⊢
        (ErrnoOwn ∗
          (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)))) ?_
    unfold ErrnoOwn
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun tp' => sepExists_elim fun errnoVal => ?_
    refine Entails.trans (by sep_perm :
        ((tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗
          (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs))) ⊢
        (tpidrOwn .discarded tp' ∗
          (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)))) ?_
    refine wpProgOps_call_ext (A := arm64V4Arch) (P := getauxvalProg) (ext := getauxvalEnvCtx pl)
      (spec := errnoCallV4Spec tp')
      (F := ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs))
      rfl ⟨rfl, rfl, tp', rfl⟩ (Entails.refl _) fun rets => ?_
    dsimp only [errnoCallV4Spec]
    refine Entails.trans (by sep_perm :
        ((tpidrOwn .discarded tp' ∗ ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝) ∗
          ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)) ⊢
        ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝ ∗
          (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗
            tpidrOwn .discarded tp' ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs))) ?_
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    prog_steps
    rw [ptsTo_encodeLE_w32]
    dsimp only [post, getauxvalV4Spec]
    rw [hLookEq, lookupAuxvFirst_drop_end]
    refine Entails.trans (by sep_perm :
        (ptsToU32 (tp' - 0xa4#64) .full 2#32 ∗
          tpidrOwn .discarded tp' ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)) ⊢
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full 2#32)) ?_
    refine pure_sepConj_intro_left rfl ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (errnoOwn_intro tp' 2#32))
  · have hIdxLt : idx < pairs.length := Nat.lt_of_le_of_ne hIdxLe hEnd
    have hkNz : (pairs[idx]'hIdxLt).1 ≠ 0#64 := hnz _ (List.getElem_mem hIdxLt)
    refine Entails.trans (by sep_perm :
        (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗ ErrnoOwn) ⊢
        (ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ErrnoOwn))) ?_
    refine wpOps_load_slice_erased (A := A) (w := .w64) (off := 16 * idx)
      rfl (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
    rw [encodeAuxvPairs_slice_tag pairs idx hIdxLt, decodeLE_leBytes64]
    prog_steps_block
    have hkNe : ((pairs[idx]'hIdxLt).1 == 0#64) = false := beq_eq_false_iff_ne.mpr hkNz
    simp only [hkNe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    cases hMatch : ((pairs[idx]'hIdxLt).1 == tag)
    · -- Mismatch: advance `curPtr` by 16 and loop back to Block 2
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hNextPtr :
          (auxvPtr + BitVec.ofNat 64 (16 * idx)) + 16#64 =
            auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)) := by
        have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
        rw [BitVec.add_assoc, h16, ← BitVec.ofNat_add]
        exact congrArg (auxvPtr + BitVec.ofNat 64 ·) (by omega)
      have hNextLook :
          lookupAuxvFirst pairs tag = lookupAuxvFirst (pairs.drop (idx + 1)) tag := by
        rw [hLookEq, lookupAuxvFirst_drop_step pairs idx hIdxLt tag, hMatch]
        simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (ih (pairs.length - (idx + 1)) _ (by omega))
      refine Entails.trans ?_ (sepExists_intro _ (idx + 1))
      refine pure_sepConj_intro_left ⟨hIdxLt, rfl, by rw [hNextPtr], hNextLook⟩ ?_
      sep_perm
    · -- Match: load `val` from `auxvPtr + 16 * idx + 8`, branch to Block 8 returning `val`
      simp only [↓reduceIte]
      prog_enter
      prog_pure
      have hAddrVal :
          (auxvPtr + BitVec.ofNat 64 (16 * idx)) + 8#64 =
            auxvPtr + BitVec.ofNat 64 (16 * idx + 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine wpOps_load_slice_erased (A := A) (w := .w64) (off := 16 * idx + 8)
        hAddrVal (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
      rw [encodeAuxvPairs_slice_val pairs idx hIdxLt, decodeLE_leBytes64]
      prog_steps
      dsimp only [post, getauxvalV4Spec]
      rw [hLookEq, lookupAuxvFirst_drop_step pairs idx hIdxLt tag, hMatch]
      simp only [↓reduceIte]
      refine pure_sepConj_intro_left trivial ?_
      sep_perm

private theorem wp_getauxval (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (args : List Val) :
    (getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).pre args ⊢
      wpProgCall arm64V4Arch .erased getauxvalProg (getauxvalEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 2 0 args
        ((getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post args) := by
  dsimp only [getauxvalV4Spec]
  split
  · rename_i tag
    refine pure_sepConj_elim_left fun ⟨hne23, _hne0, hnz, _hbnd⟩ => ?_
    prog_inline
    intro ab _
    prog_steps_block
    have hNe23 : (tag == 23#64) = false := beq_eq_false_iff_ne.mpr hne23
    simp only [hNe23, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hZeroPtr : auxvPtr = auxvPtr + BitVec.ofNat 64 (16 * 0) := by simp
    refine Entails.trans ?_
      (wp_getauxval_loop onExit pl auxvPtr dqLibc dqAuxv pairs tag ab hnz pairs.length _)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ⟨Nat.zero_le _, by omega, by rw [← hZeroPtr], rfl⟩ ?_
    sep_perm
  · exact pure_elim False.elim

public section

/-- `getauxvalAtom` satisfies `getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs`. -/
theorem getauxval_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.atomAddr getauxvalAtom.id)
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  let ctx := CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hVen : ctx ⊢ AtomVeneersLoaded getauxvalAtom pl := by
    refine Entails.trans (affine_elim _) ?_
    refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have h48 : r.offset = 0x48 := by
      have hall : ∀ r ∈ getauxvalAtom.relocs,
          (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x48 := by decide
      exact hall r hr hkind
    rw [h48]; exact hven_errno
  have hExt : ∀ s cId c sig sp,
      (getauxvalEnvCtx pl).calls s cId sp →
      (getauxvalEnvCtx pl).callConvs.lookup cId = some c →
      callConvToCallSig? c (if s = 1 then 0 else 32) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit ((getauxvalEnvCtx pl).symAddr s) (V4CallSpec.toCallSpec sig sp) := by
    intro s cId c sig sp ⟨hs, hccId, tp, hsp⟩ hLookup hSig
    subst hs hccId hsp
    change some (aapcs64CallConv 0 1 0 0 false) = some c at hLookup; cases hLookup
    change callConvToCallSig? (aapcs64CallConv 0 1 0 0 false) 0 .sysv = some sig at hSig
    have hSig0 : callConvToCallSig? (aapcs64CallConv 0 1 0 0 false) 0 .sysv =
        some (CallSig.c 0 1 0 .sysv) := rfl
    rw [hSig0] at hSig; cases hSig
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "___errno_location") _
    exact Entails.trans (sepConj_elim_right _ _)
      (fnSpecAt_of_abiCallOk_v4 hSig0 rfl (Nat.le_refl 0)
        (fun _ => Entails.refl _)
        (fun _ rb' => by
          change (tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝) ⊢
            (tpidrOwn .discarded tp ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (tp - 0xa4#64)]⌝)
          exact sepConj_mono_right _ (pure_elim fun hx0 => pure_intro (by rw [hx0])))
        (errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno))
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (ext := getauxvalEnvCtx pl) (stackOf := fun s => if s = 1 then 0 else 32)
    (sym := 2) (ccId := 0) (spec := getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs)
    hExt rfl (by change some (CallSig.c 1 1 32 .sysv) = some _; rfl)
    (fun envCtx hSym _ _ hCalls =>
      getauxval_lowerSound onExit pl ctx envCtx (sepConj_elim_left _ _) hVen
        (fun desc calleeCc sig spec hdesc hcc hsig hcall => by
          simp only [getauxval_hints, List.mem_singleton] at hdesc
          subst hdesc
          have hFn := hCalls 1 1 calleeCc sig spec hcc hsig hcall
          refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero]
          exact hFn)
        (fun desc hdesc => by
          simp only [getauxval_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
          rcases hdesc with rfl | rfl <;>
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, getauxvalEnvCtx]))
    (wp_getauxval onExit pl auxvPtr dqLibc dqAuxv pairs)
  refine AbiCallOk.conseq (Nat.le_refl 32) ?_ ?_ hOk
  · intro rb
    exact Entails.refl _
  · intro rb rb'
    dsimp only [getauxvalV4Spec, getauxvalSpec, readCallConvArgs, readCallConvRets,
      getauxval_cc, Arm64Loc.readMachineRegs]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = lookupAuxvFirst pairs rb.x0 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    exact pure_sepConj_intro_left hx0 (Entails.refl _)

@[fn_spec "getauxval"]
theorem getauxval_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.symAddr "getauxval")
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hsym]
  exact getauxval_atom_ok onExit pl auxvPtr dqLibc dqAuxv pairs hsym_errno hven_errno

end -- public section

end VerifiedLibraries.MuslRust
