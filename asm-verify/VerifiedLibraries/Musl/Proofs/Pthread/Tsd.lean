/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.TsdDefs
public import VerifiedLibraries.Musl.Proofs.Pthread.Atoms
public import VerifiedLibraries.Musl.Proofs.Pthread.Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.PthreadNodtorV4
import VerifiedLibraries.Musl.Generated.PthreadGetspecificV4
import VerifiedLibraries.Musl.Generated.PthreadSetspecificV4
import VerifiedLibraries.Musl.Generated.PthreadKeyCreateV4

/-!
# Single-Threaded Thread-Specific Data (TSD) Proofs (`VerifiedLibraries.Musl.Proofs.Pthread.Tsd`)

Placement-generic, arbitrary-`CodeAtom` ProofLib V5 proofs for stock Zig 0.17.1 / musl 1.2.5
thread-specific data primitives generalized to arbitrary key `k < 128`:
1. `nodtor` (`1` insn): `nodtor_{codeAtom,atom,codeAtom_sym,sym}_ok`.
2. `pthread_getspecific` / `tss_get` (`4` insns): arbitrary `k < 128`, both `TsdTlsAt` and
   fractional-`self->tsd` variants.
3. `pthread_setspecific` (`11` insns): arbitrary `k < 128`, updating `tsd[k]` and setting
   `self->tsd_used |= 1` when `oldVal ≠ newVal`.
4. `pthread_key_create` (`43` insns): arbitrary `startKey < 128`, arbitrary `tsdPtr` (`0` or
   non-zero), arbitrary `dtorFn` (`0` → `nodtor` or non-zero), full 128-slot cyclic scan
   handling both free-slot allocation (`0`) and table exhaustion (`11` / `EAGAIN`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pthread

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.PthreadNodtorV4
open VerifiedLibraries.Musl.Generated.PthreadGetspecificV4
open VerifiedLibraries.Musl.Generated.PthreadSetspecificV4
open VerifiedLibraries.Musl.Generated.PthreadKeyCreateV4

/-! ## 1. Pure Bitvector & `u64`-Array Focusing Helpers -/

private theorem matches_nodtorAtomOf (id : AtomId) :
    matchesNoRelocAtom nodtorCanonAtom (nodtorAtomOf id) = true := by
  simp [matchesNoRelocAtom, nodtorAtomOf, nodtorCanonAtom]

private theorem matches_pthreadGetspecificAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadGetspecificCanonAtom (pthreadGetspecificAtomOf id) = true := by
  simp [matchesNoRelocAtom, pthreadGetspecificAtomOf, pthreadGetspecificCanonAtom]

private theorem matches_pthreadSetspecificAtomOf (id : AtomId) :
    matchesNoRelocAtom pthreadSetspecificCanonAtom (pthreadSetspecificAtomOf id) = true := by
  simp [matchesNoRelocAtom, pthreadSetspecificAtomOf, pthreadSetspecificCanonAtom]

private theorem tp_add_neg58 (tp : BitVec 64) :
    tp + 18446744073709551528#64 = tp - 0x58#64 := by bv_solve

private theorem tp_add_neg96 (tp : BitVec 64) :
    tp + 18446744073709551466#64 = tp - 0x96#64 := by bv_solve

private theorem k_shl3_eq (k : BitVec 32) (hk : k.toNat < 128) :
    (k.zeroExtend 64) <<< 3 = BitVec.ofNat 64 (8 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : k.toNat % 2 ^ 64 = k.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.shiftLeft_eq]
  have h2 : k.toNat * 2 ^ 3 < 2 ^ 64 := by omega
  have h3 : 8 * k.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  omega

private theorem page_hi_add_lo (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  bv_solve

private theorem byte_or1_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b ||| 1#32) = b ||| 1#8 := by
  revert b; decide

private theorem flatMap_leBytes64_len (xs : List (BitVec 64)) :
    (xs.flatMap leBytes64).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, leBytes64_length, List.length_cons, ih]
    omega

private theorem list_split_at_elem (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ [xs.getD k 0#64] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getD_cons_succ]
      congr 1
      exact ih k' (Nat.lt_of_succ_lt_succ hk)

private theorem list_set_split_at_elem (xs : List (BitVec 64)) (k : Nat) (v : BitVec 64)
    (hk : k < xs.length) :
    xs.set k v = xs.take k ++ [v] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih k' (Nat.lt_of_succ_lt_succ hk)

private theorem ptsTo_u64Array_focus (base : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k < xs.length) (hbnd : base.toNat + 8 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (xs.flatMap leBytes64) =
      (ptsTo base .full ((xs.take k).flatMap leBytes64) ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * k)) .full (xs.getD k 0#64) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) .full ((xs.drop (k + 1)).flatMap leBytes64)) := by
  have hxs := list_split_at_elem xs k hk
  have hL : ptsTo base .full (xs.flatMap leBytes64) =
      ptsTo base .full (((xs.take k ++ [xs.getD k 0#64] ++ xs.drop (k + 1))).flatMap leBytes64) :=
    congrArg (fun l => ptsTo base .full (l.flatMap leBytes64)) hxs
  rw [hL]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  have hlen1 : ((xs.take k).flatMap leBytes64).length = 8 * k := by
    rw [flatMap_leBytes64_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hlen2 : (leBytes64 (xs.getD k 0#64)).length = 8 := leBytes64_length _
  have hlen3 : ((xs.drop (k + 1)).flatMap leBytes64).length = 8 * (xs.length - (k + 1)) := by
    rw [flatMap_leBytes64_len, List.length_drop]
  have htot1 : ((xs.take k).flatMap leBytes64).length +
      (leBytes64 (xs.getD k 0#64) ++ (xs.drop (k + 1)).flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen1, hlen2, hlen3]; omega
  rw [ptsTo_append htot1, hlen1]
  have htot2 : (leBytes64 (xs.getD k 0#64)).length +
      ((xs.drop (k + 1)).flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [hlen2, hlen3]; omega
  rw [ptsTo_append htot2, hlen2]
  have haddr2 : base + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 8 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
  rw [haddr2]
  rfl

private theorem ptsTo_u64Array_set (base : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (v : BitVec 64) (hk : k < xs.length) (hbnd : base.toNat + 8 * xs.length ≤ 2 ^ 64) :
    (ptsTo base .full ((xs.take k).flatMap leBytes64) ∗
     ptsToU64 (base + BitVec.ofNat 64 (8 * k)) .full v ∗
     ptsTo (base + BitVec.ofNat 64 (8 * (k + 1))) .full ((xs.drop (k + 1)).flatMap leBytes64)) =
      ptsTo base .full ((xs.set k v).flatMap leBytes64) := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  have hbnd' : base.toNat + 8 * (xs.set k v).length ≤ 2 ^ 64 := by simpa using hbnd
  have h := ptsTo_u64Array_focus base (xs.set k v) k hk' hbnd'
  have htake : (xs.set k v).take k = xs.take k := by
    rw [list_set_split_at_elem xs k v hk, List.append_assoc, List.take_left' (by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk))]
  have hget : (xs.set k v).getD k 0#64 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hk]; rfl
  have hdrop : (xs.set k v).drop (k + 1) = xs.drop (k + 1) := by
    rw [list_set_split_at_elem xs k v hk]
    have hlen : (xs.take k ++ [v]).length = k + 1 := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
    rw [List.drop_left' hlen]
  rw [htake, hget, hdrop] at h
  exact h.symm

/-! ## 2. `nodtor` (`1` insn, ProofLib V5) -/

public section

theorem nodtor_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom nodtorCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) nodtorSpec := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded nodtorCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  refine abiCallOk_of_midFn_ext (ccTable := nodtor_ccTable) (flavor := .sysv)
    1 0 0 0 nodtor_l2 [] 0
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      nodtor_lowerSoundWith onExit pl' (CodeAtomLoaded atom pl) envCtx hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun xs hLen => by
      match xs, hLen with
      | [], _ =>
        prog_inline
        intro ab _
        prog_steps
        dsimp only [midAllocaRes, allocaRes, matchGprList]
        sep_cancel)

theorem nodtor_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (nodtorAtomOf id) pl) nodtorSpec :=
  nodtor_codeAtom_ok onExit (nodtorAtomOf id) pl (matches_nodtorAtomOf id)

theorem nodtor_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "nodtor" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom nodtorCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "nodtor") ctx nodtorSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (nodtor_codeAtom_ok onExit atom pl hMatch)

theorem nodtor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "nodtor" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (nodtorAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "nodtor") ctx nodtorSpec :=
  nodtor_codeAtom_sym_ok hsym hcode (matches_nodtorAtomOf id)

/-! ## 3. `pthread_getspecific` (`4` insns, ProofLib V5, Arbitrary `k < 128`) -/

/-- Fractional-`self->tsd` arbitrary-`CodeAtom` ProofLib V5 proof for `pthread_getspecific(k)`
    (`k < 128`). -/
theorem pthread_getspecific_frac_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (dqTp dqSlot : Dfrac) (tp tsdPtr : BitVec 64) (k : BitVec 32) (slotVal : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadGetspecificCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadGetspecificFracSpec dqTp dqSlot tp tsdPtr k slotVal) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadGetspecificCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr pthreadGetspecificCanonAtom.id)
      pthreadGetspecific_ccTable
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0] =>
        ⌜x0.truncate 32 = k ∧ k.toNat < 128 ∧
          (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
          tsdPtr ≠ 0#64 ∧ tsdPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (tp - 0x58#64) dqTp tsdPtr ∗
        ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] =>
        ⌜r0 = slotVal⌝ ∗
        ptsToU64 (tp - 0x58#64) dqTp tsdPtr ∗
        ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) dqSlot slotVal
      | _ => ⌜False⌝
  }
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) ext pthreadGetspecific_cc 0 .sysv (fun _ => True)
      pthreadGetspecific_l2 :=
    arm64Tpidr_to_with
      (pthreadGetspecific_lowerSound onExit pl' (CodeAtomLoaded atom pl) ext hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
  have hRaw := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower
    (fun args ab _ => by
      dsimp only [v4Spec]
      split
      · rename_i x0
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hk, htp58, htsd_nz, htsd_bnd⟩ => ?_
        prog_steps
        rw [tp_add_neg58]
        prog_steps
        rw [show BitVec.truncate 32 x0 = k from hx0, k_shl3_eq k hk]
        prog_steps
        dsimp only [allocaRes]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right _ (pure_sepConj_intro_left rfl ?_))
        exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun _ => ?_) (fun _ _ => ?_) hRaw
  · dsimp only [pthreadGetspecificFracSpec, v4Spec, pthreadGetspecific_cc, readCallConvArgs,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm
  · dsimp only [pthreadGetspecificFracSpec, v4Spec, pthreadGetspecific_cc, readCallConvRets,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm

/-- `TsdTlsAt`-framed arbitrary-`CodeAtom` ProofLib V5 proof for `pthread_getspecific(k)`
    (`k < 128`). -/
theorem pthread_getspecific_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (dqSlot : Dfrac)
    (slotVal : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadGetspecificCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadGetspecificSpec tp tsdPtr tsdUsed k dqSlot slotVal) := by
  have hbase := pthread_getspecific_frac_codeAtom_ok onExit atom pl .full dqSlot tp tsdPtr k
    slotVal hMatch
  have hfr := AbiCallOk.frame (R := ptsTo (tp - 0x96#64) .full [tsdUsed]) hbase
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun _ => ?_) (fun _ _ => ?_) hfr
  · dsimp only [pthreadGetspecificSpec, pthreadGetspecificFracSpec, TsdTlsAt, AbiSpec.frame]; sep_perm
  · dsimp only [pthreadGetspecificSpec, pthreadGetspecificFracSpec, TsdTlsAt, AbiSpec.frame]; sep_perm

theorem pthread_getspecific_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (dqSlot : Dfrac)
    (slotVal : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadGetspecificAtomOf id) pl)
      (pthreadGetspecificSpec tp tsdPtr tsdUsed k dqSlot slotVal) :=
  pthread_getspecific_codeAtom_ok onExit (pthreadGetspecificAtomOf id) pl tp tsdPtr tsdUsed k
    dqSlot slotVal (matches_pthreadGetspecificAtomOf id)

theorem pthread_getspecific_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_getspecific" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (dqSlot : Dfrac)
    (slotVal : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadGetspecificCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_getspecific") ctx
      (pthreadGetspecificSpec tp tsdPtr tsdUsed k dqSlot slotVal) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_getspecific_codeAtom_ok onExit atom pl tp tsdPtr tsdUsed k dqSlot slotVal hMatch)

theorem pthread_getspecific_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_getspecific" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadGetspecificAtomOf id) pl)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (dqSlot : Dfrac)
    (slotVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_getspecific") ctx
      (pthreadGetspecificSpec tp tsdPtr tsdUsed k dqSlot slotVal) :=
  pthread_getspecific_codeAtom_sym_ok hsym hcode tp tsdPtr tsdUsed k dqSlot slotVal
    (matches_pthreadGetspecificAtomOf id)

/-! ## 4. `pthread_setspecific` (`11` insns, ProofLib V5, Arbitrary `k < 128`) -/

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `pthread_setspecific(k, newVal)` (`k < 128`). -/
theorem pthread_setspecific_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (oldVal newVal : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadSetspecificCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (pthreadSetspecificSpec tp tsdPtr tsdUsed k oldVal newVal) := by
  let pl' := constAtomAddrPlacement atom.id pl
  have hCode : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded pthreadSetspecificCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl'.atomAddr pthreadSetspecificCanonAtom.id)
      pthreadSetspecific_ccTable
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0.truncate 32 = k ∧ x1 = newVal ∧ k.toNat < 128 ∧
          (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
          (tp - 0x96#64).toNat + 1 ≤ 2 ^ 64 ∧
          tsdPtr ≠ 0#64 ∧ tsdPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
        TsdTlsAt tp tsdPtr tsdUsed ∗
        ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) .full oldVal
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] =>
        ⌜r0 = 0#64⌝ ∗
        TsdTlsAt tp tsdPtr (if oldVal = newVal then tsdUsed else tsdUsed ||| 1#8) ∗
        ptsToU64 (tsdPtr + BitVec.ofNat 64 (8 * k.toNat)) .full newVal
      | _ => ⌜False⌝
  }
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) ext pthreadSetspecific_cc 0 .sysv (fun _ => True)
      pthreadSetspecific_l2 :=
    arm64Tpidr_to_with
      (pthreadSetspecific_lowerSound onExit pl' (CodeAtomLoaded atom pl) ext hCode
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)))
  have hRaw := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower
    (fun args ab _ => by
      dsimp only [v4Spec]
      split
      · rename_i x0 x1
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hk, htp58, htp96, htsd_nz, htsd_bnd⟩ => ?_
        subst x1
        dsimp only [TsdTlsAt]
        prog_steps
        rw [tp_add_neg58]
        prog_steps
        rw [show BitVec.truncate 32 x0 = k from hx0, k_shl3_eq k hk]
        prog_steps
        by_cases heq : oldVal = newVal
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          prog_steps
          dsimp only [allocaRes]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm)
            (sepConj_mono_right _ (pure_sepConj_intro_left rfl ?_))
          exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
        · have hneB : (oldVal == newVal) = false := beq_eq_false_iff_ne.mpr heq
          simp only [hneB, Bool.false_eq_true, ↓reduceIte, heq]
          prog_steps
          rw [show BitVec.truncate 32 x0 = k from hx0, k_shl3_eq k hk]
          prog_steps
          rw [tp_add_neg96]
          prog_steps
          rw [tp_add_neg96]
          prog_steps
          dsimp only [allocaRes]
          rw [byte_or1_eq]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm)
            (sepConj_mono_right _ (pure_sepConj_intro_left rfl ?_))
          exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun _ => ?_) (fun _ _ => ?_) hRaw
  · dsimp only [pthreadSetspecificSpec, v4Spec, pthreadSetspecific_cc, readCallConvArgs,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm
  · dsimp only [pthreadSetspecificSpec, v4Spec, pthreadSetspecific_cc, readCallConvRets,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm

theorem pthread_setspecific_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32)
    (oldVal newVal : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (pthreadSetspecificAtomOf id) pl)
      (pthreadSetspecificSpec tp tsdPtr tsdUsed k oldVal newVal) :=
  pthread_setspecific_codeAtom_ok onExit (pthreadSetspecificAtomOf id) pl tp tsdPtr tsdUsed k
    oldVal newVal (matches_pthreadSetspecificAtomOf id)

theorem pthread_setspecific_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "pthread_setspecific" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (oldVal newVal : BitVec 64)
    (hMatch : matchesNoRelocAtom pthreadSetspecificCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "pthread_setspecific") ctx
      (pthreadSetspecificSpec tp tsdPtr tsdUsed k oldVal newVal) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (pthread_setspecific_codeAtom_ok onExit atom pl tp tsdPtr tsdUsed k oldVal newVal hMatch)

theorem pthread_setspecific_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "pthread_setspecific" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadSetspecificAtomOf id) pl)
    (tp tsdPtr : BitVec 64) (tsdUsed : BitVec 8) (k : BitVec 32) (oldVal newVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "pthread_setspecific") ctx
      (pthreadSetspecificSpec tp tsdPtr tsdUsed k oldVal newVal) :=
  pthread_setspecific_codeAtom_sym_ok hsym hcode tp tsdPtr tsdUsed k oldVal newVal
    (matches_pthreadSetspecificAtomOf id)

end

/-! ## 5. `pthread_key_create` (`43` insns, ProofLib V5 `MidProg`, Full 128-Slot Scan) -/

public section

/-- Default `AtomId` remapper for `pthread_key_create`'s 5 internal atom targets. -/
@[expose] def pthreadKeyCreateIdMap (selfId nodtorId keyLockId nextKeyId keysId : AtomId)
    (cid : AtomId) : AtomId :=
  if cid == pthreadKeyCreateCanonAtom.id then selfId
  else if cid == nodtorCanonId then nodtorId
  else if cid == tsdKeyLockCanonId then keyLockId
  else if cid == tsdNextKeyCanonId then nextKeyId
  else if cid == tsdKeysCanonId then keysId
  else cid

end

private theorem keyCreate_next_cur32 (cur : Nat) (hcur : cur < 128) :
    (BitVec.ofNat 64 cur).truncate 32 + 1#32 &&& 127#32 =
      BitVec.ofNat 32 ((cur + 1) % 128) := by
  apply BitVec.eq_of_toNat_eq
  have h127 : (127#32 : BitVec 32).toNat = 2 ^ 7 - 1 := by decide
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat, h127, Nat.and_two_pow_sub_one_eq_mod]
  have hlt1 : cur % 2 ^ 64 = cur := Nat.mod_eq_of_lt (by omega)
  have hlt2 : cur % 2 ^ 32 = cur := Nat.mod_eq_of_lt (by omega)
  have hlt3 : (cur + 1) % 2 ^ 32 = cur + 1 := Nat.mod_eq_of_lt (by omega)
  have hlt4 : (cur + 1) % 128 < 2 ^ 32 := by omega
  rw [hlt1, hlt2, hlt3, Nat.mod_eq_of_lt hlt4]

private theorem keyCreate_zext_ofNat32 (n : Nat) (hn : n < 128) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem keyCreate_cur_shl3 (cur : Nat) (hcur : cur < 128) :
    ((BitVec.ofNat 64 cur).truncate 32).zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * cur) := by
  have h := k_shl3_eq (BitVec.ofNat 32 cur) (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcur)
  have htr : (BitVec.ofNat 64 cur).truncate 32 = BitVec.ofNat 32 cur := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32)]
  rw [htr, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem keyCreate_startKey_zext (startKey : BitVec 32) (hs : startKey.toNat < 128) :
    startKey.zeroExtend 64 = BitVec.ofNat 64 startKey.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : startKey.toNat < 2 ^ 64)]

private theorem keyCreate_cur_trunc32 (cur : Nat) (hcur : cur < 128) :
    (BitVec.ofNat 64 cur).truncate 32 = BitVec.ofNat 32 cur := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32)]

private theorem keyCreate_mod128_step (start fuel : Nat) (_hs : start < 128) (_hf : fuel < 128) :
    ((start + (127 - fuel)) % 128 + 1) % 128 = (start + (128 - fuel)) % 128 := by
  omega

private theorem keyCreate_mod128_ne (start fuel : Nat) (_hs : start < 128)
    (_hf1 : 1 ≤ fuel) (_hf2 : fuel < 128) :
    (start + (128 - fuel)) % 128 ≠ start := by
  omega

private theorem keyCreate_mod128_eq_zero (start : Nat) (_hs : start < 128) :
    ((start + 127) % 128 + 1) % 128 = start := by
  omega

private theorem keyCreate_ofNat32_bne_iff (a b : Nat) (ha : a < 128) (hb : b < 128) :
    (BitVec.ofNat 32 a != BitVec.ofNat 32 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun heq => h (by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)] at this
      exact this)
    simp [bne_iff_ne.mpr hne, h]

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `pthread_key_create(keyOutPtr, dtorFn)` generalized
    to arbitrary `startKey < 128`, arbitrary `tsdPtr` (`0` or non-zero), both `dtorFn = 0` and
    `dtorFn ≠ 0`, and both free-slot allocation (`0`) and table exhaustion (`11` / `EAGAIN`). -/
theorem pthread_key_create_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadKeyCreateCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap pthreadKeyCreateCanonAtom atom = true := by decide)
    (hWrlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec (pl.atomAddr (idMap tsdKeyLockCanonId))))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr (idMap tsdKeyLockCanonId)) 0x7fffffff#32))
    (tp tsdPtr keyOutPtr dtorFn : BitVec 64) (tsdUsed : BitVec 8)
    (oldKeyOut startKey : BitVec 32) (keys : List (BitVec 64)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (pthreadKeyCreateSpec tp tsdPtr (pl.symAddr "__pthread_tsd_main")
        (pl.atomAddr (idMap nodtorCanonId)) (pl.atomAddr (idMap tsdKeyLockCanonId))
        (pl.atomAddr (idMap tsdNextKeyCanonId)) (pl.atomAddr (idMap tsdKeysCanonId))
        keyOutPtr dtorFn tsdUsed oldKeyOut startKey keys) := by
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded pthreadKeyCreateCanonAtom pl' :=
    hcode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdSelf : idMap pthreadKeyCreateCanonAtom.id = atom.id := by
    unfold matchesCodeAtomTemplate at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact hMatch.1.1.1.1
  let tsdMainAddr := pl.symAddr "__pthread_tsd_main"
  let nodtorAddr := pl.atomAddr (idMap nodtorCanonId)
  let keyLockAddr := pl.atomAddr (idMap tsdKeyLockCanonId)
  let nextKeyAddr := pl.atomAddr (idMap tsdNextKeyCanonId)
  let keysAddr := pl.atomAddr (idMap tsdKeysCanonId)
  let tsdPtr' := if tsdPtr = 0#64 then tsdMainAddr else tsdPtr
  let effDtor := if dtorFn = 0#64 then nodtorAddr else dtorFn
  let symAddrFn : SymId → BitVec 64 := fun s =>
    if s == 0 then tsdMainAddr
    else if s == 1 then nodtorAddr
    else if s == 2 then keyLockAddr
    else if s == 3 then pl.symAddr "__pthread_rwlock_wrlock"
    else if s == 4 then nextKeyAddr
    else if s == 5 then keysAddr
    else if s == 6 then pl.symAddr "__pthread_rwlock_unlock"
    else pl.atomAddr atom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 3 then 32 else if s == 6 then 0 else 80
  let wrlockV4 : V4CallSpec SepProp := {
    cc := 1
    pre := fun args => match args with
      | [.int .w64 x0] =>
        ⌜x0 = keyLockAddr ∧ keyLockAddr.toNat % 4 = 0 ∧ keyLockAddr.toNat + 4 ≤ 2 ^ 64⌝ ∗
        ptsToU32 keyLockAddr .full 0#32
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] => ⌜r0 = 0#64⌝ ∗ ptsToU32 keyLockAddr .full 0x7fffffff#32
      | _ => ⌜False⌝
  }
  let unlockV4 : V4CallSpec SepProp := {
    cc := 1
    pre := fun args => match args with
      | [.int .w64 x0] =>
        ⌜x0 = keyLockAddr ∧ keyLockAddr.toNat % 4 = 0 ∧ keyLockAddr.toNat + 12 ≤ 2 ^ 64⌝ ∗
        RwlockHeader keyLockAddr 0x7fffffff#32
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] => ⌜r0 = 0#64⌝ ∗ RwlockHeader keyLockAddr 0#32
      | _ => ⌜False⌝
  }
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (Arm64EnvCtx.empty symAddrFn pthreadKeyCreate_ccTable) 3 1 wrlockV4)
      6 1 unlockV4
  have hWrFn : ctx ⊢ FnSpecAt onExit (ext.symAddr 3)
      (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) wrlockV4) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ rb' _ => ?_) hWrlock
    · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, wrlockV4, pthreadRwlockWrlockSpec,
        CallSig.c, CallSig.readArgs, List.map, RegLoc.read]
      exact Entails.rfl
    · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, wrlockV4, pthreadRwlockWrlockSpec,
        CallSig.c, CallSig.readRets, List.map, RegLoc.read]
      exact Entails.rfl
  have hUnFn : ctx ⊢ FnSpecAt onExit (ext.symAddr 6)
      (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) unlockV4) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ rb' _ => ?_) hUnlock
    · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, unlockV4, pthreadRwlockUnlockSpec,
        CallSig.c, CallSig.readArgs, List.map, RegLoc.read]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, Or.inr rfl⟩ Entails.rfl
    · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, unlockV4, pthreadRwlockUnlockSpec,
        rwlockUnlockNext, CallSig.c, CallSig.readRets, List.map, RegLoc.read]
      simp only [ite_true]
      exact Entails.rfl
  have hEntryEq : pl'.atomAddr pthreadKeyCreateCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', remapAtomPlacement, hIdSelf]
  have hLower : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx ext
      pthreadKeyCreate_cc 80 .sysv
      (FrameChunksAbLayout pthreadKeyCreate_hints.frameSize pthreadKeyCreate_hints.chunks)
      pthreadKeyCreate_l2 := by
    rw [← hEntryEq]
    exact pthreadKeyCreate_lowerSoundWith onExit pl' ctx ext 32
      (fun d => stackOf d.sym) hCode' hven
      (fun d hd => by
        simp only [pthreadKeyCreate_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [pthreadKeyCreate_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        dsimp only [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hCall
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          rcases hCall with ⟨h63, _, _⟩ | ⟨_, _, rfl⟩ | hFalse
          · cases h63
          · change pthreadKeyCreate_ccTable.lookup 1 = some calleeCc at hLk
            have hcc : calleeCc =
                { argLocs := [Arm64Loc.x0], retLocs := [Arm64Loc.x0],
                  preservedLocs := Arm64Loc.aapcs64Preserved, argTys := [.int .w64],
                  retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false } :=
              (Option.some.inj hLk).symm
            subst hcc
            change callConvToCallSig? _ 32 .sysv = some sig at hSig
            have hs : sig = CallSig.c 1 1 32 .sysv := (Option.some.inj hSig).symm
            subst hs
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hWrFn
          · exact False.elim hFalse
        · refine ⟨rfl, ?_⟩
          rcases hCall with ⟨_, _, rfl⟩ | ⟨h36, _, _⟩ | hFalse
          · change pthreadKeyCreate_ccTable.lookup 1 = some calleeCc at hLk
            have hcc : calleeCc =
                { argLocs := [Arm64Loc.x0], retLocs := [Arm64Loc.x0],
                  preservedLocs := Arm64Loc.aapcs64Preserved, argTys := [.int .w64],
                  retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false } :=
              (Option.some.inj hLk).symm
            subst hcc
            change callConvToCallSig? _ 0 .sysv = some sig at hSig
            have hs : sig = CallSig.c 1 1 0 .sysv := (Option.some.inj hSig).symm
            subst hs
            rw [LinkPlacement.resolveTarget_sym_zero]
            exact hUnFn
          · cases h36
          · exact False.elim hFalse)
      (fun desc hd => by
        simp only [pthreadKeyCreate_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          simp [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddrFn,
            pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            tsdMainAddr, nodtorAddr, keyLockAddr, keysAddr])
      (fun desc hd => by
        simp only [pthreadKeyCreate_hints, List.mem_singleton] at hd
        subst hd
        simp [ext, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddrFn,
          pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          nextKeyAddr])
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => match args with
      | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0 = keyOutPtr ∧ x1 = dtorFn ∧ startKey.toNat < 128 ∧
          (tp - 0x58#64).toNat + 8 ≤ 2 ^ 64 ∧
          keyOutPtr.toNat + 4 ≤ 2 ^ 64 ∧
          nextKeyAddr.toNat + 4 ≤ 2 ^ 64 ∧
          keyLockAddr.toNat % 4 = 0 ∧ keyLockAddr.toNat + 12 ≤ 2 ^ 64⌝ ∗
        TsdTlsAt tp tsdPtr tsdUsed ∗
        ptsToU32 keyOutPtr .full oldKeyOut ∗
        ptsToU32 nextKeyAddr .full startKey ∗
        TsdKeyArray keysAddr keys ∗
        RwlockHeader keyLockAddr 0#32
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] =>
        match findFreeTsdKey keys startKey.toNat with
        | some k =>
          ⌜r0 = 0#64⌝ ∗
          TsdTlsAt tp tsdPtr' tsdUsed ∗
          ptsToU32 keyOutPtr .full (BitVec.ofNat 32 k) ∗
          ptsToU32 nextKeyAddr .full (BitVec.ofNat 32 k) ∗
          TsdKeyArray keysAddr (keys.set k effDtor) ∗
          RwlockHeader keyLockAddr 0#32
        | none =>
          ⌜r0 = 11#64⌝ ∗
          TsdTlsAt tp tsdPtr' tsdUsed ∗
          ptsToU32 keyOutPtr .full oldKeyOut ∗
          ptsToU32 nextKeyAddr .full startKey ∗
          TsdKeyArray keysAddr keys ∗
          RwlockHeader keyLockAddr 0#32
      | _ => ⌜False⌝
  }
  have hRaw := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower
    (fun args ab _ => by
      dsimp only [v4Spec]
      split
      · rename_i x0 x1
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsk, htp58, hko, hnk, hkl_al, hkl_bnd⟩ => ?_
        subst x0; subst x1
        dsimp only [TsdKeyArray]
        have hMoveKeys :
            (TsdTlsAt tp tsdPtr tsdUsed ∗ ptsToU32 keyOutPtr .full oldKeyOut ∗
             ptsToU32 nextKeyAddr .full startKey ∗
             (⌜keys.length = 128 ∧ keysAddr ≠ 0#64 ∧ keysAddr.toNat % 8 = 0 ∧
                keysAddr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
              ptsTo keysAddr .full (keys.flatMap leBytes64)) ∗
             RwlockHeader keyLockAddr 0#32) ∗
            tpidrOwn .discarded tp ∗ allocaRes pthreadKeyCreate_l2.allocas ab ⊢
            ⌜keys.length = 128 ∧ keysAddr ≠ 0#64 ∧ keysAddr.toNat % 8 = 0 ∧
              keysAddr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
            (TsdTlsAt tp tsdPtr tsdUsed ∗ ptsToU32 keyOutPtr .full oldKeyOut ∗
             ptsToU32 nextKeyAddr .full startKey ∗
             ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
             RwlockHeader keyLockAddr 0#32 ∗
             tpidrOwn .discarded tp ∗ allocaRes pthreadKeyCreate_l2.allocas ab) := by sep_perm
        refine Entails.trans hMoveKeys ?_
        refine pure_sepConj_elim_left fun ⟨hkeys_len, hkeys_nz, hkeys_al, hkeys_bnd⟩ => ?_
        dsimp only [TsdTlsAt, RwlockHeader]
        let postFn : List Val → SepProp := fun rets =>
          |==> (allocaRes pthreadKeyCreate_l2.allocas ab ∗
            match rets with
            | [.int .w64 r0] =>
              match findFreeTsdKey keys startKey.toNat with
              | some k =>
                ⌜r0 = 0#64⌝ ∗ TsdTlsAt tp tsdPtr' tsdUsed ∗
                ptsToU32 keyOutPtr .full (BitVec.ofNat 32 k) ∗
                ptsToU32 nextKeyAddr .full (BitVec.ofNat 32 k) ∗
                TsdKeyArray keysAddr (keys.set k effDtor) ∗ RwlockHeader keyLockAddr 0#32
              | none =>
                ⌜r0 = 11#64⌝ ∗ TsdTlsAt tp tsdPtr' tsdUsed ∗
                ptsToU32 keyOutPtr .full oldKeyOut ∗
                ptsToU32 nextKeyAddr .full startKey ∗
                TsdKeyArray keysAddr keys ∗ RwlockHeader keyLockAddr 0#32
            | _ => ⌜False⌝)
        -- Helper for block 7 at `Op.call 6 1 [0]` (`__pthread_rwlock_unlock` and return `retVal`)
        have hCall6 : arm64V4Arch.hasCall ext 6 1 unlockV4 := Or.inl ⟨rfl, rfl, rfl⟩
        have hCall3 : arm64V4Arch.hasCall ext 3 1 wrlockV4 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        have hBlk7 : ∀ (retVal : BitVec 64) (Q : SepProp),
            (RwlockHeader keyLockAddr 0#32 ∗ Q) ⊢
              (match findFreeTsdKey keys startKey.toNat with
              | some k =>
                ⌜retVal = 0#64⌝ ∗ TsdTlsAt tp tsdPtr' tsdUsed ∗
                ptsToU32 keyOutPtr .full (BitVec.ofNat 32 k) ∗
                ptsToU32 nextKeyAddr .full (BitVec.ofNat 32 k) ∗
                TsdKeyArray keysAddr (keys.set k effDtor) ∗ RwlockHeader keyLockAddr 0#32
              | none =>
                ⌜retVal = 11#64⌝ ∗ TsdTlsAt tp tsdPtr' tsdUsed ∗
                ptsToU32 keyOutPtr .full oldKeyOut ∗
                ptsToU32 nextKeyAddr .full startKey ∗
                TsdKeyArray keysAddr keys ∗ RwlockHeader keyLockAddr 0#32) →
            BitVec.zeroExtend 64 (BitVec.truncate 32 retVal) = retVal →
            (RwlockHeader keyLockAddr 0x7fffffff#32 ∗ Q ∗
             allocaRes pthreadKeyCreate_l2.allocas ab) ⊢
            wpOps arm64V4Arch .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
              [Op.call 6 1 [0], Op.pure (CorePureOp.trunc W.w64 W.w32) [2],
               Op.pure (CorePureOp.zext W.w32 W.w64) [0]]
              [Val.int W.w64 (arm64V4Arch.symAddr ext 2), Val.int W.w64 retVal]
              fun env' =>
                wpTerm arm64V4Arch .erased ext 7
                  (wpBlockTerm arm64V4Arch .erased ext { tlsBase := tp } pthreadKeyCreate_l2 ab
                    postFn postFn (fun o _ => onExit o))
                  postFn postFn (Term.ret [0]) env' := by
          intro retVal Q hQ hTr
          refine ProofLib.V4.Tactics.wpOps_call_ret64_erased (A := arm64V4Arch) hCall6
            (F := Q ∗ allocaRes pthreadKeyCreate_l2.allocas ab)
            (postBody := fun r0 => ⌜r0 = 0#64⌝ ∗ RwlockHeader keyLockAddr 0#32)
            (by
              dsimp only [envGetList, List.map, envGet, unlockV4, arm64V4Arch, ext,
                ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddrFn]
              refine Entails.trans (by sep_perm)
                (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hkl_al, hkl_bnd⟩ Entails.rfl)))
            (fun _ => Entails.rfl)
            (fun rets hne => by
              cases rets with
              | nil => exact Entails.rfl
              | cons v vs =>
                cases v with
                | int w bv =>
                  cases w with
                  | w64 =>
                    cases vs with
                    | nil => exact False.elim (hne bv rfl)
                    | cons _ _ => exact Entails.rfl
                  | _ => exact Entails.rfl
                | _ => exact Entails.rfl)
            (fun rUn => by
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun _ => ?_)
              prog_steps
              rw [hTr]
              dsimp only [postFn]
              refine Entails.trans ?_ (bupd_intro _)
              exact Entails.trans (by sep_perm) (sepConj_mono_right _ hQ))
        -- Block 3 scan loop by induction on `fuel` (`1 .. 128`) at `Op.load MemW.w64 0`
        have hLoop : ∀ (fuel : Nat), 1 ≤ fuel → fuel ≤ 128 →
            ∀ (cur : Nat), cur = (startKey.toNat + (128 - fuel)) % 128 →
            (findFreeTsdKeyAux keys cur fuel = findFreeTsdKey keys startKey.toNat) →
            (ptsToU64 (tp - 0x58#64) .full tsdPtr' ∗
             ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
             ptsToU32 keyOutPtr .full oldKeyOut ∗
             ptsToU32 nextKeyAddr .full startKey ∗
             ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
             RwlockHeader keyLockAddr 0x7fffffff#32 ∗
             allocaRes pthreadKeyCreate_l2.allocas ab) ⊢
            wpOps arm64V4Arch .erased ext { tlsBase := tp } ab (fun o _ => onExit o)
              [Op.load MemW.w64 0, Op.pure (CorePureOp.const W.w64 0#64) [],
               Op.pure (CorePureOp.cmp CmpPred.eq W.w64) [1, 0]]
              [Val.int W.w64 (keysAddr + BitVec.ofNat 64 (8 * cur)),
               Val.int W.w64 (BitVec.ofNat 64 (8 * cur)),
               Val.int W.w64 3#64,
               Val.int W.w64 (BitVec.ofNat 64 cur),
               Val.int W.w32 (BitVec.ofNat 32 cur),
               Val.int W.w64 effDtor,
               Val.int W.w64 (BitVec.ofNat 64 startKey.toNat),
               Val.int W.w64 (BitVec.ofNat 64 cur),
               Val.int W.w64 keysAddr,
               Val.int W.w64 (nextKeyAddr &&& 18446744073709547520#64),
               Val.int W.w64 keyOutPtr]
              fun env' =>
                wpTerm arm64V4Arch .erased ext 3
                  (wpBlockTerm arm64V4Arch .erased ext { tlsBase := tp } pthreadKeyCreate_l2 ab
                    postFn postFn (fun o _ => onExit o))
                  postFn postFn (Term.condBr 0 6 [13, 12, 11, 10, 8] 4 [13, 12, 11, 10, 9, 8])
                  env' := by
          intro fuel
          induction fuel with
          | zero => intro hf1; omega
          | succ fuel' ih =>
            intro hf1 hf2 cur hcur_eq hFind
            have hcur_lt : cur < 128 := by rw [hcur_eq]; exact Nat.mod_lt _ (by decide)
            have hcur_len : cur < keys.length := by rw [hkeys_len]; exact hcur_lt
            have hkeys_bnd' : keysAddr.toNat + 8 * keys.length ≤ 2 ^ 64 := by
              rw [hkeys_len]; exact hkeys_bnd
            rw [ptsTo_u64Array_focus keysAddr keys cur hcur_len hkeys_bnd']
            prog_steps
            by_cases hSlot0 : keys.getD cur 0#64 = 0#64
            · -- Found free slot `cur` (`keys[cur] = 0#64`)
              have hCond : (keys.getD cur 0#64 == 0#64) = true := beq_iff_eq.mpr hSlot0
              simp only [hCond, ↓reduceIte]
              have hFindSome : findFreeTsdKey keys startKey.toNat = some cur := by
                rw [← hFind]; simp only [findFreeTsdKeyAux, hCond, ↓reduceIte]
              prog_steps
              rw [show arm64V4Arch.symAddr ext 4 = nextKeyAddr from rfl, page_hi_add_lo]
              prog_steps
              rw [keyCreate_cur_trunc32 cur hcur_lt]
              have hrejoin :
                  (ptsTo keysAddr .full ((keys.take cur).flatMap leBytes64) ∗
                   ptsToU64 (keysAddr + BitVec.ofNat 64 (8 * cur)) .full effDtor ∗
                   ptsTo (keysAddr + BitVec.ofNat 64 (8 * (cur + 1))) .full
                     ((keys.drop (cur + 1)).flatMap leBytes64)) =
                  ptsTo keysAddr .full ((keys.set cur effDtor).flatMap leBytes64) :=
                ptsTo_u64Array_set keysAddr keys cur effDtor hcur_len hkeys_bnd'
              refine Entails.trans (by sep_perm) (hBlk7 0#64
                (ptsToU64 (tp - 0x58#64) .full tsdPtr' ∗
                 ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
                 ptsToU32 keyOutPtr .full (BitVec.ofNat 32 cur) ∗
                 ptsToU32 nextKeyAddr .full (BitVec.ofNat 32 cur) ∗
                 ptsTo keysAddr .full ((keys.take cur).flatMap leBytes64) ∗
                 ptsToU64 (keysAddr + BitVec.ofNat 64 (8 * cur)) .full effDtor ∗
                 ptsTo (keysAddr + BitVec.ofNat 64 (8 * (cur + 1))) .full
                   ((keys.drop (cur + 1)).flatMap leBytes64)) ?_ (by decide))
              rw [hFindSome]
              dsimp only [TsdTlsAt, TsdKeyArray]
              have hlen_set : (keys.set cur effDtor).length = 128 := by simp [hkeys_len]
              refine pure_sepConj_intro_left rfl ?_
              rw [← hrejoin]
              have hp : (keys.set cur effDtor).length = 128 ∧ keysAddr ≠ 0#64 ∧
                  keysAddr.toNat % 8 = 0 ∧ keysAddr.toNat + 1024 ≤ 2 ^ 64 :=
                ⟨hlen_set, hkeys_nz, hkeys_al, hkeys_bnd⟩
              exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
            · -- Slot `cur` is occupied (`keys[cur] ≠ 0#64`)
              have hSlotNe : (keys.getD cur 0#64 == 0#64) = false := beq_eq_false_iff_ne.mpr hSlot0
              simp only [hSlotNe, Bool.false_eq_true, ↓reduceIte]
              rw [← ptsTo_u64Array_focus keysAddr keys cur hcur_len hkeys_bnd']
              prog_steps
              rw [keyCreate_next_cur32 cur hcur_lt,
                  keyCreate_cur_trunc32 startKey.toNat hsk,
                  keyCreate_ofNat32_bne_iff ((cur + 1) % 128) startKey.toNat
                    (Nat.mod_lt _ (by decide)) hsk,
                  keyCreate_zext_ofNat32 ((cur + 1) % 128) (Nat.mod_lt _ (by decide))]
              cases fuel' with
              | zero =>
                have heq : (cur + 1) % 128 = startKey.toNat := by
                  rw [hcur_eq]
                  exact keyCreate_mod128_eq_zero startKey.toNat hsk
                have hFindNone : findFreeTsdKey keys startKey.toNat = none := by
                  rw [← hFind]; simp only [findFreeTsdKeyAux, hSlotNe, Bool.false_eq_true, ↓reduceIte]
                simp only [heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                prog_steps
                refine Entails.trans (by sep_perm) (hBlk7 11#64
                  (ptsToU64 (tp - 0x58#64) .full tsdPtr' ∗
                   ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
                   ptsToU32 keyOutPtr .full oldKeyOut ∗
                   ptsToU32 nextKeyAddr .full startKey ∗
                   ptsTo keysAddr .full (keys.flatMap leBytes64)) ?_ (by decide))
                rw [hFindNone]
                dsimp only [TsdTlsAt, TsdKeyArray]
                refine pure_sepConj_intro_left rfl ?_
                refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left ⟨hkeys_len, hkeys_nz, hkeys_al, hkeys_bnd⟩ Entails.rfl)))))
              | succ f' =>
                have hstep : (cur + 1) % 128 = (startKey.toNat + (128 - (f' + 1))) % 128 := by
                  rw [hcur_eq]
                  have : 128 - (f' + 1 + 1) = 127 - (f' + 1) := by omega
                  rw [this]
                  exact keyCreate_mod128_step startKey.toNat (f' + 1) hsk (by omega)
                have hne : (cur + 1) % 128 ≠ startKey.toNat := by
                  rw [hstep]
                  exact keyCreate_mod128_ne startKey.toNat (f' + 1) hsk (by omega) (by omega)
                simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
                prog_steps
                have hnxt_lt : (cur + 1) % 128 < 128 := Nat.mod_lt _ (by decide)
                rw [keyCreate_cur_shl3 ((cur + 1) % 128) hnxt_lt,
                    keyCreate_cur_trunc32 ((cur + 1) % 128) hnxt_lt,
                    keyCreate_zext_ofNat32 ((cur + 1) % 128) hnxt_lt]
                have hFind' : findFreeTsdKeyAux keys ((cur + 1) % 128) (f' + 1) =
                    findFreeTsdKey keys startKey.toNat := by
                  rw [← hFind]; simp only [findFreeTsdKeyAux, hSlotNe, Bool.false_eq_true, ↓reduceIte]
                exact Entails.trans (by sep_perm) (ih (by omega) (by omega) ((cur + 1) % 128) hstep hFind')
        -- Helper for block 2 at `Op.call 3 1 [1]` (after `self->tsd` is ensured non-zero)
        have hBlk2 :
            (ptsToU64 (tp - 0x58#64) .full tsdPtr' ∗
             ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
             ptsToU32 keyOutPtr .full oldKeyOut ∗
             ptsToU32 nextKeyAddr .full startKey ∗
             ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
             ptsToU32 keyLockAddr .full 0#32 ∗
             ptsToU32 (keyLockAddr + 4#64) .full 0#32 ∗
             ptsToU32 (keyLockAddr + 8#64) .full 0#32 ∗
             allocaRes pthreadKeyCreate_l2.allocas ab) ⊢
            wpOps arm64V4Arch .erased ext { tlsBase := tp } ab (fun out _ => onExit out)
              [Op.call 3 1 [1], Op.pure (CorePureOp.symAddr 4 (Int.ofNat 0)) [],
               Op.pure (CorePureOp.const W.w64 18446744073709547520#64) [],
               Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0],
               Op.pure (CorePureOp.symAddr 5 (Int.ofNat 0)) [],
               Op.pure (CorePureOp.symAddr 4 (Int.ofNat 0)) [],
               Op.pure (CorePureOp.const W.w64 4095#64) [],
               Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0],
               Op.pure (CorePureOp.bin BinOp.add W.w64) [4, 0],
               Op.load MemW.w32 0, Op.pure (CorePureOp.zext W.w32 W.w64) [0],
               Op.pure (CorePureOp.zext W.w32 W.w64) [1]]
              [Val.int W.w64 (if (dtorFn == 0#64) = true then arm64V4Arch.symAddr ext 1 else dtorFn),
               Val.int W.w64 (arm64V4Arch.symAddr ext 2),
               Val.int W.w64 (arm64V4Arch.symAddr ext 1),
               Val.bool (evalOvfPred OvfPred.subS W.w64 dtorFn 0#64),
               Val.bool ((0#64).ule dtorFn),
               Val.bool (dtorFn == 0#64),
               Val.bool (dtorFn.slt 0#64),
               Val.int W.w64 0#64, Val.int W.w64 dtorFn, Val.int W.w64 0#64,
               Val.int W.w64 keyOutPtr, Val.int W.w64 dtorFn]
              fun env' =>
                wpTerm arm64V4Arch .erased ext 2
                  (wpBlockTerm arm64V4Arch .erased ext { tlsBase := tp } pthreadKeyCreate_l2 ab
                    postFn postFn (fun out _ => onExit out))
                  postFn postFn (Term.br 3 [22, 8, 7, 0, 1, 12]) env' := by
          refine ProofLib.V4.Tactics.wpOps_call_ret64_erased (A := arm64V4Arch) hCall3
            (F := ptsToU64 (tp - 0x58#64) .full tsdPtr' ∗
                  ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
                  ptsToU32 keyOutPtr .full oldKeyOut ∗
                  ptsToU32 nextKeyAddr .full startKey ∗
                  ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
                  ptsToU32 (keyLockAddr + 4#64) .full 0#32 ∗
                  ptsToU32 (keyLockAddr + 8#64) .full 0#32 ∗
                  allocaRes pthreadKeyCreate_l2.allocas ab)
            (postBody := fun r0 => ⌜r0 = 0#64⌝ ∗ ptsToU32 keyLockAddr .full 0x7fffffff#32)
            (by
              dsimp only [envGetList, List.map, envGet, wrlockV4, arm64V4Arch, ext,
                ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddrFn]
              refine Entails.trans (by sep_perm)
                (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hkl_al, by omega⟩ Entails.rfl)))
            (fun _ => Entails.rfl)
            (fun rets hne => by
              cases rets with
              | nil => exact Entails.rfl
              | cons v vs =>
                cases v with
                | int w bv =>
                  cases w with
                  | w64 =>
                    cases vs with
                    | nil => exact False.elim (hne bv rfl)
                    | cons _ _ => exact Entails.rfl
                  | _ => exact Entails.rfl
                | _ => exact Entails.rfl)
            (fun rWr => by
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun _ => ?_)
              prog_steps
              have hsel : (if (dtorFn == 0#64) = true then arm64V4Arch.symAddr ext 1 else dtorFn) =
                  effDtor := by
                simp only [beq_iff_eq, effDtor]; rfl
              have hsk_eq : BitVec.ofNat 32 startKey.toNat = startKey := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [hsel, k_shl3_eq startKey hsk, keyCreate_startKey_zext startKey hsk,
                  show arm64V4Arch.symAddr ext 5 = keysAddr from rfl,
                  show arm64V4Arch.symAddr ext 4 = nextKeyAddr from rfl]
              have hcur0 : startKey.toNat = (startKey.toNat + (128 - 128)) % 128 := by
                simp [Nat.mod_eq_of_lt hsk]
              have hLoop0 := hLoop 128 (by omega) (Nat.le_refl _) startKey.toNat hcur0 (by
                unfold findFreeTsdKey; rw [Nat.mod_eq_of_lt hsk])
              rw [hsk_eq] at hLoop0
              dsimp only [RwlockHeader] at hLoop0
              exact Entails.trans (by sep_perm) hLoop0)
        -- Block 0: drop persistent `tpidrOwn`, check `tsdPtr != 0`
        have hDropTp :
            (ptsToU64 (tp - 0x58#64) .full tsdPtr ∗ ptsTo (tp - 0x96#64) .full [tsdUsed]) ∗
            ptsToU32 keyOutPtr .full oldKeyOut ∗
            ptsToU32 nextKeyAddr .full startKey ∗
            ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
            (ptsToU32 keyLockAddr .full 0#32 ∗ ptsToU32 (keyLockAddr + 4#64) .full 0#32 ∗
              ptsToU32 (keyLockAddr + 8#64) .full 0#32) ∗
            tpidrOwn .discarded tp ∗ allocaRes pthreadKeyCreate_l2.allocas ab ⊢
            ptsToU64 (tp - 0x58#64) .full tsdPtr ∗ ptsTo (tp - 0x96#64) .full [tsdUsed] ∗
            ptsToU32 keyOutPtr .full oldKeyOut ∗
            ptsToU32 nextKeyAddr .full startKey ∗
            ptsTo keysAddr .full (keys.flatMap leBytes64) ∗
            ptsToU32 keyLockAddr .full 0#32 ∗ ptsToU32 (keyLockAddr + 4#64) .full 0#32 ∗
            ptsToU32 (keyLockAddr + 8#64) .full 0#32 ∗
            allocaRes pthreadKeyCreate_l2.allocas ab :=
          Entails.trans (by sep_perm) (sepConj_elim_right (tpidrOwn .discarded tp) _)
        refine Entails.trans hDropTp ?_
        prog_steps
        rw [tp_add_neg58]
        prog_steps
        by_cases hTsd0 : tsdPtr = 0#64
        · simp only [hTsd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have htp' : tsdPtr' = tsdMainAddr := by simp [tsdPtr', hTsd0]
          prog_steps
          rw [tp_add_neg58]
          prog_steps
          have hAddr0 : arm64V4Arch.symAddr ext 0 = tsdPtr' := by
            rw [htp']; rfl
          rw [hAddr0]
          exact Entails.trans (by sep_perm) hBlk2
        · have hne0 : (tsdPtr != 0#64) = true := bne_iff_ne.mpr hTsd0
          simp only [hne0, ↓reduceIte]
          have htp' : tsdPtr' = tsdPtr := by simp [tsdPtr', hTsd0]
          prog_steps
          rw [← htp']
          exact Entails.trans (by sep_perm) hBlk2
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 80) (fun _ => ?_) (fun _ _ => ?_) hRaw
  · dsimp only [pthreadKeyCreateSpec, v4Spec, pthreadKeyCreate_cc, readCallConvArgs,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    sep_perm
  · dsimp only [pthreadKeyCreateSpec, v4Spec, pthreadKeyCreate_cc, readCallConvRets,
      List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr,
      tsdPtr', effDtor, tsdMainAddr, nodtorAddr, keyLockAddr, nextKeyAddr, keysAddr]
    cases findFreeTsdKey keys startKey.toNat <;> (dsimp only []; sep_perm)

theorem pthread_key_create_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (id nodtorId keyLockId nextKeyId keysId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadKeyCreateAtomOf id nodtorId keyLockId nextKeyId keysId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadKeyCreateCanonAtom
      (remapAtomPlacement (pthreadKeyCreateIdMap id nodtorId keyLockId nextKeyId keysId) pl))
    (hInj : remapRelocTargetsInjective
      (pthreadKeyCreateIdMap id nodtorId keyLockId nextKeyId keysId)
      pthreadKeyCreateCanonAtom.relocs = true := by decide)
    (hWrlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec (pl.atomAddr keyLockId)))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr keyLockId) 0x7fffffff#32))
    (tp tsdPtr keyOutPtr dtorFn : BitVec 64) (tsdUsed : BitVec 8)
    (oldKeyOut startKey : BitVec 32) (keys : List (BitVec 64)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (pthreadKeyCreateSpec tp tsdPtr (pl.symAddr "__pthread_tsd_main")
        (pl.atomAddr nodtorId) (pl.atomAddr keyLockId)
        (pl.atomAddr nextKeyId) (pl.atomAddr keysId)
        keyOutPtr dtorFn tsdUsed oldKeyOut startKey keys) := by
  let idMap := pthreadKeyCreateIdMap id nodtorId keyLockId nextKeyId keysId
  have hMatch : matchesCodeAtomTemplate idMap pthreadKeyCreateCanonAtom
      (pthreadKeyCreateAtomOf id nodtorId keyLockId nextKeyId keysId) = true := by
    unfold matchesCodeAtomTemplate pthreadKeyCreateAtomOf
    have hrel : pthreadKeyCreateCanonAtom.relocs =
      [{ offset := 0x20, kind := .adrpHi21, target := .sym "__pthread_tsd_main" false, addend := 0 },
       { offset := 0x24, kind := .addLo12, target := .sym "__pthread_tsd_main" false, addend := 0 },
       { offset := 0x30, kind := .adrpHi21, target := .atom nodtorCanonId 0, addend := 0 },
       { offset := 0x34, kind := .addLo12, target := .atom nodtorCanonId 0, addend := 0 },
       { offset := 0x38, kind := .adrpHi21, target := .atom tsdKeyLockCanonId 0, addend := 0 },
       { offset := 0x3c, kind := .addLo12, target := .atom tsdKeyLockCanonId 0, addend := 0 },
       { offset := 0x44, kind := .call26, target := .sym "__pthread_rwlock_wrlock" false, addend := 0 },
       { offset := 0x48, kind := .adrpHi21, target := .atom tsdNextKeyCanonId 0, addend := 0 },
       { offset := 0x4c, kind := .adrpHi21, target := .atom tsdKeysCanonId 0, addend := 0 },
       { offset := 0x50, kind := .addLo12, target := .atom tsdKeysCanonId 0, addend := 0 },
       { offset := 0x54, kind := .ldst32Lo12, target := .atom tsdNextKeyCanonId 0, addend := 0 },
       { offset := 0x84, kind := .ldst32Lo12, target := .atom tsdNextKeyCanonId 0, addend := 0 },
       { offset := 0x8c, kind := .adrpHi21, target := .atom tsdKeyLockCanonId 0, addend := 0 },
       { offset := 0x90, kind := .addLo12, target := .atom tsdKeyLockCanonId 0, addend := 0 },
       { offset := 0x94, kind := .call26, target := .sym "__pthread_rwlock_unlock" false, addend := 0 }] := rfl
    have hal : pthreadKeyCreateCanonAtom.align = 4 := rfl
    have hidSelf : pthreadKeyCreateCanonAtom.id = ⟨"musl_tpl_pthread_key_create", 0⟩ := rfl
    rw [hInj, Bool.and_true, hal]
    simp only [hrel, hidSelf, idMap, pthreadKeyCreateIdMap, nodtorCanonId, tsdKeyLockCanonId,
      tsdNextKeyCanonId, tsdKeysCanonId, remapReloc, remapTargetRef, List.map,
      beq_self_eq_true, Bool.and_true]
    simp
  simpa [idMap, pthreadKeyCreateIdMap, pthreadKeyCreateAtomOf, pthreadKeyCreateCanonAtom,
      nodtorCanonId, tsdKeyLockCanonId, tsdNextKeyCanonId, tsdKeysCanonId] using
    pthread_key_create_codeAtom_ok idMap hcode hven hMatch hWrlock hUnlock tp tsdPtr keyOutPtr
      dtorFn tsdUsed oldKeyOut startKey keys

theorem pthread_key_create_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (idMap : AtomId → AtomId)
    (hsym : pl.symAddr "pthread_key_create" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadKeyCreateCanonAtom (remapAtomPlacement idMap pl))
    (hMatch : matchesCodeAtomTemplate idMap pthreadKeyCreateCanonAtom atom = true := by decide)
    (hWrlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec (pl.atomAddr (idMap tsdKeyLockCanonId))))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr (idMap tsdKeyLockCanonId)) 0x7fffffff#32))
    (tp tsdPtr keyOutPtr dtorFn : BitVec 64) (tsdUsed : BitVec 8)
    (oldKeyOut startKey : BitVec 32) (keys : List (BitVec 64)) :
    AbiCallOk onExit (pl.symAddr "pthread_key_create") ctx
      (pthreadKeyCreateSpec tp tsdPtr (pl.symAddr "__pthread_tsd_main")
        (pl.atomAddr (idMap nodtorCanonId)) (pl.atomAddr (idMap tsdKeyLockCanonId))
        (pl.atomAddr (idMap tsdNextKeyCanonId)) (pl.atomAddr (idMap tsdKeysCanonId))
        keyOutPtr dtorFn tsdUsed oldKeyOut startKey keys) := by
  rw [hsym]
  exact pthread_key_create_codeAtom_ok idMap hcode hven hMatch hWrlock hUnlock tp tsdPtr keyOutPtr
    dtorFn tsdUsed oldKeyOut startKey keys

theorem pthread_key_create_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (id nodtorId keyLockId nextKeyId keysId : AtomId)
    (hsym : pl.symAddr "pthread_key_create" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (pthreadKeyCreateAtomOf id nodtorId keyLockId nextKeyId keysId) pl)
    (hven : ctx ⊢ AtomVeneersLoaded pthreadKeyCreateCanonAtom
      (remapAtomPlacement (pthreadKeyCreateIdMap id nodtorId keyLockId nextKeyId keysId) pl))
    (hInj : remapRelocTargetsInjective
      (pthreadKeyCreateIdMap id nodtorId keyLockId nextKeyId keysId)
      pthreadKeyCreateCanonAtom.relocs = true := by decide)
    (hWrlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_wrlock") ctx
      (pthreadRwlockWrlockSpec (pl.atomAddr keyLockId)))
    (hUnlock : AbiCallOk onExit (pl.symAddr "__pthread_rwlock_unlock") ctx
      (pthreadRwlockUnlockSpec (pl.atomAddr keyLockId) 0x7fffffff#32))
    (tp tsdPtr keyOutPtr dtorFn : BitVec 64) (tsdUsed : BitVec 8)
    (oldKeyOut startKey : BitVec 32) (keys : List (BitVec 64)) :
    AbiCallOk onExit (pl.symAddr "pthread_key_create") ctx
      (pthreadKeyCreateSpec tp tsdPtr (pl.symAddr "__pthread_tsd_main")
        (pl.atomAddr nodtorId) (pl.atomAddr keyLockId)
        (pl.atomAddr nextKeyId) (pl.atomAddr keysId)
        keyOutPtr dtorFn tsdUsed oldKeyOut startKey keys) := by
  rw [hsym]
  exact pthread_key_create_atom_ok id nodtorId keyLockId nextKeyId keysId hcode hven hInj
    hWrlock hUnlock tp tsdPtr keyOutPtr dtorFn tsdUsed oldKeyOut startKey keys

end

end VerifiedLibraries.Musl.Pthread
