/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionRecord::archive_current_state_inner` Stage 4 (`P065`, `Protocol.SessionRecord2b`)

Proves address-independent `VecU8SlicePayloads` relocation across `realloc` and Stage 4
(`p065_grow_if_full`, `p065_shift_write_drop`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append ptsToUninit_add ptsTo_nil
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  sepImp_mp_symm pure_sepConj_elim_left sepConj_elim_left
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_toNat ofNat64_eq_zero_iff pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  archiveCurrentStateInnerAtom reloc_vecU8Slice writeSlice_prepend_24
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  grow24_le39_bounds mul24_shl_eq
  CsP065 csP065_upd csP065_call csP065_merge
  PoppedVecVecU8Own EncVecPayload pack_encVecPayload
)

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
    simp only [Carbon.length_leBytes64, List.length_append, Nat.reduceAdd, hhdr_len] at ha1 ha2 ha3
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
    simp only [Carbon.length_leBytes64, List.length_append, Nat.reduceAdd] at ha1 ha2 ha3
    rw [ha3, ha2, ha1]
    have hpack_v := pack_rustVecU8Src (block := block) (ptr := dst) (bufPtr := bufPtr)
      (dq := dq) (cap := cap) (bs := v) ⟨hdst24, hle, hc63, hne, hbnd⟩
    have ih := vecU8Slice_of_raw block dq rest (dst + 24#64) rawRest hrest
    sep_rw [hpack_v]; sep_rw [ih]; sep_frame

/-! ## 2. Stage 4 (`+0x11c..+0x17c`): `grow_one` + `memmove` Prepend + `drop_glue` -/

theorem rawVecGrowOne24Cap_gt {oldCap : Nat} (hle : oldCap ≤ 39) :
    oldCap < rawVecGrowOne24Cap oldCap ∧
    rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧
    24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 := by
  match oldCap with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37
  | 38 | 39 => decide
  | n + 40 => omega

theorem p065_grow_if_full {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa1 sa1 stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF recPtr : BitVec 64) (rb0 rb3 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stRem)
    (_hf400 : spF.toNat + 400 ≤ 2 ^ 64)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (prev1 : List (List (BitVec 8))) (encCap encLen : Nat) (encBuf : BitVec 64)
    (hpa1 : Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤ pa1)
    (hsa1 : Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤ sa1)
    (hsp : rb3.sp = spF) (hx29 : rb3.x29 = spF + 400#64)
    (hx19 : rb3.x19 = recPtr) (hx21 : rb3.x21 = spF + 352#64)
    (hx23 : rb3.x23 = BitVec.ofNat 64 prev1.length) (hcs3 : CsP065 rb0 rb3) :
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x11c#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF stRem ∗
        PoppedVecVecU8Own m.Block recPtr prev1 ∗
        ptsTo (spF + 376#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
        ptsToU64 (spF + 392#64) .full (BitVec.ofNat 64 encLen) ∗
        ptsToUninit (spF + 352#64) 24 ∗ m.Heap pa1 sa1)
      (∃ₛ rb4 : MachineRegs, ∃ₛ newCap : Nat, ∃ₛ newBuf : BitVec 64, ∃ₛ pa2 sa2 : Nat,
        ⌜rb4.sp = spF ∧ rb4.x29 = spF + 400#64 ∧ rb4.x19 = recPtr ∧
          rb4.x21 = spF + 352#64 ∧ rb4.x22 = rb3.x22 ∧
          rb4.x23 = BitVec.ofNat 64 prev1.length ∧ rb4.x28 = rb3.x28 ∧
          CsP065 rb0 rb4 ∧
          recPtr.toNat + 24 ≤ 2 ^ 64 ∧ prev1.length < newCap ∧
          newCap < 2 ^ 63 ∧ 24 * newCap < 2 ^ 63 ∧
          newBuf ≠ 0#64 ∧ newBuf.toNat % 8 = 0 ∧
          newBuf.toNat + 24 * newCap ≤ 2 ^ 64 ∧
          pa1 - Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤ pa2 ∧
          sa1 - Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤ sa2⌝ ∗
        regsOwn rb4 ∗ StackBelow spF stRem ∗
        ptsToU64 recPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (recPtr + 8#64) .full newBuf ∗
        ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev1.length) ∗
        RustVecU8SliceOwn m.Block newBuf .full prev1 ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (24 * prev1.length)) (24 * (newCap - prev1.length)) ∗
        m.Block newBuf (24 * newCap) ∗
        ptsTo (spF + 352#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
        ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 encLen) ∗
        ptsToUninit (spF + 376#64) 24 ∗ m.Heap pa2 sa2) := by
  have hven := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x13c
  have ho_sub24 : (spF + 400#64) - 24#64 = spF + 376#64 := by bv_omega
  have ho_sub8 : (spF + 400#64) - 8#64 = spF + 392#64 := by bv_omega
  have ho_sub32 : (spF + 400#64) - 32#64 = spF + 368#64 := by bv_omega
  have ho_352_16 : (spF + 352#64) + 16#64 = spF + 368#64 := by bv_omega
  have ho_376_16 : (spF + 376#64) + 16#64 = spF + 392#64 := by bv_omega
  unfold ReachesAt
  have hr : rb3 = { rb3 with sp := spF, x29 := spF + 400#64, x19 := recPtr, x21 := spF + 352#64, x23 := BitVec.ofNat 64 prev1.length } := by
    cases rb3; dsimp only at *; rw [hsp, hx29, hx19, hx21, hx23]
  rw [hr]; dsimp only [PoppedVecVecU8Own]
  sym_open_inv as ⟨cap, bufPtr, hhdr24, hle, hlt_or_39, hc63, h24c, hne, hal, hbnd⟩
  rw [ptsToUninit_add (addr := spF + 352#64) (m := 16) (n := 8) (by decide), ho_352_16]
  sym_steps to 0x134; rw [Carbon.Pure.leBytes128_append]
  refine reaches_forget_ptsTo (spF + 376#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 392#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 376#64) 16 8 (by decide)
    (by rw [ho_376_16]; sep_frame; exact Entails.rfl) ?_
  sym_branch hbne
  · have hne_len : prev1.length ≠ cap := fun heq => by subst heq; simp at hbne
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]; sym_bind_regs rb4
    have hcs_rb4 : CsP065 rb0 rb4 := csP065_upd hcs3
    sym_pack_post [rb4, cap, bufPtr, pa1, sa1]
  · have heq_len : prev1.length = cap := by
      have hb : BitVec.ofNat 64 prev1.length = BitVec.ofNat 64 cap := by
        simpa [bne_eq_false_iff_eq] using hbne
      have ht := congrArg BitVec.toNat hb
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
    have hcap39 : cap ≤ 39 := by omega
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte]
      have hprev_nil : prev1 = [] := List.eq_nil_of_length_eq_zero heq_len
      subst hprev_nil; sym_steps to 0x13c
      have hpure_fg : recPtr = recPtr ∧ recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧
          recPtr.toNat + 16 ≤ 2 ^ 64 ∧ mallocPhysCost 96 ≤ pa1 ∧ mallocSlotsCost 96 ≤ sa1 :=
        ⟨rfl, hrec_nz, hrec_al, by omega,
          Nat.le_trans (Nat.le_max_left _ _) hpa1,
          Nat.le_trans (Nat.le_max_left _ _) hsa1⟩
      sym_call (grow_one_vec_u8_fresh_in_runtime_ctx m recPtr bufPtr pa1 sa1 hpl.runtime hrt hm)
      have hcs4 := csP065_call hcs3 hcs3 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newPtr, hnewNe, hnewAl16, _, hnewBnd⟩
      have hnewAl8 : newPtr.toNat % 8 = 0 := by omega
      have h4lt : (4 : Nat) < 2 ^ 63 := by decide
      have h96lt : 24 * 4 < 2 ^ 63 := by decide
      have hpa_sub : pa1 - Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤ pa1 - mallocPhysCost 96 :=
        Nat.sub_le_sub_left (Nat.le_max_left _ _) pa1
      have hsa_sub : sa1 - Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤ sa1 - mallocSlotsCost 96 :=
        Nat.sub_le_sub_left (Nat.le_max_left _ _) sa1
      sym_bind_regs rb4
      have hcs_rb4 : CsP065 rb0 rb4 := csP065_merge hcs3 hcs4
      dsimp only [RustVecU8SliceOwn, List.length_nil]
      simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      sym_pack_post [rb4, (4 : Nat), newPtr, pa1 - mallocPhysCost 96, sa1 - mallocSlotsCost 96]
    · have hc_pos : 0 < cap := by omega
      simp only [hc0, ↓reduceIte]
      obtain ⟨hmax_req, hphys_le, hslots_le⟩ := grow24_le39_bounds hcap39
      obtain ⟨hgt_new, hnew63, hnew24_63⟩ := rawVecGrowOne24Cap_gt hcap39
      have hto_raw := vecU8Slice_to_raw m.Block .full prev1 bufPtr (by rw [heq_len]; exact hbnd)
      sep_rw [hto_raw]; sym_open_inv as ⟨rawPrev, hraw_len⟩; sym_steps to 0x13c
      have h24_eq : 24 * (cap - prev1.length) = 24 * cap - rawPrev.length := by
        rw [hraw_len, heq_len]; omega
      rw [h24_eq, show 24 * prev1.length = rawPrev.length from hraw_len.symm]
      have hpa_need : reallocPhysCost (24 * rawVecGrowOne24Cap cap) ≤ pa1 :=
        Nat.le_trans hphys_le (Nat.le_trans (Nat.le_max_right _ _) hpa1)
      have hsa_need : reallocSlotsCost (24 * rawVecGrowOne24Cap cap) ≤ sa1 :=
        Nat.le_trans hslots_le (Nat.le_trans (Nat.le_max_right _ _) hsa1)
      have hpure_gr : recPtr = recPtr ∧ recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧
          recPtr.toNat + 16 ≤ 2 ^ 64 ∧ 0 < cap ∧ bufPtr ≠ 0#64 ∧ rawPrev.length ≤ 24 * cap ∧
          24 * rawVecGrowOne24Cap cap ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          reallocPhysCost (24 * rawVecGrowOne24Cap cap) ≤ pa1 ∧
          reallocSlotsCost (24 * rawVecGrowOne24Cap cap) ≤ sa1 :=
        ⟨rfl, hrec_nz, hrec_al, by omega, hc_pos, hne, by omega, hmax_req, hpa_need, hsa_need⟩
      sym_call (grow_one_vec_u8_realloc_in_runtime_ctx m recPtr bufPtr cap rawPrev pa1 sa1 hpl.runtime hrt hm)
      have hcs4 := csP065_call hcs3 hcs3 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newPtr, hnewNe, hnewAl16, _, hnewBnd⟩
      have hnewAl8 : newPtr.toNat % 8 = 0 := by omega
      have hpa_sub : pa1 - Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) ≤
          pa1 - reallocPhysCost (24 * rawVecGrowOne24Cap cap) +
            VerifiedLibraries.Mallocng.Pure.freePhysRefund (24 * cap) :=
        Nat.le_trans
          (Nat.sub_le_sub_left (Nat.le_trans hphys_le (Nat.le_max_right _ _)) pa1)
          (Nat.le_add_right _ _)
      have hsa_sub : sa1 - Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) ≤
          sa1 - reallocSlotsCost (24 * rawVecGrowOne24Cap cap) :=
        Nat.sub_le_sub_left (Nat.le_trans hslots_le (Nat.le_max_right _ _)) sa1
      have hof_raw := vecU8Slice_of_raw m.Block .full prev1 newPtr rawPrev (by rw [heq_len]; omega)
      sep_rw [hof_raw]
      rw [hraw_len, show 24 * rawVecGrowOne24Cap cap - 24 * prev1.length =
          24 * (rawVecGrowOne24Cap cap - prev1.length) by omega]
      sym_bind_regs rb4
      have hcs_rb4 : CsP065 rb0 rb4 := csP065_merge hcs3 hcs4
      sym_pack_post [rb4, rawVecGrowOne24Cap cap, newPtr,
        pa1 - reallocPhysCost (24 * rawVecGrowOne24Cap cap) +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund (24 * cap),
        sa1 - reallocSlotsCost (24 * rawVecGrowOne24Cap cap)]

theorem p065_shift_write_drop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (pa2 sa2 stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF recPtr newBuf : BitVec 64) (rb0 rb4 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 128 + m.freeStackNeed ≤ stRem)
    (_hf400 : spF.toNat + 400 ≤ 2 ^ 64)
    (prev1 : List (List (BitVec 8))) (newCap encCap : Nat) (encBuf : BitVec 64)
    (sd1 : ProtoSessionData)
    (hhdr24 : recPtr.toNat + 24 ≤ 2 ^ 64)
    (hlt_cap : prev1.length < newCap) (hnew63 : newCap < 2 ^ 63) (hnew24_63 : 24 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl : newBuf.toNat % 8 = 0)
    (hnewBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hsp : rb4.sp = spF) (hx29 : rb4.x29 = spF + 400#64)
    (hx19 : rb4.x19 = recPtr) (hx21 : rb4.x21 = spF + 352#64)
    (hx23 : rb4.x23 = BitVec.ofNat 64 prev1.length) (hcs4 : CsP065 rb0 rb4) :
    let encBs := encodeSessionStructure sd1
    ReachesAt onExit
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x140#64)
      (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x17c#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow spF stRem ∗
        ptsToU64 recPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (recPtr + 8#64) .full newBuf ∗
        ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev1.length) ∗
        RustVecU8SliceOwn m.Block newBuf .full prev1 ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (24 * prev1.length)) (24 * (newCap - prev1.length)) ∗
        m.Block newBuf (24 * newCap) ∗
        SessionStructureOwn m.Block (spF + 8#64) .full sd1 ∗
        EncVecPayload m.Block encCap encBuf encBs ∗
        ptsTo (spF + 352#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
        ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 encBs.length) ∗ m.Heap pa2 sa2)
      (∃ₛ rb5 : MachineRegs,
        ⌜rb5.sp = spF ∧ rb5.x29 = spF + 400#64 ∧ rb5.x22 = rb4.x22 ∧
          rb5.x28 = rb4.x28 ∧ CsP065 rb0 rb5⌝ ∗
        regsOwn rb5 ∗ StackBelow spF stRem ∗
        RustVecVecU8Own m.Block recPtr .full (encBs :: prev1) ∗
        ptsToUninit (spF + 8#64) 344 ∗
        ptsToUninit (spF + 352#64) 24 ∗ m.Heap pa2 sa2) := by
  have hven_mm := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x158
  have hven_drop := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x178
  have ho_sub32 : (spF + 400#64) - 32#64 = spF + 368#64 := by bv_omega
  have ho_352_16 : (spF + 352#64) + 16#64 = spF + 368#64 := by bv_omega
  have hnew24_bnd : newBuf.toNat + 24 ≤ 2 ^ 64 := by omega
  dsimp only; unfold ReachesAt
  have hr : rb4 = { rb4 with sp := spF, x29 := spF + 400#64, x19 := recPtr, x21 := spF + 352#64, x23 := BitVec.ofNat 64 prev1.length } := by
    cases rb4; dsimp only at *; rw [hsp, hx29, hx19, hx21, hx23]
  rw [hr]
  have hjoin : ∀ (rbM : MachineRegs),
      rbM.sp = spF → rbM.x29 = spF + 400#64 → rbM.x19 = recPtr →
      rbM.x20 = newBuf → rbM.x21 = spF + 352#64 → rbM.x22 = rb4.x22 →
      rbM.x23 = BitVec.ofNat 64 prev1.length → rbM.x28 = rb4.x28 → CsP065 rb0 rbM →
      Reaches onExit (pl.atomAddr archiveCurrentStateInnerAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow spF stRem ∗
          ptsToU64 recPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (recPtr + 8#64) .full newBuf ∗
          ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev1.length) ∗
          ptsToUninit newBuf 16 ∗ ptsToUninit (newBuf + 16#64) 8 ∗
          RustVecU8SliceOwn m.Block (newBuf + 24#64) .full prev1 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev1.length + 1)))
            (24 * (newCap - (prev1.length + 1))) ∗
          m.Block newBuf (24 * newCap) ∗
          SessionStructureOwn m.Block (spF + 8#64) .full sd1 ∗
          EncVecPayload m.Block encCap encBuf (encodeSessionStructure sd1) ∗
          ptsTo (spF + 352#64) .full (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encBuf) ∗
          ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 (encodeSessionStructure sd1).length) ∗
          m.Heap pa2 sa2)
        (fun pc' => ⌜pc' = pl.atomAddr archiveCurrentStateInnerAtom.id + 0x17c#64⌝ ∗
          ∃ₛ rb5 : MachineRegs,
            ⌜rb5.sp = spF ∧ rb5.x29 = spF + 400#64 ∧ rb5.x22 = rb4.x22 ∧
              rb5.x28 = rb4.x28 ∧ CsP065 rb0 rb5⌝ ∗
            regsOwn rb5 ∗ StackBelow spF stRem ∗
            RustVecVecU8Own m.Block recPtr .full (encodeSessionStructure sd1 :: prev1) ∗
            ptsToUninit (spF + 8#64) 344 ∗
            ptsToUninit (spF + 352#64) 24 ∗ m.Heap pa2 sa2) := by
    intro rbM hsM h29M h19M h20M h21M h22M h23M h28M hcsM
    have hrM : rbM = { rbM with sp := spF, x29 := spF + 400#64, x19 := recPtr, x20 := newBuf, x21 := spF + 352#64, x22 := rb4.x22, x23 := BitVec.ofNat 64 prev1.length, x28 := rb4.x28 } := by
      cases rbM; dsimp only at *; rw [hsM, h29M, h19M, h20M, h21M, h22M, h23M, h28M]
    rw [hrM]; sym_steps to 0x178
    rw [Carbon.Pure.leBytes128_append, show BitVec.ofNat 64 prev1.length + 1#64 =
        BitVec.ofNat 64 (prev1.length + 1) by
      have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
        ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]]
    have hpack_elem := pack_encVecPayload (block := m.Block) (hdrPtr := newBuf) (bufPtr := encBuf)
      (cap := encCap) (bs := encodeSessionStructure sd1) hnew24_bnd
    sep_rw [hpack_elem]
    refine reaches_forget_ptsTo (spF + 352#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (spF + 368#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit (spF + 352#64) 16 8 (by decide)
      (by rw [ho_352_16]; sep_frame; exact Entails.rfl) ?_
    sym_call (drop_glue_session_structure_atom_ok m (spF + 8#64) sd1 pa2 sa2 hpl halloc hrt hm)
    have hcs5 := csP065_call hcsM hcsM ‹CalleeSavedPreserved _ _›
    have hnc_ne0 : newCap ≠ 0 := by omega
    sym_bind_regs rb5
    have hcs_rb5 : CsP065 rb0 rb5 := csP065_merge hcsM hcs5
    dsimp only [RustVecVecU8Own, RustVecU8SliceOwn, List.length_cons]
    sym_pack_post [rb5, newCap, newBuf]
    simp only [hnc_ne0, ↓reduceIte]; refine Entails.trans ?_ (bupd_intro _); sep_frame
  sym_steps to 0x144; sym_branch hcbz
  · have hz0 : prev1.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    have hnil : prev1 = [] := List.eq_nil_of_length_eq_zero hz0
    subst hnil
    dsimp only [RustVecU8SliceOwn, List.length_nil]
    simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj]
    have hsplit_u : ptsToUninit newBuf (24 * newCap) =
        (ptsToUninit newBuf 16 ∗ ptsToUninit (newBuf + 16#64) 8 ∗
          ptsToUninit (newBuf + 24#64) (24 * (newCap - 1))) := by
      rw [show 24 * newCap = 24 + 24 * (newCap - 1) by omega,
        ptsToUninit_add (addr := newBuf) (m := 24) (n := 24 * (newCap - 1)) (by omega),
        ptsToUninit_add (addr := newBuf) (m := 16) (n := 8) (by decide), sepConj_assoc]
    sep_rw [Entails.of_eq hsplit_u]
    sym_bind_regs rbM
    have hjoin0 := hjoin rbM rfl rfl rfl rfl rfl rfl rfl rfl (csP065_upd hcs4)
    dsimp only [RustVecU8SliceOwn, List.length_nil] at hjoin0
    simp only [Nat.zero_add, Nat.mul_one, emp_sepConj] at hjoin0
    exact Reaches.mono_pre (by sep_frame) hjoin0
  · have hpos : 1 ≤ prev1.length := by
      by_contra h0; exact Bool.eq_false_iff.mp hcbz ((ofNat64_eq_zero_iff (by omega)).mpr (by omega))
    have hdst_sl : (newBuf + 24#64).toNat + 24 * prev1.length ≤ 2 ^ 64 := by
      have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hrel := reloc_vecU8Slice m.Block .full prev1 newBuf (newBuf + 24#64) hdst_sl
    dsimp only at hrel; sep_rw [hrel]; sym_open_inv as ⟨rawPrev, hraw_len⟩
    rw [show 24 * (newCap - prev1.length) = 24 + 24 * (newCap - (prev1.length + 1)) by omega,
      ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (24 * prev1.length))
        (m := 24) (n := 24 * (newCap - (prev1.length + 1))) (by omega),
      show (newBuf + BitVec.ofNat 64 (24 * prev1.length)) + BitVec.ofNat 64 24 =
        newBuf + BitVec.ofNat 64 (24 * (prev1.length + 1)) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega]
    refine reaches_mat_uninit (newBuf + BitVec.ofNat 64 (24 * prev1.length)) 24
      (by sep_frame; exact Entails.rfl) fun u24 hu24 => ?_
    have hjoin_buf : (ptsTo newBuf .full rawPrev ∗
        ptsTo (newBuf + BitVec.ofNat 64 (24 * prev1.length)) .full u24) =
        ptsTo newBuf .full (rawPrev ++ u24) := by
      have h := (ptsTo_append (addr := newBuf) (dq := .full) (bs1 := rawPrev) (bs2 := u24)
        (by rw [hraw_len, hu24]; omega)).symm
      rwa [hraw_len] at h
    sym_steps to 0x158
    have hshl := mul24_shl_eq (n := prev1.length) (by omega)
    have hpure_mm : newBuf + 24#64 = newBuf + BitVec.ofNat 64 24 ∧
        newBuf = newBuf + BitVec.ofNat 64 0 ∧
        24 + ((BitVec.ofNat 64 prev1.length + (BitVec.ofNat 64 prev1.length <<< 1)) <<< 3).toNat ≤
          (rawPrev ++ u24).length ∧
        0 + ((BitVec.ofNat 64 prev1.length + (BitVec.ofNat 64 prev1.length <<< 1)) <<< 3).toNat ≤
          (rawPrev ++ u24).length ∧
        ((BitVec.ofNat 64 prev1.length + (BitVec.ofNat 64 prev1.length <<< 1)) <<< 3).toNat < 2 ^ 63 ∧
        newBuf.toNat + (rawPrev ++ u24).length ≤ 2 ^ 64 := by
      rw [hshl, List.length_append, hraw_len, hu24]
      exact ⟨rfl, (BitVec.add_zero _).symm, by omega, by omega, by omega, by omega⟩
    sep_rw [Entails.of_eq hjoin_buf]
    sym_call (hmemmove newBuf (rawPrev ++ u24) 24 0)
    have hcsM := csP065_call hcs4 hcs4 ‹CalleeSavedPreserved _ rb_ret›
    rw [hshl, ← hraw_len]
    obtain ⟨hws_eq, htake24⟩ := writeSlice_prepend_24 (raw := rawPrev) (u24 := u24) (by omega) hu24
    rw [hws_eq, ptsTo_append (addr := newBuf) (dq := .full) (bs1 := rawPrev.take 24) (bs2 := rawPrev)
      (by rw [htake24, hraw_len]; omega), htake24]
    have hwand : (ptsTo (newBuf + 24#64) .full rawPrev ∗
        (ptsTo (newBuf + 24#64) .full rawPrev -∗
          RustVecU8SliceOwn m.Block (newBuf + 24#64) .full prev1)) ⊢
        RustVecU8SliceOwn m.Block (newBuf + 24#64) .full prev1 := sepImp_mp_symm _ _
    sep_rw [hwand]
    refine reaches_forget_ptsTo newBuf 24 (by sep_frame; exact Entails.rfl) htake24 ?_
    rw [ptsToUninit_add (addr := newBuf) (m := 16) (n := 8) (by decide)]
    sym_bind_regs rbM
    exact Reaches.mono_pre (by sep_frame)
      (hjoin rbM rfl rfl rfl rfl rfl rfl rfl rfl (csP065_merge hcs4 hcsM))

end LibsignalBinary.Proofs.Protocol.SessionRecord2b
