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
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2c

/-!
# `SessionRecord::promote_state` (`P090`) & `SessionRecord::promote_old_session` (`P075`) (`Protocol.SessionRecord3`)

Proves reusable `Vec<Vec<u8>>` element-erasure helpers (`slice_open_for_erase`,
`slice_close_after_erase`) and `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) for
`P090` `SessionRecord::promote_state` and `P075` `SessionRecord::promote_old_session`, with
`AbiSpec`s `rfl`-identical to `Cli.ExtDepsProtocol2` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepImp_intro sepImp_mp_symm
  pure_intro pure_sepConj_elim_left sepConj_elim_left
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  bupd_mono bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reloc_sessionStructure
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteStateSym sessionRecordPromoteOldSessionSym
  promoteStateAtom promoteOldSessionAtom promotePrev promoteOldPrev
  ProtocolSessionRecordCodecs
  reloc_vecU8Slice rustVecU8SliceOwn_append rustVecU8SliceOwn_split_at writeSlice_erase_24
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
  mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (archive_current_state_inner_atom_ok)

/-! ## 1. Shared `Vec<Vec<u8>>` Element-Erasure Helpers (Reused by `P075` & `P062`) -/

theorem add_mvn_eq_sub {len idx : Nat} (_hlen63 : len < 2 ^ 63) (hidx : idx < len) :
    BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 idx) = BitVec.ofNat 64 (len - 1 - idx) := by
  have heq : BitVec.ofNat 64 idx + BitVec.ofNat 64 (len - 1 - idx) + 1#64 = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
  generalize BitVec.ofNat 64 len = x, BitVec.ofNat 64 idx = y,
    BitVec.ofNat 64 (len - 1 - idx) = z at heq ⊢
  bv_omega

theorem hs_idx_len_false {idx len : Nat} (hidx : idx < len) (hlen63 : len < 2 ^ 63) :
    decide (BitVec.ofNat 64 len ≤ BitVec.ofNat 64 idx) = false := by
  rw [decide_eq_false_iff_not, BitVec.le_def, ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
  omega

/-- Splits `RustVecU8SliceOwn block bufPtr .full vs` at `idx < vs.length` for `Vec::remove(idx)`. -/
theorem slice_open_for_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx : Nat} (hidx : idx < vs.length)
    (bufPtr : BitVec 64) (h24_lt : 24 * vs.length < 2 ^ 63)
    (hbnd : bufPtr.toNat + 24 * vs.length ≤ 2 ^ 64) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    RustVecU8SliceOwn block bufPtr .full vs ⊢
      ∃ₛ eCap : Nat, ∃ₛ eBuf : BitVec 64, ∃ₛ tailRaw : List (BitVec 8),
        ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧
          vs[idx].length ≤ eCap ∧ eCap < 2 ^ 63 ∧
          eBuf ≠ 0#64 ∧ eBuf.toNat + eCap ≤ 2 ^ 64 ∧
          tailRaw.length = 24 * (vs.length - 1 - idx)⌝ ∗
        ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
        ptsToU64 (elemPtr + 8#64) .full eBuf ∗
        ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 vs[idx].length) ∗
        ptsTo (elemPtr + 24#64) .full tailRaw ∗
        (if eCap = 0 then emp
         else ptsTo eBuf .full vs[idx] ∗
           ptsToUninit (eBuf + BitVec.ofNat 64 vs[idx].length) (eCap - vs[idx].length) ∗
           block eBuf eCap) ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) := by
  intro elemPtr
  rw [rustVecU8SliceOwn_split_at block .full vs hidx bufPtr (by omega)]
  have hdrop_len : (vs.drop (idx + 1)).length = vs.length - 1 - idx := by
    rw [List.length_drop]; omega
  have hdst_tail : elemPtr.toNat + 24 * (vs.drop (idx + 1)).length ≤ 2 ^ 64 := by
    dsimp only [elemPtr]
    rw [hdrop_len, BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hrel := reloc_vecU8Slice block .full (vs.drop (idx + 1))
    (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) elemPtr hdst_tail
  dsimp only at hrel
  have hp24_eq : bufPtr + BitVec.ofNat 64 (24 * (idx + 1)) = elemPtr + 24#64 := by
    dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
  rw [hp24_eq] at hrel ⊢; rw [hdrop_len] at hrel
  sep_rw [hrel]; dsimp only [RustVecU8Own]; simp only [↓reduceIte]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tailRaw => ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun eCap => ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun eBuf => ?_
  have herase_eq : RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) =
      (RustVecU8SliceOwn block bufPtr .full (vs.take idx) ∗
        RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1))) := by
    have htake_len : (vs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    rw [List.eraseIdx_eq_take_drop_succ,
      rustVecU8SliceOwn_append block .full (vs.take idx) (vs.drop (idx + 1)) bufPtr
        (by rw [htake_len]; omega), htake_len]
  have hwand_comb :
      (RustVecU8SliceOwn block bufPtr .full (vs.take idx) ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1)))) ⊢
      (ptsTo elemPtr .full tailRaw -∗
        RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) := by
    refine sepImp_intro ?_; rw [herase_eq]
    have hmp : (ptsTo elemPtr .full tailRaw ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1)))) ⊢
        RustVecU8SliceOwn block elemPtr .full (vs.drop (idx + 1)) := sepImp_mp_symm _ _
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ hmp)
  sep_rw [hwand_comb]
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, ∃ₛ r, _) eCap)
  refine Entails.trans ?_ (sepExists_intro (fun b => ∃ₛ r, _) eBuf)
  refine Entails.trans ?_ (sepExists_intro _ tailRaw)
  have hpure_pull :
      ((ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) ∗
        ⌜tailRaw.length = 24 * (vs.length - 1 - idx)⌝ ∗
        ptsTo (elemPtr + 24#64) .full tailRaw ∗
        ⌜(bufPtr + BitVec.ofNat 64 (24 * idx)).toNat + 24 ≤ 2 ^ 64 ∧
          vs[idx].length ≤ eCap ∧ eCap < 2 ^ 63 ∧
          eBuf ≠ 0#64 ∧ eBuf.toNat + eCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * idx)) .full (BitVec.ofNat 64 eCap) ∗
        ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * idx)) + 8#64) .full eBuf ∗
        ptsToU64 ((bufPtr + BitVec.ofNat 64 (24 * idx)) + 16#64) .full
          (BitVec.ofNat 64 vs[idx].length) ∗
        if eCap = 0 then emp
        else ptsTo eBuf .full vs[idx] ∗
          ptsToUninit (eBuf + BitVec.ofNat 64 vs[idx].length) (eCap - vs[idx].length) ∗
          block eBuf eCap) =
      (⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ vs[idx].length ≤ eCap ∧ eCap < 2 ^ 63 ∧
          eBuf ≠ 0#64 ∧ eBuf.toNat + eCap ≤ 2 ^ 64⌝ ∗
        ⌜tailRaw.length = 24 * (vs.length - 1 - idx)⌝ ∗
        (ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
          ptsToU64 (elemPtr + 8#64) .full eBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 vs[idx].length) ∗
          ptsTo (elemPtr + 24#64) .full tailRaw ∗
          (if eCap = 0 then emp
           else ptsTo eBuf .full vs[idx] ∗
             ptsToUninit (eBuf + BitVec.ofNat 64 vs[idx].length) (eCap - vs[idx].length) ∗
             block eBuf eCap) ∗
          (ptsTo elemPtr .full tailRaw -∗
            RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)))) := by
    dsimp only [elemPtr]; sep_perm
  rw [hpure_pull]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
    pure_sepConj_elim_left fun h6 => ?_
  rw [pure_eq_emp ⟨h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; exact Entails.rfl

/-- Joins the `24`-byte header at `elemPtr` with `tailRaw` into a single `ptsTo` buffer. -/
theorem hdr24_join_tail (elemPtr w0 w1 w2 : BitVec 64) (tailRaw : List (BitVec 8))
    (hbnd : 24 + tailRaw.length ≤ 2 ^ 64) :
    (ptsToU64 elemPtr .full w0 ∗ ptsToU64 (elemPtr + 8#64) .full w1 ∗
      ptsToU64 (elemPtr + 16#64) .full w2 ∗ ptsTo (elemPtr + 24#64) .full tailRaw) =
    ptsTo elemPtr .full ((leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ++ tailRaw) := by
  have ha1 := (ptsTo_append (addr := elemPtr) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) (by simp)).symm
  have ha2 := (ptsTo_append (addr := elemPtr) (dq := .full)
    (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2) (by simp)).symm
  have ha3 := (ptsTo_append (addr := elemPtr) (dq := .full)
    (bs1 := leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) (bs2 := tailRaw)
    (by simp; omega)).symm
  simp only [Carbon.length_leBytes64, List.length_append, Nat.reduceAdd] at ha1 ha2 ha3
  dsimp only [ptsToU64]; rw [← ha3, ← ha2, ← ha1]; simp only [sepConj_assoc]

/-- Reassembles `RustVecU8SliceOwn` + updated trailing `ptsToUninit` after `memmove`. -/
theorem slice_close_after_erase (block : BitVec 64 → Nat → SepProp)
    (vs : List (List (BitVec 8))) {idx cap : Nat} (hidx : idx < vs.length) (hle : vs.length ≤ cap)
    (bufPtr : BitVec 64) (h24c : 24 * cap < 2 ^ 63) (hbnd : bufPtr.toNat + 24 * cap ≤ 2 ^ 64)
    (hdr24 tailRaw : List (BitVec 8)) (hhdr : hdr24.length = 24)
    (htail : tailRaw.length = 24 * (vs.length - 1 - idx)) :
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    (ptsTo elemPtr .full
        (Carbon.Pure.writeSlice (hdr24 ++ tailRaw) 0
          (Carbon.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length)) ∗
      (ptsTo elemPtr .full tailRaw -∗
        RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length))) ⊢
    |==> (RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length))
        (24 * (cap - (vs.eraseIdx idx).length))) := by
  intro elemPtr
  obtain ⟨rem24, hrem24, hws⟩ := writeSlice_erase_24 (tailRaw := tailRaw) hhdr
  rw [hws, ptsTo_append (addr := elemPtr) (dq := .full) (bs1 := tailRaw) (bs2 := rem24) (by omega)]
  have herase_len : (vs.eraseIdx idx).length = vs.length - 1 := List.length_eraseIdx_of_lt hidx
  have hp_rem : elemPtr + BitVec.ofNat 64 tailRaw.length =
      bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length) := by
    dsimp only [elemPtr]; rw [htail, herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
  have hp_end : (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) + BitVec.ofNat 64 24 =
      bufPtr + BitVec.ofNat 64 (24 * vs.length) := by
    rw [herase_len, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
  rw [hp_rem]
  have hwand : (ptsTo elemPtr .full tailRaw ∗
      (ptsTo elemPtr .full tailRaw -∗
        RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx))) ⊢
      RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) := sepImp_mp_symm _ _
  have huninit : ptsTo (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) .full rem24 ⊢
      |==> ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) 24 :=
    hrem24 ▸ ptsTo_uninit_of_full _ rem24
  have hperm1 :
      ((ptsTo elemPtr .full tailRaw ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) .full rem24) ∗
        (ptsTo elemPtr .full tailRaw -∗
          RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx)) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length))) ⊢
      ptsTo (bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length)) .full rem24 ∗
        (RustVecU8SliceOwn block bufPtr .full (vs.eraseIdx idx) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length))) := by
    sep_rw [hwand]; sep_frame
  refine Entails.trans hperm1 ?_
  refine Entails.trans (Entails.trans (sepConj_mono_left _ huninit) (bupd_frame_r _ _)) (bupd_mono ?_)
  rw [← hp_end, show 24 * (cap - (vs.eraseIdx idx).length) = 24 + 24 * (cap - vs.length) by
      rw [herase_len]; omega,
    Carbon.ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (24 * (vs.eraseIdx idx).length))
      (m := 24) (n := 24 * (cap - vs.length)) (by omega)]
  sep_frame

/-! ## 2. Shared Tail `memcpy(recPtr + 24, srcStatePtr, 344)` Helper (`P090` & `P075`) -/

private theorem reaches_tail_install_state {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (recPtr srcStatePtr : BitVec 64) (prev' : List (List (BitVec 8))) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed pa sa stCap : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rbTail : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64)
    (hpa_out : physAvail - physNeed ≤ pa) (hsa_out : slotsAvail - slotsNeed ≤ sa)
    (hsp : rbTail.sp = rb0.sp) (hx30 : rbTail.x30 = rb0.x30)
    (hx0 : rbTail.x0 = recPtr + 0x18#64) (hx1 : rbTail.x1 = srcStatePtr)
    (hx2 : rbTail.x2 = 344#64) (hcs : CalleeSavedPreserved rb0 rbTail) :
    Reaches onExit (pl.symAddr "memcpy")
      (ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp stCap ∗
        ptsToUninit (recPtr + 0x18#64) 344 ∗
        SessionStructureOwn m.Block srcStatePtr .full newSd ∗
        RustVecVecU8Own m.Block recPtr .full prev' ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stCap ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          SessionRecordRawOwn m.Block recPtr .full prev' (some newSd) ∗
          ptsToUninit srcStatePtr 344 ∗ m.Heap pa' sa')) := by
  have hdst344 : (recPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsrc344_ent : SessionStructureOwn m.Block srcStatePtr .full newSd ⊢
      ⌜srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ := by
    dsimp only [SessionStructureOwn]; exact pure_sepConj_elim_left fun h => pure_intro h
  apply Reaches.assert_pure (φ := srcStatePtr.toNat + 344 ≤ 2 ^ 64)
    (by refine Entails.trans (by sep_cancel) hsrc344_ent)
  intro hsrc344
  have hrel := reloc_sessionStructure m.Block .full newSd srcStatePtr (recPtr + 0x18#64) hdst344
  dsimp only at hrel; sep_rw [hrel]; sym_open_inv as ⟨raw, hraw344⟩
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full raw hpl.runtime.sym_memcpy)
  let Frame := (ptsTo (recPtr + 0x18#64) .full raw -∗
      SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd) ∗
    RustVecVecU8Own m.Block recPtr .full prev' ∗ m.Heap pa sa
  have hsp_tail : rbTail.sp.toNat % 16 = 0 := hsp ▸ hsp0
  have hcall := (hmemcpy.frame Frame) rbTail stCap hsp_tail (Nat.zero_le _)
  dsimp only [AbiSpec.frame, memcpyUninitSpec] at hcall
  rw [hsp, hx30, hx0, hx1, hx2, show (344#64 : BitVec 64).toNat = 344 from rfl,
    pure_eq_emp ⟨hraw344, hdst344, hsrc344⟩, emp_sepConj] at hcall
  refine Reaches.bupd_post (Reaches.mono_pre (by dsimp only [Frame]; sep_frame)
    (Reaches.mono_post ?_ hcall))
  intro pc'
  have hbupd_ex : ∀ (Φ : MachineRegs → SepProp), (∃ₛ r, |==> Φ r) ⊢ |==> (∃ₛ r, Φ r) :=
    fun Φ => sepExists_elim fun r => bupd_mono (sepExists_intro Φ r)
  refine Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb2 => ?_) (hbupd_ex _)))
    (bupd_frame_l _ _)
  dsimp only [Frame, SessionRecordRawOwn, OptSessionStructureOwn]
  refine pure_sepConj_elim_left fun hcs2 => ?_
  have hcs02 := CalleeSavedPreserved.trans hcs hcs2
  have hwand : (ptsTo (recPtr + 0x18#64) .full raw ∗
      (ptsTo (recPtr + 0x18#64) .full raw -∗
        SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd)) ⊢
      SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd := sepImp_mp_symm _ _
  have huninit : ptsTo srcStatePtr .full raw ⊢ |==> ptsToUninit srcStatePtr 344 :=
    hraw344 ▸ ptsTo_uninit_of_full srcStatePtr raw
  sep_rw [hwand]
  have hp_front :
      (SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd ∗
        regsOwn rb2 ∗ StackBelow rb0.sp stCap ∗
        ptsTo srcStatePtr .full raw ∗ ⌜rb2.x0 = recPtr + 0x18#64⌝ ∗
        RustVecVecU8Own m.Block recPtr .full prev' ∗ m.Heap pa sa) =
      (⌜rb2.x0 = recPtr + 0x18#64⌝ ∗
        (ptsTo srcStatePtr .full raw ∗
          (regsOwn rb2 ∗ StackBelow rb0.sp stCap ∗
            SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd ∗
            RustVecVecU8Own m.Block recPtr .full prev' ∗ m.Heap pa sa))) := by sep_perm
  rw [hp_front]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (Entails.trans (sepConj_mono_left _ huninit) (bupd_frame_r _ _)) (bupd_mono ?_)
  rw [pure_eq_emp hcs02, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro (fun p => ∃ₛ s, _) pa)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa)))
  rw [pure_eq_emp ⟨hpa_out, hsa_out⟩, pure_eq_emp hrec368, emp_sepConj, emp_sepConj]; sep_frame

/-! ## 3. `P090` `SessionRecord::promote_state` (`17` Instructions) -/

/-- `SessionRecord::promote_state(recPtr @ x0, srcStatePtr @ x1)` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteStateSpec`). -/
@[expose] def sessionRecordPromoteStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promotePrev prev curr) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteStateSpec heap block promotePrev recPtr srcStatePtr prev curr newSd
      pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteStateSpec heap block promotePrev recPtr srcStatePtr prev curr newSd
      pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem session_record_promote_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hsn : 32 + archiveStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteStateAtom.id) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteStateAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_arch := hpl.no_veneers promoteStateAtom.id 0x014
  have hven_mc := hpl.no_veneers promoteStateAtom.id 0x040
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionRecordPromoteStateSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hpa_in, hsa_in⟩ => ?_
  subst hx0 hx1
  sym_stack_alloc 32; sym_steps to 0x014
  have hpure_arch : rb0.x0 = rb0.x0 ∧ ArchiveCurrBounded curr ∧
      archiveCurrPhys curr ≤ physAvail ∧ archiveCurrSlots curr ≤ slotsAvail :=
    ⟨rfl, hbnd_curr, by omega, by omega⟩
  sym_call (archive_current_state_inner_atom_ok m codecs hmemmove rb0.x0 prev curr
    physAvail slotsAvail hrec_nz hrec_al hpl halloc hsess hrt hm)
  rcases ‹CalleeSavedPreserved _ rb_ret› with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    cd8, cd9, cd10, cd11, cd12, cd13, cd14, cd15⟩
  dsimp only at cd8 cd9 cd10 cd11 cd12 cd13 cd14 cd15
  sym_open_inv as ⟨pa1, sa1, _, hpa1, hsa1⟩
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  sym_open_inv as ⟨tail336, hrec368, _, htail336⟩
  sym_steps to 0x020; sym_branch heq_niche
  sym_steps to 0x040
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_stack_free
  refine reaches_forget_ptsTo (rb0.x0 + 24#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.x0 + 32#64) 336 (by sep_frame; exact Entails.rfl) htail336 ?_
  refine reaches_merge_uninit (rb0.x0 + 24#64) 8 336 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbTail
  exact Reaches.mono_pre (by sep_frame)
    (reaches_tail_install_state m rb0.x0 rb0.x1 (promotePrev prev curr) newSd
      physAvail slotsAvail physNeed slotsNeed pa1 sa1 stackNeed hpl hrt rb0 rbTail hsp0 hrec368
      (by omega) (by omega) rfl rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        cd8, cd9, cd10, cd11, cd12, cd13, cd14, cd15⟩)

theorem session_record_promote_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hsn : 32 + archiveStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteStateSym; rw [hpl.sym_30]
  exact session_record_promote_state_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

/-! ## 4. `P075` `SessionRecord::promote_old_session` (`50` Instructions) -/

/-- `SessionRecord::promote_old_session(recPtr @ x0, idx @ x1, srcStatePtr @ x2)` (`rfl`-identical
to the canonical 3-arg `Cli.ExtDepsProtocol2.sessionRecordPromoteOldSessionSpec`). -/
@[expose] def sessionRecordPromoteOldSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOldPrev : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 idx ∧ rb.x2 = srcStatePtr ∧
      idx < prev.length ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promoteOldPrev prev curr idx) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteOldSessionSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOldPrev : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (idx : Nat) (newSd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteOldSessionSpec heap block promoteOldPrev recPtr srcStatePtr
      prev curr idx newSd pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteOldSessionSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOldPrev : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (idx : Nat) (newSd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteOldSessionSpec heap block promoteOldPrev recPtr srcStatePtr
      prev curr idx newSd pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem session_record_promote_old_session_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hsn : 64 + archiveStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteOldSessionAtom.id) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteOldSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_mm := hpl.no_veneers promoteOldSessionAtom.id 0x050
  have hven_de := hpl.no_veneers promoteOldSessionAtom.id 0x074
  have hven_arch := hpl.no_veneers promoteOldSessionAtom.id 0x07c
  have hven_mc := hpl.no_veneers promoteOldSessionAtom.id 0x0b0
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionRecordPromoteOldSessionSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hidx, hpa_in, hsa_in⟩ => ?_
  subst hx0 hx2
  sym_open_inv [SessionRecordRawOwn, RustVecVecU8Own] as
    ⟨cap, bufPtr, hrec368, hhdr24, hle, hc63, h24c, hne, hal, hbnd⟩
  have hcap_ne0 : cap ≠ 0 := by omega
  simp only [hcap_ne0, ↓reduceIte]
  sym_stack_alloc 64; sym_steps to 0x020; rw [hx1]; sym_branch hbhs
  · exfalso; rw [hs_idx_len_false hidx (by omega)] at hbhs; cases hbhs
  · have hopen := slice_open_for_erase m.Block prev hidx bufPtr (by omega) (by omega)
    dsimp only at hopen; sep_rw [hopen]
    sym_open_inv as ⟨eCap, eBuf, tailRaw, he24, heLe, he63, heNe, heBnd, htail_len⟩
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    sym_steps to 0x034; rw [mul24_madd_eq bufPtr (by omega)]
    sym_steps to 0x040; rw [add_mvn_eq_sub (by omega) hidx]
    sym_steps to 0x050
    have hshl := mul24_shl_eq (n := prev.length - 1 - idx) (by omega)
    let hdr24 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
      leBytes64 (BitVec.ofNat 64 prev[idx].length)
    have hhdr_len : hdr24.length = 24 := by simp [hdr24]
    have hjoin_mm := hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf
      (BitVec.ofNat 64 prev[idx].length) tailRaw (by omega)
    have hx1_eq : bufPtr + BitVec.ofNat 64 (24 * idx + 24) = elemPtr + 24#64 := by
      dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
    rw [hx1_eq]
    have hpure_mm : elemPtr = elemPtr + BitVec.ofNat 64 0 ∧
        elemPtr + 24#64 = elemPtr + BitVec.ofNat 64 24 ∧
        0 + ((BitVec.ofNat 64 (prev.length - 1 - idx) +
            (BitVec.ofNat 64 (prev.length - 1 - idx) <<< 1)) <<< 3).toNat ≤
          (hdr24 ++ tailRaw).length ∧
        24 + ((BitVec.ofNat 64 (prev.length - 1 - idx) +
            (BitVec.ofNat 64 (prev.length - 1 - idx) <<< 1)) <<< 3).toNat ≤
          (hdr24 ++ tailRaw).length ∧
        ((BitVec.ofNat 64 (prev.length - 1 - idx) +
            (BitVec.ofNat 64 (prev.length - 1 - idx) <<< 1)) <<< 3).toNat < 2 ^ 63 ∧
        elemPtr.toNat + (hdr24 ++ tailRaw).length ≤ 2 ^ 64 := by
      rw [hshl, List.length_append, hhdr_len, htail_len]
      refine ⟨(BitVec.add_zero _).symm, rfl, by omega, by omega, by omega, ?_⟩
      dsimp only [elemPtr]
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    sep_rw [Entails.of_eq hjoin_mm]
    sym_call (hmemmove elemPtr (hdr24 ++ tailRaw) 0 24)
    have hsimd1 := SessionClone0.simdCsEq_step (SessionClone0.simdCsEq_refl rb0)
      ‹CalleeSavedPreserved _ rb_ret›
    rw [hshl, ← htail_len]
    have hclose := slice_close_after_erase m.Block prev hidx hle bufPtr h24c hbnd
      hdr24 tailRaw hhdr_len htail_len
    dsimp only at hclose
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ hclose) (bupd_frame_r _ _))) ?_
    have herase_len : (prev.eraseIdx idx).length = prev.length - 1 :=
      List.length_eraseIdx_of_lt hidx
    sym_steps to 0x05c
    rw [ofNat64_sub_one (by omega) (by omega), ← herase_len]
    have hjoin78 : ∀ (rbD : MachineRegs),
        rbD.sp = rb0.sp - 64#64 → rbD.x29 = rb0.sp - 64#64 →
        rbD.x19 = rb0.x0 → rbD.x20 = rb0.x2 →
        rbD.x25 = rb0.x25 → rbD.x26 = rb0.x26 → rbD.x27 = rb0.x27 → rbD.x28 = rb0.x28 →
        SessionClone0.SimdCsEq rb0 rbD →
        Reaches onExit (pl.atomAddr promoteOldSessionAtom.id + 0x078#64)
          (ctx ∗ regsOwn rbD ∗ StackBelow (rb0.sp - 64#64) (stackNeed - 64) ∗
            SessionRecordRawOwn m.Block rb0.x0 .full (prev.eraseIdx idx) curr ∗
            SessionStructureOwn m.Block rb0.x2 .full newSd ∗
            ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo ((rb0.sp - 64#64) + 16#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo ((rb0.sp - 64#64) + 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo ((rb0.sp - 64#64) + 48#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            m.Heap physAvail slotsAvail)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
            (∃ₛ pa sa : Nat,
              ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
              SessionRecordRawOwn m.Block rb0.x0 .full (promoteOldPrev prev curr idx) (some newSd) ∗
              ptsToUninit rb0.x2 344 ∗ m.Heap pa sa)) := by
      intro rbD hsD h29D h19D h20D h25D h26D h27D h28D hsimdD
      have hrD : rbD = { rbD with
          sp := rb0.sp - 64#64, x29 := rb0.sp - 64#64,
          x19 := rb0.x0, x20 := rb0.x2,
          x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28 } := by
        cases rbD; dsimp only at *; rw [hsD, h29D, h19D, h20D, h25D, h26D, h27D, h28D]
      rw [hrD]; sym_steps to 0x07c
      have hpure_arch : rb0.x0 = rb0.x0 ∧ ArchiveCurrBounded curr ∧
          archiveCurrPhys curr ≤ physAvail ∧ archiveCurrSlots curr ≤ slotsAvail :=
        ⟨rfl, hbnd_curr, by omega, by omega⟩
      sym_call (archive_current_state_inner_atom_ok m codecs hmemmove rb0.x0
        (prev.eraseIdx idx) curr physAvail slotsAvail hrec_nz hrec_al hpl halloc hsess hrt hm)
      have hsimd2 := SessionClone0.simdCsEq_step hsimdD ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨pa1, sa1, _, hpa1, hsa1⟩
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      sym_open_inv as ⟨tail336, _, _, htail336⟩
      sym_steps to 0x088; sym_branch heq_niche
      sym_steps to 0x0b0
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_stack_free
      refine reaches_forget_ptsTo (rb0.x0 + 24#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 32#64) 336 (by sep_frame; exact Entails.rfl) htail336 ?_
      refine reaches_merge_uninit (rb0.x0 + 24#64) 8 336 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_step; sym_bind_regs rbTail
      obtain ⟨sd8, sd9, sd10, sd11, sd12, sd13, sd14, sd15⟩ := hsimd2
      exact Reaches.mono_pre (by dsimp only [promoteOldPrev]; sep_frame)
        (reaches_tail_install_state m rb0.x0 rb0.x2 (promoteOldPrev prev curr idx) newSd
          physAvail slotsAvail physNeed slotsNeed pa1 sa1 stackNeed hpl hrt rb0 rbTail hsp0 hrec368
          (by omega) (by omega) rfl rfl rfl rfl rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            sd8, sd9, sd10, sd11, sd12, sd13, sd14, sd15⟩)
    have hpack_rec :
        ((ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 (prev.eraseIdx idx).length) ∗
            RustVecU8SliceOwn m.Block bufPtr .full (prev.eraseIdx idx) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (prev.eraseIdx idx).length))
              (24 * (cap - (prev.eraseIdx idx).length)) ∗
            m.Block bufPtr (24 * cap)) ∗
          OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr) ⊢
        SessionRecordRawOwn m.Block rb0.x0 .full (prev.eraseIdx idx) curr := by
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
      rw [pure_eq_emp hrec368, emp_sepConj]
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      have hp_in : rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧ (prev.eraseIdx idx).length ≤ cap ∧
          cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64 :=
        ⟨hhdr24, by omega, hc63, h24c, hne, hal, hbnd⟩
      rw [pure_eq_emp hp_in, emp_sepConj]
      simp only [hcap_ne0, ↓reduceIte]; sep_frame
    sep_rw [hpack_rec]
    sym_branch hcbz_e
    · have he0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_e
      subst he0; simp only [↓reduceIte]; sym_bind_regs rbD
      refine Reaches.mono_pre ?_ (hjoin78 rbD rfl rfl rfl rfl rfl rfl rfl rfl hsimd1)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    · have he_ne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_e
      simp only [he_ne0, ↓reduceIte]; sym_steps to 0x064; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_one_ne_zero he63] at hcmn_e; cases hcmn_e
      · refine reaches_forget_vec_data eBuf eCap prev[idx] heLe (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x074
        have hst_free : m.freeStackNeed ≤ stackNeed - 64 := by
          dsimp only [archiveStackNeed] at hsn
          have h1 : 128 + m.freeStackNeed ≤
              Nat.max 320 (Nat.max (128 + m.freeStackNeed)
                (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          omega
        sym_call (dealloc_no_refund_in_runtime_ctx m eBuf eCap physAvail slotsAvail hpl hrt hm)
        have hsimd_d := SessionClone0.simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
        sym_bind_regs rbD
        refine Reaches.mono_pre ?_ (hjoin78 rbD rfl rfl rfl rfl rfl rfl rfl rfl hsimd_d)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

theorem session_record_promote_old_session_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpn : archiveCurrPhys curr ≤ physNeed) (hsl : archiveCurrSlots curr ≤ slotsNeed)
    (hsn : 64 + archiveStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteOldSessionSym; rw [hpl.sym_32]
  exact session_record_promote_old_session_atom_ok m codecs hmemmove recPtr srcStatePtr
    prev curr idx newSd physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_curr hpn hsl hsn hpl halloc hsess hrt hm

end LibsignalBinary.Proofs.Protocol.SessionRecord3
