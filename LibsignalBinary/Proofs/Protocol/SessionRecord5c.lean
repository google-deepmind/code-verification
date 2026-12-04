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
public import LibsignalBinary.Proofs.Protocol.SessionRecord2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionRecord3

/-!
# `SessionRecord::promote_matching_session` Exhausted & Match-Promotion Blocks (`P062`, `Protocol.SessionRecord5c`)

Proves stack-slot cleanup (`forget_p062_iter_slots`), exhausted-iterator return
(`p062_exhausted_at_128`), archived-session promotion (`p062_promote_match_at_238`),
and defines the `+0x170` loop-entry candidate predicate `P062StepOutOwn` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsToUninit_add
  sepExists_intro
  sepImp_mp_symm
  sepConj_assoc emp_sepConj sepConj_mono_left
  bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq
  ofNat64_toNat ofNat64_add_one_ne_zero
  reloc_ptsTo reloc_pair
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any uninit_split ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  promoteMatchingSessionAtom PromoteMatchingResultOwn
  promoteOldPrev promoteMatch ProtocolSessionRecordCodecs
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec_frameX16 archiveCurrentStateInnerSpec_frameX30
  mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
  archive_current_state_inner_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  add_mvn_eq_sub hs_idx_len_false
  slice_open_for_erase hdr24_join_tail slice_close_after_erase
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  promoteMatchSubStack promoteMatchStackNeed
  P062SavedRegs p062SavedRegs_upd p062SavedRegs_call
  P062SavedArea P062OutBody P062Post p062_sp_facts
  pack_promoteMatchingResult_bool p062_epilogue_at_2e4
)

attribute [local simp]
  archiveCurrentStateInnerSpec_frameX16 archiveCurrentStateInnerSpec_frameX30

/-! ## 1. Stack Scratch Forgetting & Exhausted Return Epilogue -/

theorem ofNat64_add_two_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 2#64 == 0#64) = false := by
  apply beq_false_of_ne; intro heq
  have hto := congrArg BitVec.toNat heq
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
  simp at hto

/-- Candidate slot `[sp0 + 736 .. + 1080]` (`344` B) upon reaching `+0x170` with `x28 = [sp0 + 736]`. -/
@[expose] def P062StepOutOwn (block : BitVec 64 → Nat → SepProp)
    (sp0 x28 : BitVec 64) : Option ProtoSessionData → SepProp
  | none => ⌜x28 = vecNoneNicheWord⌝ ∗ PrevIterNextOutOwn block (sp0 + 736#64) (some none)
  | some sd =>
    ∃ₛ sCap : Nat, ∃ₛ sBuf : BitVec 64,
      ⌜x28 = BitVec.ofNat 64 sCap ∧
        (sp0 + 736#64).toNat + 344 ≤ 2 ^ 64 ∧ (sp0 + 736#64).toNat + 24 ≤ 2 ^ 64 ∧
        sd.localIdentityPublic.length ≤ sCap ∧ sCap < 2 ^ 63 ∧
        sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sp0 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (sp0 + 744#64) .full sBuf ∗
      ptsToU64 (sp0 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         if Dfrac.full = .full then
           ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
             (sCap - sd.localIdentityPublic.length) ∗ block sBuf sCap
         else emp) ∗
      SessionTail320Own block (sp0 + 760#64) .full sd

/-- Forgets all active iterator scratch words (`[sp0 + 0 .. +80]`) + uninit `[sp0 + 80 .. +1088]`
into `ptsToUninit sp0 1088`. -/
theorem forget_p062_iter_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (sp0 w0 w8 w16 w24 w32 w40 w48 w56 w64 w72 : BitVec 64)
    {post : BitVec 64 → SepProp}
    (_hf1184 : sp0.toNat + 1184 ≤ 2 ^ 64)
    (hex : P ⊢ ptsToU64 sp0 .full w0 ∗
      ptsToU64 (sp0 + 8#64) .full w8 ∗ ptsToU64 (sp0 + 16#64) .full w16 ∗
      ptsToU64 (sp0 + 24#64) .full w24 ∗ ptsToU64 (sp0 + 32#64) .full w32 ∗
      ptsToU64 (sp0 + 40#64) .full w40 ∗ ptsToU64 (sp0 + 48#64) .full w48 ∗
      ptsToU64 (sp0 + 56#64) .full w56 ∗ ptsToU64 (sp0 + 64#64) .full w64 ∗
      ptsToU64 (sp0 + 72#64) .full w72 ∗ ptsToUninit (sp0 + 80#64) 1008 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit sp0 1088 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hex ?_
  have hjoin80 :
      (ptsToU64 sp0 .full w0 ∗
        ptsToU64 (sp0 + 8#64) .full w8 ∗ ptsToU64 (sp0 + 16#64) .full w16 ∗
        ptsToU64 (sp0 + 24#64) .full w24 ∗ ptsToU64 (sp0 + 32#64) .full w32 ∗
        ptsToU64 (sp0 + 40#64) .full w40 ∗ ptsToU64 (sp0 + 48#64) .full w48 ∗
        ptsToU64 (sp0 + 56#64) .full w56 ∗ ptsToU64 (sp0 + 64#64) .full w64 ∗
        ptsToU64 (sp0 + 72#64) .full w72) =
      ptsTo sp0 .full (leBytes64 w0 ++ leBytes64 w8 ++ leBytes64 w16 ++ leBytes64 w24 ++
        leBytes64 w32 ++ leBytes64 w40 ++ leBytes64 w48 ++ leBytes64 w56 ++
        leBytes64 w64 ++ leBytes64 w72) := by
    have hb : ∀ (a b : List (BitVec 8)), a.length + b.length ≤ 80 →
        ptsTo sp0 .full (a ++ b) =
          (ptsTo sp0 .full a ∗ ptsTo (sp0 + BitVec.ofNat 64 a.length) .full b) :=
      fun a b h => Carbon.ptsTo_append (by omega)
    rw [hb _ (leBytes64 w72) (by simp), hb _ (leBytes64 w64) (by simp),
        hb _ (leBytes64 w56) (by simp), hb _ (leBytes64 w48) (by simp),
        hb _ (leBytes64 w40) (by simp), hb _ (leBytes64 w32) (by simp),
        hb _ (leBytes64 w24) (by simp), hb _ (leBytes64 w16) (by simp),
        hb _ (leBytes64 w8) (by simp)]
    simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
    rfl
  sep_rw [Entails.of_eq hjoin80]
  refine reaches_forget_any sp0 (leBytes64 w0 ++ leBytes64 w8 ++ leBytes64 w16 ++ leBytes64 w24 ++
      leBytes64 w32 ++ leBytes64 w40 ++ leBytes64 w48 ++ leBytes64 w56 ++
      leBytes64 w64 ++ leBytes64 w72) 80 (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  have hu1088 : (ptsToUninit sp0 80 ∗ ptsToUninit (sp0 + 80#64) 1008) = ptsToUninit sp0 1088 :=
    (ptsToUninit_add (addr := sp0) (m := 80) (n := 1008) (by omega)).symm
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu1088]; sep_frame) hk

set_option maxHeartbeats 400000 in
/-- `+0x128..+0x134 -> +0x2e4`: iterator exhausted (`Ok(false)`). -/
theorem p062_exhausted_at_128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr bufPtr curEnd idxWord : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (paCur saCur physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsn : 1184 ≤ stackNeed) (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64)
    (hpm : promoteMatch prev curr ver bkBs = some (false, prev, curr))
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hs : P062SavedRegs rb0 r) :
    let sp0 := rb0.sp - 1184#64
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x128#64)
      (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
        ptsToU64 sp0 .full 0#64 ∗
        ptsToU64 (sp0 + 8#64) .full (recPtr + 0x18#64) ∗
        ptsToU64 (sp0 + 16#64) .full bufPtr ∗
        ptsToU64 (sp0 + 24#64) .full recPtr ∗
        ptsToU64 (sp0 + 32#64) .full (BitVec.ofNat 64 prev.length) ∗
        ptsToU64 (sp0 + 40#64) .full sretPtr ∗
        ptsToU64 (sp0 + 48#64) .full bkPtr ∗
        ptsToU64 (sp0 + 56#64) .full curEnd ∗
        ptsToU64 (sp0 + 64#64) .full curEnd ∗
        ptsToU64 (sp0 + 72#64) .full idxWord ∗
        ptsToUninit (sp0 + 80#64) 656 ∗
        ptsToU64 (sp0 + 736#64) .full prevIterNoneWord ∗
        ptsToUninit (sp0 + 744#64) 344 ∗
        ptsToUninit sretPtr 16 ∗
        SessionRecordRawOwn m.Block recPtr .full prev curr ∗
        ptsTo bkPtr dqBk bkBs ∗
        m.Heap paCur saCur)
      (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev curr ver bkBs physOut slotsOut stackNeed) := by
  intro sp0
  obtain ⟨hsp_al, hf1184⟩ := p062_sp_facts (subStack := stackNeed - 1184) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1184#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1184#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with x29 := sp0 + 1088#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r ⊢; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
  rw [show ptsToUninit sretPtr 16 =
        ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 by
        rw [ptsToUninit_add (addr := sretPtr) (m := 9) (n := 7) (by omega),
            ptsToUninit_add (addr := sretPtr) (m := 8) (n := 1) (by omega), sepConj_assoc]]
  refine reaches_materialize_any (sretPtr + 9#64) 7 (by sep_frame; exact Entails.rfl)
    fun pad7 hpad7 => ?_
  sym_steps to 0x2e4; sym_bind_regs rEnd
  refine reaches_forget_any (sp0 + 736#64) (leBytes64 prevIterNoneWord) 8 (by simp [leBytes64])
    (by (try dsimp [ptsToU64]); sep_frame; exact Entails.rfl) ?_
  have hu1008 : (ptsToUninit (sp0 + 80#64) 656 ∗ ptsToUninit (sp0 + 736#64) 8 ∗
      ptsToUninit (sp0 + 744#64) 344) = ptsToUninit (sp0 + 80#64) 1008 := by
    symm
    rw [uninit_split sp0 80 656 1088 (by decide) (by omega),
        uninit_split sp0 736 8 1088 (by decide) (by omega)]
  sep_rw [Entails.of_eq hu1008]
  refine forget_p062_iter_slots sp0 0#64 (recPtr + 0x18#64) bufPtr recPtr
    (BitVec.ofNat 64 prev.length) sretPtr bkPtr curEnd curEnd idxWord (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  have hpack_res := pack_promoteMatchingResult_bool sretPtr false pad7 hsret16 hpad7
  simp only [Bool.false_eq_true, ↓reduceIte] at hpack_res
  have hout : (PromoteMatchingResultOwn sretPtr (some false) ∗
      SessionRecordRawOwn m.Block recPtr .full prev curr) ⊢
      P062OutBody m sretPtr recPtr prev curr ver bkBs := by
    unfold P062OutBody; rw [hpm]; exact Entails.rfl
  refine Reaches.mono_pre ?_
    (p062_epilogue_at_2e4 (r := rEnd) m rb0 sretPtr recPtr bkPtr dqBk prev curr
      ver bkBs paCur saCur physOut slotsOut stackNeed hsp0 (by omega) hsp_sn hpa_out hsa_out
      hcode (p062SavedRegs_upd rEnd hs))
  dsimp only [P062SavedArea, sp0]; sep_rw [hpack_res]; sep_rw [hout]; sep_frame

/-! ## 2. Archived-Match Promotion (`+0x238..+0x2e4`) -/

set_option maxHeartbeats 400000 in
/-- Promotes matched archived session `sd` at index `idx < prev.length` (`+0x238..+0x2e4`):
stages `sd` (`336` B) to `sp0 + 400`, erases `prev[idx]`, archives `curr` via `P065`, installs
`sd` into `recPtr + 24`, writes `Ok(true)` to `sretPtr`, and runs `p062_epilogue_at_2e4`. -/
theorem p062_promote_match_at_238 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr bufPtr curIt endIt idxNextWord sBuf : BitVec 64) (dqBk : Dfrac)
    (pCap idx sCap ver : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (sd : ProtoSessionData) (bkBs : List (BitVec 8))
    (paCur saCur physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsn : promoteMatchStackNeed m ≤ stackNeed) (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0) (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64)
    (hhdr24 : recPtr.toNat + 24 ≤ 2 ^ 64) (hpLe : prev.length ≤ pCap)
    (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63) (hpNe : bufPtr ≠ 0#64)
    (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hidx : idx < prev.length)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hbnd_curr : ArchiveCurrBounded curr)
    (hpa_in : archiveCurrPhys curr ≤ paCur) (hsa_in : archiveCurrSlots curr ≤ saCur)
    (hpa_out : physOut ≤ paCur - archiveCurrPhys curr)
    (hsa_out : slotsOut ≤ saCur - archiveCurrSlots curr)
    (hpm : promoteMatch prev curr ver bkBs = some (true, promoteOldPrev prev curr idx, some sd))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P062SavedRegs rb0 r)
    (hx25 : r.x25 = rb0.sp - 1184#64 + 736#64)
    (hx26 : r.x26 = BitVec.ofNat 64 idx)
    (hx28 : r.x28 = BitVec.ofNat 64 sCap) :
    let sp0 := rb0.sp - 1184#64
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x238#64)
      (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
        ptsToU64 sp0 .full 0#64 ∗
        ptsToU64 (sp0 + 8#64) .full (recPtr + 0x18#64) ∗
        ptsToU64 (sp0 + 16#64) .full bufPtr ∗
        ptsToU64 (sp0 + 24#64) .full recPtr ∗
        ptsToU64 (sp0 + 32#64) .full (BitVec.ofNat 64 prev.length) ∗
        ptsToU64 (sp0 + 40#64) .full sretPtr ∗
        ptsToU64 (sp0 + 48#64) .full bkPtr ∗
        ptsToU64 (sp0 + 56#64) .full curIt ∗
        ptsToU64 (sp0 + 64#64) .full endIt ∗
        ptsToU64 (sp0 + 72#64) .full idxNextWord ∗
        ptsToUninit (sp0 + 80#64) 320 ∗
        ptsToUninit (sp0 + 400#64) 336 ∗
        ptsToU64 (sp0 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (sp0 + 744#64) .full sBuf ∗
        ptsToU64 (sp0 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if sCap = 0 then emp
         else ptsTo sBuf .full sd.localIdentityPublic ∗
           if Dfrac.full = .full then
             ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
               (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap
           else emp) ∗
        SessionTail320Own m.Block (sp0 + 760#64) .full sd ∗
        ptsToUninit (sp0 + 1080#64) 8 ∗
        ptsToUninit sretPtr 16 ∗
        ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (recPtr + 8#64) .full bufPtr ∗
        ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        RustVecU8SliceOwn m.Block bufPtr .full prev ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
        m.Block bufPtr (24 * pCap) ∗
        OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗
        ptsTo bkPtr dqBk bkBs ∗
        m.Heap paCur saCur)
      (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev curr ver bkBs physOut slotsOut stackNeed) := by
  intro sp0
  obtain ⟨hsp_al, hf1184⟩ := p062_sp_facts (subStack := stackNeed - 1184) hsp0
    (by unfold promoteMatchStackNeed at hsn; omega)
  have hsp0_def : sp0 = rb0.sp - 1184#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1184#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hst_arch : archiveStackNeed m ≤ stackNeed - 1184 := by
    have hmax_a : archiveStackNeed m ≤ promoteMatchSubStack m := Nat.le_max_right _ _
    unfold promoteMatchStackNeed at hsn; omega
  have hst_free : m.freeStackNeed ≤ stackNeed - 1184 := by
    dsimp only [archiveStackNeed] at hst_arch
    have h1 : 128 + m.freeStackNeed ≤
        Nat.max 320 (Nat.max (128 + m.freeStackNeed)
          (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))) :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  have hv244 := hpl.no_veneers promoteMatchingSessionAtom.id 0x244
  have hv278 := hpl.no_veneers promoteMatchingSessionAtom.id 0x278
  have hv2a0 := hpl.no_veneers promoteMatchingSessionAtom.id 0x2a0
  have hv2a8 := hpl.no_veneers promoteMatchingSessionAtom.id 0x2a8
  have hv2d0 := hpl.no_veneers promoteMatchingSessionAtom.id 0x2d0
  have hp_cap_ne0 : pCap ≠ 0 := by omega
  have hrec32_336 : (recPtr + 32#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp400_336 : (sp0 + 400#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (400#64 : BitVec 64).toNat = 400 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp744_336 : (sp0 + 744#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (744#64 : BitVec 64).toNat = 744 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hrel336 := reloc_pair
    (reloc_ptsTo .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
    (reloc_sessionTail320 m.Block .full sd) (sp0 + 744#64) (recPtr + 32#64)
    (by simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd]; exact hrec32_336)
  dsimp only at hrel336
  simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd] at hrel336
  rw [show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl,
      show (sp0 + 744#64) + 16#64 = sp0 + 760#64 by bv_omega,
      show (recPtr + 32#64) + 16#64 = recPtr + 48#64 by bv_omega] at hrel336
  have hp744 : (ptsToU64 (sp0 + 744#64) .full sBuf ∗
      ptsToU64 (sp0 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
      ptsTo (sp0 + 744#64) .full
        (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) := by
    rw [show sp0 + 752#64 = (sp0 + 744#64) + 8#64 by bv_omega]
    exact ptsToU64_pair_eq _ _ _
  sep_rw [Entails.of_eq hp744]; sep_rw [hrel336]
  sym_open_inv as ⟨raw336, hraw336⟩
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw336) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full raw336 hpl.runtime.sym_memcpy)
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x25 := sp0 + 736#64, x26 := BitVec.ofNat 64 idx, x28 := BitVec.ofNat 64 sCap,
      x29 := sp0 + 1088#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx25 hx26 hx28 ⊢
    subst hsp_r hx29_r hx25 hx26 hx28; rfl
  rw [hr_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
  sym_steps to 0x244
  have hpure_mc1 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
      (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
      (sp0 + 744#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 := by
    change raw336.length = 336 ∧ (sp0 + 400#64).toNat + 336 ≤ 2 ^ 64 ∧ (sp0 + 744#64).toNat + 336 ≤ 2 ^ 64
    exact ⟨hraw336, hsp400_336, hsp744_336⟩
  sym_call hmemcpy
  have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
  refine reaches_forget_any (sp0 + 736#64) (leBytes64 (BitVec.ofNat 64 sCap)) 8 (by simp [leBytes64])
    (by (try dsimp [ptsToU64]); sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 744#64) raw336 336 hraw336 (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x250; sym_branch hbhs
  · exfalso; rw [hs_idx_len_false hidx (by omega)] at hbhs; cases hbhs
  · have hopen := slice_open_for_erase m.Block prev hidx bufPtr (by omega) (by omega)
    dsimp only at hopen; sep_rw [hopen]
    sym_open_inv as ⟨eCap, eBuf, tailRaw, he24, heLe, he63, heNe, heBnd, htail_len⟩
    let elemPtr := bufPtr + BitVec.ofNat 64 (24 * idx)
    sym_steps to 0x260; rw [mul24_madd_eq bufPtr (by omega)]
    sym_steps to 0x268; rw [add_mvn_eq_sub (by omega) hidx]
    sym_steps to 0x278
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
    have hs2 := p062SavedRegs_call hs1 ‹CalleeSavedPreserved _ _›
    rw [hshl, ← htail_len]
    have hclose := slice_close_after_erase m.Block prev hidx hpLe bufPtr hp24c hpBnd
      hdr24 tailRaw hhdr_len htail_len
    dsimp only at hclose
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ hclose) (bupd_frame_r _ _))) ?_
    have herase_len : (prev.eraseIdx idx).length = prev.length - 1 :=
      List.length_eraseIdx_of_lt hidx
    sym_steps to 0x288
    rw [ofNat64_sub_one (by omega) (by omega), ← herase_len]
    have hpack_rec :
        ((ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (recPtr + 8#64) .full bufPtr ∗
            ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 (prev.eraseIdx idx).length) ∗
            RustVecU8SliceOwn m.Block bufPtr .full (prev.eraseIdx idx) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (prev.eraseIdx idx).length))
              (24 * (pCap - (prev.eraseIdx idx).length)) ∗
            m.Block bufPtr (24 * pCap)) ∗
          OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr) ⊢
        SessionRecordRawOwn m.Block recPtr .full (prev.eraseIdx idx) curr := by
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
      rw [pure_eq_emp hrec368, emp_sepConj]
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pCap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hhdr24, by omega, hp63, hp24c, hpNe, hpAl, hpBnd⟩, emp_sepConj]
      simp only [hp_cap_ne0, ↓reduceIte]; sep_frame
    sep_rw [hpack_rec]
    have hjoin_2a4 : ∀ (rA : MachineRegs), P062SavedRegs rb0 rA →
        rA.x19 = recPtr → rA.x28 = BitVec.ofNat 64 sCap →
        Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x2a4#64)
          (ctx ∗ regsOwn rA ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
            ptsToU64 sp0 .full 0#64 ∗
            ptsToU64 (sp0 + 8#64) .full (recPtr + 0x18#64) ∗
            ptsToU64 (sp0 + 16#64) .full bufPtr ∗
            ptsToU64 (sp0 + 24#64) .full recPtr ∗
            ptsToU64 (sp0 + 32#64) .full (BitVec.ofNat 64 prev.length) ∗
            ptsToU64 (sp0 + 40#64) .full sretPtr ∗
            ptsToU64 (sp0 + 48#64) .full bkPtr ∗
            ptsToU64 (sp0 + 56#64) .full curIt ∗
            ptsToU64 (sp0 + 64#64) .full endIt ∗
            ptsToU64 (sp0 + 72#64) .full idxNextWord ∗
            ptsToUninit (sp0 + 80#64) 320 ∗
            ptsTo (sp0 + 400#64) .full raw336 ∗
            ptsToUninit (sp0 + 736#64) 8 ∗
            ptsToUninit (sp0 + 744#64) 336 ∗
            ptsToUninit (sp0 + 1080#64) 8 ∗
            (if sCap = 0 then emp
             else ptsTo sBuf .full sd.localIdentityPublic ∗
               ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                 (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap) ∗
            (ptsTo (recPtr + 32#64) .full raw336 -∗
              (ptsTo (recPtr + 32#64) .full
                  (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
                SessionTail320Own m.Block (recPtr + 48#64) .full sd)) ∗
            ptsToUninit sretPtr 16 ∗
            SessionRecordRawOwn m.Block recPtr .full (prev.eraseIdx idx) curr ∗
            ptsTo bkPtr dqBk bkBs ∗
            m.Heap paCur saCur)
          (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev curr ver bkBs physOut slotsOut stackNeed) := by
      intro rA hsA h19A h28A
      have hspA := hsA.1; have hx29A := hsA.2.1
      have hrA_eq : rA = { rA with
          x19 := recPtr, x28 := BitVec.ofNat 64 sCap, x29 := sp0 + 1088#64, sp := sp0 } := by
        cases rA; dsimp only [sp0] at hspA hx29A h19A h28A ⊢; subst hspA hx29A h19A h28A; rfl
      rw [hrA_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
      sym_steps to 0x2a8
      have hpure_arch : recPtr = recPtr ∧ ArchiveCurrBounded curr ∧
          archiveCurrPhys curr ≤ paCur ∧ archiveCurrSlots curr ≤ saCur :=
        ⟨rfl, hbnd_curr, hpa_in, hsa_in⟩
      sym_call (archive_current_state_inner_atom_ok m codecs hmemmove recPtr
        (prev.eraseIdx idx) curr paCur saCur hrec_nz hrec_al hpl halloc hsess hrt hm)
      have hsA1 := p062SavedRegs_call hsA ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨pa1, sa1, _, hpa1, hsa1⟩
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      sym_open_inv as ⟨tail336, _, _, htail336⟩
      sym_steps to 0x2c0
      refine reaches_forget_any (recPtr + 32#64) tail336 336 htail336
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x2d0
      have hpure_mc2 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
          (recPtr + 32#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 := by
        change raw336.length = 336 ∧ (recPtr + 32#64).toNat + 336 ≤ 2 ^ 64 ∧ (sp0 + 400#64).toNat + 336 ≤ 2 ^ 64
        exact ⟨hraw336, hrec32_336, hsp400_336⟩
      sym_call hmemcpy
      have hsA2 := p062SavedRegs_call hsA1 ‹CalleeSavedPreserved _ _›
      rw [show ptsToUninit sretPtr 16 =
            ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 by
            rw [ptsToUninit_add (addr := sretPtr) (m := 9) (n := 7) (by omega),
                ptsToUninit_add (addr := sretPtr) (m := 8) (n := 1) (by omega), sepConj_assoc]]
      refine reaches_materialize_any (sretPtr + 9#64) 7 (by sep_frame; exact Entails.rfl)
        fun pad7 hpad7 => ?_
      sym_steps to 0x2e4; sym_bind_regs rEnd
      refine reaches_forget_any (sp0 + 400#64) raw336 336 hraw336
        (by sep_frame; exact Entails.rfl) ?_
      have hu1008 : (ptsToUninit (sp0 + 80#64) 320 ∗ ptsToUninit (sp0 + 400#64) 336 ∗
          ptsToUninit (sp0 + 736#64) 8 ∗ ptsToUninit (sp0 + 744#64) 336 ∗
          ptsToUninit (sp0 + 1080#64) 8) = ptsToUninit (sp0 + 80#64) 1008 := by
        symm
        rw [uninit_split sp0 80 320 1088 (by decide) (by omega),
            uninit_split sp0 400 336 1088 (by decide) (by omega),
            uninit_split sp0 736 8 1088 (by decide) (by omega),
            uninit_split sp0 744 336 1088 (by decide) (by omega)]
      sep_rw [Entails.of_eq hu1008]
      refine forget_p062_iter_slots sp0 0#64 (recPtr + 0x18#64) bufPtr recPtr
        (BitVec.ofNat 64 prev.length) sretPtr bkPtr curIt endIt idxNextWord (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      have hwand : (ptsTo (recPtr + 32#64) .full raw336 ∗
          (ptsTo (recPtr + 32#64) .full raw336 -∗
            (ptsTo (recPtr + 32#64) .full
                (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
              SessionTail320Own m.Block (recPtr + 48#64) .full sd))) ⊢
          (ptsToU64 ((recPtr + 0x18#64) + 8#64) .full sBuf ∗
            ptsToU64 ((recPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
            SessionTail320Own m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd) := by
        refine Entails.trans (sepImp_mp_symm _ _) ?_
        rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; exact Entails.rfl
      have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := recPtr + 0x18#64) (bufPtr := sBuf)
        (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic)
        ⟨by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega,
          hsLe, hs63, hsNe, hsBnd⟩
      have hpack_res := pack_promoteMatchingResult_bool sretPtr true pad7 hsret16 hpad7
      try simp only [↓reduceIte] at hpack_res
      have hout : (PromoteMatchingResultOwn sretPtr (some true) ∗
          SessionRecordRawOwn m.Block recPtr .full (promoteOldPrev prev curr idx) (some sd)) ⊢
          P062OutBody m sretPtr recPtr prev curr ver bkBs := by
        unfold P062OutBody; rw [hpm]; exact Entails.rfl
      refine Reaches.mono_pre ?_
        (p062_epilogue_at_2e4 (r := rEnd) m rb0 sretPtr recPtr bkPtr dqBk prev curr
          ver bkBs pa1 sa1 physOut slotsOut stackNeed hsp0
          (by unfold promoteMatchStackNeed at hsn; omega) hsp_sn
          (by omega) (by omega) hcode (p062SavedRegs_upd rEnd hsA2))
      dsimp only [P062SavedArea, sp0]
      sep_rw [hwand]
      simp only [↓reduceIte] at hpack_li ⊢
      sep_rw [hpack_li]
      have hpack_full : (RustVecVecU8Own m.Block recPtr .full (promoteOldPrev prev curr idx) ∗
          RustVecU8Own m.Block (recPtr + 0x18#64) .full sd.localIdentityPublic ∗
          SessionTail320Own m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd) ⊢
          SessionRecordRawOwn m.Block recPtr .full (promoteOldPrev prev curr idx) (some sd) := by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, promoteOldPrev]
        rw [sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd]
        have h344 : (recPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        rw [pure_eq_emp hrec368, emp_sepConj, pure_eq_emp h344, emp_sepConj]; sep_frame
      dsimp only [promoteOldPrev] at hpack_full
      sep_rw [hpack_full]; sep_rw [hpack_res]; sep_rw [hout]; sep_frame
    sym_branch hcbz_e
    · have he0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_e
      subst he0; simp only [↓reduceIte]; sym_bind_regs rA
      exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
        (hjoin_2a4 rA (p062SavedRegs_upd rA hs2) rfl rfl)
    · have he_ne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_e
      simp only [he_ne0, ↓reduceIte]; sym_steps to 0x290; sym_branch hcmn_e
      · exfalso; rw [ofNat64_add_one_ne_zero he63] at hcmn_e; cases hcmn_e
      · refine reaches_forget_vec_data eBuf eCap prev[idx] heLe (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x2a0
        sym_call (dealloc_no_refund_in_runtime_ctx m eBuf eCap paCur saCur hpl hrt hm)
        have hs3 := p062SavedRegs_call hs2 ‹CalleeSavedPreserved _ _›
        sym_bind_regs rA
        exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
          (hjoin_2a4 rA (p062SavedRegs_upd rA hs3) rfl rfl)

end LibsignalBinary.Proofs.Protocol.SessionRecord5c
