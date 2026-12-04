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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5c -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.SessionRecord5b

/-!
# `SessionRecord::promote_matching_session` Iterator Loop (`P062`, `Protocol.SessionRecord5d`)

Proves the inductive `PreviousSessionStates` iterator body `p062_step_at_170` (`+0x170..+0x234`,
`+0x150..+0x16c`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  sepExists_intro
  sepImp_mp_symm
  sepConj_assoc emp_sepConj sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx ProtocolMergedRoCtx
  subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp
  ofNat64_toNat ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSessionStructureAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  promoteMatchingSessionAtom PromoteMatchingResultOwn
  promoteOldPrev promoteMatchingLoop promoteMatch
  ProtocolSessionRecordCodecs rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec_frameX16 archiveCurrentStateInnerSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  PrevIterNextOutOwn prevNextStackNeed
  previousSessionStatesNextSpec_frameX16 previousSessionStatesNextSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (previous_session_states_next_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
  promoteMatchSubStack promoteMatchStackNeed
  P062SavedRegs p062SavedRegs_upd p062SavedRegs_call
  P062SavedArea P062OutBody P062Post p062_sp_facts
  p062_epilogue_at_2e4
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5b (p062_prev_check_at_1c4)
open LibsignalBinary.Proofs.Protocol.SessionRecord5c (
  ofNat64_add_two_ne_zero P062StepOutOwn
  forget_p062_iter_slots p062_exhausted_at_128 p062_promote_match_at_238
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  archiveCurrentStateInnerSpec_frameX16 archiveCurrentStateInnerSpec_frameX30
  previousSessionStatesNextSpec_frameX16 previousSessionStatesNextSpec_frameX30

/-! ## 1. `PreviousSessionStates` Iterator Loop (`+0x170`) -/

set_option maxHeartbeats 400000 in
/-- Inductive iterator body at `+0x170`: given `P062StepOutOwn` for `raw` (`prev.drop idx = raw :: rest`),
handles `Err`, `Ok(matched)`, or `Ok(unmatched)` (dropping `sd` at `+0x154`, calling `P063` at
`+0x160`, and either exiting via `+0x128` or recursing on `rest`). -/
theorem p062_step_at_170 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr bufPtr : BitVec 64) (dqBk : Dfrac)
    (pCap ver : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (bkBs : List (BitVec 8))
    (physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsn : promoteMatchStackNeed m ≤ stackNeed) (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0) (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64)
    (hhdr24 : recPtr.toNat + 24 ≤ 2 ^ 64) (hpLe : prev.length ≤ pCap)
    (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63) (hpNe : bufPtr ≠ 0#64)
    (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hbk63 : bkBs.length < 2 ^ 63) (hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ∀ (rest : List (List (BitVec 8))) (raw : List (BitVec 8)) (idx : Nat)
      (r : MachineRegs) (paCur saCur : Nat),
      prev.drop idx = raw :: rest →
      idx < prev.length →
      Nat.max (archiveCurrPhys curr) (promoteMatchLoopPhys curr rest) ≤ paCur →
      Nat.max (archiveCurrSlots curr) (promoteMatchLoopSlots curr rest) ≤ saCur →
      physOut ≤ paCur - Nat.max (archiveCurrPhys curr) (promoteMatchLoopPhys curr rest) →
      slotsOut ≤ saCur - Nat.max (archiveCurrSlots curr) (promoteMatchLoopSlots curr rest) →
      promoteMatch prev curr ver bkBs = promoteMatchingLoop prev curr ver bkBs idx (raw :: rest) →
      P062SavedRegs rb0 r →
      r.x20 = BitVec.ofNat 64 bkBs.length →
      r.x23 = 2#64 →
      r.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) →
      r.x25 = rb0.sp - 1184#64 + 736#64 →
      let sp0 := rb0.sp - 1184#64
      let endPtr := bufPtr + BitVec.ofNat 64 (24 * prev.length)
      let nextCur := bufPtr + BitVec.ofNat 64 (24 * (idx + 1))
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x170#64)
        (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
          ptsToU64 sp0 .full 0#64 ∗
          ptsToU64 (sp0 + 8#64) .full (recPtr + 0x18#64) ∗
          ptsToU64 (sp0 + 16#64) .full bufPtr ∗
          ptsToU64 (sp0 + 24#64) .full recPtr ∗
          ptsToU64 (sp0 + 32#64) .full (BitVec.ofNat 64 prev.length) ∗
          ptsToU64 (sp0 + 40#64) .full sretPtr ∗
          ptsToU64 (sp0 + 48#64) .full bkPtr ∗
          ptsToU64 (sp0 + 56#64) .full nextCur ∗
          ptsToU64 (sp0 + 64#64) .full endPtr ∗
          ptsToU64 (sp0 + 72#64) .full (BitVec.ofNat 64 idx) ∗
          ptsToUninit (sp0 + 80#64) 320 ∗
          ptsToUninit (sp0 + 400#64) 336 ∗
          P062StepOutOwn m.Block sp0 r.x28 (decodeSessionStructureAt 100 raw) ∗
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
        (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev curr ver bkBs physOut slotsOut stackNeed)
  | rest, raw, idx, r, paCur, saCur, hdrop, hidx, hpa_in, hsa_in, hpa_out, hsa_out,
      hpm_eq, hs, hx20, hx23, hx24, hx25 => by
    intro sp0 endPtr nextCur
    obtain ⟨hsp_al, hf1184⟩ := p062_sp_facts (subStack := stackNeed - 1184) hsp0
      (by unfold promoteMatchStackNeed at hsn; omega)
    have hsp0_def : sp0 = rb0.sp - 1184#64 := rfl
    have hsp0_nat : sp0.toNat = (rb0.sp - 1184#64).toNat := rfl
    have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
    have hst_next : prevNextStackNeed m ≤ stackNeed - 1184 := by
      have hmax_n : prevNextStackNeed m ≤ promoteMatchSubStack m := Nat.le_max_left _ _
      unfold promoteMatchStackNeed at hsn; omega
    have hst_drop : 128 + m.freeStackNeed ≤ stackNeed - 1184 := by
      have h1 := (SessionRecord4a.prevNextSubStack_bounds m).2.2.2.1
      unfold prevNextStackNeed at hst_next; omega
    have hst16 : 16 ≤ stackNeed - 1184 := by unfold prevNextStackNeed at hst_next; omega
    have hv154 := hpl.no_veneers promoteMatchingSessionAtom.id 0x154
    have hv160 := hpl.no_veneers promoteMatchingSessionAtom.id 0x160
    have hv184 := hpl.no_veneers promoteMatchingSessionAtom.id 0x184
    have hv1a8 := hpl.no_veneers promoteMatchingSessionAtom.id 0x1a8
    have hv1c0 := hpl.no_veneers promoteMatchingSessionAtom.id 0x1c0
    have hp_cap_ne0 : pCap ≠ 0 := by omega
    have hidx63 : idx < 2 ^ 63 := by omega
    have ho744 : (sp0 + 736#64) + 8#64 = sp0 + 744#64 := by rw [BitVec.add_assoc]; rfl
    have ho752 : (sp0 + 736#64) + 16#64 = sp0 + 752#64 := by rw [BitVec.add_assoc]; rfl
    have ho760 : (sp0 + 736#64) + 24#64 = sp0 + 760#64 := by rw [BitVec.add_assoc]; rfl
    have ho760x : (sp0 + 736#64) + 0x18#64 = sp0 + 760#64 := by rw [BitVec.add_assoc]; rfl
    have hb80 : (sp0 + 80#64).toNat + 320 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hb400 : (sp0 + 400#64).toNat + 320 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (400#64 : BitVec 64).toNat = 400 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hb760 : (sp0 + 760#64).toNat + 320 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (760#64 : BitVec 64).toNat = 760 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [show ptsToUninit (sp0 + 400#64) 336 =
          ptsToUninit (sp0 + 400#64) 320 ∗ ptsToUninit (sp0 + 720#64) 16 from
        uninit_split sp0 400 320 736 (by decide) (by omega)]
    cases hdec : decodeSessionStructureAt 100 raw with
    | none =>
      dsimp only [P062StepOutOwn, PrevIterNextOutOwn]
      sym_open_inv as ⟨sPtr, sBs, tail320, hx28_inv, hsnz, hslt63, hsbnd, htail320⟩
      generalize hdisc : ptsTo sPtr .discarded sBs = discOwn
      rw [ho744, ho752, ho760]
      have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full tail320) :=
        AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
          (memcpy_uninit_sym_ok .full tail320 hpl.runtime.sym_memcpy)
      have hsp_r := hs.1; have hx29_r := hs.2.1
      have hr_eq : r = { r with
          x25 := sp0 + 736#64, x28 := vecNoneNicheWord, x29 := sp0 + 1088#64, sp := sp0 } := by
        cases r; dsimp only [sp0] at hsp_r hx29_r hx25 hx28_inv ⊢
        subst hsp_r hx29_r hx25 hx28_inv; rfl
      rw [hr_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
      sym_steps to 0x184
      have hpure_mc1 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
          (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 760#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
        change tail320.length = 320 ∧ (sp0 + 400#64).toNat + 320 ≤ 2 ^ 64 ∧ (sp0 + 760#64).toNat + 320 ≤ 2 ^ 64
        exact ⟨htail320, hb400, hb760⟩
      sym_call hmemcpy
      have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
      sym_steps to 0x190; sym_branch hcmn_idx
      · exfalso; rw [ofNat64_add_one_ne_zero hidx63] at hcmn_idx; cases hcmn_idx
      · sym_steps to 0x1a8
        have hpure_mc2 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
            (sp0 + 80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
            (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
          change tail320.length = 320 ∧ (sp0 + 80#64).toNat + 320 ≤ 2 ^ 64 ∧ (sp0 + 400#64).toNat + 320 ≤ 2 ^ 64
          exact ⟨htail320, hb80, hb400⟩
        sym_call hmemcpy
        have hs2 := p062SavedRegs_call hs1 ‹CalleeSavedPreserved _ _›
        sym_steps to 0x2e4; sym_bind_regs rEnd
        refine reaches_forget_any (sp0 + 80#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 400#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 736#64) (leBytes64 vecNoneNicheWord) 8 (by simp [leBytes64])
          (by (try dsimp [ptsToU64]); sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 744#64) (leBytes64 sPtr) 8 (by simp [leBytes64])
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 752#64) (leBytes64 (BitVec.ofNat 64 sBs.length)) 8 (by simp [leBytes64])
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 760#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
        have hu1008 : (ptsToUninit (sp0 + 80#64) 320 ∗ ptsToUninit (sp0 + 400#64) 320 ∗
            ptsToUninit (sp0 + 720#64) 16 ∗ ptsToUninit (sp0 + 736#64) 8 ∗
            ptsToUninit (sp0 + 744#64) 8 ∗ ptsToUninit (sp0 + 752#64) 8 ∗
            ptsToUninit (sp0 + 760#64) 320 ∗ ptsToUninit (sp0 + 1080#64) 8) =
            ptsToUninit (sp0 + 80#64) 1008 := by
          symm
          rw [uninit_split sp0 80 320 1088 (by decide) (by omega),
              uninit_split sp0 400 320 1088 (by decide) (by omega),
              uninit_split sp0 720 16 1088 (by decide) (by omega),
              uninit_split sp0 736 8 1088 (by decide) (by omega),
              uninit_split sp0 744 8 1088 (by decide) (by omega),
              uninit_split sp0 752 8 1088 (by decide) (by omega),
              uninit_split sp0 760 320 1088 (by decide) (by omega)]
        sep_rw [Entails.of_eq hu1008]
        refine forget_p062_iter_slots sp0 0#64 (recPtr + 0x18#64) bufPtr recPtr
          (BitVec.ofNat 64 prev.length) sretPtr bkPtr nextCur endPtr (BitVec.ofNat 64 idx + 1#64)
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        have hpm_none : promoteMatch prev curr ver bkBs = none := by
          rw [hpm_eq]; simp [promoteMatchingLoop, hdec]
        subst hdisc
        have hpack_err : (ptsTo sretPtr .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length)) ∗
            ptsTo sPtr .discarded sBs) ⊢ PromoteMatchingResultOwn sretPtr none := by
          rw [ptsTo_pair64_split sretPtr sPtr (BitVec.ofNat 64 sBs.length) hsret16]
          dsimp only [PromoteMatchingResultOwn]
          refine Entails.trans ?_ (sepExists_intro (fun sp => ∃ₛ sb, _) sPtr)
          refine Entails.trans ?_ (sepExists_intro _ sBs)
          rw [pure_eq_emp ⟨hsret16, hsnz, hslt63, hsbnd⟩, emp_sepConj]; sep_frame
        have hpack_rec :
            ((ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
                ptsToU64 (recPtr + 8#64) .full bufPtr ∗
                ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
                RustVecU8SliceOwn m.Block bufPtr .full prev ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
                m.Block bufPtr (24 * pCap)) ∗
              OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr) ⊢
            SessionRecordRawOwn m.Block recPtr .full prev curr := by
          dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
          rw [pure_eq_emp hrec368, emp_sepConj]
          refine sepConj_mono_left _ ?_
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pCap)
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          rw [pure_eq_emp ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩, emp_sepConj]
          simp only [hp_cap_ne0, ↓reduceIte]; sep_frame
        have hout : (PromoteMatchingResultOwn sretPtr none ∗
            SessionRecordRawOwn m.Block recPtr .full prev curr) ⊢
            P062OutBody m sretPtr recPtr prev curr ver bkBs := by
          unfold P062OutBody; rw [hpm_none]
          refine Entails.trans ?_ (sepExists_intro (fun p => ∃ₛ c, _) prev)
          refine Entails.trans ?_ (sepExists_intro _ curr); exact Entails.rfl
        refine Reaches.mono_pre ?_
          (p062_epilogue_at_2e4 (r := rEnd) m rb0 sretPtr recPtr bkPtr dqBk prev curr
            ver bkBs paCur saCur physOut slotsOut stackNeed hsp0
            (by clear *- hsn; unfold promoteMatchStackNeed at hsn; omega) hsp_sn
            (Nat.le_trans hpa_out (Nat.sub_le paCur _))
            (Nat.le_trans hsa_out (Nat.sub_le saCur _)) hcode (p062SavedRegs_upd rEnd hs2))
        dsimp only [P062SavedArea, sp0]
        dsimp only [ptsToU64] at hpack_rec ⊢
        sep_rw [hpack_err]; sep_rw [hpack_rec]; sep_rw [hout]; sep_frame
    | some sd =>
      dsimp only [P062StepOutOwn]
      sym_open_inv as ⟨sCap, sBuf, hx28, _, _, hsLe, hs63, hsNe, hsBnd⟩
      have hrel := reloc_sessionTail320 m.Block .full sd (sp0 + 760#64) (sp0 + 760#64) hb760
      dsimp only at hrel; sep_rw [hrel]
      sym_open_inv as ⟨tail320, htail320⟩
      have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full tail320) :=
        AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
          (memcpy_uninit_sym_ok .full tail320 hpl.runtime.sym_memcpy)
      have hsp_r := hs.1; have hx29_r := hs.2.1
      have hr_eq : r = { r with
          x20 := BitVec.ofNat 64 bkBs.length, x23 := 2#64,
          x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
          x25 := sp0 + 736#64, x28 := BitVec.ofNat 64 sCap,
          x29 := sp0 + 1088#64, sp := sp0 } := by
        cases r; dsimp only [sp0] at hsp_r hx29_r hx20 hx23 hx24 hx25 hx28 ⊢
        subst hsp_r hx29_r hx20 hx23 hx24 hx25 hx28; rfl
      rw [hr_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
      sym_steps to 0x184
      have hpure_mc1 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
          (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 760#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
        change tail320.length = 320 ∧ (sp0 + 400#64).toNat + 320 ≤ 2 ^ 64 ∧ (sp0 + 760#64).toNat + 320 ≤ 2 ^ 64
        exact ⟨htail320, hb400, hb760⟩
      sym_call hmemcpy
      have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
      sym_steps to 0x190; sym_branch hcmn_idx
      · exfalso; rw [ofNat64_add_one_ne_zero hidx63] at hcmn_idx; cases hcmn_idx
      · sym_steps to 0x1a8
        have hpure_mc2 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
            (sp0 + 80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
            (sp0 + 400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
          change tail320.length = 320 ∧ (sp0 + 80#64).toNat + 320 ≤ 2 ^ 64 ∧ (sp0 + 400#64).toNat + 320 ≤ 2 ^ 64
          exact ⟨htail320, hb80, hb400⟩
        sym_call hmemcpy
        have hs2 := p062SavedRegs_call hs1 ‹CalleeSavedPreserved _ _›
        sym_steps to 0x1b0; sym_branch hcmn_cap
        · exfalso; rw [ofNat64_add_one_ne_zero hs63] at hcmn_cap; cases hcmn_cap
        · refine reaches_forget_any (sp0 + 760#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x1c0
          have hpure_mc3 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
              (sp0 + 760#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
              (sp0 + 80#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
            change tail320.length = 320 ∧ (sp0 + 760#64).toNat + 320 ≤ 2 ^ 64 ∧ (sp0 + 80#64).toNat + 320 ≤ 2 ^ 64
            exact ⟨htail320, hb760, hb80⟩
          sym_call hmemcpy
          have hs3 := p062SavedRegs_call hs2 ‹CalleeSavedPreserved _ _›
          refine reaches_forget_any (sp0 + 80#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_any (sp0 + 400#64) tail320 320 htail320 (by sep_frame; exact Entails.rfl) ?_
          have hu400 : (ptsToUninit (sp0 + 400#64) 320 ∗ ptsToUninit (sp0 + 720#64) 16) =
              ptsToUninit (sp0 + 400#64) 336 :=
            (show ptsToUninit (sp0 + 400#64) 336 =
                ptsToUninit (sp0 + 400#64) 320 ∗ ptsToUninit (sp0 + 720#64) 16 from
              uninit_split sp0 400 320 736 (by decide) (by omega)).symm
          have hwand : (ptsTo (sp0 + 760#64) .full tail320 ∗
              (ptsTo (sp0 + 760#64) .full tail320 -∗ SessionTail320Own m.Block (sp0 + 760#64) .full sd)) ⊢
              SessionTail320Own m.Block (sp0 + 760#64) .full sd := sepImp_mp_symm _ _
          sep_rw [Entails.of_eq hu400]; sep_rw [hwand]
          sym_bind_regs rChk
          let prevRestFrame : SepProp :=
            ptsTo (sp0 + 1088#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp0 + 1104#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
            ptsTo (sp0 + 1120#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
            ptsTo (sp0 + 1136#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (sp0 + 1152#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (sp0 + 1168#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToU64 sp0 .full 0#64 ∗
            ptsToU64 (sp0 + 8#64) .full (recPtr + 0x18#64) ∗
            ptsToU64 (sp0 + 16#64) .full bufPtr ∗
            ptsToU64 (sp0 + 24#64) .full recPtr ∗
            ptsToU64 (sp0 + 32#64) .full (BitVec.ofNat 64 prev.length) ∗
            ptsToU64 (sp0 + 40#64) .full sretPtr ∗
            ptsToU64 (sp0 + 56#64) .full nextCur ∗
            ptsToU64 (sp0 + 64#64) .full endPtr ∗
            ptsToU64 (sp0 + 72#64) .full (BitVec.ofNat 64 idx + 1#64) ∗
            ptsToUninit (sp0 + 80#64) 320 ∗
            ptsToUninit (sp0 + 400#64) 336 ∗
            ptsToUninit (sp0 + 1080#64) 8 ∗
            ptsToUninit sretPtr 16 ∗
            ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (recPtr + 8#64) .full bufPtr ∗
            ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
            RustVecU8SliceOwn m.Block bufPtr .full prev ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
            m.Block bufPtr (24 * pCap) ∗
            OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗
            m.Heap paCur saCur
          refine Reaches.mono_pre
            (by dsimp only [P062SavedArea, prevRestFrame, sp0, ptsToU64]; sep_frame)
            (p062_prev_check_at_1c4 (r := rChk) m rb0 bkPtr sBuf dqBk sCap idx ver sd bkBs
              (stackNeed - 1184) prevRestFrame _ hsp_al hf1184 hst16 hbk63 hbk_bnd
              hsLe hs63 hsNe hsBnd
              hpl hcode hbb (p062SavedRegs_upd rChk hs3) rfl rfl rfl rfl rfl rfl rfl rfl
              (fun rNo hsNo h20N h23N h24N h25N hsm_f => ?_)
              (fun rYes hsYes h25Y h26Y h28Y hsm_t => ?_))
          · dsimp only [prevRestFrame]
            have hpm_next : promoteMatch prev curr ver bkBs =
                promoteMatchingLoop prev curr ver bkBs (idx + 1) rest := by
              rw [hpm_eq]; simp [promoteMatchingLoop, hdec, hsm_f]
            have hpa_rest : promoteMatchLoopPhys curr rest ≤ paCur :=
              Nat.le_trans (Nat.le_max_right _ _) hpa_in
            have hsa_rest : promoteMatchLoopSlots curr rest ≤ saCur :=
              Nat.le_trans (Nat.le_max_right _ _) hsa_in
            have hpa_out_rest : physOut ≤ paCur - promoteMatchLoopPhys curr rest :=
              Nat.le_trans hpa_out (Nat.sub_le_sub_left (Nat.le_max_right _ _) paCur)
            have hsa_out_rest : slotsOut ≤ saCur - promoteMatchLoopSlots curr rest :=
              Nat.le_trans hsa_out (Nat.sub_le_sub_left (Nat.le_max_right _ _) saCur)
            have hspN := hsNo.1; have hx29N := hsNo.2.1
            have hrNo_eq : rNo = { rNo with
                x20 := BitVec.ofNat 64 bkBs.length, x23 := 2#64,
                x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
                x25 := sp0 + 736#64, x29 := sp0 + 1088#64, sp := sp0 } := by
              cases rNo; dsimp only [sp0] at hspN hx29N h20N h23N h24N h25N ⊢
              subst hspN hx29N h20N h23N h24N h25N; rfl
            rw [hrNo_eq, ← hsp0_def]
            sym_steps to 0x154
            sym_call (drop_glue_session_structure_atom_ok m (sp0 + 736#64) sd
              paCur saCur hpl halloc hrt hm)
            have hsNo1 := p062SavedRegs_call hsNo ‹CalleeSavedPreserved _ _›
            have hdrop_next : prev.drop (idx + 1) = rest := by
              rw [← List.drop_drop, hdrop]; rfl
            have hprev_split_eq : prev = prev.take (idx + 1) ++ rest := by
              rw [← hdrop_next, List.take_append_drop]
            have htake_len : (prev.take (idx + 1)).length = idx + 1 :=
              List.length_take_of_le (by clear *- hidx; omega)
            have hlen_sum : prev.length = (idx + 1) + rest.length := by
              have h := congrArg List.length hprev_split_eq
              rw [List.length_append, htake_len] at h; exact h
            have hsl_split : RustVecU8SliceOwn m.Block bufPtr .full prev =
                (RustVecU8SliceOwn m.Block bufPtr .full (prev.take (idx + 1)) ∗
                 RustVecU8SliceOwn m.Block nextCur .full rest) := by
              conv_lhs => rw [hprev_split_eq]
              rw [rustVecU8SliceOwn_append m.Block .full (prev.take (idx + 1)) rest bufPtr
                  (by rw [htake_len]; clear *- hidx hpLe hp24c; omega), htake_len]
            have hend_eq : endPtr = nextCur + BitVec.ofNat 64 (24 * rest.length) := by
              dsimp only [endPtr, nextCur]
              rw [hlen_sum, BitVec.add_assoc]; apply congrArg (bufPtr + ·)
              apply BitVec.eq_of_toNat_eq
              clear *- hlen_sum hpLe hp24c
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
            have hnext_bnd : SessionRecord4a.PrevNextBounded rest := by
              cases rest with
              | nil => trivial
              | cons r0 rs =>
                have hmem : r0 ∈ prev := by rw [hprev_split_eq]; simp
                exact hbnd_all.2 r0 hmem
            have hpa_pn : SessionRecord4a.prevNextPhys rest ≤ paCur := by
              cases rest with
              | nil => simp [SessionRecord4a.prevNextPhys]
              | cons r0 rs =>
                clear *- hpa_rest
                dsimp only [SessionRecord4a.prevNextPhys]
                dsimp only [promoteMatchLoopPhys] at hpa_rest; omega
            have hsa_pn : SessionRecord4a.prevNextSlots rest ≤ saCur := by
              cases rest with
              | nil => simp [SessionRecord4a.prevNextSlots]
              | cons r0 rs =>
                clear *- hsa_rest
                dsimp only [SessionRecord4a.prevNextSlots]
                dsimp only [promoteMatchLoopSlots] at hsa_rest; omega
            have hnextCur_bnd : nextCur.toNat + 24 * rest.length ≤ 2 ^ 64 := by
              rcases rest with _ | ⟨r0, rs⟩
              · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
                exact Nat.le_of_lt nextCur.isLt
              · dsimp only [nextCur]
                simp only [List.length_cons] at hlen_sum ⊢
                have h24i : 24 * (idx + 1) < 2 ^ 64 := by clear *- hlen_sum hpLe hp24c; omega
                rw [BitVec.toNat_add, ofNat64_toNat h24i,
                    Nat.mod_eq_of_lt (by clear *- hlen_sum hpLe hpBnd; omega)]
                clear *- hlen_sum hpLe hpBnd; omega
            rw [hsl_split, hend_eq]
            sym_steps to 0x160
            have hpure_nx : sp0 + 736#64 = sp0 + 736#64 ∧ sp0 + 56#64 = sp0 + 56#64 ∧
                (sp0 + 736#64).toNat + 344 ≤ 2 ^ 64 ∧ (sp0 + 56#64).toNat + 16 ≤ 2 ^ 64 ∧
                24 * rest.length < 2 ^ 63 ∧ nextCur.toNat + 24 * rest.length ≤ 2 ^ 64 ∧
                SessionRecord4a.PrevNextBounded rest ∧
                SessionRecord4a.prevNextPhys rest ≤ paCur ∧
                SessionRecord4a.prevNextSlots rest ≤ saCur := by
              refine ⟨rfl, rfl, ?_, ?_, ?_, hnextCur_bnd, hnext_bnd, hpa_pn, hsa_pn⟩
              · clear *- hf1184 hsp0_nat
                rw [BitVec.toNat_add, show (736#64 : BitVec 64).toNat = 736 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
              · clear *- hf1184 hsp0_nat
                rw [BitVec.toNat_add, show (56#64 : BitVec 64).toNat = 56 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
              · clear *- hlen_sum hpLe hp24c; omega
            sym_call (previous_session_states_next_atom_ok m codecs (sp0 + 736#64) (sp0 + 56#64)
              nextCur .full rest paCur saCur h169_nz hpl halloc hsess hro hfmt hrt hm)
            have hsNo2 := p062SavedRegs_call hsNo1 ‹CalleeSavedPreserved _ _›
            sym_open_inv as ⟨paNext, saNext, hpaN, hsaN⟩
            rw [← hend_eq]; sep_rw [Entails.of_eq hsl_split.symm]
            rcases rest with _ | ⟨raw', rest'⟩
            · dsimp only [PrevIterNextOutOwn]
              rw [ho744]
              sym_steps to 0x128
              sym_bind_regs rEx
              have hpack_rec :
                  ((ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
                      ptsToU64 (recPtr + 8#64) .full bufPtr ∗
                      ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
                      RustVecU8SliceOwn m.Block bufPtr .full prev ∗
                      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length))
                        (24 * (pCap - prev.length)) ∗
                      m.Block bufPtr (24 * pCap)) ∗
                    OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr) ⊢
                  SessionRecordRawOwn m.Block recPtr .full prev curr := by
                dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
                rw [pure_eq_emp hrec368, emp_sepConj]
                refine sepConj_mono_left _ ?_
                refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pCap)
                refine Entails.trans ?_ (sepExists_intro _ bufPtr)
                rw [pure_eq_emp ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩, emp_sepConj]
                simp only [hp_cap_ne0, ↓reduceIte]; sep_frame
              have hcur_eq_end : nextCur = endPtr := by
                have := hend_eq; simp at this; exact this.symm
              rw [hcur_eq_end]
              refine Reaches.mono_pre ?_
                (p062_exhausted_at_128 (r := rEx) m rb0 sretPtr recPtr bkPtr bufPtr endPtr
                  (BitVec.ofNat 64 idx + 1#64) dqBk prev curr ver bkBs paNext saNext
                  physOut slotsOut stackNeed hsp0
                  (by clear *- hsn; unfold promoteMatchStackNeed at hsn; omega) hsp_sn hsret16
                  (by rw [hpm_next]; rfl)
                  (by clear *- hpa_out_rest hpaN; dsimp only [SessionRecord4a.prevNextPhys] at hpaN; omega)
                  (by clear *- hsa_out_rest hsaN; dsimp only [SessionRecord4a.prevNextSlots] at hsaN; omega)
                  hcode (p062SavedRegs_upd rEx hsNo2))
              dsimp only [P062SavedArea, sp0]
              rw [show ptsToUninit (rb0.sp - 1184#64 + 80#64) 656 =
                    ptsToUninit (rb0.sp - 1184#64 + 80#64) 320 ∗
                    ptsToUninit (rb0.sp - 1184#64 + 400#64) 336 from
                    uninit_split (rb0.sp - 1184#64) 80 320 736 (by decide) (by omega),
                  show ptsToUninit (rb0.sp - 1184#64 + 744#64) 344 =
                    ptsToUninit (rb0.sp - 1184#64 + 744#64) 336 ∗
                    ptsToUninit (rb0.sp - 1184#64 + 1080#64) 8 from
                    uninit_split (rb0.sp - 1184#64) 744 336 1088 (by decide) (by omega)]
              sep_rw [hpack_rec]; sep_frame
            · have hidx_lt' : idx + 1 < prev.length := by
                have := congrArg List.length hprev_split_eq
                simp [htake_len] at this; omega
              have hnextCur' : nextCur + 24#64 = bufPtr + BitVec.ofNat 64 (24 * (idx + 1 + 1)) := by
                dsimp only [nextCur]; rw [BitVec.add_assoc]; apply congrArg (bufPtr + ·)
                apply BitVec.eq_of_toNat_eq; clear *- hidx_lt' hpLe hp24c
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (24#64 : BitVec 64).toNat = 24 from rfl]
                have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
              have hidx_w : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
                apply BitVec.eq_of_toNat_eq; clear *- hidx_lt' hpLe hp24c
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                  show (1#64 : BitVec 64).toNat = 1 from rfl]
                have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega
              rw [hnextCur', hidx_w]
              dsimp only [SessionRecord4a.prevNextPhys, SessionRecord4a.prevNextSlots] at hpaN hsaN
              dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots] at hpa_rest hsa_rest hpa_out_rest hsa_out_rest
              dsimp only
              cases hdec' : decodeSessionStructureAt 100 raw' with
              | none =>
                dsimp only [PrevIterNextOutOwn]
                sym_open_inv as ⟨sPtr', sBs', tail320', hsnz', hslt63', hsbnd', htail320'⟩
                sym_steps to 0x170
                sym_bind_regs rRec
                have hrepack_err :
                    (ptsToU64 (sp0 + 736#64) .full vecNoneNicheWord ∗
                      ptsToU64 ((sp0 + 736#64) + 8#64) .full sPtr' ∗
                      ptsToU64 ((sp0 + 736#64) + 16#64) .full (BitVec.ofNat 64 sBs'.length) ∗
                      ptsTo ((sp0 + 736#64) + 24#64) .full tail320' ∗
                      ptsTo sPtr' .discarded sBs') ⊢
                    P062StepOutOwn m.Block sp0 rRec.x28 (decodeSessionStructureAt 100 raw') := by
                  rw [hdec']; dsimp only [P062StepOutOwn, PrevIterNextOutOwn]
                  rw [pure_eq_emp (rfl : rRec.x28 = vecNoneNicheWord), emp_sepConj]
                  refine Entails.trans ?_ (sepExists_intro (fun sp => ∃ₛ sb, ∃ₛ tl, _) sPtr')
                  refine Entails.trans ?_ (sepExists_intro (fun sb => ∃ₛ tl, _) sBs')
                  refine Entails.trans ?_ (sepExists_intro _ tail320')
                  rw [pure_eq_emp ⟨hsnz', hslt63', hsbnd', htail320'⟩, emp_sepConj]; sep_frame
                sep_rw [hrepack_err]
                exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
                  (p062_step_at_170 m codecs hmemmove hbb rb0 sretPtr recPtr bkPtr bufPtr dqBk
                    pCap ver prev curr bkBs physOut slotsOut stackNeed hsp0 hsn hsp_sn hsret16
                    hrec_nz hrec_al hrec368 hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hbk63 hbk_bnd
                    hbnd_all h169_nz hpl hcode halloc hsess hro hfmt hrt hm
                    rest' raw' (idx + 1) rRec paNext saNext hdrop_next hidx_lt'
                    (by omega) (by omega) (by omega) (by omega) hpm_next
                    (p062SavedRegs_upd rRec hsNo2) rfl rfl rfl rfl)
              | some sd' =>
                dsimp only [PrevIterNextOutOwn]
                rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 736#64) .full sd', ho760x]
                sym_open_inv [RustVecU8Own] as ⟨sCap', sBuf', hs344', hs24', hsLe', hs63', hsNe', hsBnd'⟩
                sym_steps to 0x16c; sym_branch hcmn2
                · exfalso; rw [ofNat64_add_two_ne_zero hs63'] at hcmn2; cases hcmn2
                · sym_bind_regs rRec
                  have hrepack_sd' :
                      (ptsToU64 (sp0 + 736#64) .full (BitVec.ofNat 64 sCap') ∗
                        ptsToU64 ((sp0 + 736#64) + 8#64) .full sBuf' ∗
                        ptsToU64 ((sp0 + 736#64) + 16#64) .full
                          (BitVec.ofNat 64 sd'.localIdentityPublic.length) ∗
                        (if sCap' = 0 then emp
                         else ptsTo sBuf' .full sd'.localIdentityPublic ∗
                           if Dfrac.full = .full then
                             ptsToUninit (sBuf' + BitVec.ofNat 64 sd'.localIdentityPublic.length)
                               (sCap' - sd'.localIdentityPublic.length) ∗ m.Block sBuf' sCap'
                           else emp) ∗
                        SessionTail320Own m.Block (sp0 + 760#64) .full sd') ⊢
                      P062StepOutOwn m.Block sp0 rRec.x28 (decodeSessionStructureAt 100 raw') := by
                    rw [hdec']; dsimp only [P062StepOutOwn]
                    rw [ho744, ho752]
                    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) sCap')
                    refine Entails.trans ?_ (sepExists_intro _ sBuf')
                    rw [pure_eq_emp ⟨rfl, hs344', hs24', hsLe', hs63', hsNe', hsBnd'⟩, emp_sepConj]
                    sep_frame
                  sep_rw [hrepack_sd']
                  exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
                    (p062_step_at_170 m codecs hmemmove hbb rb0 sretPtr recPtr bkPtr bufPtr dqBk
                      pCap ver prev curr bkBs physOut slotsOut stackNeed hsp0 hsn hsp_sn hsret16
                      hrec_nz hrec_al hrec368 hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hbk63 hbk_bnd
                      hbnd_all h169_nz hpl hcode halloc hsess hro hfmt hrt hm
                      rest' raw' (idx + 1) rRec paNext saNext hdrop_next hidx_lt'
                      (by omega) (by omega) (by omega) (by omega) hpm_next
                      (p062SavedRegs_upd rRec hsNo2) rfl rfl rfl rfl)
          · dsimp only [prevRestFrame]
            have hpm_yes : promoteMatch prev curr ver bkBs =
                some (true, promoteOldPrev prev curr idx, some sd) := by
              rw [hpm_eq]; simp [promoteMatchingLoop, hdec, hsm_t]
            exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
              (p062_promote_match_at_238 (r := rYes) m codecs hmemmove rb0
                sretPtr recPtr bkPtr bufPtr nextCur endPtr (BitVec.ofNat 64 idx + 1#64) sBuf dqBk
                pCap idx sCap ver prev curr sd bkBs paCur saCur physOut slotsOut stackNeed
                hsp0 hsn hsp_sn hsret16 hrec_nz hrec_al hrec368 hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
                hidx hsLe hs63 hsNe hsBnd hbnd_all.1
                (Nat.le_trans (Nat.le_max_left _ _) hpa_in)
                (Nat.le_trans (Nat.le_max_left _ _) hsa_in)
                (Nat.le_trans hpa_out (Nat.sub_le_sub_left (Nat.le_max_left _ _) paCur))
                (Nat.le_trans hsa_out (Nat.sub_le_sub_left (Nat.le_max_left _ _) saCur))
                hpm_yes hpl hcode halloc hsess hrt hm
                hsYes h25Y h26Y h28Y)

end LibsignalBinary.Proofs.Protocol.SessionRecord5d
