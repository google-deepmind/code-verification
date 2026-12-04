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
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.SessionRecord5b
import LibsignalBinary.Proofs.Protocol.SessionRecord5c
import LibsignalBinary.Proofs.Protocol.SessionRecord5d

/-!
# `SessionRecord::promote_matching_session` Contract (`P062`, `Protocol.SessionRecord5`)

Proves iterator initialization (`p062_start_iter_at_0ec`) and the top-level `0-sorry` contracts
`session_record_promote_matching_atom_ok` and `session_record_promote_matching_sym_ok`
(with `AbiSpec` `100%` `rfl`-identical to `Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsToUninit_add
  sepExists_intro
  sepConj_assoc emp_sepConj sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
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
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp pack_rustVecU8Src reaches_pure_4th ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSessionStructureAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteMatchingSym promoteMatchingSessionAtom
  sessionMatches promoteMatchingLoop promoteMatch
  ProtocolSessionRecordCodecs
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (archiveStackNeed mul24_madd_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  PrevIterNextOutOwn prevNextStackNeed PrevNextBounded prevNextPhys prevNextSlots
  previousSessionStatesNextSpec_frameX16 previousSessionStatesNextSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (
  stackBelow_peek previous_session_states_next_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
  promoteMatchSubStack promoteMatchStackNeed sessionRecordPromoteMatchingSpec
  P062SavedRegs p062SavedRegs_upd p062SavedRegs_call
  P062SavedArea P062Post p062_sp_facts
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5b (p062_curr_check_at_044)
open LibsignalBinary.Proofs.Protocol.SessionRecord5c (
  ofNat64_add_two_ne_zero P062StepOutOwn p062_exhausted_at_128
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5d (p062_step_at_170)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  previousSessionStatesNextSpec_frameX16 previousSessionStatesNextSpec_frameX30

private theorem trunc32_ofNat64 (ver : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 ver) = BitVec.ofNat 32 ver := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem mov_w_ofNat32 (ver : Nat) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ver)))) =
    BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) := by
  rw [trunc32_ofNat64, trunc32_ofNat64]
  generalize BitVec.ofNat 32 ver = v
  have h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 0) = 0#64 := rfl
  rw [h0, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

attribute [local simp] mov_w_ofNat32 trunc32_ofNat64

/-! ## 1. Iterator Startup (`+0x0ec`) & Top-Level `P062` Contracts -/

private theorem extract_prev_slice {block : BitVec 64 → Nat → SepProp}
    (bufPtr : BitVec 64) (pCap : Nat) (prev : List (List (BitVec 8)))
    (hpLe : prev.length ≤ pCap) :
    (if pCap = 0 then emp
     else RustVecU8SliceOwn block bufPtr .full prev ∗
       if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
           block bufPtr (24 * pCap)
       else emp) =
    (RustVecU8SliceOwn block bufPtr .full prev ∗
      if pCap = 0 then emp
      else ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
        block bufPtr (24 * pCap)) := by
  by_cases hc0 : pCap = 0
  · have hp0 : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hp0; simp [RustVecU8SliceOwn]
  · simp [hc0]

set_option maxHeartbeats 400000 in
/-- Starts the `PreviousSessionStates` iterator at `+0x0ec..+0x13c`: calls `P063` at `+0x118`,
returning `Ok(false)` at `+0x128` when `prev = []` or entering `p062_step_at_170` when `prev = raw :: rest`. -/
private theorem p062_start_iter_at_0ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (ver : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (bkBs : List (BitVec 8))
    (paCur saCur physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsn : promoteMatchStackNeed m ≤ stackNeed) (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0) (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64)
    (hbk63 : bkBs.length < 2 ^ 63) (hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (hpa_in : promoteMatchLoopPhys curr prev ≤ paCur)
    (hsa_in : promoteMatchLoopSlots curr prev ≤ saCur)
    (hpa_out : physOut ≤ paCur - promoteMatchLoopPhys curr prev)
    (hsa_out : slotsOut ≤ saCur - promoteMatchLoopSlots curr prev)
    (hpm_loop : promoteMatch prev curr ver bkBs = promoteMatchingLoop prev curr ver bkBs 0 prev)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P062SavedRegs rb0 r)
    (hx0 : r.x0 = recPtr)
    (hx20 : r.x20 = BitVec.ofNat 64 bkBs.length)
    (hx23 : r.x23 = sretPtr)
    (hx24 : r.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver))
    (hx27 : r.x27 = recPtr + 0x18#64) :
    let sp0 := rb0.sp - 1184#64
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x0ec#64)
      (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
        ptsToU64 sp0 .full 0#64 ∗
        ptsToUninit (sp0 + 8#64) 40 ∗
        ptsToU64 (sp0 + 48#64) .full bkPtr ∗
        ptsToUninit (sp0 + 56#64) 1032 ∗
        ptsToUninit sretPtr 16 ∗
        RustVecVecU8Own m.Block recPtr .full prev ∗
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
  have hst_next : prevNextStackNeed m ≤ stackNeed - 1184 := by
    have hmax_n : prevNextStackNeed m ≤ promoteMatchSubStack m := Nat.le_max_left _ _
    unfold promoteMatchStackNeed at hsn; omega
  have hv118 := hpl.no_veneers promoteMatchingSessionAtom.id 0x118
  have ho744 : (sp0 + 736#64) + 8#64 = sp0 + 744#64 := by rw [BitVec.add_assoc]; rfl
  have ho752 : (sp0 + 736#64) + 16#64 = sp0 + 752#64 := by rw [BitVec.add_assoc]; rfl
  have ho760x : (sp0 + 736#64) + 0x18#64 = sp0 + 760#64 := by rw [BitVec.add_assoc]; rfl
  have ho64 : (sp0 + 56#64) + 8#64 = sp0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  sym_open_inv [RustVecVecU8Own] as ⟨pCap, bufPtr, hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
  rw [extract_prev_slice bufPtr pCap prev hpLe]
  rw [show ptsToUninit (sp0 + 8#64) 40 =
        ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 8 ∗ ptsToUninit (sp0 + 32#64) 16 by
        rw [uninit_split sp0 8 16 48 (by decide) (by omega),
            uninit_split sp0 24 8 48 (by decide) (by omega)],
      show ptsToUninit (sp0 + 56#64) 1032 =
        ptsToUninit (sp0 + 56#64) 16 ∗ ptsToUninit (sp0 + 72#64) 8 ∗
        ptsToUninit (sp0 + 80#64) 656 ∗ ptsToUninit (sp0 + 736#64) 344 ∗
        ptsToUninit (sp0 + 1080#64) 8 by
        rw [uninit_split sp0 56 16 1088 (by decide) (by omega),
            uninit_split sp0 72 8 1088 (by decide) (by omega),
            uninit_split sp0 80 656 1088 (by decide) (by omega),
            uninit_split sp0 736 344 1088 (by decide) (by omega)]]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := recPtr, x20 := BitVec.ofNat 64 bkBs.length, x23 := sretPtr,
      x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
      x27 := recPtr + 0x18#64, x29 := sp0 + 1088#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx0 hx20 hx23 hx24 hx27 ⊢
    subst hsp_r hx29_r hx0 hx20 hx23 hx24 hx27; rfl
  rw [hr_eq]; dsimp only [P062SavedArea]; rw [← hsp0_def]
  sym_steps to 0x10c
  rw [mul24_madd_eq bufPtr (by omega)]
  sym_steps to 0x118
  have hb_sp : ∀ k : Nat, k ≤ 64 → (sp0 + BitVec.ofNat 64 k).toNat + 16 ≤ 2 ^ 64 := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [ptsTo_pair64_split (sp0 + 8#64) (recPtr + 0x18#64) bufPtr (hb_sp 8 (by decide)),
      ptsTo_pair64_split (sp0 + 32#64) (BitVec.ofNat 64 prev.length) sretPtr (hb_sp 32 (by decide)),
      ptsTo_pair64_split (sp0 + 56#64) bufPtr (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (hb_sp 56 (by decide)),
      ho64]
  have hnext_bnd : PrevNextBounded prev := by
    cases prev with
    | nil => trivial
    | cons r0 rs => exact hbnd_all.2 r0 (.head _)
  have hpa_pn : prevNextPhys prev ≤ paCur := by
    cases prev with
    | nil => simp [prevNextPhys]
    | cons r0 rs =>
      dsimp only [prevNextPhys]; dsimp only [promoteMatchLoopPhys] at hpa_in; omega
  have hsa_pn : prevNextSlots prev ≤ saCur := by
    cases prev with
    | nil => simp [prevNextSlots]
    | cons r0 rs =>
      dsimp only [prevNextSlots]; dsimp only [promoteMatchLoopSlots] at hsa_in; omega
  have hpure_nx : sp0 + 736#64 = sp0 + 736#64 ∧ sp0 + 56#64 = sp0 + 56#64 ∧
      (sp0 + 736#64).toNat + 344 ≤ 2 ^ 64 ∧ (sp0 + 56#64).toNat + 16 ≤ 2 ^ 64 ∧
      24 * prev.length < 2 ^ 63 ∧ bufPtr.toNat + 24 * prev.length ≤ 2 ^ 64 ∧
      PrevNextBounded prev ∧
      prevNextPhys prev ≤ paCur ∧
      prevNextSlots prev ≤ saCur := by
    refine ⟨rfl, rfl, ?_, hb_sp 56 (by decide), by omega, by omega, hnext_bnd, hpa_pn, hsa_pn⟩
    rw [BitVec.toNat_add, show (736#64 : BitVec 64).toNat = 736 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  sym_call (previous_session_states_next_atom_ok m codecs (sp0 + 736#64) (sp0 + 56#64)
    bufPtr .full prev paCur saCur h169_nz hpl halloc hsess hro hfmt hrt hm)
  have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨paNext, saNext, hpaN, hsaN⟩
  have hrejoin_sl :
      (RustVecU8SliceOwn m.Block bufPtr .full prev ∗
        if pCap = 0 then emp
        else ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
          m.Block bufPtr (24 * pCap)) =
      (if pCap = 0 then emp
       else RustVecU8SliceOwn m.Block bufPtr .full prev ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
         m.Block bufPtr (24 * pCap)) := by
    by_cases hc0 : pCap = 0
    · have hp0 : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc0 hp0; simp [RustVecU8SliceOwn]
    · simp [hc0]
  sep_rw [Entails.of_eq hrejoin_sl]
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by rw [BitVec.add_assoc]; rfl,
             show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by rw [BitVec.add_assoc]; rfl]
  rcases prev with _ | ⟨raw, rest⟩
  · dsimp only [PrevIterNextOutOwn]
    rw [ho744]
    sym_steps to 0x128
    sym_bind_regs rEx
    have hpack_rec :
        ((ptsToU64 recPtr .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (recPtr + 8#64) .full bufPtr ∗
            ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 ([] : List (List (BitVec 8))).length) ∗
            (if pCap = 0 then emp
             else RustVecU8SliceOwn m.Block bufPtr .full [] ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * ([] : List (List (BitVec 8))).length))
                 (24 * (pCap - ([] : List (List (BitVec 8))).length)) ∗
               m.Block bufPtr (24 * pCap))) ∗
          OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr) ⊢
        SessionRecordRawOwn m.Block recPtr .full [] curr := by
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
      rw [pure_eq_emp hrec368, emp_sepConj]
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pCap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩, emp_sepConj]
      simp only [↓reduceIte]; sep_frame
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero] at hpack_rec ⊢
    refine Reaches.mono_pre ?_
      (p062_exhausted_at_128 (r := rEx) m rb0 sretPtr recPtr bkPtr bufPtr bufPtr 0#64
        dqBk [] curr ver bkBs paNext saNext physOut slotsOut stackNeed hsp0
        (by unfold promoteMatchStackNeed at hsn; omega) hsp_sn
        hsret16 (by rw [hpm_loop]; rfl)
        (by dsimp only [prevNextPhys] at hpaN; omega)
        (by dsimp only [prevNextSlots] at hsaN; omega)
        hcode (p062SavedRegs_upd rEx hs1))
    dsimp only [P062SavedArea, sp0, List.length_nil]
    rw [show ptsToUninit (rb0.sp - 1184#64 + 744#64) 344 =
          ptsToUninit (rb0.sp - 1184#64 + 744#64) 336 ∗
          ptsToUninit (rb0.sp - 1184#64 + 1080#64) 8 from
          uninit_split (rb0.sp - 1184#64) 744 336 1088 (by decide) (by omega)]
    sep_rw [hpack_rec]; sep_frame
  · have hp_cap_ne0 : pCap ≠ 0 := by simp at hpLe; omega
    simp only [hp_cap_ne0, ↓reduceIte]
    dsimp only [prevNextPhys, prevNextSlots] at hpaN hsaN
    dsimp only [promoteMatchLoopPhys, promoteMatchLoopSlots] at hpa_in hsa_in hpa_out hsa_out
    rw [show ptsToUninit (sp0 + 80#64) 656 =
          ptsToUninit (sp0 + 80#64) 320 ∗ ptsToUninit (sp0 + 400#64) 336 from
        uninit_split sp0 80 320 736 (by decide) (by omega)]
    have hcur1 : bufPtr + 24#64 = bufPtr + BitVec.ofNat 64 (24 * (0 + 1)) := rfl
    cases hdec : decodeSessionStructureAt 100 raw with
    | none =>
      dsimp only [PrevIterNextOutOwn]
      sym_open_inv as ⟨sPtr, sBs, tail320, hsnz, hslt63, hsbnd, htail320⟩
      sym_steps to 0x170
      sym_bind_regs rStep
      have hrepack_err :
          (ptsToU64 (sp0 + 736#64) .full vecNoneNicheWord ∗
            ptsToU64 ((sp0 + 736#64) + 8#64) .full sPtr ∗
            ptsToU64 ((sp0 + 736#64) + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
            ptsTo ((sp0 + 736#64) + 24#64) .full tail320 ∗
            ptsTo sPtr .discarded sBs) ⊢
          P062StepOutOwn m.Block sp0 rStep.x28 (decodeSessionStructureAt 100 raw) := by
        rw [hdec]; dsimp only [P062StepOutOwn, PrevIterNextOutOwn]
        rw [pure_eq_emp (rfl : rStep.x28 = vecNoneNicheWord), emp_sepConj]
        refine Entails.trans ?_ (sepExists_intro (fun sp => ∃ₛ sb, ∃ₛ tl, _) sPtr)
        refine Entails.trans ?_ (sepExists_intro (fun sb => ∃ₛ tl, _) sBs)
        refine Entails.trans ?_ (sepExists_intro _ tail320)
        rw [pure_eq_emp ⟨hsnz, hslt63, hsbnd, htail320⟩, emp_sepConj]; sep_frame
      sep_rw [hrepack_err]; rw [hcur1]
      exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
        (p062_step_at_170 m codecs hmemmove hbb rb0 sretPtr recPtr bkPtr bufPtr dqBk
          pCap ver (raw :: rest) curr bkBs physOut slotsOut stackNeed hsp0 hsn hsp_sn hsret16
          hrec_nz hrec_al hrec368 hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hbk63 hbk_bnd
          hbnd_all h169_nz hpl hcode halloc hsess hro hfmt hrt hm
          rest raw 0 rStep paNext saNext rfl (by simp)
          (by omega) (by omega) (by omega) (by omega) hpm_loop
          (p062SavedRegs_upd rStep hs1) rfl rfl rfl rfl)
    | some sd =>
      dsimp only [PrevIterNextOutOwn]
      rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 736#64) .full sd, ho760x]
      sym_open_inv [RustVecU8Own] as ⟨sCap, sBuf, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
      sym_steps to 0x124; sym_branch hcmn2
      · sym_steps to 0x170
        sym_bind_regs rStep
        have hrepack_sd :
            (ptsToU64 (sp0 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
              ptsToU64 ((sp0 + 736#64) + 8#64) .full sBuf ∗
              ptsToU64 ((sp0 + 736#64) + 16#64) .full
                (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
              (if sCap = 0 then emp
               else ptsTo sBuf .full sd.localIdentityPublic ∗
                 if Dfrac.full = .full then
                   ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                     (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap
                 else emp) ∗
              SessionTail320Own m.Block (sp0 + 760#64) .full sd) ⊢
            P062StepOutOwn m.Block sp0 rStep.x28 (decodeSessionStructureAt 100 raw) := by
          rw [hdec]; dsimp only [P062StepOutOwn]; rw [ho744, ho752]
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) sCap)
          refine Entails.trans ?_ (sepExists_intro _ sBuf)
          rw [pure_eq_emp ⟨rfl, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩, emp_sepConj]; sep_frame
        sep_rw [hrepack_sd]; rw [hcur1]
        exact Reaches.mono_pre (by dsimp only [P062SavedArea, sp0]; sep_frame)
          (p062_step_at_170 m codecs hmemmove hbb rb0 sretPtr recPtr bkPtr bufPtr dqBk
            pCap ver (raw :: rest) curr bkBs physOut slotsOut stackNeed hsp0 hsn hsp_sn hsret16
            hrec_nz hrec_al hrec368 hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hbk63 hbk_bnd
            hbnd_all h169_nz hpl hcode halloc hsess hro hfmt hrt hm
            rest raw 0 rStep paNext saNext rfl (by simp)
            (by omega) (by omega) (by omega) (by omega) hpm_loop
            (p062SavedRegs_upd rStep hs1) rfl rfl rfl rfl)
      · exfalso
        have hfalse := ofNat64_add_two_ne_zero hs63
        simp only [bne_eq_false_iff_eq] at hcmn2
        rw [hcmn2] at hfalse; simp at hfalse

set_option maxHeartbeats 400000 in
/-- Top-level `0-sorry` atom contract for `P062` `SessionRecord::promote_matching_session` (`201` insns),
parameterized over `physNeed`, `slotsNeed`, `stackNeed` with `AbiSpec` `100%` `rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`. -/
theorem session_record_promote_matching_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
    (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
    (hsn : promoteMatchStackNeed m ≤ stackNeed)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteMatchingSessionAtom.id) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionRecordPromoteMatchingSpec]
  refine reaches_pure_4th
    fun ⟨hx8, hx0, hx1, hx2, hx3, _hver63, hbk63, _hsret_al, hsret16, hbk_bnd, hpa_in, hsa_in⟩ => ?_
  dsimp only [SessionRecordRawOwn]
  sym_open_inv as ⟨hrec368⟩
  sep_rw [stackBelow_peek rb0.sp stackNeed]
  sym_open_inv as ⟨hsp_sn⟩
  have h1184 : 1184 ≤ stackNeed := by unfold promoteMatchStackNeed at hsn; omega
  have h1200 : 1184 + 16 ≤ stackNeed := by
    have h1 : 16 ≤ prevNextStackNeed m := by unfold prevNextStackNeed; omega
    have h2 : prevNextStackNeed m ≤ promoteMatchSubStack m := Nat.le_max_left _ _
    unfold promoteMatchStackNeed at hsn; omega
  sym_stack_alloc 1184
  obtain ⟨_hsp_al, hf1184⟩ := p062_sp_facts (subStack := stackNeed - 1184) hsp0 (by omega)
  have hsp_sub : rb0.sp - 96#64 - 1088#64 = rb0.sp - 1184#64 := by clear *- ; bv_omega
  have hsp96 : rb0.sp - 96#64 = rb0.sp - 1184#64 + 1088#64 := by clear *- ; bv_omega
  -- Step `+0x000..+0x020` first so `stp ... [sp, #-96]!` splits `ptsToUninit (rb0.sp - 1184#64) 1184` automatically:
  sym_steps to 0x020
  rw [hx8, hx0, hx1, hx2, hx3]
  simp only [hsp_sub]
  rw [show ptsToUninit (rb0.sp - 1184#64) 1088 =
        ptsToUninit (rb0.sp - 1184#64) 8 ∗
        ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
        ptsToUninit (rb0.sp - 1184#64 + 48#64) 8 ∗
        ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032 by
      rw [ptsToUninit_add (addr := rb0.sp - 1184#64) (m := 8) (n := 1080) (by omega),
          uninit_split (rb0.sp - 1184#64) 8 40 1088 (by decide) (by omega),
          uninit_split (rb0.sp - 1184#64) 48 8 1088 (by decide) (by omega)]]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]
    sym_open_inv as ⟨tail336, hnone344, htail336⟩
    sym_steps to 0x0ec
    sym_bind_regs rEc
    have hs0 : P062SavedRegs rb0 rEc :=
      ⟨rfl, by dsimp only [rEc]; exact hsp96, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hrepack_none :
        (ptsToU64 (recPtr + 0x18#64) .full vecNoneNicheWord ∗
          ptsTo ((recPtr + 0x18#64) + 8#64) .full tail336) ⊢
        OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full none := by
      dsimp only [OptSessionStructureOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail336)
      rw [pure_eq_emp ⟨hnone344, htail336⟩, emp_sepConj]; sep_frame
    sep_rw [hrepack_none]
    exact Reaches.mono_pre
      (by dsimp only [P062SavedArea]; simp only [hsp96, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
      (p062_start_iter_at_0ec (r := rEc) m codecs hmemmove hbb rb0
        sretPtr recPtr bkPtr dqBk ver prev none bkBs
        physAvail slotsAvail (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed
        hsp0 hsn hsp_sn hsret16 hrec_nz hrec_al hrec368 hbk63 hbk_bnd hbnd_all
        (by omega) (by omega) (by omega) (by omega) rfl
        h169_nz hpl hcode halloc hsess hro hfmt hrt hm hs0 rfl rfl rfl (by dsimp only [rEc]; simp) rfl)
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd]
    sym_open_inv [RustVecU8Own] as ⟨cCap, cBuf, hc344, hc24, hcLe, hc63, hcNe, hcBnd⟩
    sym_steps to 0x040; sym_branch hcmn1
    · exfalso; rw [ofNat64_add_one_ne_zero hc63] at hcmn1; cases hcmn1
    · sym_bind_regs rChk
      have hs0 : P062SavedRegs rb0 rChk :=
        ⟨rfl, by dsimp only [rChk]; exact hsp96, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      have hrepack_sd :
          (ptsToU64 (recPtr + 0x18#64) .full (BitVec.ofNat 64 cCap) ∗
            ptsToU64 ((recPtr + 0x18#64) + 8#64) .full cBuf ∗
            ptsToU64 ((recPtr + 0x18#64) + 16#64) .full
              (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
            (if cCap = 0 then emp
             else ptsTo cBuf .full sd.localIdentityPublic ∗
               if Dfrac.full = .full then
                 ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                   (cCap - sd.localIdentityPublic.length) ∗ m.Block cBuf cCap
               else emp) ∗
            SessionTail320Own m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd) ⊢
          SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd := by
        rw [sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd]
        have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := recPtr + 0x18#64)
          (bufPtr := cBuf) (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic)
          ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩
        simp only [↓reduceIte] at hp_li ⊢
        sep_rw [hp_li]; rw [pure_eq_emp hc344, emp_sepConj]; sep_frame
      sep_rw [hrepack_sd]
      refine Reaches.mono_pre
        (by dsimp only [P062SavedArea]; simp only [hsp96, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
        (p062_curr_check_at_044 (r := rChk) m rb0 sretPtr recPtr bkPtr dqBk prev sd ver bkBs
          physAvail slotsAvail (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed
          hsp0 h1200 hsp_sn hsret16 hrec368 hbk63 hbk_bnd (by omega) (by omega)
          hpl hcode hbb hs0 rfl rfl rfl (by dsimp only [rChk]; simp) rfl
          fun rEc hsEc h0E h20E h23E h24E h27E hsm_f => ?_)
      have hpm_loop : promoteMatch prev (some sd) ver bkBs =
          promoteMatchingLoop prev (some sd) ver bkBs 0 prev := by
        dsimp only [promoteMatch]; rw [hsm_f]; rfl
      exact p062_start_iter_at_0ec (r := rEc) m codecs hmemmove hbb rb0
        sretPtr recPtr bkPtr dqBk ver prev (some sd) bkBs
        physAvail slotsAvail (physAvail - physNeed) (slotsAvail - slotsNeed) stackNeed
        hsp0 hsn hsp_sn hsret16 hrec_nz hrec_al hrec368 hbk63 hbk_bnd hbnd_all
        (by omega) (by omega) (by omega) (by omega) hpm_loop
        h169_nz hpl hcode halloc hsess hro hfmt hrt hm hsEc h0E h20E h23E h24E h27E

/-- Symbol-addressed `0-sorry` contract for `P062` (`pl.symAddr sessionRecordPromoteMatchingSym`),
with `AbiSpec` `100%` `rfl`-identical to `Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`. -/
theorem session_record_promote_matching_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
    (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
    (hsn : promoteMatchStackNeed m ≤ stackNeed)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteMatchingSym; rw [hpl.sym_33]
  exact session_record_promote_matching_atom_ok m codecs hmemmove hbb sretPtr recPtr bkPtr dqBk
    prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_all hpn hsln hsn h169_nz hpl halloc hsess hro hfmt hrt hm

end LibsignalBinary.Proofs.Protocol.SessionRecord5
