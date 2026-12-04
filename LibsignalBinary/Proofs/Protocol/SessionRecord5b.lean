/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a

/-!
# `SessionRecord::promote_matching_session` Match Dispatch (`P062`, `Protocol.SessionRecord5b`)

Proves `p062_curr_check_at_044` (`+0x044..+0x0ec`, checking `current_session`) and
`p062_prev_check_at_1c4` (`+0x1c4..+0x228` + `+0x140..+0x150`/`+0x238`, checking each
decoded archived `SessionStructure`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  CodeAtomLoaded ptsToUninit_add
  sepConj_assoc emp_sepConj
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp pack_rustVecU8Src)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any uninit_split ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (ct_bb_ite list_beq_symm)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  promoteMatchingSessionAtom effectiveSessionVersion sessionMatches promoteMatch
  PromoteMatchingResultOwn
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  P062SavedRegs p062SavedRegs_upd p062SavedRegs_call
  P062SavedArea P062OutBody P062Post p062_sp_facts
  pack_promoteMatchingResult_bool p062_epilogue_at_2e4
  sessionTail320_focus_abk_ver effVer_ne_of_branch effVer_eq_of_branch
  p062_curr_ct_loop_at_080 p062_prev_ct_loop_at_208
)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. `current_session` Match Check (`+0x044..+0x0ec`) -/

set_option maxHeartbeats 400000 in
/-- Checks `sessionMatches ver bkBs sd` on `current_session = some sd` at `+0x044..+0x0ec`:
returns `Ok(true)` via `+0x2e4` on match, or reaches `+0x0ec` with `SessionStructureOwn`
intact when `sessionMatches ver bkBs sd = false`. -/
theorem p062_curr_check_at_044 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (paCur saCur physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsn : 1184 + 16 ≤ stackNeed) (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64) (hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64)
    (hbk63 : bkBs.length < 2 ^ 63) (hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hs : P062SavedRegs rb0 r)
    (hx0 : r.x0 = recPtr) (hx20 : r.x20 = BitVec.ofNat 64 bkBs.length)
    (hx23 : r.x23 = sretPtr) (hx24 : r.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver))
    (hx27 : r.x27 = recPtr + 0x18#64)
    (hk_ec : ∀ rEc : MachineRegs, P062SavedRegs rb0 rEc →
      rEc.x0 = recPtr → rEc.x20 = BitVec.ofNat 64 bkBs.length →
      rEc.x23 = sretPtr → rEc.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) →
      rEc.x27 = recPtr + 0x18#64 →
      sessionMatches ver bkBs sd = false →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x0ec#64)
        (ctx ∗ regsOwn rEc ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
          ptsToU64 (rb0.sp - 1184#64) .full 0#64 ∗
          ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032 ∗
          ptsToUninit sretPtr 16 ∗
          RustVecVecU8Own m.Block recPtr .full prev ∗
          SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗
          m.Heap paCur saCur)
        (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev (some sd) ver bkBs physOut slotsOut stackNeed)) :
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x044#64)
      (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
        ptsToU64 (rb0.sp - 1184#64) .full 0#64 ∗
        ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
        ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
        ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032 ∗
        ptsToUninit sretPtr 16 ∗
        RustVecVecU8Own m.Block recPtr .full prev ∗
        SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd ∗
        ptsTo bkPtr dqBk bkBs ∗
        m.Heap paCur saCur)
      (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev (some sd) ver bkBs physOut slotsOut stackNeed) := by
  obtain ⟨hsp_al, hf1184⟩ := p062_sp_facts (subStack := stackNeed - 1184) hsp0 (by omega)
  have hst16 : 16 ≤ stackNeed - 1184 := by omega
  have hv0b0 := hpl.no_veneers promoteMatchingSessionAtom.id 0x0b0
  have hv0dc := hpl.no_veneers promoteMatchingSessionAtom.id 0x0dc
  -- Shared `+0x0c0..+0x0cc -> +0x2e4` match-return helper:
  have hmatch_0c0 : ∀ (rM : MachineRegs), P062SavedRegs rb0 rM →
      rM.x23 = sretPtr → sessionMatches ver bkBs sd = true →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x0c0#64)
        (ctx ∗ regsOwn rM ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
          ptsToU64 (rb0.sp - 1184#64) .full 0#64 ∗
          ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032 ∗
          ptsToUninit sretPtr 16 ∗
          RustVecVecU8Own m.Block recPtr .full prev ∗
          SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗
          m.Heap paCur saCur)
        (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev (some sd) ver bkBs physOut slotsOut stackNeed) := by
    intro rM hsM hx23M hsm
    have hspM := hsM.1; have hx29M := hsM.2.1
    have hrM_eq : rM = { rM with
        x23 := sretPtr, x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
      cases rM; dsimp only at hspM hx29M hx23M; subst hspM hx29M hx23M; rfl
    rw [hrM_eq]; dsimp only [P062SavedArea]
    rw [show ptsToUninit sretPtr 16 =
          ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 by
          rw [ptsToUninit_add (addr := sretPtr) (m := 9) (n := 7) (by omega),
              ptsToUninit_add (addr := sretPtr) (m := 8) (n := 1) (by omega), sepConj_assoc]]
    refine reaches_materialize_any (sretPtr + 9#64) 7 (by sep_frame; exact Entails.rfl)
      fun pad7 hpad7 => ?_
    sym_steps to 0x2e4; sym_bind_regs rEnd
    refine reaches_forget_any (rb0.sp - 1184#64) (leBytes64 0#64) 8 (by simp [leBytes64])
      (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb0.sp - 1184#64 + 48#64) (leBytes64 bkPtr) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    have hu1088 : (ptsToUninit (rb0.sp - 1184#64) 8 ∗ ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
        ptsToUninit (rb0.sp - 1184#64 + 48#64) 8 ∗ ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032) =
        ptsToUninit (rb0.sp - 1184#64) 1088 := by
      symm
      rw [ptsToUninit_add (addr := rb0.sp - 1184#64) (m := 8) (n := 1080) (by omega),
          uninit_split (rb0.sp - 1184#64) 8 40 1088 (by decide) (by omega),
          uninit_split (rb0.sp - 1184#64) 48 8 1088 (by decide) (by omega)]
    have hpack_rec : (RustVecVecU8Own m.Block recPtr .full prev ∗
        SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd) ⊢
        SessionRecordRawOwn m.Block recPtr .full prev (some sd) := by
      dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
      rw [pure_eq_emp hrec368, emp_sepConj]; exact Entails.rfl
    have hpack_res := pack_promoteMatchingResult_bool sretPtr true pad7 hsret16 hpad7
    try simp only [↓reduceIte] at hpack_res
    have hpm_eq : promoteMatch prev (some sd) ver bkBs = some (true, prev, some sd) := by
      dsimp only [promoteMatch]; rw [hsm]; rfl
    have hout : (PromoteMatchingResultOwn sretPtr (some true) ∗
        SessionRecordRawOwn m.Block recPtr .full prev (some sd)) ⊢
        P062OutBody m sretPtr recPtr prev (some sd) ver bkBs := by
      unfold P062OutBody; rw [hpm_eq]; exact Entails.rfl
    refine Reaches.mono_pre ?_
      (p062_epilogue_at_2e4 (r := rEnd) m rb0 sretPtr recPtr bkPtr dqBk prev (some sd)
        ver bkBs paCur saCur physOut slotsOut stackNeed hsp0 (by omega) hsp_sn hpa_out hsa_out
        hcode (p062SavedRegs_upd rEnd hsM))
    dsimp only [P062SavedArea]
    sep_rw [Entails.of_eq hu1088]; sep_rw [hpack_rec]; sep_rw [hpack_res]; sep_rw [hout]; sep_frame
  -- Shared `+0x0ac..+0x0bc` black_box check helper:
  have hjoin_0ac : ∀ (rJ : MachineRegs) (acc : Bool), P062SavedRegs rb0 rJ →
      rJ.x20 = BitVec.ofNat 64 bkBs.length → rJ.x23 = sretPtr →
      rJ.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) →
      rJ.x25 = (if acc then 1#64 else 0#64) →
      rJ.x26 = recPtr → rJ.x27 = recPtr + 0x18#64 →
      (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = true →
      acc = (sd.aliceBaseKey == bkBs) →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x0ac#64)
        (ctx ∗ regsOwn rJ ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
          ptsToU64 (rb0.sp - 1184#64) .full 0#64 ∗
          ptsToUninit (rb0.sp - 1184#64 + 8#64) 40 ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          ptsToUninit (rb0.sp - 1184#64 + 56#64) 1032 ∗
          ptsToUninit sretPtr 16 ∗
          RustVecVecU8Own m.Block recPtr .full prev ∗
          SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗
          m.Heap paCur saCur)
        (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev (some sd) ver bkBs physOut slotsOut stackNeed) := by
    intro rJ acc hsJ hx20J hx23J hx24J hx25J hx26J hx27J hver_eq hacc_eq
    have hspJ := hsJ.1; have hx29J := hsJ.2.1
    have hrJ_eq : rJ = { rJ with
        x20 := BitVec.ofNat 64 bkBs.length, x23 := sretPtr,
        x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
        x25 := (if acc then 1#64 else 0#64), x26 := recPtr, x27 := recPtr + 0x18#64,
        x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
      cases rJ; dsimp only at hspJ hx29J hx20J hx23J hx24J hx25J hx26J hx27J
      subst hspJ hx29J hx20J hx23J hx24J hx25J hx26J hx27J; rfl
    rw [hrJ_eq]; dsimp only [P062SavedArea]
    sym_steps to 0x0b0
    sym_call hbb
    have hsJ1 := p062SavedRegs_call hsJ ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret⟩
    cases acc with
    | false =>
      have hret0 : rb_ret.x0 = 0#64 := by simpa using hret
      rw [hret0]
      sym_steps to 0x0ec
      sym_bind_regs rEc
      have hsm : sessionMatches ver bkBs sd = false := by
        unfold sessionMatches; rw [hver_eq, ← hacc_eq]; rfl
      exact Reaches.mono_pre (by dsimp only [P062SavedArea]; sep_frame)
        (hk_ec rEc (p062SavedRegs_upd rEc hsJ1) rfl rfl rfl rfl rfl hsm)
    | true =>
      have hret1 : rb_ret.x0 = 1#64 := by simpa using hret
      rw [hret1]
      sym_steps to 0x0c0
      sym_bind_regs rM
      have hsm : sessionMatches ver bkBs sd = true := by
        unfold sessionMatches; rw [hver_eq, ← hacc_eq]; rfl
      exact Reaches.mono_pre (by dsimp only [P062SavedArea]; sep_frame)
        (hmatch_0c0 rM (p062SavedRegs_upd rM hsJ1) rfl hsm)
  -- Open `(aliceBaseKey, sessionVersion)` inside `SessionStructureOwn (recPtr + 24)`:
  rw [sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd,
      sessionTail320_focus_abk_ver m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv [RustVecU8Own] as ⟨liCap, liBuf, abkCap, abkBuf, hsd344,
    hliHdr, hliLe, hli63, hliNe, hliBnd, habkHdr, habkLe, habk63, habkNe, habkBnd⟩
  have hrepack_sd :
      (ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 liCap) ∗
        ptsToU64 (recPtr + 32#64) .full liBuf ∗
        ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if liCap = 0 then emp
         else ptsTo liBuf .full sd.localIdentityPublic ∗
           if Dfrac.full = .full then
             ptsToUninit (liBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
               (liCap - sd.localIdentityPublic.length) ∗ m.Block liBuf liCap
           else emp) ∗
        ptsToU64 (recPtr + 120#64) .full (BitVec.ofNat 64 abkCap) ∗
        ptsToU64 (recPtr + 128#64) .full abkBuf ∗
        ptsToU64 (recPtr + 136#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        (if abkCap = 0 then emp
         else ptsTo abkBuf .full sd.aliceBaseKey ∗
           if Dfrac.full = .full then
             ptsToUninit (abkBuf + BitVec.ofNat 64 sd.aliceBaseKey.length)
               (abkCap - sd.aliceBaseKey.length) ∗ m.Block abkBuf abkCap
           else emp) ∗
        ptsToU32 (recPtr + 352#64) .full sd.sessionVersion ∗
        SessionRecord5a.SessionTailRestOwn m.Block (recPtr + 48#64) .full sd) ⊢
      SessionStructureOwn m.Block (recPtr + 0x18#64) .full sd := by
    have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := recPtr + 24#64) (bufPtr := liBuf)
      (dq := .full) (cap := liCap) (bs := sd.localIdentityPublic)
      ⟨hliHdr, hliLe, hli63, hliNe, hliBnd⟩
    have hp_abk := pack_rustVecU8Src (block := m.Block) (ptr := recPtr + 120#64) (bufPtr := abkBuf)
      (dq := .full) (cap := abkCap) (bs := sd.aliceBaseKey)
      ⟨habkHdr, habkLe, habk63, habkNe, habkBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at hp_li hp_abk ⊢
    sep_rw [hp_li]; sep_rw [hp_abk]
    rw [sessionStructure_eq_head_tail320 m.Block (recPtr + 0x18#64) .full sd,
        sessionTail320_focus_abk_ver m.Block ((recPtr + 0x18#64) + 0x18#64) .full sd]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp hsd344, emp_sepConj]; sep_frame
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := recPtr, x20 := BitVec.ofNat 64 bkBs.length, x23 := sretPtr,
      x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver), x27 := recPtr + 0x18#64,
      x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx0 hx20 hx23 hx24 hx27
    subst hsp_r hx29_r hx0 hx20 hx23 hx24 hx27; rfl
  rw [hr_eq]; dsimp only [P062SavedArea]
  sym_steps to 0x058; sym_branch hver_br
  · -- Effective session version mismatch -> `+0x0ec`:
    have hver_f := effVer_ne_of_branch (by simpa using hver_br)
    have hsm : sessionMatches ver bkBs sd = false := by unfold sessionMatches; rw [hver_f]; rfl
    sym_bind_regs rEc
    refine Reaches.mono_pre ?_
      (hk_ec rEc (p062SavedRegs_upd rEc hs) rfl rfl rfl rfl rfl hsm)
    dsimp only [P062SavedArea]; sep_rw [hrepack_sd]; sep_frame
  · have hver_t := effVer_eq_of_branch (by simpa using hver_br)
    sym_steps to 0x064; sym_branch hlen_br
    · -- `bkBs.length ≠ sd.aliceBaseKey.length` -> `+0x0a4..+0x0ac` with `acc = false`:
      have hlen_ne : sd.aliceBaseKey.length ≠ bkBs.length := by
        intro heq; rw [heq] at hlen_br; simp at hlen_br
      have habk_f : (sd.aliceBaseKey == bkBs) = false :=
        beq_eq_false_iff_ne.mpr fun heq => hlen_ne (congrArg List.length heq)
      sym_steps to 0x0ac; sym_bind_regs rJ
      refine Reaches.mono_pre ?_
        (hjoin_0ac rJ false (p062SavedRegs_upd rJ hs) rfl rfl rfl rfl rfl rfl hver_t habk_f.symm)
      dsimp only [P062SavedArea]; sep_rw [hrepack_sd]; sep_frame
    · have hlen_eq : sd.aliceBaseKey.length = bkBs.length := by
        have heq_bv : BitVec.ofNat 64 bkBs.length = BitVec.ofNat 64 sd.aliceBaseKey.length := by
          clear *- hlen_br; simp at hlen_br; exact hlen_br
        have h1 := congrArg BitVec.toNat heq_bv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1.symm
      sym_branch hcbz_len
      · -- Both empty (`bkBs = []`, `sd.aliceBaseKey = []`) -> `+0x0d0..+0x0e8 -> +0x0c0`:
        have hbk0 : bkBs.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz_len)
        have hbk_nil : bkBs = [] := List.eq_nil_of_length_eq_zero hbk0
        have habk_nil : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        sym_steps to 0x0dc
        sym_call hbb
        have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨hret⟩
        have hret1 : rb_ret.x0 = 1#64 := hret
        rw [hret1]
        sym_steps to 0x0c0
        sym_bind_regs rM
        have hsm : sessionMatches ver bkBs sd = true := by
          unfold sessionMatches; rw [hver_t, hbk_nil, habk_nil]; rfl
        refine Reaches.mono_pre ?_
          (hmatch_0c0 rM (p062SavedRegs_upd rM hs1) rfl hsm)
        dsimp only [P062SavedArea]; sep_rw [hrepack_sd]; sep_frame
      · -- Non-empty equal length -> `+0x06c..+0x080`, run `p062_curr_ct_loop_at_080`:
        have hbk_pos : 0 < bkBs.length := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; simp [h0] at hcbz_len
        have hbk_ne : bkBs ≠ [] := List.ne_nil_of_length_pos hbk_pos
        have habk_cap_ne : abkCap ≠ 0 := by omega
        simp only [habk_cap_ne, ↓reduceIte]
        sym_steps to 0x080; sym_bind_regs rLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (p062_curr_ct_loop_at_080 dqBk rb0 (stackNeed - 1184) hpl hcode hbb hsp_al hst16
            bkBs sd.aliceBaseKey bkPtr abkBuf true rLoop hbk_ne hlen_eq (by omega) hbk_bnd
            (by omega) (p062SavedRegs_upd rLoop hs) rfl rfl rfl rfl) ?_
        sym_open_inv as ⟨rJ, hsJ, h20J, h23J, h24J, h25J, h26J, h27J⟩
        have habk_sym : (true && (bkBs == sd.aliceBaseKey)) = (sd.aliceBaseKey == bkBs) := by
          rw [Bool.true_and, list_beq_symm]
        refine Reaches.mono_pre ?_
          (hjoin_0ac rJ (true && (bkBs == sd.aliceBaseKey)) hsJ h20J h23J h24J h25J h26J h27J
            hver_t habk_sym)
        dsimp only [P062SavedArea]
        have hrepack_ne := hrepack_sd
        simp only [habk_cap_ne, ↓reduceIte] at hrepack_ne
        sep_rw [hrepack_ne]; sep_frame

/-! ## 2. Archived-Candidate Match Check (`+0x1c4..+0x228 -> +0x140..+0x150` / `+0x238`) -/

set_option maxHeartbeats 400000 in
/-- Checks `sessionMatches ver bkBs sd` on an archived candidate at `sp0 + 736` (`+0x1c4`):
reaches `+0x150` (`hk_no`, with `SessionStructureOwn` packed for `drop_glue`) when `false`,
or reaches `+0x238` (`hk_yes`, preserving `sCap` in `x28` and `[sp0 + 736..+1080]`) when `true`. -/
theorem p062_prev_check_at_1c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (bkPtr sBuf : BitVec 64) (dqBk : Dfrac)
    (sCap idx ver : Nat) (sd : ProtoSessionData) (bkBs : List (BitVec 8))
    (stCap : Nat) (restFrame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 1184#64).toNat % 16 = 0)
    (hf1184 : (rb0.sp - 1184#64).toNat + 1184 ≤ 2 ^ 64)
    (hst16 : 16 ≤ stCap)
    (hbk63 : bkBs.length < 2 ^ 63) (hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hs : P062SavedRegs rb0 r)
    (hx20 : r.x20 = BitVec.ofNat 64 bkBs.length)
    (hx21 : r.x21 = sBuf)
    (hx23 : r.x23 = 2#64)
    (hx24 : r.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver))
    (hx25 : r.x25 = rb0.sp - 1184#64 + 736#64)
    (hx26 : r.x26 = BitVec.ofNat 64 idx)
    (hx27 : r.x27 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx28 : r.x28 = BitVec.ofNat 64 sCap)
    (hk_no : ∀ rNo : MachineRegs, P062SavedRegs rb0 rNo →
      rNo.x20 = BitVec.ofNat 64 bkBs.length → rNo.x23 = 2#64 →
      rNo.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) →
      rNo.x25 = rb0.sp - 1184#64 + 736#64 →
      sessionMatches ver bkBs sd = false →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x150#64)
        (ctx ∗ regsOwn rNo ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          SessionStructureOwn m.Block (rb0.sp - 1184#64 + 736#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗ restFrame)
        post)
    (hk_yes : ∀ rYes : MachineRegs, P062SavedRegs rb0 rYes →
      rYes.x25 = rb0.sp - 1184#64 + 736#64 →
      rYes.x26 = BitVec.ofNat 64 idx →
      rYes.x28 = BitVec.ofNat 64 sCap →
      sessionMatches ver bkBs sd = true →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x238#64)
        (ctx ∗ regsOwn rYes ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          ptsToU64 (rb0.sp - 1184#64 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (rb0.sp - 1184#64 + 744#64) .full sBuf ∗
          ptsToU64 (rb0.sp - 1184#64 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          (if sCap = 0 then emp
           else ptsTo sBuf .full sd.localIdentityPublic ∗
             if Dfrac.full = .full then
               ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                 (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap
             else emp) ∗
          SessionTail320Own m.Block (rb0.sp - 1184#64 + 760#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗ restFrame)
        post) :
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x1c4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
        ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
        ptsToU64 (rb0.sp - 1184#64 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (rb0.sp - 1184#64 + 744#64) .full sBuf ∗
        ptsToU64 (rb0.sp - 1184#64 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if sCap = 0 then emp
         else ptsTo sBuf .full sd.localIdentityPublic ∗
           if Dfrac.full = .full then
             ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
               (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap
           else emp) ∗
        SessionTail320Own m.Block (rb0.sp - 1184#64 + 760#64) .full sd ∗
        ptsTo bkPtr dqBk bkBs ∗ restFrame)
      post := by
  simp only [↓reduceIte] at hk_yes ⊢
  have hv144 := hpl.no_veneers promoteMatchingSessionAtom.id 0x144
  have hsd344 : (rb0.sp - 1184#64 + 736#64).toNat + 344 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (736#64 : BitVec 64).toNat = 736 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hpack_ss :
      (ptsToU64 (rb0.sp - 1184#64 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (rb0.sp - 1184#64 + 744#64) .full sBuf ∗
        ptsToU64 (rb0.sp - 1184#64 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        (if sCap = 0 then emp
         else ptsTo sBuf .full sd.localIdentityPublic ∗
           ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
             (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap) ∗
        SessionTail320Own m.Block (rb0.sp - 1184#64 + 760#64) .full sd) ⊢
      SessionStructureOwn m.Block (rb0.sp - 1184#64 + 736#64) .full sd := by
    have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := rb0.sp - 1184#64 + 736#64)
      (bufPtr := sBuf) (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic)
      ⟨by omega, hsLe, hs63, hsNe, hsBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at hp_li ⊢
    sep_rw [hp_li]
    rw [sessionStructure_eq_head_tail320 m.Block (rb0.sp - 1184#64 + 736#64) .full sd]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp hsd344, emp_sepConj]; sep_frame
  -- Shared `+0x140..+0x14c` black_box check helper:
  have hjoin_140 : ∀ (rJ : MachineRegs) (acc : Bool), P062SavedRegs rb0 rJ →
      rJ.x20 = BitVec.ofNat 64 bkBs.length → rJ.x23 = 2#64 →
      rJ.x24 = BitVec.zeroExtend 64 (BitVec.ofNat 32 ver) →
      rJ.x25 = rb0.sp - 1184#64 + 736#64 → rJ.x26 = BitVec.ofNat 64 idx →
      rJ.x27 = (if acc then 1#64 else 0#64) → rJ.x28 = BitVec.ofNat 64 sCap →
      (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = true →
      acc = (sd.aliceBaseKey == bkBs) →
      Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x140#64)
        (ctx ∗ regsOwn rJ ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsToU64 (rb0.sp - 1184#64 + 48#64) .full bkPtr ∗
          ptsToU64 (rb0.sp - 1184#64 + 736#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (rb0.sp - 1184#64 + 744#64) .full sBuf ∗
          ptsToU64 (rb0.sp - 1184#64 + 752#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          (if sCap = 0 then emp
           else ptsTo sBuf .full sd.localIdentityPublic ∗
             ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
               (sCap - sd.localIdentityPublic.length) ∗ m.Block sBuf sCap) ∗
          SessionTail320Own m.Block (rb0.sp - 1184#64 + 760#64) .full sd ∗
          ptsTo bkPtr dqBk bkBs ∗ restFrame)
        post := by
    intro rJ acc hsJ h20J h23J h24J h25J h26J h27J h28J hver_t hacc_eq
    have hspJ := hsJ.1; have hx29J := hsJ.2.1
    have hrJ_eq : rJ = { rJ with
        x20 := BitVec.ofNat 64 bkBs.length, x23 := 2#64,
        x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
        x25 := rb0.sp - 1184#64 + 736#64, x26 := BitVec.ofNat 64 idx,
        x27 := (if acc then 1#64 else 0#64), x28 := BitVec.ofNat 64 sCap,
        x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
      cases rJ; dsimp only at hspJ hx29J h20J h23J h24J h25J h26J h27J h28J
      subst hspJ hx29J h20J h23J h24J h25J h26J h27J h28J; rfl
    rw [hrJ_eq]
    sym_steps to 0x144
    sym_call hbb
    have hsJ1 := p062SavedRegs_call hsJ ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret⟩
    cases acc with
    | false =>
      have hret0 : rb_ret.x0 = 0#64 := by simpa using hret
      rw [hret0]
      sym_steps to 0x150
      sym_bind_regs rNo
      have hsm : sessionMatches ver bkBs sd = false := by
        unfold sessionMatches; rw [hver_t, ← hacc_eq]; rfl
      refine Reaches.mono_pre ?_
        (hk_no rNo (p062SavedRegs_upd rNo hsJ1) rfl rfl rfl rfl hsm)
      sep_rw [hpack_ss]; sep_frame
    | true =>
      have hret1 : rb_ret.x0 = 1#64 := by simpa using hret
      rw [hret1]
      sym_steps to 0x238
      sym_bind_regs rYes
      have hsm : sessionMatches ver bkBs sd = true := by
        unfold sessionMatches; rw [hver_t, ← hacc_eq]; rfl
      exact Reaches.mono_pre (by sep_frame)
        (hk_yes rYes (p062SavedRegs_upd rYes hsJ1) rfl rfl rfl hsm)
  -- Focus `(aliceBaseKey, sessionVersion)` inside `SessionTail320Own (sp0 + 760)`:
  rw [sessionTail320_focus_abk_ver m.Block (rb0.sp - 1184#64 + 760#64) .full sd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv [RustVecU8Own] as ⟨abkCap, abkBuf, habkHdr, habkLe, habk63, habkNe, habkBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  have hrepack_tail :
      (ptsToU64 (rb0.sp - 1184#64 + 832#64) .full (BitVec.ofNat 64 abkCap) ∗
        ptsToU64 (rb0.sp - 1184#64 + 840#64) .full abkBuf ∗
        ptsToU64 (rb0.sp - 1184#64 + 848#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
        (if abkCap = 0 then emp
         else ptsTo abkBuf .full sd.aliceBaseKey ∗
           ptsToUninit (abkBuf + BitVec.ofNat 64 sd.aliceBaseKey.length)
             (abkCap - sd.aliceBaseKey.length) ∗ m.Block abkBuf abkCap) ∗
        Carbon.ptsToU32 (rb0.sp - 1184#64 + 1064#64) .full sd.sessionVersion ∗
        SessionRecord5a.SessionTailRestOwn m.Block (rb0.sp - 1184#64 + 760#64) .full sd) ⊢
      SessionTail320Own m.Block (rb0.sp - 1184#64 + 760#64) .full sd := by
    have hp_abk := pack_rustVecU8Src (block := m.Block) (ptr := rb0.sp - 1184#64 + 832#64)
      (bufPtr := abkBuf) (dq := .full) (cap := abkCap) (bs := sd.aliceBaseKey)
      ⟨habkHdr, habkLe, habk63, habkNe, habkBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at hp_abk ⊢
    sep_rw [hp_abk]
    rw [sessionTail320_focus_abk_ver m.Block (rb0.sp - 1184#64 + 760#64) .full sd]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := BitVec.ofNat 64 bkBs.length, x21 := sBuf, x23 := 2#64,
      x24 := BitVec.zeroExtend 64 (BitVec.ofNat 32 ver),
      x25 := rb0.sp - 1184#64 + 736#64, x26 := BitVec.ofNat 64 idx,
      x27 := BitVec.ofNat 64 sd.localIdentityPublic.length,
      x28 := BitVec.ofNat 64 sCap,
      x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
    subst hsp_r hx29_r hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28; rfl
  rw [hr_eq]
  sym_steps to 0x1e0; sym_branch hver_br
  · have hver_f := effVer_ne_of_branch (by simpa using hver_br)
    have hsm : sessionMatches ver bkBs sd = false := by unfold sessionMatches; rw [hver_f]; rfl
    sym_bind_regs rNo
    refine Reaches.mono_pre ?_
      (hk_no rNo (p062SavedRegs_upd rNo hs) rfl rfl rfl rfl hsm)
    sep_rw [hrepack_tail]; sep_rw [hpack_ss]; sep_frame
  · have hver_t := effVer_eq_of_branch (by simpa using hver_br)
    sym_steps to 0x1f0; sym_branch hlen_br
    · -- Length mismatch -> `+0x140` with `w27 = 0`:
      have hlen_ne : sd.aliceBaseKey.length ≠ bkBs.length := by
        intro heq; rw [heq] at hlen_br; simp at hlen_br
      have habk_f : (sd.aliceBaseKey == bkBs) = false :=
        beq_eq_false_iff_ne.mpr fun heq => hlen_ne (congrArg List.length heq)
      sym_bind_regs rJ
      refine Reaches.mono_pre ?_
        (hjoin_140 rJ false (p062SavedRegs_upd rJ hs) rfl rfl rfl rfl rfl
          rfl rfl hver_t habk_f.symm)
      sep_rw [hrepack_tail]; sep_frame
    · have hlen_eq : sd.aliceBaseKey.length = bkBs.length := by
        have heq_bv : BitVec.ofNat 64 bkBs.length = BitVec.ofNat 64 sd.aliceBaseKey.length := by
          clear *- hlen_br; simp at hlen_br; exact hlen_br
        have h1 := congrArg BitVec.toNat heq_bv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1.symm
      sym_branch hcbz_len
      · -- Both empty -> `+0x140` with `w27 = 1`:
        have hbk0 : bkBs.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz_len)
        have hbk_nil : bkBs = [] := List.eq_nil_of_length_eq_zero hbk0
        have habk_nil : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        sym_bind_regs rJ
        refine Reaches.mono_pre ?_
          (hjoin_140 rJ true (p062SavedRegs_upd rJ hs) rfl rfl rfl rfl rfl
            rfl rfl hver_t
            (by rw [hbk_nil, habk_nil]; rfl))
        sep_rw [hrepack_tail]; sep_frame
      · -- Non-empty equal length -> `+0x1f8..+0x208`, run `p062_prev_ct_loop_at_208`:
        have hbk_pos : 0 < bkBs.length := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; simp [h0] at hcbz_len
        have hbk_ne : bkBs ≠ [] := List.ne_nil_of_length_pos hbk_pos
        have habk_cap_ne : abkCap ≠ 0 := by omega
        simp only [habk_cap_ne, ↓reduceIte]
        sym_steps to 0x208; sym_bind_regs rLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (p062_prev_ct_loop_at_208 dqBk rb0 stCap hpl hcode hbb hsp_al hst16
            bkBs sd.aliceBaseKey bkPtr abkBuf true rLoop hbk_ne hlen_eq (by omega) hbk_bnd
            (by omega) (p062SavedRegs_upd rLoop hs) rfl rfl rfl rfl) ?_
        sym_open_inv as ⟨rJ, hsJ, h20J, h23J, h24J, h25J, h26J, h27J, h28J⟩
        have habk_sym : (true && (bkBs == sd.aliceBaseKey)) = (sd.aliceBaseKey == bkBs) := by
          rw [Bool.true_and, list_beq_symm]
        refine Reaches.mono_pre ?_
          (hjoin_140 rJ (true && (bkBs == sd.aliceBaseKey)) hsJ h20J h23J h24J h25J h26J h27J h28J
            hver_t habk_sym)
        have hrepack_ne := hrepack_tail
        simp only [habk_cap_ne, ↓reduceIte] at hrepack_ne
        sep_rw [hrepack_ne]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionRecord5b
