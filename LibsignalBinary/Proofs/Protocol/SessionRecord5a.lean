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
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a

/-!
# `SessionRecord::promote_matching_session` Spec & Match Loops (`P062`, `Protocol.SessionRecord5a`)

Defines `sessionRecordPromoteMatchingSpec` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`), its heap/stack ceilings, the
shared `+0x2e4` epilogue, and the `0-sorry` constant-time `aliceBaseKey` + `sessionVersion`
checks for both `current_session` (`+0x044..+0x0ec`) and archived candidates
(`+0x1c4..+0x228`, `+0x140..+0x14c`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  CodeAtomLoaded
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc emp_sepConj sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step pure_eq_emp pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any uninit_split ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  cset_eq_bb ct_and32_ite ct_and32_raw ct_and32_imm1 ct_bb_ite ct_zext32_ite
  ct_mov32_ite ct_and64_ite ct_and32_left_ite ct_and32_right_ite ct_mov32_zero_or
  list_beq_symm
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  promoteMatchingSessionAtom PromoteMatchingResultOwn
  effectiveSessionVersion sessionMatches promoteMatch
  prevSessionDecodePhys prevSessionDecodeSlots
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (prevNextStackNeed)

attribute [local simp]
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. `sessionRecordPromoteMatchingSpec` (`rfl`-Aligned with `Cli.ExtDepsProtocol2`) & Budgets -/

/-- Allocation-safety bounds for `SessionRecord::promote_matching_session`:
`ArchiveCurrBounded curr` plus `PROTO_LEN_CAP` bound on each archived session slice. -/
@[expose] def PromoteMatchingBounded (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Prop :=
  ArchiveCurrBounded curr ∧ ∀ raw ∈ prev, raw.length ≤ PROTO_LEN_CAP

/-- Worst-case physical-memory ceiling across the archived-session iterator loop. -/
@[expose] def promoteMatchLoopPhys (curr : Option ProtoSessionData) :
    List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: rest =>
    prevSessionDecodePhys raw + Nat.max (archiveCurrPhys curr) (promoteMatchLoopPhys curr rest)

/-- Worst-case `vaSlots` ceiling across the archived-session iterator loop. -/
@[expose] def promoteMatchLoopSlots (curr : Option ProtoSessionData) :
    List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: rest =>
    prevSessionDecodeSlots raw + Nat.max (archiveCurrSlots curr) (promoteMatchLoopSlots curr rest)

@[expose] def promoteMatchSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max (prevNextStackNeed m) (archiveStackNeed m)

@[expose] def promoteMatchStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  1184 + promoteMatchSubStack m

/-- `SessionRecord::promote_matching_session(recPtr @ x0, ver @ w1, baseKey @ x2/x3, sret @ x8 : 16 B)`
(`100%` `rfl`-identical to `Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`). -/
@[expose] def sessionRecordPromoteMatchingSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 ver ∧
      rb.x2 = bkPtr ∧ rb.x3 = BitVec.ofNat 64 bkBs.length ∧
      ver < 2 ^ 63 ∧ bkBs.length < 2 ^ 63 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bkPtr.toNat + bkBs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 16 ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    ptsTo bkPtr dqBk bkBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match promoteMatch prev curr ver bkBs with
       | some (matched, prev', curr') =>
         PromoteMatchingResultOwn sretPtr (some matched) ∗
         SessionRecordRawOwn block recPtr .full prev' curr'
       | none =>
         ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
           PromoteMatchingResultOwn sretPtr none ∗
           SessionRecordRawOwn block recPtr .full prev' curr') ∗
      ptsTo bkPtr dqBk bkBs ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteMatchingSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteMatchingSpec heap block promoteMatch sretPtr recPtr bkPtr dqBk
      prev curr ver bkBs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteMatchingSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteMatchingSpec heap block promoteMatch sretPtr recPtr bkPtr dqBk
      prev curr ver bkBs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Frame Invariant, Result Packing, & Shared `+0x2e4` Epilogue -/

@[expose] def P062SavedRegs (rb0 r : MachineRegs) : Prop :=
  r.sp = rb0.sp - 1184#64 ∧ r.x29 = (rb0.sp - 1184#64) + 1088#64 ∧ SimdCsEq rb0 r

theorem p062SavedRegs_upd (r' : MachineRegs) {rb0 r : MachineRegs}
    (hs : P062SavedRegs rb0 r)
    (hsp : r'.sp = rb0.sp - 1184#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 1184#64) + 1088#64 := by rfl)
    (hsimd : r.simd = r'.simd := by rfl) :
    P062SavedRegs rb0 r' :=
  ⟨hsp, hx29, simdCsEq_upd hs.2.2 hsimd⟩

theorem p062SavedRegs_call {rb0 r r' rRet : MachineRegs}
    (hs : P062SavedRegs rb0 r) (hcs : CalleeSavedPreserved r' rRet)
    (hsp : r'.sp = rb0.sp - 1184#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 1184#64) + 1088#64 := by rfl)
    (hsim_in : r.simd = r'.simd := by rfl) :
    P062SavedRegs rb0 { rRet with
      x19 := r'.x19, x20 := r'.x20, x21 := r'.x21, x22 := r'.x22,
      x23 := r'.x23, x24 := r'.x24, x25 := r'.x25, x26 := r'.x26,
      x27 := r'.x27, x28 := r'.x28, x29 := r'.x29, sp := r'.sp } :=
  ⟨hsp, hx29, simdCsEq_upd (simdCsEq_step hs.2.2 hcs hsim_in) rfl⟩

@[expose] def P062SavedArea (rb0 : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb0.sp - 1184#64) subStack ∗
  ptsTo ((rb0.sp - 1184#64) + 1088#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo ((rb0.sp - 1184#64) + 1104#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo ((rb0.sp - 1184#64) + 1120#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo ((rb0.sp - 1184#64) + 1136#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo ((rb0.sp - 1184#64) + 1152#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo ((rb0.sp - 1184#64) + 1168#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def P062OutBody {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) : SepProp :=
  match promoteMatch prev curr ver bkBs with
  | some (matched, prev', curr') =>
    PromoteMatchingResultOwn sretPtr (some matched) ∗
    SessionRecordRawOwn m.Block recPtr .full prev' curr'
  | none =>
    ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
      PromoteMatchingResultOwn sretPtr none ∗
      SessionRecordRawOwn m.Block recPtr .full prev' curr'

@[expose] def P062Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physOut slotsOut stackNeed : Nat) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (∃ₛ pa sa : Nat,
      ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
      P062OutBody m sretPtr recPtr prev curr ver bkBs ∗
      ptsTo bkPtr dqBk bkBs ∗
      m.Heap pa sa)

theorem p062_sp_facts {rb0 : MachineRegs} {subStack : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp1184 : 1184 + subStack ≤ rb0.sp.toNat) :
    (rb0.sp - 1184#64).toNat % 16 = 0 ∧ (rb0.sp - 1184#64).toNat + 1184 ≤ 2 ^ 64 := by
  have hle : 1184#64 ≤ rb0.sp := by rw [BitVec.le_def]; change 1184 ≤ rb0.sp.toNat; omega
  have hsub := BitVec.toNat_sub_of_le hle
  have hlt := rb0.sp.isLt
  change (rb0.sp - 1184#64).toNat = rb0.sp.toNat - 1184 at hsub
  exact ⟨by omega, by omega⟩

theorem pack_promoteMatchingResult_bool (sretPtr : BitVec 64) (b : Bool)
    (pad7 : List (BitVec 8)) (hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsTo sretPtr .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 8#64) .full [if b then 1#8 else 0#8] ∗
      ptsTo (sretPtr + 9#64) .full pad7) ⊢
    PromoteMatchingResultOwn sretPtr (some b) := by
  dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨hsret16, hpad7⟩, emp_sepConj]; sep_frame

/-- Shared `+0x2e4..+0x300` epilogue for all four return paths of `P062`. -/
theorem p062_epilogue_at_2e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (paCur saCur physOut slotsOut stackNeed : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsn : 1184 ≤ stackNeed)
    (hsp_sn : stackNeed ≤ rb0.sp.toNat)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hs : P062SavedRegs rb0 r) :
    Reaches onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x2e4#64)
      (ctx ∗ regsOwn r ∗ P062SavedArea rb0 (stackNeed - 1184) ∗
        ptsToUninit (rb0.sp - 1184#64) 1088 ∗
        P062OutBody m sretPtr recPtr prev curr ver bkBs ∗
        ptsTo bkPtr dqBk bkBs ∗
        m.Heap paCur saCur)
      (P062Post m rb0 sretPtr recPtr bkPtr dqBk prev curr ver bkBs physOut slotsOut stackNeed) := by
  have hsp_r := hs.1; have hx29_r := hs.2.1
  rcases hs.2.2 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hr_eq : r = { r with
      x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
    cases r; dsimp only at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [P062SavedArea]; unfold P062Post
  sym_steps to 0x300
  sym_stack_free; sym_ret
  sym_pack_post [paCur, saCur]

/-! ## 3. `SessionTail320Own` Focus on `(aliceBaseKey, sessionVersion)` -/

@[expose] def SessionTailRestOwn (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block q dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (q + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (q + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (q + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (q + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (q + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (q + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (q + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (q + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (q + 0x13c#64) dq sd.localRegistrationId

theorem sessionTail320_focus_abk_ver (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionTail320Own block q dq sd =
      (RustVecU8Own block (q + 0x48#64) dq sd.aliceBaseKey ∗
        ptsToU32 (q + 0x130#64) dq sd.sessionVersion ∗
        SessionTailRestOwn block q dq sd) := by
  dsimp only [SessionTail320Own, SessionTailRestOwn]; sep_perm

theorem effVer_ne_of_branch {sd : ProtoSessionData} {ver : Nat}
    (hbr : ((if (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion) != 0#32) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion))
    else 2#64).truncate 32 != BitVec.ofNat 32 ver) = true) :
    (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = false := by
  unfold effectiveSessionVersion
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion) = sd.sessionVersion := by
    bv_omega
  rw [htr] at hbr
  by_cases hsv0 : sd.sessionVersion = 0#32
  · rw [hsv0] at hbr ⊢; simpa using hbr
  · simp only [hsv0, ↓reduceIte]
    rw [bne_iff_ne.mpr hsv0] at hbr
    simp only [↓reduceIte, htr] at hbr
    exact beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hbr)

theorem effVer_eq_of_branch {sd : ProtoSessionData} {ver : Nat}
    (hbr : ¬ ((if (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion) != 0#32) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion))
    else 2#64).truncate 32 != BitVec.ofNat 32 ver) = true) :
    (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = true := by
  unfold effectiveSessionVersion
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 sd.sessionVersion) = sd.sessionVersion := by
    bv_omega
  rw [htr] at hbr
  by_cases hsv0 : sd.sessionVersion = 0#32
  · rw [hsv0] at hbr ⊢; simp at hbr ⊢; exact hbr
  · simp only [hsv0, ↓reduceIte]
    rw [bne_iff_ne.mpr hsv0] at hbr
    simp only [↓reduceIte, htr, Bool.not_eq_true, bne_eq_false_iff_eq] at hbr
    exact beq_iff_eq.mpr hbr

/-! ## 4. Constant-Time Byte-Slice Equality Loops & `sessionMatches` Checks -/

private theorem reachesAt_reg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {R : MachineRegs → SepProp} {φ : MachineRegs → Prop}
    {r : MachineRegs} (hφ : φ r) (hP : P ⊢ R r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r1, ⌜φ r1⌝ ∗ R r1) :=
  Reaches.conseq
    (Entails.trans (pure_sepConj_intro_left hφ hP)
      (sepExists_intro (fun r1 => ⌜φ r1⌝ ∗ R r1) r))
    (fun _ => Entails.rfl) (Reaches.refl onExit pc _)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem p062_curr_ct_loop_at_080 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqBk : Dfrac) (rb0 : MachineRegs) (stCap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsp_al : (rb0.sp - 1184#64).toNat % 16 = 0) (hst16 : 16 ≤ stCap) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool) (r0 : MachineRegs),
      xs ≠ [] →
      ys.length = xs.length →
      xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 →
      pAbk.toNat + ys.length ≤ 2 ^ 64 →
      P062SavedRegs rb0 r0 →
      r0.x22 = pBk →
      r0.x19 = pAbk →
      r0.x21 = BitVec.ofNat 64 xs.length →
      r0.x25 = (if acc then 1#64 else 0#64) →
      ReachesAt onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x080#64)
        (pl.atomAddr promoteMatchingSessionAtom.id + 0x0ac#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsTo pBk dqBk xs ∗ ptsTo pAbk .full ys)
        (∃ₛ r1 : MachineRegs,
          ⌜P062SavedRegs rb0 r1 ∧
            r1.x20 = r0.x20 ∧ r1.x23 = r0.x23 ∧ r1.x24 = r0.x24 ∧
            r1.x25 = (if (acc && (xs == ys)) then 1#64 else 0#64) ∧
            r1.x26 = r0.x26 ∧ r1.x27 = r0.x27⌝ ∗
          ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsTo pBk dqBk xs ∗ ptsTo pAbk .full ys)
  | [], _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, r0, _ => by
    intro hlen hlt64 hbndA hbndB hs hx22 hx19 hx21 hx25
    unfold ReachesAt
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hv090 := hpl.no_veneers promoteMatchingSessionAtom.id 0x090
    have hsplitA : ptsTo pBk dqBk (a :: xs') =
        (ptsToU8 pBk dqBk a ∗ ptsTo (pBk + 1#64) dqBk xs') := by
      change ptsTo pBk dqBk ([a] ++ xs') = _
      rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]; rfl
    have hsplitB : ptsTo pAbk .full (b :: ys') =
        (ptsToU8 pAbk .full b ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _
      rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]; rfl
    rw [hsplitA, hsplitB]
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr0_eq : r0 = { r0 with
        x19 := pAbk, x21 := BitVec.ofNat 64 (a :: xs').length, x22 := pBk,
        x25 := (if acc then 1#64 else 0#64),
        x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
      cases r0; dsimp only at hsp_r hx29_r hx19 hx21 hx22 hx25
      subst hsp_r hx29_r hx19 hx21 hx22 hx25; rfl
    conv in (regsOwn r0) => rw [hr0_eq]
    sym_steps to 0x090
    sym_call hbb
    have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret⟩
    rw [cset_eq_bb a b] at hret
    sym_steps to 0x09c
    rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'
      subst hysNil
      sym_branch
      sym_steps to 0x0ac
      have hbeq1 : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      rw [hbeq1]
      sym_bind_regs rOut
      have hx25_out : rOut.x25 = (if (acc && (a == b)) then 1#64 else 0#64) := by
        dsimp only [rOut]
        simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite, ct_and64_ite,
          ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw, Bool.and_comm]
      exact reachesAt_reg ⟨p062SavedRegs_upd rOut hs1, rfl, rfl, rfl, hx25_out, rfl, rfl⟩
        (by simp only [ptsTo_nil]; sep_frame)
    · have hne' : a2 :: xs'' ≠ [] := List.cons_ne_nil _ _
      have _hlt' : xs''.length + 1 + 1 < 2 ^ 64 := by simpa using hlt64
      have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 =
          BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      sym_branch hbr
      · sym_bind_regs rNext
        have hih := p062_curr_ct_loop_at_080 dqBk rb0 stCap hpl hcode hbb hsp_al hst16
          (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b)) rNext
          hne' hlen' (by simp at hlt64 ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndA; omega)]; simp at hbndA ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndB hlen; omega)]; simp at hbndB hlen ⊢; omega)
          (p062SavedRegs_upd rNext hs1) rfl rfl
          (by dsimp only [rNext]; exact hsub)
          (by dsimp only [rNext]; simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite,
                ct_and64_ite, ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw,
                Bool.and_comm])
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨r1, hs_end, h20, h23, h24, h25, h26, h27⟩
        sep_rw [Entails.of_eq hsplitA.symm, Entails.of_eq hsplitB.symm]
        have hbeq_cons : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        have h25' : r1.x25 = (if (acc && ((a :: a2 :: xs'') == (b :: ys'))) then 1#64 else 0#64) := by
          rw [h25, hbeq_cons, Bool.and_assoc]
        exact reachesAt_reg ⟨hs_end, h20, h23, h24, h25', h26, h27⟩ (by sep_frame)
      · exfalso
        rw [bne_eq_false_iff_eq] at hbr
        have ht := congrArg BitVec.toNat hbr
        simp [BitVec.toNat_ofNat] at ht; omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem p062_prev_ct_loop_at_208 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqBk : Dfrac) (rb0 : MachineRegs) (stCap : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsp_al : (rb0.sp - 1184#64).toNat % 16 = 0) (hst16 : 16 ≤ stCap) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool) (r0 : MachineRegs),
      xs ≠ [] →
      ys.length = xs.length →
      xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 →
      pAbk.toNat + ys.length ≤ 2 ^ 64 →
      P062SavedRegs rb0 r0 →
      r0.x19 = pBk →
      r0.x21 = pAbk →
      r0.x22 = BitVec.ofNat 64 xs.length →
      r0.x27 = (if acc then 1#64 else 0#64) →
      ReachesAt onExit (pl.atomAddr promoteMatchingSessionAtom.id + 0x208#64)
        (pl.atomAddr promoteMatchingSessionAtom.id + 0x140#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsTo pBk dqBk xs ∗ ptsTo pAbk .full ys)
        (∃ₛ r1 : MachineRegs,
          ⌜P062SavedRegs rb0 r1 ∧
            r1.x20 = r0.x20 ∧ r1.x23 = r0.x23 ∧ r1.x24 = r0.x24 ∧
            r1.x25 = r0.x25 ∧ r1.x26 = r0.x26 ∧
            r1.x27 = (if (acc && (xs == ys)) then 1#64 else 0#64) ∧
            r1.x28 = r0.x28⌝ ∗
          ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 1184#64) stCap ∗
          ptsTo pBk dqBk xs ∗ ptsTo pAbk .full ys)
  | [], _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, r0, _ => by
    intro hlen hlt64 hbndA hbndB hs hx19 hx21 hx22 hx27
    unfold ReachesAt
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hv218 := hpl.no_veneers promoteMatchingSessionAtom.id 0x218
    have hsplitA : ptsTo pBk dqBk (a :: xs') =
        (ptsToU8 pBk dqBk a ∗ ptsTo (pBk + 1#64) dqBk xs') := by
      change ptsTo pBk dqBk ([a] ++ xs') = _
      rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]; rfl
    have hsplitB : ptsTo pAbk .full (b :: ys') =
        (ptsToU8 pAbk .full b ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _
      rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]; rfl
    rw [hsplitA, hsplitB]
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr0_eq : r0 = { r0 with
        x19 := pBk, x21 := pAbk, x22 := BitVec.ofNat 64 (a :: xs').length,
        x27 := (if acc then 1#64 else 0#64),
        x29 := (rb0.sp - 1184#64) + 1088#64, sp := rb0.sp - 1184#64 } := by
      cases r0; dsimp only at hsp_r hx29_r hx19 hx21 hx22 hx27
      subst hsp_r hx29_r hx19 hx21 hx22 hx27; rfl
    conv in (regsOwn r0) => rw [hr0_eq]
    sym_steps to 0x218
    sym_call hbb
    have hs1 := p062SavedRegs_call hs ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hret⟩
    rw [cset_eq_bb a b] at hret
    sym_steps to 0x224
    rcases xs' with _ | ⟨a2, xs''⟩
    · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'
      subst hysNil
      sym_branch
      sym_steps to 0x140
      have hbeq1 : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
        change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
      rw [hbeq1]
      sym_bind_regs rOut
      have hx27_out : rOut.x27 = (if (acc && (a == b)) then 1#64 else 0#64) := by
        dsimp only [rOut]
        simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite, ct_and64_ite,
          ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw, Bool.and_comm]
      exact reachesAt_reg ⟨p062SavedRegs_upd rOut hs1, rfl, rfl, rfl, rfl, rfl, hx27_out, rfl⟩
        (by simp only [ptsTo_nil]; sep_frame)
    · have hne' : a2 :: xs'' ≠ [] := List.cons_ne_nil _ _
      have _hlt' : xs''.length + 1 + 1 < 2 ^ 64 := by simpa using hlt64
      have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 =
          BitVec.ofNat 64 (a2 :: xs'').length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      sym_branch hbr
      · sym_bind_regs rNext
        have hih := p062_prev_ct_loop_at_208 dqBk rb0 stCap hpl hcode hbb hsp_al hst16
          (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b)) rNext
          hne' hlen' (by simp at hlt64 ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndA; omega)]; simp at hbndA ⊢; omega)
          (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by simp at hbndB hlen; omega)]; simp at hbndB hlen ⊢; omega)
          (p062SavedRegs_upd rNext hs1) rfl rfl
          (by dsimp only [rNext]; exact hsub)
          (by dsimp only [rNext]; simp only [hret, ct_mov32_zero_or, ct_mov32_ite, ct_zext32_ite,
                ct_and64_ite, ct_and32_left_ite, ct_and32_right_ite, ct_and32_ite, ct_and32_raw,
                Bool.and_comm])
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨r1, hs_end, h20, h23, h24, h25, h26, h27, h28⟩
        sep_rw [Entails.of_eq hsplitA.symm, Entails.of_eq hsplitB.symm]
        have hbeq_cons : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
        have h27' : r1.x27 = (if (acc && ((a :: a2 :: xs'') == (b :: ys'))) then 1#64 else 0#64) := by
          rw [h27, hbeq_cons, Bool.and_assoc]
        exact reachesAt_reg ⟨hs_end, h20, h23, h24, h25, h26, h27', h28⟩ (by sep_frame)
      · exfalso
        rw [bne_eq_false_iff_eq] at hbr
        have ht := congrArg BitVec.toNat hbr
        simp [BitVec.toNat_ofNat] at ht; omega

end LibsignalBinary.Proofs.Protocol.SessionRecord5a
