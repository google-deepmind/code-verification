/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `<session_structure::Chain as Clone>::clone` & `<SessionStructure as Clone>::clone` (`Protocol.SessionClone`) — `0-sorry` `AbiCallOk` contracts and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepConj_assoc emp_sepConj sepConj_emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_strip_alloc_pure ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step reloc_protoChain vecU8ClonePhysCost vecU8CloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost optChainClonePhysCost optChainCloneSlotsCost chainSliceClonePhysCost chainSliceCloneSlotsCost vecChainClonePhysCost vecChainCloneSlotsCost optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost sessionStructureClonePhysCost sessionStructureCloneSlotsCost ProtoChainCloneBounded SessionStructureCloneBounded ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty pack_rustVecU8Src alloc_u8_pure memcpy_u8_pure memcpy_in_rt ClonedVecChainParts ze64_trunc32 ite_true_of ite_false_of mul_104_bv)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30 protoChainCloneCostSpec protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30 proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym chainSliceCost chainSliceCost_std_phys chainSliceCost_std_slots reaches_strip_eq SimdCs9_15 simdCs9_15_of_full simdCs9_15_upd simdCs9_15_step leBytes128_pair_of_len32 leBytes128_slice leBytes64_slice leBytes32_slice drop_take_merge ClonedOptScParts preKeyIdBytes optPreKeyId_eq_ptsTo ClonedOptPpkParts ClonedOptPkbParts clone_rc_loop_gen ss_clone_tail_vecs_end)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 protoChainCloneCostSpec_frameX16 protoChainCloneCostSpec_frameX30

export LibsignalBinary.Proofs.Protocol.SessionClone0 (ProtoMessageKeyCloneBounded ProtoChainCloneBounded SessionStructureCloneBounded protoChainClonePhysCost protoChainCloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone0 (sessionStructureClonePhysCost sessionStructureCloneSlotsCost vecU8ClonePhysCost vecU8CloneSlotsCost)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneSym protoChainCloneSpec protoChainCloneSpec_frameX16 protoChainCloneSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionClone1 (proto_chain_clone_atom_ok proto_chain_clone_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom sessionStructureCloneSym)

@[expose] def optChainCost (f : ProtoChainData → Nat) : Option ProtoChainData → Nat
  | none => 0
  | some ch => f ch
@[expose] def vecChainCost (rcBufF : Nat → Nat) (chF : ProtoChainData → Nat) (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else rcBufF (104 * chs.length) + chainSliceCost chF chs

@[expose] def sessionStructureCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 656 + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ ssPhys sd ≤ physAvail ∧ ssSlots sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - ssPhys sd) (slotsAvail - ssSlots sd) }
@[simp] theorem sessionStructureCloneCostSpec_frameX16 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (ssPhys ssSlots : ProtoSessionData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (pa sa sn : Nat) : (sessionStructureCloneCostSpec heap dstBlock srcBlock ssPhys ssSlots sretPtr srcPtr dq sd pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem sessionStructureCloneCostSpec_frameX30 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (ssPhys ssSlots : ProtoSessionData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (pa sa sn : Nat) : (sessionStructureCloneCostSpec heap dstBlock srcBlock ssPhys ssSlots sretPtr srcPtr dq sd pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def sessionStructureCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 656 + allocStackNeed, pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ SessionStructureCloneBounded sd ∧ sessionStructureClonePhysCost sd ≤ physAvail ∧ sessionStructureCloneSlotsCost sd ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 344 ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗ heap physAvail slotsAvail, post := fun _ _ => SessionStructureOwn dstBlock sretPtr .full sd ∗ SessionStructureOwn srcBlock srcPtr dq sd ∗
      heap (physAvail - sessionStructureClonePhysCost sd) (slotsAvail - sessionStructureCloneSlotsCost sd) }
theorem sessionStructureCloneSpec_frameX16 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (pa sa sn : Nat) : (sessionStructureCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq sd pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem sessionStructureCloneSpec_frameX30 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (pa sa sn : Nat) : (sessionStructureCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq sd pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 1. Middle Option Stages (`pending_pre_key` + `pending_kyber_pre_key`, `ss_clone_mid_opts`) -/
private theorem optPpk_to_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr dq (some ppk) ⊢ ∃ₛ padOpt : List (BitVec 8), ∃ₛ padEnd : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ (match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0)⌝ ∗
      RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine Carbon.sepExists_elim fun padEnd => Carbon.pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    dsimp only; simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    refine Carbon.sepExists_elim fun padId => Entails.trans (by sep_frame : _ ⊢ ⌜padId.length = 4⌝ ∗ (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) ∗ RustVecU8Own block ptr dq ppk.baseKey ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd)
      (Carbon.pure_sepConj_elim_left fun h4 => ?_)
    have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padId h4; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) padId); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, h4⟩, emp_sepConj, h]; sep_frame
  | some id =>
    dsimp only; have h := optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) [] rfl; dsimp only at h; rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at h
    refine Entails.trans ?_ (sepExists_intro (fun po => ∃ₛ pe, _) []); refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2, rfl⟩, emp_sepConj]; sep_rw [Entails.of_eq h]; sep_frame

private theorem optPpk_of_bytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ppk : ProtoPendingPreKeyData)
    (padOpt padEnd : List (BitVec 8)) (h1 : ptr.toNat + 48 ≤ 2 ^ 64) (h2 : padEnd.length = 4) (h3 : match ppk.preKeyId with | none => padOpt.length = 4 | some _ => padOpt.length = 0) :
    (RustVecU8Own block ptr dq ppk.baseKey ∗ ptsTo (ptr + 24#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (ptr + 32#64) dq ppk.timestamp ∗ ptsToU32 (ptr + 40#64) dq ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd) ⊢
    OptPendingPreKeyOwn block ptr dq (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨h1, h2⟩, emp_sepConj]
  revert h3; cases ppk.preKeyId <;> intro h3
  · dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq none padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega]
    have hid_pack : (ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padOpt) ⊢ (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId) := by
      refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp h3, emp_sepConj]; exact Entails.rfl
    sep_rw [hid_pack]; sep_frame
  · rename_i id; dsimp only at h3 ⊢; have h := (optPreKeyId_eq_ptsTo (ptr + 24#64) dq (some id) padOpt h3).symm; dsimp only at h; rw [h, show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega]; sep_frame

set_option maxHeartbeats 400000 in
private theorem ss_clone_pkb_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 : MachineRegs) (hsp_bound : 448 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 448#64).toNat % 16 = 0) (hsret344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hpkbMax : match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) (haliceMax : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ) (hpqMax : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ) (paEnd saEnd pa6 sa6 : Nat)
    (hpa6_cost : pa6 - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = paEnd)
    (hsa6_cost : sa6 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = saEnd)
    (hpa6_le : optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa6)
    (hsa6_le : optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa6) (cA cP : Nat) (bA bP : BitVec 64)
    (hleA : sd.aliceBaseKey.length ≤ cA) (hcA63 : cA < 2 ^ 63) (hbndA : bA.toNat + cA ≤ 2 ^ 64) (hleP : sd.pqRatchetState.length ≤ cP) (hcP63 : cP < 2 ^ 63) (hbndP : bP.toNat + cP ≤ 2 ^ 64) (SrcEarly : SepProp)
    (hpackSrc : (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
      ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
      (OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ SrcEarly)) ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd)
    (oLoc oRem oRoot oChs wSc0 iPkbBuf wPpkCap wPpkBuf wPpkTs : BitVec 64) (iPkbId wPpkOpt0 wPpkOpt1 wPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (rb6 : MachineRegs)
    (s_sp : rb6.sp = rb0.sp - 448#64) (s_29 : rb6.x29 = (rb0.sp - 448#64) + 352#64) (s_19 : rb6.x19 = rb0.x0) (s_25 : rb6.x25 = rb0.x1)
    (s_26 : rb6.x26 = BitVec.ofNat 64 sd.receiverChains.length) (s_27 : rb6.x27 = oChs) (s_28 : rb6.x28 = wPpkCap) (s_23 : rb6.x23.truncate 32 = wPpkOpt0) (s_24 : rb6.x24.truncate 32 = wPpkOpt1)
    (hx8_n : sd.pendingKyberPreKey = none → rb6.x8 = vecNoneNicheWord) (hsimd6 : SimdCs9_15 rb0 rb6) :
    let spF := rb0.sp - 448#64; Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + match sd.pendingKyberPreKey with | none => 0x260#64 | some _ => 0x290#64)
      (ctx ∗ regsOwn rb6 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
        ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
        ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗ ClonedOptPpkParts m.Block wPpkCap wPpkBuf wPpkOpt0 wPpkOpt1 wPpkTs wPpkSpk sd.pendingPreKey ∗
        ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 iPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 wPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 wPpkBuf) ∗
        ptsTo (spF + 32#64) .full (leBytes32 iPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 wPpkSpk) ∗ ptsToUninit (spF + 40#64) 8 ∗
        (ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗ ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
          ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗ ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
          ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
          ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗ ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
          ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp)) ∗
        (OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ SrcEarly) ∗ m.Heap pa6 sa6)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗ (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗ m.Heap paEnd saEnd)) := by
  intro spF
  have hven_s2 := hpl.no_veneers sessionStructureCloneAtom.id 0x2a4; have hven_a2 := hpl.no_veneers sessionStructureCloneAtom.id 0x2b0; have hven_m2 := hpl.no_veneers sessionStructureCloneAtom.id 0x2c8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt; have hlt63 := max_malloc_req_lt_pow63
  let pa7 := pa6 - optPendingKyberClonePhysCost sd.pendingKyberPreKey; let sa7 := sa6 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey
  have hpa7_le : vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa7 := by dsimp only [pa7]; omega
  have hsa7_le : vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa7 := by dsimp only [sa7]; omega
  let SrcKeep : SepProp := OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ SrcEarly
  cases hkb : sd.pendingKyberPreKey with
  | none =>
    have e_8 := hx8_n hkb
    have hr6 : rb6 = { rb6 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs, x28 := wPpkCap, x8 := vecNoneNicheWord } := by
      cases rb6; dsimp only at s_sp s_29 s_19 s_25 s_26 s_27 s_28 e_8 ⊢; rw [s_sp, s_29, s_19, s_25, s_26, s_27, s_28, e_8]
    rw [hr6]; have hp7 : pa7 = pa6 := (by simp [pa7, optPendingKyberClonePhysCost, hkb]); have hs7 : sa7 = sa6 := by simp [sa7, optPendingKyberCloneSlotsCost, hkb]
    have hkb_n : emp ⊢ ClonedOptPkbParts m.Block vecNoneNicheWord iPkbBuf iPkbId none := by dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    sym_steps to 0x26c; sym_branch hbr_a
    · have ha0 : sd.aliceBaseKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_a
      sym_bind_regs rb7
      have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iPkbBuf wPpkOpt0 wPpkOpt1 wPpkSpk iPkbId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hsimd6)
      dsimp only at htail; rw [ite_false_of ha0] at htail
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hkb]; rw [← hp7, ← hs7, ← emp_sepConj (m.Heap pa7 sa7)]; sep_rw [hkb_n]; sep_frame) htail
    · have ha0 : sd.aliceBaseKey.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_a; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_a)
      sym_step; sym_bind_regs rb7
      have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs vecNoneNicheWord iPkbBuf wPpkOpt0 wPpkOpt1 wPpkSpk iPkbId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hsimd6)
      dsimp only at htail; rw [ite_true_of ha0] at htail
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hkb]; rw [← hp7, ← hs7, ← emp_sepConj (m.Heap pa7 sa7)]; sep_rw [hkb_n]; sep_frame) htail
  | some pkb =>
    have hpkb_lenMax : pkb.ciphertext.length ≤ MAX_MALLOC_REQ := by simpa [hkb] using hpkbMax
    have hr6 : rb6 = { rb6 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs, x28 := wPpkCap } := by
      cases rb6; dsimp only at s_sp s_29 s_19 s_25 s_26 s_27 s_28 ⊢; rw [s_sp, s_29, s_19, s_25, s_26, s_27, s_28]
    rw [hr6]; conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb)); dsimp only [OptPendingKyberOwn, RustVecU8Own]
    sym_open_inv as ⟨srcKbPad, cKb, bKb, hsKb32, hsrcKbPad, hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackSrcKb : (ptsToU64 (rb0.x1 + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 (rb0.x1 + 304#64) dq bKb ∗ ptsToU64 (rb0.x1 + 312#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 (rb0.x1 + 320#64) dq pkb.preKeyId ∗ ptsTo (rb0.x1 + 324#64) dq srcKbPad) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb) := by
      dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ srcKbPad); rw [pure_eq_emp ⟨hsKb32, hsrcKbPad⟩, emp_sepConj]
      have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    by_cases hkb0 : pkb.ciphertext.length = 0
    · have hkb_nil : pkb.ciphertext = [] := List.eq_nil_of_length_eq_zero hkb0
      have hp7 : pa7 = pa6 := (by simp [pa7, optPendingKyberClonePhysCost, hkb, vecU8ClonePhysCost, hkb0]); have hs7 : sa7 = sa6 := by simp [sa7, optPendingKyberCloneSlotsCost, hkb, vecU8CloneSlotsCost, hkb0]
      have hkb_p : emp ⊢ ClonedOptPkbParts m.Block 0#64 1#64 pkb.preKeyId (some pkb) := by
        dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨by simp [hkb0], rfl⟩, emp_sepConj]; exact hkb_nil ▸ clonedVecParts_empty m.Block
      sym_steps to 0x29c; sym_branch hbr_kb
      · sym_steps to 0x370; sym_branch hbr_a
        · have ha0 : sd.aliceBaseKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_a
          sym_bind_regs rb7
          have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wPpkOpt0 wPpkOpt1 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hsimd6)
          dsimp only at htail; rw [ite_false_of ha0] at htail
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; (try simp only [hkb]); rw [← hp7, ← hs7, ← emp_sepConj (m.Heap pa7 sa7)]; sep_rw [hpackSrcKb]; sep_rw [hkb_p]; sep_frame) htail
        · have ha0 : sd.aliceBaseKey.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_a; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_a)
          sym_bind_regs rb7
          have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs 0#64 1#64 wPpkOpt0 wPpkOpt1 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hsimd6)
          dsimp only at htail; rw [ite_true_of ha0] at htail
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; (try simp only [hkb]); rw [← hp7, ← hs7, ← emp_sepConj (m.Heap pa7 sa7)]; sep_rw [hpackSrcKb]; sep_rw [hkb_p]; sep_frame) htail
      · exfalso; simp [hkb0] at hbr_kb
    · have hcKb_ne : cKb ≠ 0 := by omega
      simp only [hcKb_ne, ↓reduceIte] at hpackSrcKb ⊢
      sym_steps to 0x29c; sym_branch hbr_kb
      · exfalso; exact hkb0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_kb)
      · sym_steps; sym_call hshim; have hs_a := simdCs9_15_step hsimd6 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa6) (sa := sa6) (by omega : 1 ≤ pkb.ciphertext.length) hpkb_lenMax (by dsimp only [optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa6_le; simp only [hkb, hkb0, ↓reduceIte] at hpa6_le; omega) (by dsimp only [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa6_le; simp only [hkb, hkb0, ↓reduceIte] at hsa6_le; omega)
        sym_call (rust_alloc_in_runtime_ctx m pa6 sa6 hpl.runtime hrt hm); have hs_b := simdCs9_15_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let oKb := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oKb) (n := pkb.ciphertext.length) (by sep_frame; exact Entails.rfl) fun hoKbNe _ hoKbBnd => ?_; sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hpkb_lenMax hoKbBnd (by omega)
          sym_call (memcpy_in_rt dq pkb.ciphertext hpl hrt); have hs_c := simdCs9_15_step hs_b ‹CalleeSavedPreserved _ _›
          refine reaches_strip_eq (a := rb_ret.x0) (b := oKb) (by sep_frame; exact Entails.rfl) ?_
          have hp7 : pa7 = pa6 - mallocPhysCost pkb.ciphertext.length := (by simp [pa7, optPendingKyberClonePhysCost, hkb, vecU8ClonePhysCost, hkb0]); have hs7 : sa7 = sa6 - mallocSlotsCost pkb.ciphertext.length := by simp [sa7, optPendingKyberCloneSlotsCost, hkb, vecU8CloneSlotsCost, hkb0]
          have hkb_p : (ptsTo oKb .full pkb.ciphertext ∗ m.Block oKb pkb.ciphertext.length) ⊢ ClonedOptPkbParts m.Block (BitVec.ofNat 64 pkb.ciphertext.length) oKb pkb.preKeyId (some pkb) := by
            dsimp only [ClonedOptPkbParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hkb0 (by omega) hoKbNe hoKbBnd
          sym_steps to 0x2d4; sym_branch hbr_a
          · have ha0 : sd.aliceBaseKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_a
            sym_bind_regs rb7
            have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wPpkOpt0 wPpkOpt1 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hs_c)
            dsimp only at htail; rw [ite_true_of ha0] at htail
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; (try simp only [hkb]); rw [← hp7, ← hs7]; sep_rw [hpackSrcKb]; sep_rw [hkb_p]; sep_frame) htail
          · have ha0 : sd.aliceBaseKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_a
            sym_bind_regs rb7
            have htail := ss_clone_tail_vecs_end m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 haliceMax hpqMax paEnd saEnd pa7 sa7 hpa6_cost hsa6_cost hpa7_le hsa7_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcKeep hpackSrc oLoc oRem oRoot oChs wSc0 wPpkCap wPpkBuf wPpkTs (BitVec.ofNat 64 pkb.ciphertext.length) oKb wPpkOpt0 wPpkOpt1 wPpkSpk pkb.preKeyId q70 q80 q90 qa0 qb0 qc0 rb7 rfl rfl rfl rfl rfl rfl rfl s_23 s_24 rfl (by simp [rb7]) (simdCs9_15_upd hs_c)
            dsimp only at htail; rw [ite_false_of ha0] at htail
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; (try simp only [hkb]); rw [← hp7, ← hs7]; sep_rw [hpackSrcKb]; sep_rw [hkb_p]; sep_frame) htail

set_option maxHeartbeats 400000 in
private theorem ss_clone_mid_opts {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 : MachineRegs) (hsp_bound : 448 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 448#64).toNat % 16 = 0) (hsret344 : rb0.x0.toNat + 344 ≤ 2 ^ 64) (hppkMax : match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ)
    (hpkbMax : match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) (haliceMax : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ) (hpqMax : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ) (paEnd saEnd pa5 sa5 : Nat)
    (hpa5_cost : pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = paEnd)
    (hsa5_cost : sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = saEnd)
    (hpa5_le : optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5)
    (hsa5_le : optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5) (cA cP : Nat) (bA bP : BitVec 64)
    (hleA : sd.aliceBaseKey.length ≤ cA) (hcA63 : cA < 2 ^ 63) (hbndA : bA.toNat + cA ≤ 2 ^ 64) (hleP : sd.pqRatchetState.length ≤ cP) (hcP63 : cP < 2 ^ 63) (hbndP : bP.toNat + cP ≤ 2 ^ 64) (SrcEarly : SepProp)
    (hpackSrc : (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
      ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
      (OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ SrcEarly)) ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd)
    (oLoc oRem oRoot oChs wSc0 iPkbBuf iPpkTs iPpkBuf : BitVec 64) (iPkbId iPpkSpk : BitVec 32) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128) (rb5 : MachineRegs)
    (e_sp : rb5.sp = rb0.sp - 448#64) (e_29 : rb5.x29 = (rb0.sp - 448#64) + 352#64) (e_19 : rb5.x19 = rb0.x0) (e_25 : rb5.x25 = rb0.x1) (e_26 : rb5.x26 = BitVec.ofNat 64 sd.receiverChains.length) (e_27 : rb5.x27 = oChs) (hsimd5 : SimdCs9_15 rb0 rb5) :
    let spF := rb0.sp - 448#64; Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + match sd.pendingPreKey with | none => 0x250#64 | some _ => 0x1ec#64) (ctx ∗ regsOwn rb5 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
        ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedVecChainParts m.Block oChs sd.receiverChains ∗
        ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗ ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 iPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 iPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 iPpkBuf) ∗
        ptsTo (spF + 32#64) .full (leBytes32 iPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 iPpkSpk) ∗ ptsToUninit (spF + 40#64) 8 ∗
        (ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗ ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
          ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
          ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
          ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
          ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗
          ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
          ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
          OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗ SrcEarly) ∗
        m.Heap pa5 sa5) (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗ (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗
          m.Heap paEnd saEnd)) := by
  intro spF
  have hven_s1 := hpl.no_veneers sessionStructureCloneAtom.id 0x208; have hven_a1 := hpl.no_veneers sessionStructureCloneAtom.id 0x214; have hven_m1 := hpl.no_veneers sessionStructureCloneAtom.id 0x228
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt; have hlt63 := max_malloc_req_lt_pow63
  let pa6 := pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey; let sa6 := sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  have hpa6_le : optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa6 := by dsimp only [pa6]; omega
  have hsa6_le : optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa6 := by dsimp only [sa6]; omega
  have hpkb := fun rb6 wPpkCap wPpkBuf wPpkTs wPpkOpt0 wPpkOpt1 wPpkSpk s_sp s_29 s_19 s_25 s_26 s_27 s_28 s_23 s_24 hx8_n hsimd6 =>
    ss_clone_pkb_stage m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 hpkbMax haliceMax hpqMax paEnd saEnd pa6 sa6 hpa5_cost hsa5_cost hpa6_le hsa6_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcEarly hpackSrc oLoc oRem oRoot oChs wSc0 iPkbBuf wPpkCap wPpkBuf wPpkTs iPkbId wPpkOpt0 wPpkOpt1 wPpkSpk q70 q80 q90 qa0 qb0 qc0 rb6 s_sp s_29 s_19 s_25 s_26 s_27 s_28 s_23 s_24 hx8_n hsimd6
  have hr5 : rb5 = { rb5 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oChs } := by
    cases rb5; dsimp only at e_sp e_29 e_19 e_25 e_26 e_27 ⊢; rw [e_sp, e_29, e_19, e_25, e_26, e_27]
  cases hppk : sd.pendingPreKey with
  | none =>
    rw [hr5]
    have hp6 : pa6 = pa5 := (by simp [pa6, optPendingPreKeyClonePhysCost, hppk]); have hs6 : sa6 = sa5 := by simp [sa6, optPendingPreKeyCloneSlotsCost, hppk]
    have hppk_n : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord iPpkBuf (rb5.x23.truncate 32) (rb5.x24.truncate 32) iPpkTs iPpkSpk none := by
      dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    cases hkb : sd.pendingKyberPreKey with
    | none =>
      conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none); dsimp only [OptPendingKyberOwn]
      sym_open_inv as ⟨kbTail, hsKb32, hkbTail⟩
      have hpackKbN : (ptsToU64 (rb0.x1 + 296#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 296#64) + 8#64) dq kbTail) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none := by
        dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_frame
      sym_steps to 0x25c; sym_branch hbr_kb
      sym_bind_regs rb6; have hs_kb := hpkb rb6 vecNoneNicheWord iPpkBuf iPpkTs (rb5.x23.truncate 32) (rb5.x24.truncate 32) iPpkSpk rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (simdCs9_15_upd hsimd5)
      dsimp only at hs_kb; rw [hkb] at hs_kb
      exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hpackKbN]; sep_rw [hppk_n]; sep_frame) hs_kb
    | some pkb =>
      conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb)); dsimp only [OptPendingKyberOwn, RustVecU8Own]
      sym_open_inv as ⟨kbPad, cKb, bKb, hsKb32, hkbPad, hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
      have hpackKbS : (ptsToU64 (rb0.x1 + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((rb0.x1 + 296#64) + 8#64) dq bKb ∗ ptsToU64 ((rb0.x1 + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 ((rb0.x1 + 296#64) + 24#64) dq pkb.preKeyId ∗ ptsTo ((rb0.x1 + 296#64) + 28#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb) := by
        dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
        sep_rw [pk]; sep_frame
      sym_steps to 0x25c; sym_branch hbr_kb
      · sym_bind_regs rb6
        have hs_kb := hpkb rb6 vecNoneNicheWord iPpkBuf iPpkTs (rb5.x23.truncate 32) (rb5.x24.truncate 32) iPpkSpk rfl rfl rfl rfl rfl rfl rfl rfl rfl (by intro h; rw [hkb] at h; cases h) (simdCs9_15_upd hsimd5)
        dsimp only at hs_kb; rw [hkb] at hs_kb
        exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hpackKbS]; sep_rw [hppk_n]; sep_frame) hs_kb
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr_kb; have := ofNat64_add_one_ne_zero hcKb63; rw [beq_iff_eq.mpr hbr_kb] at this; cases this
  | some ppk =>
    have hppk_lenMax : ppk.baseKey.length ≤ MAX_MALLOC_REQ := by simpa [hppk] using hppkMax
    rw [hr5]; sep_rw [optPpk_to_bytes srcBlock (rb0.x1 + 248#64) dq ppk]
    conv => arg 3; pattern (RustVecU8Own srcBlock (rb0.x1 + 248#64) dq ppk.baseKey); dsimp only [RustVecU8Own]
    sym_open_inv as ⟨padOpt, padEnd, cPk, bPk, hsPk48, hpadEnd, hpadOpt, hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hoptLen : (preKeyIdBytes ppk.preKeyId padOpt).length = 8 := by
      revert hpadOpt; cases ppk.preKeyId <;> intro hpadOpt <;> simp [preKeyIdBytes, hpadOpt]
    let wOpt0 := word32OfBytesLE (Carbon.Pure.readSlice (preKeyIdBytes ppk.preKeyId padOpt) 0 4) 0
    let wOpt1 := word32OfBytesLE (Carbon.Pure.readSlice (preKeyIdBytes ppk.preKeyId padOpt) 4 4) 0
    have hopt_recomb : leBytes32 wOpt0 ++ leBytes32 wOpt1 = preKeyIdBytes ppk.preKeyId padOpt := by
      dsimp only [wOpt0, wOpt1]
      rw [leBytes32_slice _ 0 (by omega), leBytes32_slice _ 4 (by omega), drop_take_merge _ 0 4 4, List.drop_zero, List.take_of_length_le (by omega)]
    have hpackSrcPk : (ptsToU64 (rb0.x1 + 248#64) dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 (rb0.x1 + 256#64) dq bPk ∗ ptsToU64 (rb0.x1 + 264#64) dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk dq ppk.baseKey ∗ if dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ srcBlock bPk cPk else emp) ∗ ptsTo (rb0.x1 + 272#64) dq (preKeyIdBytes ppk.preKeyId padOpt) ∗ ptsToU64 (rb0.x1 + 280#64) dq ppk.timestamp ∗ ptsToU32 (rb0.x1 + 288#64) dq ppk.signedPreKeyId ∗ ptsTo (rb0.x1 + 292#64) dq padEnd) ⊢ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq (some ppk) := by
      have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 248#64) (bufPtr := bPk) (dq := dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]
      exact Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) (optPpk_of_bytes srcBlock (rb0.x1 + 248#64) dq ppk padOpt padEnd hsPk48 hpadEnd hpadOpt)
    by_cases hpk0 : ppk.baseKey.length = 0
    · have hpk_nil : ppk.baseKey = [] := List.eq_nil_of_length_eq_zero hpk0
      have hp6 : pa6 = pa5 := (by simp [pa6, optPendingPreKeyClonePhysCost, hppk, vecU8ClonePhysCost, hpk0]); have hs6 : sa6 = sa5 := by simp [sa6, optPendingPreKeyCloneSlotsCost, hppk, vecU8CloneSlotsCost, hpk0]
      have hppk_p : emp ⊢ ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) 1#64 wOpt0 wOpt1 ppk.timestamp ppk.signedPreKeyId (some ppk) := by
        dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp ⟨hpadOpt, rfl, hopt_recomb, rfl, rfl⟩, emp_sepConj]; exact hpk_nil ▸ clonedVecParts_empty m.Block
      sym_steps to 0x200; sym_branch hbr_pk
      · cases hkb : sd.pendingKyberPreKey with
        | none =>
          conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none); dsimp only [OptPendingKyberOwn]
          sym_open_inv as ⟨kbTail, hsKb32, hkbTail⟩
          have hpackKbN : (ptsToU64 (rb0.x1 + 296#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 296#64) + 8#64) dq kbTail) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none := by
            dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_frame
          sym_steps to 0x28c; sym_branch hbr_kb
          sym_bind_regs rb6; have hs_kb := hpkb rb6 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb6, wOpt0]; exact ze64_trunc32 _) (by dsimp only [rb6, wOpt1]; exact ze64_trunc32 _) (fun _ => rfl) (simdCs9_15_upd hsimd5)
          dsimp only at hs_kb; rw [hkb] at hs_kb
          exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hpackSrcPk]; sep_rw [hpackKbN]; sep_rw [hppk_p]; sep_frame) hs_kb
        | some pkb =>
          conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb)); dsimp only [OptPendingKyberOwn, RustVecU8Own]
          sym_open_inv as ⟨kbPad, cKb, bKb, hsKb32, hkbPad, hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
          have hpackKbS : (ptsToU64 (rb0.x1 + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((rb0.x1 + 296#64) + 8#64) dq bKb ∗ ptsToU64 ((rb0.x1 + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 ((rb0.x1 + 296#64) + 24#64) dq pkb.preKeyId ∗ ptsTo ((rb0.x1 + 296#64) + 28#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb) := by
            dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
            have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
            sep_rw [pk]; sep_frame
          sym_steps to 0x28c; sym_branch hbr_kb
          · exfalso; rw [ofNat64_add_one_ne_zero hcKb63] at hbr_kb; cases hbr_kb
          · sym_bind_regs rb6
            have hs_kb := hpkb rb6 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb6, wOpt0]; exact ze64_trunc32 _) (by dsimp only [rb6, wOpt1]; exact ze64_trunc32 _) (by intro h; rw [hkb] at h; cases h) (simdCs9_15_upd hsimd5)
            dsimp only at hs_kb; rw [hkb] at hs_kb
            exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6, ← emp_sepConj (m.Heap pa6 sa6)]; sep_rw [hpackSrcPk]; sep_rw [hpackKbS]; sep_rw [hppk_p]; sep_frame) hs_kb
      · exfalso; simp [hpk0] at hbr_pk
    · have hcPk_ne : cPk ≠ 0 := by omega
      simp only [hcPk_ne, ↓reduceIte] at hpackSrcPk ⊢
      sym_steps to 0x200; sym_branch hbr_pk
      · exfalso; exact hpk0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_pk)
      · sym_steps; sym_call hshim; have hs_a := simdCs9_15_step hsimd5 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa5) (sa := sa5) (by omega : 1 ≤ ppk.baseKey.length) hppk_lenMax (by dsimp only [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost] at hpa5_le; simp only [hppk, hpk0, ↓reduceIte] at hpa5_le; omega) (by dsimp only [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa5_le; simp only [hppk, hpk0, ↓reduceIte] at hsa5_le; omega)
        sym_call (rust_alloc_in_runtime_ctx m pa5 sa5 hpl.runtime hrt hm); have hs_b := simdCs9_15_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let oPk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oPk) (n := ppk.baseKey.length) (by sep_frame; exact Entails.rfl) fun hoPkNe _ hoPkBnd => ?_; sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_lenMax hoPkBnd (by omega)
          sym_call (memcpy_in_rt dq ppk.baseKey hpl hrt); have hs_c := simdCs9_15_step hs_b ‹CalleeSavedPreserved _ _›
          refine reaches_strip_eq (a := rb_ret.x0) (b := oPk) (by sep_frame; exact Entails.rfl) ?_
          have hp6 : pa6 = pa5 - mallocPhysCost ppk.baseKey.length := (by simp [pa6, optPendingPreKeyClonePhysCost, hppk, vecU8ClonePhysCost, hpk0]); have hs6 : sa6 = sa5 - mallocSlotsCost ppk.baseKey.length := by simp [sa6, optPendingPreKeyCloneSlotsCost, hppk, vecU8CloneSlotsCost, hpk0]
          have hppk_p : (ptsTo oPk .full ppk.baseKey ∗ m.Block oPk ppk.baseKey.length) ⊢ ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oPk wOpt0 wOpt1 ppk.timestamp ppk.signedPreKeyId (some ppk) := by
            dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp ⟨hpadOpt, rfl, hopt_recomb, rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hpk0 (by omega) hoPkNe hoPkBnd
          cases hkb : sd.pendingKyberPreKey with
          | none =>
            conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none); dsimp only [OptPendingKyberOwn]
            sym_open_inv as ⟨kbTail, hsKb32, hkbTail⟩
            have hpackKbN : (ptsToU64 (rb0.x1 + 296#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 296#64) + 8#64) dq kbTail) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq none := by
              dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbTail); rw [pure_eq_emp ⟨hsKb32, hkbTail⟩, emp_sepConj]; sep_frame
            sym_steps to 0x28c; sym_branch hbr_kb
            sym_bind_regs rb6; have hs_kb := hpkb rb6 (BitVec.ofNat 64 ppk.baseKey.length) oPk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb6, wOpt0]; exact ze64_trunc32 _) (by dsimp only [rb6, wOpt1]; exact ze64_trunc32 _) (fun _ => rfl) (simdCs9_15_upd hs_c)
            dsimp only at hs_kb; rw [hkb] at hs_kb
            exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6]; sep_rw [hpackSrcPk]; sep_rw [hpackKbN]; sep_rw [hppk_p]; sep_frame) hs_kb
          | some pkb =>
            conv => arg 3; pattern (OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb)); dsimp only [OptPendingKyberOwn, RustVecU8Own]
            sym_open_inv as ⟨kbPad, cKb, bKb, hsKb32, hkbPad, hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
            have hpackKbS : (ptsToU64 (rb0.x1 + 296#64) dq (BitVec.ofNat 64 cKb) ∗ ptsToU64 ((rb0.x1 + 296#64) + 8#64) dq bKb ∗ ptsToU64 ((rb0.x1 + 296#64) + 16#64) dq (BitVec.ofNat 64 pkb.ciphertext.length) ∗ (if cKb = 0 then emp else ptsTo bKb dq pkb.ciphertext ∗ if dq = .full then ptsToUninit (bKb + BitVec.ofNat 64 pkb.ciphertext.length) (cKb - pkb.ciphertext.length) ∗ srcBlock bKb cKb else emp) ∗ ptsToU32 ((rb0.x1 + 296#64) + 24#64) dq pkb.preKeyId ∗ ptsTo ((rb0.x1 + 296#64) + 28#64) dq kbPad) ⊢ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq (some pkb) := by
              dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kbPad); rw [pure_eq_emp ⟨hsKb32, hkbPad⟩, emp_sepConj]
              have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 296#64) (bufPtr := bKb) (dq := dq) (cap := cKb) (bs := pkb.ciphertext) ⟨hsKb24, hleKb, hcKb63, hneKb, hbndKb⟩
              sep_rw [pk]; sep_frame
            sym_steps to 0x28c; sym_branch hbr_kb
            · exfalso; rw [ofNat64_add_one_ne_zero hcKb63] at hbr_kb; cases hbr_kb
            · sym_bind_regs rb6
              have hs_kb := hpkb rb6 (BitVec.ofNat 64 ppk.baseKey.length) oPk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb6, wOpt0]; exact ze64_trunc32 _) (by dsimp only [rb6, wOpt1]; exact ze64_trunc32 _) (by intro h; rw [hkb] at h; cases h) (simdCs9_15_upd hs_c)
              dsimp only at hs_kb; rw [hkb] at hs_kb
              exact Reaches.mono_pre (by dsimp only [spF]; simp only [hppk]; rw [← hp6, ← hs6]; sep_rw [hpackSrcPk]; sep_rw [hpackKbS]; sep_rw [hppk_p]; sep_frame) hs_kb

/-! ## 2. Chains Stage (`sender_chain` + `receiver_chains`, `ss_clone_chains`, `0xec..0x24c`) -/
set_option maxHeartbeats 400000 in
private theorem ss_clone_chains {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed))
    (rb0 : MachineRegs) (hsp_bound : 448 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 448#64).toNat % 16 = 0) (hsp448 : (rb0.sp - 448#64).toNat + 448 ≤ 2 ^ 64) (hsret344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hscBnd : match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) (hchs104Max : 104 * sd.receiverChains.length ≤ MAX_MALLOC_REQ) (hchsAll : ∀ ch ∈ sd.receiverChains, ProtoChainCloneBounded ch)
    (hppkMax : match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) (hpkbMax : match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ)
    (haliceMax : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ) (hpqMax : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (paEnd saEnd pa3 sa3 chPhys0 chSlots0 pa5 sa5 : Nat)
    (henter : m.Heap pa3 sa3 ⊢ chainHeap chPhys0 chSlots0)
    (hexit : chainHeap (chPhys0 - optChainCost chPhys sd.senderChain - vecChainCost rcBufPhys chPhys sd.receiverChains)
      (chSlots0 - optChainCost chSlots sd.senderChain - vecChainCost rcBufSlots chSlots sd.receiverChains) ⊢ m.Heap pa5 sa5)
    (hch_le_p : optChainCost chPhys sd.senderChain + vecChainCost rcBufPhys chPhys sd.receiverChains ≤ chPhys0)
    (hch_le_s : optChainCost chSlots sd.senderChain + vecChainCost rcBufSlots chSlots sd.receiverChains ≤ chSlots0)
    (hpa5_cost : pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = paEnd)
    (hsa5_cost : sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = saEnd)
    (hpa5_le : optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5)
    (hsa5_le : optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5)
    (cChs cA cP : Nat) (bChs bA bP : BitVec 64) (hleChs : sd.receiverChains.length ≤ cChs) (hleA : sd.aliceBaseKey.length ≤ cA) (hcA63 : cA < 2 ^ 63) (hbndA : bA.toNat + cA ≤ 2 ^ 64)
    (hleP : sd.pqRatchetState.length ≤ cP) (hcP63 : cP < 2 ^ 63) (hbndP : bP.toNat + cP ≤ 2 ^ 64) (SrcVecs123 : SepProp)
    (hpackSrc : (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
      ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
      (OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗
        (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
          OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter ∗ SrcVecs123))) ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd)
    (oLoc oRem oRoot iPkbBuf iPpkTs iPpkBuf : BitVec 64) (iPkbId iPpkSpk : BitVec 32) (i70 i80 i90 ia0 ib0 ic0 : BitVec 128) (rb3 : MachineRegs)
    (e_sp : rb3.sp = rb0.sp - 448#64) (e_29 : rb3.x29 = (rb0.sp - 448#64) + 352#64) (e_19 : rb3.x19 = rb0.x0) (e_25 : rb3.x25 = rb0.x1) (e_22 : rb3.x22.truncate 32 = sd.sessionVersion) (e_23 : rb3.x23 = oLoc)
    (e_24 : rb3.x24 = BitVec.ofNat 64 sd.remoteIdentityPublic.length) (e_26 : rb3.x26 = oRem) (e_27 : rb3.x27 = BitVec.ofNat 64 sd.rootKey.length) (hsimd3 : SimdCsEq rb0 rb3) :
    let spF := rb0.sp - 448#64; Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + 0xec#64) (ctx ∗ regsOwn rb3 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗
        ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗
        ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 iPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 iPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 iPpkBuf) ∗
        ptsTo (spF + 32#64) .full (leBytes32 iPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 iPpkSpk) ∗ ptsToUninit (spF + 40#64) 24 ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsToUninit (spF + 72#64) 40 ∗
        ptsTo (spF + 112#64) .full (leBytes128 i70 ++ leBytes128 i80) ∗ ptsTo (spF + 144#64) .full (leBytes128 i90 ++ leBytes128 ia0) ∗ ptsTo (spF + 176#64) .full (leBytes128 ib0 ++ leBytes128 ic0) ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗ ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        (ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
          ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
          OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗
          ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
          OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter ∗ SrcVecs123) ∗ m.Heap pa3 sa3)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗ (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗
          m.Heap paEnd saEnd)) := by
  intro spF
  have hven_sc := hpl.no_veneers sessionStructureCloneAtom.id 0x118
  have hven_s := hpl.no_veneers sessionStructureCloneAtom.id 0x160; have hven_a := hpl.no_veneers sessionStructureCloneAtom.id 0x16c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  have hscratch104 : (spF + 216#64).toNat + 104 ≤ 2 ^ 64 := by dsimp only [spF]; rw [BitVec.toNat_add, show (216#64 : BitVec 64).toNat = 216 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let chPhys1 := chPhys0 - optChainCost chPhys sd.senderChain; let chSlots1 := chSlots0 - optChainCost chSlots sd.senderChain
  let chPhys2 := chPhys1 - vecChainCost rcBufPhys chPhys sd.receiverChains; let chSlots2 := chSlots1 - vecChainCost rcBufSlots chSlots sd.receiverChains
  sep_rw [henter]
  let SavedGprs : SepProp := ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let SrcMid : SepProp :=
    ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
    ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
    OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId)
  let SrcEarly : SepProp :=
    ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
    OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter ∗ SrcVecs123
  let FinalPost : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗ (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗ m.Heap paEnd saEnd)
  have hrc_stage : ∀ (rb4 : MachineRegs) (wSc0 : BitVec 64) (q70 q80 q90 qa0 qb0 qc0 : BitVec 128), rb4.sp = spF → rb4.x29 = spF + 352#64 → rb4.x21 = spF + 216#64 → rb4.x19 = rb0.x0 → rb4.x25 = rb0.x1 →
      rb4.x26 = BitVec.ofNat 64 sd.receiverChains.length → SimdCsEq rb0 rb4 → Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + if sd.receiverChains.length = 0 then 0x240#64 else 0x154#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗
          ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗
          ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 iPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 iPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 iPpkBuf) ∗
          ptsTo (spF + 32#64) .full (leBytes32 iPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 iPpkSpk) ∗ ptsToUninit (spF + 40#64) 8 ∗
          ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗ ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
          ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
          ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
          ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
          ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗
          ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          SavedGprs ∗ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ SrcMid ∗ SrcEarly ∗ chainHeap chPhys1 chSlots1) FinalPost := by
    intro rb4 wSc0 q70 q80 q90 qa0 qb0 qc0 s_sp s_29 s_21 s_19 s_25 s_26 hsimd4
    have hr4 : rb4 = { rb4 with sp := spF, x29 := spF + 352#64, x21 := spF + 216#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length } := by
      cases rb4; dsimp only at s_sp s_29 s_21 s_19 s_25 s_26 ⊢; rw [s_sp, s_29, s_21, s_19, s_25, s_26]
    by_cases hrc0 : sd.receiverChains.length = 0
    · have hrc_nil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hrc0
      rw [ite_true_of hrc0, hr4]
      have hp5 : chPhys2 = chPhys1 := by simp [chPhys2, vecChainCost, hrc0]
      have hs5 : chSlots2 = chSlots1 := by simp [chSlots2, vecChainCost, hrc0]
      have hrc_e : emp ⊢ ClonedVecChainParts m.Block 8#64 sd.receiverChains := by
        rw [hrc_nil]; dsimp only [ClonedVecChainParts]; rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
      cases hppk : sd.pendingPreKey with
      | none =>
        dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨pkTail, hsPk48, hpkTail⟩
        have hpackPkN : (ptsToU64 (rb0.x1 + 248#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 248#64) + 8#64) dq pkTail) ⊢ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq none := by
          dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ pkTail); rw [pure_eq_emp ⟨hsPk48, hpkTail⟩, emp_sepConj]; sep_frame
        sym_steps to 0x24c; sym_branch hbr_pk
        sym_bind_regs rb5
        have hmid := ss_clone_mid_opts m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 hppkMax hpkbMax haliceMax hpqMax paEnd saEnd pa5 sa5 hpa5_cost hsa5_cost hpa5_le hsa5_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcEarly hpackSrc oLoc oRem oRoot 8#64 wSc0 iPkbBuf iPpkTs iPpkBuf iPkbId iPpkSpk q70 q80 q90 qa0 qb0 qc0 rb5 rfl rfl rfl rfl rfl rfl (simdCs9_15_of_full (simdCsEq_upd hsimd4 rfl))
        dsimp only at hmid; rw [hppk] at hmid
        exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF, FinalPost]; rw [← hp5, ← hs5]; sep_rw [hexit]; rw [← emp_sepConj (m.Heap pa5 sa5)]; sep_rw [hpackPkN]; sep_rw [hrc_e]; sep_frame) hmid
      | some ppk =>
        sep_rw [optPpk_to_bytes srcBlock (rb0.x1 + 248#64) dq ppk]; dsimp only [RustVecU8Own]
        sym_open_inv as ⟨po, pe, cPk, bPk, hsPk48, hpe, hpo, hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
        have hpackPkS : (ptsToU64 (rb0.x1 + 248#64) dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 ((rb0.x1 + 248#64) + 8#64) dq bPk ∗ ptsToU64 ((rb0.x1 + 248#64) + 16#64) dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk dq ppk.baseKey ∗ if dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ srcBlock bPk cPk else emp) ∗ ptsTo ((rb0.x1 + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId po) ∗ ptsToU64 ((rb0.x1 + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((rb0.x1 + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((rb0.x1 + 248#64) + 44#64) dq pe) ⊢ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq (some ppk) := by
          have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 248#64) (bufPtr := bPk) (dq := dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
          sep_rw [pk]; exact Entails.trans (by sep_frame) (optPpk_of_bytes srcBlock (rb0.x1 + 248#64) dq ppk po pe hsPk48 hpe hpo)
        sym_steps to 0x24c; sym_branch hbr_pk
        · sym_bind_regs rb5
          have hmid := ss_clone_mid_opts m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 hppkMax hpkbMax haliceMax hpqMax paEnd saEnd pa5 sa5 hpa5_cost hsa5_cost hpa5_le hsa5_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcEarly hpackSrc oLoc oRem oRoot 8#64 wSc0 iPkbBuf iPpkTs iPpkBuf iPkbId iPpkSpk q70 q80 q90 qa0 qb0 qc0 rb5 rfl rfl rfl rfl rfl rfl (simdCs9_15_of_full (simdCsEq_upd hsimd4 rfl))
          dsimp only at hmid; rw [hppk] at hmid
          exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF, FinalPost]; rw [← hp5, ← hs5]; sep_rw [hexit]; rw [← emp_sepConj (m.Heap pa5 sa5)]; sep_rw [hpackPkS]; sep_rw [hrc_e]; sep_frame) hmid
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr_pk; have := ofNat64_add_one_ne_zero hcPk63; rw [beq_iff_eq.mpr hbr_pk] at this; cases this
    · have hcChs_ne : cChs ≠ 0 := by omega
      have h104_lt63 : 104 * sd.receiverChains.length < 2 ^ 63 := by omega
      have h104_tn : (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat = 104 * sd.receiverChains.length := ofNat64_toNat (by omega)
      rw [ite_false_of hrc0, hr4]; dsimp only [SrcEarly]; simp only [hcChs_ne, ↓reduceIte]
      sym_steps; rw [mul_104_bv (by omega)]; sym_call hshim; have hs_a := simdCsEq_step hsimd4 ‹CalleeSavedPreserved _ _›; sym_steps
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ∧ (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ∧ rcBufPhys (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ chPhys1 ∧ rcBufSlots (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ chSlots1 := by
        rw [h104_tn, show (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 from rfl]
        dsimp only [chPhys1, chSlots1, vecChainCost] at hch_le_p hch_le_s ⊢
        simp only [hrc0, ↓reduceIte] at hch_le_p hch_le_s ⊢; exact ⟨by omega, hchs104Max, by decide, by omega, by omega, by omega⟩
      obtain ⟨_, _, _, _, _, _⟩ := hpure_alloc
      sym_call (hrcAlloc chPhys1 chSlots1); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let outChsBuf := rb_ret.x0; rw [h104_tn]
        refine reaches_strip_alloc_pure (o := outChsBuf) (n := 104 * sd.receiverChains.length) (by sep_frame; exact Entails.rfl) fun hchsNe hchsAl16 hchsBnd => ?_
        sym_steps to 0x18c; rw [mul_104_bv (by omega)]; sym_bind_regs rbLoop
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbLoop ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit (outChsBuf + BitVec.ofNat 64 0) (104 * sd.receiverChains.length) ∗ ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ ptsToUninit (spF + 216#64) 104 ∗ chainHeap (chPhys1 - rcBufPhys (104 * sd.receiverChains.length)) (chSlots1 - rcBufSlots (104 * sd.receiverChains.length)) ∗
          (ptsToUninit rb0.x0 344 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗ ClonedVecParts m.Block oRoot sd.rootKey ∗ ClonedOptScParts m.Block (rb0.x0 + 0x90#64) wSc0 q70 q80 q90 qa0 qb0 qc0 sd.senderChain ∗ m.Block outChsBuf (104 * sd.receiverChains.length) ∗
            ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 iPkbBuf) ∗ ptsTo (spF + 16#64) .full (leBytes64 iPpkTs) ∗ ptsTo (spF + 24#64) .full (leBytes64 iPpkBuf) ∗ ptsTo (spF + 32#64) .full (leBytes32 iPkbId) ∗ ptsTo (spF + 36#64) .full (leBytes32 iPpkSpk) ∗ ptsToUninit (spF + 40#64) 8 ∗
            ptsTo (spF + 48#64) .full (leBytes64 wSc0) ∗ ptsToUninit (spF + 56#64) 4 ∗ ptsTo (spF + 60#64) .full (leBytes32 sd.previousCounter) ∗ ptsTo (spF + 64#64) .full (leBytes64 oRoot) ∗ ptsTo (spF + 72#64) .full (leBytes64 (BitVec.ofNat 64 sd.rootKey.length)) ∗
            ptsTo (spF + 80#64) .full (leBytes64 oRem) ∗ ptsTo (spF + 88#64) .full (leBytes64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) ∗ ptsTo (spF + 96#64) .full (leBytes64 oLoc) ∗
            ptsToUninit (spF + 104#64) 4 ∗ ptsTo (spF + 108#64) .full (leBytes32 sd.sessionVersion) ∗
            ptsTo (spF + 112#64) .full (leBytes128 q70 ++ leBytes128 q80) ∗ ptsTo (spF + 144#64) .full (leBytes128 q90 ++ leBytes128 qa0) ∗ ptsTo (spF + 176#64) .full (leBytes128 qb0 ++ leBytes128 qc0) ∗
            ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 320#64) 16 ∗ ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
            SavedGprs ∗ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ SrcMid ∗
            ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗ OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter ∗ SrcVecs123))
          (by simp only [BitVec.add_zero]; sep_frame) ?_
        exact clone_rc_loop_gen chainHeap m.Block srcBlock m.mallocStackNeed chPhys chSlots dq hpl hcode hchain spF rb0.x0 rb0.x1 outChsBuf rb0 hsp_al hsp448 sd.receiverChains.length 0 sd.receiverChains bChs (chPhys1 - rcBufPhys (104 * sd.receiverChains.length)) (chSlots1 - rcBufSlots (104 * sd.receiverChains.length)) rbLoop _ _
          (fun hnil => hrc0 (by simp [hnil])) (by omega) (by omega) hchsAll (by dsimp only [chPhys1, vecChainCost] at hch_le_p ⊢; simp only [hrc0, ↓reduceIte] at hch_le_p ⊢; omega)
          (by dsimp only [chSlots1, vecChainCost] at hch_le_s ⊢; simp only [hrc0, ↓reduceIte] at hch_le_s ⊢; omega) rfl rfl rfl rfl rfl rfl rfl (by simp [rbLoop]) rfl rfl rfl (simdCsEq_upd hs_b rfl) (fun rbDone d_sp d_29 d_21 d_19 d_25 d_26 d_27 hsimdD => by
            have hrD : rbDone = { rbDone with sp := spF, x29 := spF + 352#64, x21 := spF + 216#64, x19 := rb0.x0, x25 := rb0.x1, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := outChsBuf } := by
              cases rbDone; dsimp only at d_sp d_29 d_21 d_19 d_25 d_26 d_27 ⊢; rw [d_sp, d_29, d_21, d_19, d_25, d_26, d_27]
            rw [hrD]; simp only [BitVec.add_zero]
            have hpackChs : (ProtoChainSliceOwn m.Block outChsBuf .full sd.receiverChains ∗ m.Block outChsBuf (104 * sd.receiverChains.length)) ⊢ ClonedVecChainParts m.Block outChsBuf sd.receiverChains := by
              dsimp only [ClonedVecChainParts]; rw [pure_eq_emp ⟨by omega, h104_lt63, hchsNe, by omega, hchsBnd⟩, emp_sepConj]; simp only [hrc0, ↓reduceIte]; exact Entails.rfl
            have hp5_eq : chPhys1 - rcBufPhys (104 * sd.receiverChains.length) - chainSliceCost chPhys sd.receiverChains = chPhys2 := by simp [chPhys2, vecChainCost, hrc0, Nat.sub_sub]
            have hs5_eq : chSlots1 - rcBufSlots (104 * sd.receiverChains.length) - chainSliceCost chSlots sd.receiverChains = chSlots2 := by simp [chSlots2, vecChainCost, hrc0, Nat.sub_sub]
            rw [hp5_eq, hs5_eq]
            sep_rw [hexit]
            cases hppk : sd.pendingPreKey with
            | none =>
              dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨pkTail, hsPk48, hpkTail⟩
              have hpackPkN : (ptsToU64 (rb0.x1 + 248#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 248#64) + 8#64) dq pkTail) ⊢ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq none := by
                dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ pkTail); rw [pure_eq_emp ⟨hsPk48, hpkTail⟩, emp_sepConj]; sep_frame
              sym_steps to 0x1e8; sym_branch hbr_pk
              sym_bind_regs rb5
              have hmid := ss_clone_mid_opts m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 hppkMax hpkbMax haliceMax hpqMax paEnd saEnd pa5 sa5 hpa5_cost hsa5_cost hpa5_le hsa5_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcEarly hpackSrc oLoc oRem oRoot outChsBuf wSc0 iPkbBuf iPpkTs iPpkBuf iPkbId iPpkSpk q70 q80 q90 qa0 qb0 qc0 rb5 rfl rfl rfl rfl rfl rfl (simdCs9_15_of_full (simdCsEq_upd hsimdD rfl))
              dsimp only at hmid; rw [hppk] at hmid
              exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF, FinalPost]; simp only [hcChs_ne, ↓reduceIte]; sep_rw [hpackPkN]; sep_rw [hpackChs]; sep_frame) hmid
            | some ppk =>
              sep_rw [optPpk_to_bytes srcBlock (rb0.x1 + 248#64) dq ppk]; dsimp only [RustVecU8Own]
              sym_open_inv as ⟨po, pe, cPk, bPk, hsPk48, hpe, hpo, hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
              have hpackPkS : (ptsToU64 (rb0.x1 + 248#64) dq (BitVec.ofNat 64 cPk) ∗ ptsToU64 ((rb0.x1 + 248#64) + 8#64) dq bPk ∗ ptsToU64 ((rb0.x1 + 248#64) + 16#64) dq (BitVec.ofNat 64 ppk.baseKey.length) ∗ (if cPk = 0 then emp else ptsTo bPk dq ppk.baseKey ∗ if dq = .full then ptsToUninit (bPk + BitVec.ofNat 64 ppk.baseKey.length) (cPk - ppk.baseKey.length) ∗ srcBlock bPk cPk else emp) ∗ ptsTo ((rb0.x1 + 248#64) + 24#64) dq (preKeyIdBytes ppk.preKeyId po) ∗ ptsToU64 ((rb0.x1 + 248#64) + 32#64) dq ppk.timestamp ∗ ptsToU32 ((rb0.x1 + 248#64) + 40#64) dq ppk.signedPreKeyId ∗ ptsTo ((rb0.x1 + 248#64) + 44#64) dq pe) ⊢ OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq (some ppk) := by
                have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 248#64) (bufPtr := bPk) (dq := dq) (cap := cPk) (bs := ppk.baseKey) ⟨hsPk24, hlePk, hcPk63, hnePk, hbndPk⟩
                sep_rw [pk]; exact Entails.trans (by sep_frame) (optPpk_of_bytes srcBlock (rb0.x1 + 248#64) dq ppk po pe hsPk48 hpe hpo)
              sym_steps to 0x1e8; sym_branch hbr_pk
              · exfalso; rw [ofNat64_add_one_ne_zero hcPk63] at hbr_pk; cases hbr_pk
              · sym_bind_regs rb5
                have hmid := ss_clone_mid_opts m srcBlock dq sd hpl hcode hrt hm rb0 hsp_bound hsp_al hsret344 hppkMax hpkbMax haliceMax hpqMax paEnd saEnd pa5 sa5 hpa5_cost hsa5_cost hpa5_le hsa5_le cA cP bA bP hleA hcA63 hbndA hleP hcP63 hbndP SrcEarly hpackSrc oLoc oRem oRoot outChsBuf wSc0 iPkbBuf iPpkTs iPpkBuf iPkbId iPpkSpk q70 q80 q90 qa0 qb0 qc0 rb5 rfl rfl rfl rfl rfl rfl (simdCs9_15_of_full (simdCsEq_upd hsimdD rfl))
                dsimp only at hmid; rw [hppk] at hmid
                exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF, FinalPost]; simp only [hcChs_ne, ↓reduceIte]; sep_rw [hpackPkS]; sep_rw [hpackChs]; sep_frame) hmid)
  have hr3 : rb3 = { rb3 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x23 := oLoc, x24 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x26 := oRem, x27 := BitVec.ofNat 64 sd.rootKey.length } := by
    cases rb3; dsimp only at e_sp e_29 e_19 e_25 e_23 e_24 e_26 e_27 ⊢; rw [e_sp, e_29, e_19, e_25, e_23, e_24, e_26, e_27]
  cases hsc : sd.senderChain with
  | none =>
    rw [hr3]; dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨scTail, hsSc104, hscTail⟩
    have hpackScN : (ptsToU64 (rb0.x1 + 144#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 144#64) + 8#64) dq scTail) ⊢ OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq none := by
      dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail); rw [pure_eq_emp ⟨hsSc104, hscTail⟩, emp_sepConj]; sep_frame
    have hp4 : chPhys1 = chPhys0 := by simp [chPhys1, optChainCost, hsc]
    have hs4 : chSlots1 = chSlots0 := by simp [chSlots1, optChainCost, hsc]
    have hsc_n : emp ⊢ ClonedOptScParts m.Block (rb0.x0 + 0x90#64) vecNoneNicheWord i70 i80 i90 ia0 ib0 ic0 none := by
      dsimp only [ClonedOptScParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    sym_steps to 0x110; rw [e_22, ← ptsToU64_pair_eq (spF + 88#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_branch hbr_sc
    sym_steps to 0x23c; sym_branch hbr_rc
    · have hrc0 : sd.receiverChains.length ≠ 0 := fun h0 => by simp [h0] at hbr_rc
      sym_bind_regs rb4; have hs_rc := hrc_stage rb4 vecNoneNicheWord i70 i80 i90 ia0 ib0 ic0 rfl rfl (by dsimp only [rb4]; bv_omega) rfl rfl rfl (simdCsEq_upd hsimd3 rfl)
      rw [ite_false_of hrc0] at hs_rc
      exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF]; (try simp only [hsc]); rw [← hp4, ← hs4, ← emp_sepConj (chainHeap chPhys1 chSlots1)]; sep_rw [hpackScN]; sep_rw [hsc_n]; sep_frame) hs_rc
    · have hrc0 : sd.receiverChains.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_rc; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_rc)
      sym_bind_regs rb4; have hs_rc := hrc_stage rb4 vecNoneNicheWord i70 i80 i90 ia0 ib0 ic0 rfl rfl (by dsimp only [rb4]; bv_omega) rfl rfl rfl (simdCsEq_upd hsimd3 rfl)
      rw [ite_true_of hrc0] at hs_rc
      exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, spF]; (try simp only [hsc]); rw [← hp4, ← hs4, ← emp_sepConj (chainHeap chPhys1 chSlots1)]; sep_rw [hpackScN]; sep_rw [hsc_n]; sep_frame) hs_rc
  | some sc =>
    have hsc_bnd : ProtoChainCloneBounded sc := by simpa [hsc] using hscBnd
    rw [hr3]; dsimp only [OptProtoChainOwn, ProtoChainOwn, RustVecU8Own]
    sym_open_inv as ⟨cS1, bS1, cS2, bS2, hsc104, hsS1_24, hleS1, hcS1_63, hneS1, hbndS1, hsS2_24, hleS2, hcS2_63, hneS2, hbndS2⟩
    have hpackScS : (ptsToU64 (rb0.x1 + 144#64) dq (BitVec.ofNat 64 cS1) ∗ ptsToU64 ((rb0.x1 + 144#64) + 8#64) dq bS1 ∗ ptsToU64 ((rb0.x1 + 144#64) + 16#64) dq (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗ (if cS1 = 0 then emp else ptsTo bS1 dq sc.senderRatchetKey ∗ if dq = .full then ptsToUninit (bS1 + BitVec.ofNat 64 sc.senderRatchetKey.length) (cS1 - sc.senderRatchetKey.length) ∗ srcBlock bS1 cS1 else emp) ∗
        ptsToU64 ((rb0.x1 + 144#64) + 24#64) dq (BitVec.ofNat 64 cS2) ∗ ptsToU64 (((rb0.x1 + 144#64) + 24#64) + 8#64) dq bS2 ∗ ptsToU64 (((rb0.x1 + 144#64) + 24#64) + 16#64) dq (BitVec.ofNat 64 sc.senderRatchetKeyPrivate.length) ∗ (if cS2 = 0 then emp else ptsTo bS2 dq sc.senderRatchetKeyPrivate ∗ if dq = .full then ptsToUninit (bS2 + BitVec.ofNat 64 sc.senderRatchetKeyPrivate.length) (cS2 - sc.senderRatchetKeyPrivate.length) ∗ srcBlock bS2 cS2 else emp) ∗
        VecProtoMessageKeyOwn srcBlock ((rb0.x1 + 144#64) + 48#64) dq sc.messageKeys ∗ OptProtoChainKeyOwn srcBlock ((rb0.x1 + 144#64) + 72#64) dq sc.chainKey) ⊢ ProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sc := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsc104, emp_sepConj]
      have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 144#64) (bufPtr := bS1) (dq := dq) (cap := cS1) (bs := sc.senderRatchetKey) ⟨hsS1_24, hleS1, hcS1_63, hneS1, hbndS1⟩
      have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := (rb0.x1 + 144#64) + 24#64) (bufPtr := bS2) (dq := dq) (cap := cS2) (bs := sc.senderRatchetKeyPrivate) ⟨hsS2_24, hleS2, hcS2_63, hneS2, hbndS2⟩
      sep_rw [p1]; sep_rw [p2]; sep_frame
    sym_steps to 0x110; rw [e_22, ← ptsToU64_pair_eq (spF + 88#64)]
    sym_branch hbr_sc
    · exfalso; rw [ofNat64_add_one_ne_zero hcS1_63] at hbr_sc; cases hbr_sc
    · sep_rw [hpackScS]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x118; rw [show (spF + 352#64) - 136#64 = spF + 216#64 by bv_omega]
      have hp_sc : chPhys sc ≤ chPhys0 := by dsimp only [optChainCost] at hch_le_p; simp only [hsc] at hch_le_p; omega
      have hs_sc : chSlots sc ≤ chSlots0 := by dsimp only [optChainCost] at hch_le_s; simp only [hsc] at hch_le_s; omega
      sym_call (hchain (spF + 216#64) (rb0.x1 + 144#64) sc chPhys0 chSlots0)
      have hs_c := simdCsEq_step hsimd3 ‹CalleeSavedPreserved _ _›
      have hdstSc104 : (rb0.x0 + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x90#64 : BitVec 64).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hrel := reloc_protoChain m.Block .full sc (spF + 216#64) (rb0.x0 + 0x90#64) hdstSc104
      dsimp only at hrel; sep_rw [hrel]; sym_open_inv as ⟨bsSc, hbsSc, hwandSc⟩
      sym_steps to 0x150
      refine reaches_forget_ptsTo (spF + 216#64) 104 (by sep_frame; exact Entails.rfl) hbsSc ?_
      let w0 := word64OfBytesLE (Carbon.Pure.readSlice bsSc 0 8) 0
      let q70 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 8 16) 0
      let q80 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 24 16) 0
      let q90 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 40 16) 0
      let qa0 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 56 16) 0
      let qb0 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 72 16) 0
      let qc0 := word128OfBytesLE (Carbon.Pure.readSlice bsSc 88 16) 0
      have hsc_p : (ptsTo (rb0.x0 + 0x90#64) .full bsSc -∗ ProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full sc) ⊢ ClonedOptScParts m.Block (rb0.x0 + 0x90#64) w0 q70 q80 q90 qa0 qb0 qc0 (some sc) := by
        dsimp only [ClonedOptScParts]; refine Entails.trans ?_ (sepExists_intro _ bsSc)
        rw [pure_eq_emp ⟨hbsSc, leBytes64_slice bsSc 0 (by omega), leBytes128_slice bsSc 8 (by omega), leBytes128_slice bsSc 24 (by omega), leBytes128_slice bsSc 40 (by omega), leBytes128_slice bsSc 56 (by omega), leBytes128_slice bsSc 72 (by omega), leBytes128_slice bsSc 88 (by omega)⟩, emp_sepConj]
        exact Entails.rfl
      have hp4 : chPhys1 = chPhys0 - chPhys sc := by simp [chPhys1, optChainCost, hsc]
      have hs4 : chSlots1 = chSlots0 - chSlots sc := by simp [chSlots1, optChainCost, hsc]
      sym_branch hbr_rc
      · have hrc0 : sd.receiverChains.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_rc
        sym_bind_regs rb4; have hs_rc := hrc_stage rb4 w0 q70 q80 q90 qa0 qb0 qc0 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hs_c)
        rw [ite_true_of hrc0] at hs_rc
        exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, OptProtoChainOwn, spF]; (try simp only [hsc]); rw [← hp4, ← hs4]; sep_rw [hsc_p]; sep_frame) hs_rc
      · have hrc0 : sd.receiverChains.length ≠ 0 := fun h0 => by simp [h0] at hbr_rc
        sym_bind_regs rb4; have hs_rc := hrc_stage rb4 w0 q70 q80 q90 qa0 qb0 qc0 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hs_c)
        rw [ite_false_of hrc0] at hs_rc
        exact Reaches.mono_pre (by dsimp only [SavedGprs, SrcMid, SrcEarly, OptProtoChainOwn, spF]; (try simp only [hsc]); rw [← hp4, ← hs4]; sep_rw [hsc_p]; sep_frame) hs_rc

/-! ## 3. Entry Stage (`local_identity_public`, `remote_identity_public`, `root_key`) & Top-Level Contracts -/
set_option maxHeartbeats 400000 in
theorem session_structure_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (ssPhys ssSlots : ProtoSessionData → Nat)
    (chainHeap : Nat → Nat → SepProp) (rcBufPhys rcBufSlots : Nat → Nat) (chPhys chSlots : ProtoChainData → Nat)
    (chPhys0 chSlots0 pa5 sa5 : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcAlloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec chainHeap m.Block MAX_MALLOC_REQ rcBufPhys rcBufSlots pa sa m.mallocStackNeed))
    (hchain : ∀ (sretPtr srcPtr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec chainHeap m.Block srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa m.mallocStackNeed))
    (hpre_le_p : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey ≤ ssPhys sd)
    (hpre_le_s : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey ≤ ssSlots sd)
    (hch_le_p : ssPhys sd ≤ physAvail → optChainCost chPhys sd.senderChain + vecChainCost rcBufPhys chPhys sd.receiverChains ≤ chPhys0)
    (hch_le_s : ssSlots sd ≤ slotsAvail → optChainCost chSlots sd.senderChain + vecChainCost rcBufSlots chSlots sd.receiverChains ≤ chSlots0)
    (hpa5_le : ssPhys sd ≤ physAvail → optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa5)
    (hsa5_le : ssSlots sd ≤ slotsAvail → optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa5)
    (hpa5_cost : ssPhys sd ≤ physAvail → pa5 - optPendingPreKeyClonePhysCost sd.pendingPreKey - optPendingKyberClonePhysCost sd.pendingKyberPreKey - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = physAvail - ssPhys sd)
    (hsa5_cost : ssSlots sd ≤ slotsAvail → sa5 - optPendingPreKeyCloneSlotsCost sd.pendingPreKey - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = slotsAvail - ssSlots sd)
    (henter : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      m.Heap (physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey)
             (slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey) ⊢
        chainHeap chPhys0 chSlots0)
    (hexit : ssPhys sd ≤ physAvail → ssSlots sd ≤ slotsAvail →
      chainHeap (chPhys0 - optChainCost chPhys sd.senderChain - vecChainCost rcBufPhys chPhys sd.receiverChains)
                (chSlots0 - optChainCost chSlots sd.senderChain - vecChainCost rcBufSlots chSlots sd.receiverChains) ⊢
        m.Heap pa5 sa5) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneCostSpec m.Heap m.Block srcBlock ssPhys ssSlots sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureCloneAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_s1 := hpl.no_veneers sessionStructureCloneAtom.id 0x3c; have hven_a1 := hpl.no_veneers sessionStructureCloneAtom.id 0x48; have hven_m1 := hpl.no_veneers sessionStructureCloneAtom.id 0x5c
  have hven_s2 := hpl.no_veneers sessionStructureCloneAtom.id 0x6c; have hven_a2 := hpl.no_veneers sessionStructureCloneAtom.id 0x78; have hven_m2 := hpl.no_veneers sessionStructureCloneAtom.id 0x8c
  have hven_s3 := hpl.no_veneers sessionStructureCloneAtom.id 0xa0; have hven_a3 := hpl.no_veneers sessionStructureCloneAtom.id 0xac; have hven_m3 := hpl.no_veneers sessionStructureCloneAtom.id 0xc0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [sessionStructureCloneCostSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hsret344, ⟨hlocMax, hremMax, hrootMax, hscBnd, hchs104Max, hchsAll, hppkMax, hpkbMax, haliceMax, hpqMax⟩, hpa0, hsa0⟩ => ?_
  subst hx0 hx1
  let FinalPost : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (656 + m.mallocStackNeed) ∗ (SessionStructureOwn m.Block rb0.x0 .full sd ∗ SessionStructureOwn srcBlock rb0.x1 dq sd ∗ m.Heap (physAvail - ssPhys sd) (slotsAvail - ssSlots sd))
  change Reaches _ _ _ FinalPost
  dsimp only [SessionStructureOwn, RustVecU8Own, VecProtoChainOwn]
  sym_open_inv as ⟨cL, bL, cR, bR, cRt, bRt, cChs, bChs, cA, bA, cP, bP, hsrc344, hsL24, hleL, hcL63, hneL, hbndL, hsR24, hleR, hcR63, hneR, hbndR, hsRt24, hleRt, hcRt63, hneRt, hbndRt, hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs, hsA24, hleA, hcA63, hneA, hbndA, hsP24, hleP, hcP63, hneP, hbndP⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmergeReg : (ptsToU32 (rb0.x1 + 336#64) dq sd.remoteRegistrationId ∗ ptsToU32 (rb0.x1 + 340#64) dq sd.localRegistrationId) = ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) := by
    have h := (ptsTo_append (addr := rb0.x1 + 336#64) (dq := dq) (bs1 := leBytes32 sd.remoteRegistrationId) (bs2 := leBytes32 sd.localRegistrationId) (by simp)).symm; dsimp only [ptsToU32]; simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  sep_rw [Entails.of_eq hmergeReg]
  rw [show 656 + m.mallocStackNeed = 448 + (208 + m.mallocStackNeed) by omega]
  sym_stack_alloc 448
  let spF := rb0.sp - 448#64
  have hsp_al : spF.toNat % 16 = 0 := by dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound), show (448#64 : BitVec 64).toNat = 448 from rfl]; omega
  have hsp448 : spF.toNat + 448 ≤ 2 ^ 64 := by dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound), show (448#64 : BitVec 64).toNat = 448 from rfl]; have := rb0.sp.isLt; omega
  -- Step prologue 0x04..0x20 first, then materialize the conditional stack scratch slots!
  sym_steps to 0x24
  refine reaches_mat_uninit (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) fun p08 hp08 => reaches_mat_uninit (spF + 16#64) 8 (by sep_frame; exact Entails.rfl) fun p10 hp10 => ?_
  refine reaches_mat_uninit (spF + 24#64) 8 (by sep_frame; exact Entails.rfl) fun p18 hp18 => reaches_mat_uninit (spF + 32#64) 4 (by sep_frame; exact Entails.rfl) fun p20 hp20 => ?_
  refine reaches_mat_uninit (spF + 36#64) 4 (by sep_frame; exact Entails.rfl) fun p24 hp24 => reaches_mat_uninit (spF + 112#64) 32 (by sep_frame; exact Entails.rfl) fun p70 hp70 => ?_
  refine reaches_mat_uninit (spF + 144#64) 32 (by sep_frame; exact Entails.rfl) fun p90 hp90 => reaches_mat_uninit (spF + 176#64) 32 (by sep_frame; exact Entails.rfl) fun pb0 hpb0 => ?_
  have ep08 : p08 = leBytes64 (word64OfBytesLE p08 0) := by rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := p08) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have ep10 : p10 = leBytes64 (word64OfBytesLE p10 0) := by rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := p10) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have ep18 : p18 = leBytes64 (word64OfBytesLE p18 0) := by rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := p18) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have ep20 : p20 = leBytes32 (word32OfBytesLE p20 0) := by rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := p20) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have ep24 : p24 = leBytes32 (word32OfBytesLE p24 0) := by rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := p24) (off := 0) (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [ep08, ep10, ep18, ep20, ep24, ← leBytes128_pair_of_len32 hp70, ← leBytes128_pair_of_len32 hp90, ← leBytes128_pair_of_len32 hpb0]
  have hcarve208 : ptsToUninit (spF + 208#64) 128 = (ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16) := by
    have a1 := ptsToUninit_add (addr := spF + 208#64) (m := 8) (n := 120) (by decide)
    have a2 := ptsToUninit_add (addr := spF + 216#64) (m := 104) (n := 16) (by decide)
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2
    rw [a1, a2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hcarve208]
  let pa1 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic; let sa1 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic; let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  let pa3 := pa2 - vecU8ClonePhysCost sd.rootKey; let sa3 := sa2 - vecU8CloneSlotsCost sd.rootKey
  let SrcVecs123 : SepProp :=
    ptsToU64 rb0.x1 dq (BitVec.ofNat 64 cL) ∗ ptsToU64 (rb0.x1 + 8#64) dq bL ∗ ptsToU64 (rb0.x1 + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ (if cL = 0 then emp else ptsTo bL dq sd.localIdentityPublic ∗ if dq = .full then ptsToUninit (bL + BitVec.ofNat 64 sd.localIdentityPublic.length) (cL - sd.localIdentityPublic.length) ∗ srcBlock bL cL else emp) ∗
    ptsToU64 (rb0.x1 + 24#64) dq (BitVec.ofNat 64 cR) ∗ ptsToU64 (rb0.x1 + 32#64) dq bR ∗ ptsToU64 (rb0.x1 + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ (if cR = 0 then emp else ptsTo bR dq sd.remoteIdentityPublic ∗ if dq = .full then ptsToUninit (bR + BitVec.ofNat 64 sd.remoteIdentityPublic.length) (cR - sd.remoteIdentityPublic.length) ∗ srcBlock bR cR else emp) ∗
    ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 cRt) ∗ ptsToU64 (rb0.x1 + 56#64) dq bRt ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 sd.rootKey.length) ∗ (if cRt = 0 then emp else ptsTo bRt dq sd.rootKey ∗ if dq = .full then ptsToUninit (bRt + BitVec.ofNat 64 sd.rootKey.length) (cRt - sd.rootKey.length) ∗ srcBlock bRt cRt else emp)
  let SrcTail : SepProp :=
    ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
    ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
    OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗
    ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
    OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter
  have hpackSrc : (ptsToU64 (rb0.x1 + 96#64) dq (BitVec.ofNat 64 cA) ∗ ptsToU64 (rb0.x1 + 104#64) dq bA ∗ ptsToU64 (rb0.x1 + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ (if cA = 0 then emp else ptsTo bA dq sd.aliceBaseKey ∗ if dq = .full then ptsToUninit (bA + BitVec.ofNat 64 sd.aliceBaseKey.length) (cA - sd.aliceBaseKey.length) ∗ srcBlock bA cA else emp) ∗
      ptsToU64 (rb0.x1 + 120#64) dq (BitVec.ofNat 64 cP) ∗ ptsToU64 (rb0.x1 + 128#64) dq bP ∗ ptsToU64 (rb0.x1 + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ (if cP = 0 then emp else ptsTo bP dq sd.pqRatchetState ∗ if dq = .full then ptsToUninit (bP + BitVec.ofNat 64 sd.pqRatchetState.length) (cP - sd.pqRatchetState.length) ∗ srcBlock bP cP else emp) ∗
      (OptPendingPreKeyOwn srcBlock (rb0.x1 + 248#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn srcBlock (rb0.x1 + 296#64) dq sd.pendingKyberPreKey ∗ ptsTo (rb0.x1 + 336#64) dq (leBytes32 sd.remoteRegistrationId ++ leBytes32 sd.localRegistrationId) ∗
        (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ∗
          OptProtoChainOwn srcBlock (rb0.x1 + 144#64) dq sd.senderChain ∗ ptsToU32 (rb0.x1 + 328#64) dq sd.sessionVersion ∗ ptsToU32 (rb0.x1 + 332#64) dq sd.previousCounter ∗ SrcVecs123))) ⊢ SessionStructureOwn srcBlock rb0.x1 dq sd := by
    dsimp only [SrcVecs123, SessionStructureOwn]; rw [pure_eq_emp hsrc344, emp_sepConj]; sep_rw [Entails.of_eq hmergeReg.symm]
    have pL := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1) (bufPtr := bL) (dq := dq) (cap := cL) (bs := sd.localIdentityPublic) ⟨hsL24, hleL, hcL63, hneL, hbndL⟩
    have pR := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 24#64) (bufPtr := bR) (dq := dq) (cap := cR) (bs := sd.remoteIdentityPublic) ⟨hsR24, hleR, hcR63, hneR, hbndR⟩
    have pRt := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 48#64) (bufPtr := bRt) (dq := dq) (cap := cRt) (bs := sd.rootKey) ⟨hsRt24, hleRt, hcRt63, hneRt, hbndRt⟩
    have pA := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 96#64) (bufPtr := bA) (dq := dq) (cap := cA) (bs := sd.aliceBaseKey) ⟨hsA24, hleA, hcA63, hneA, hbndA⟩
    have pP := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 120#64) (bufPtr := bP) (dq := dq) (cap := cP) (bs := sd.pqRatchetState) ⟨hsP24, hleP, hcP63, hneP, hbndP⟩
    have pChs : (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cChs) ∗ ptsToU64 (rb0.x1 + 80#64) dq bChs ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ if cChs = 0 then emp else ProtoChainSliceOwn srcBlock bChs dq sd.receiverChains ∗ if dq = .full then ptsToUninit (bChs + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cChs - sd.receiverChains.length)) ∗ srcBlock bChs (104 * cChs) else emp) ⊢ VecProtoChainOwn srcBlock (rb0.x1 + 72#64) dq sd.receiverChains := by
      dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cChs); refine Entails.trans ?_ (sepExists_intro _ bChs)
      rw [pure_eq_emp ⟨hsChs24, hleChs, hcChs63, h104Chs, hneChs, halChs, hbndChs⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at pR pRt pA pP
    sep_rw [pL]; sep_rw [pR]; sep_rw [pRt]; sep_rw [pChs]; sep_rw [pA]; sep_rw [pP]; sep_frame
  let StackInit : SepProp := ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 (word64OfBytesLE p08 0)) ∗ ptsTo (spF + 16#64) .full (leBytes64 (word64OfBytesLE p10 0)) ∗ ptsTo (spF + 24#64) .full (leBytes64 (word64OfBytesLE p18 0)) ∗
    ptsTo (spF + 32#64) .full (leBytes32 (word32OfBytesLE p20 0)) ∗ ptsTo (spF + 36#64) .full (leBytes32 (word32OfBytesLE p24 0)) ∗ ptsTo (spF + 112#64) .full (leBytes128 (word128OfBytesLE p70 0) ++ leBytes128 (word128OfBytesLE p70 16)) ∗
    ptsTo (spF + 144#64) .full (leBytes128 (word128OfBytesLE p90 0) ++ leBytes128 (word128OfBytesLE p90 16)) ∗ ptsTo (spF + 176#64) .full (leBytes128 (word128OfBytesLE pb0 0) ++ leBytes128 (word128OfBytesLE pb0 16)) ∗
    ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 104 ∗ ptsToUninit (spF + 320#64) 16 ∗ ptsTo (spF + 336#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗
    ptsTo (spF + 352#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 368#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 384#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (spF + 400#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 416#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 432#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  have hpre_p : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey ≤ physAvail := Nat.le_trans hpre_le_p hpa0
  have hpre_s : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey ≤ slotsAvail := Nat.le_trans hpre_le_s hsa0
  have hroot_stage : ∀ (rb2 : MachineRegs) (oLoc oRem : BitVec 64), rb2.sp = spF → rb2.x29 = spF + 352#64 → rb2.x19 = rb0.x0 → rb2.x25 = rb0.x1 → rb2.x22.truncate 32 = sd.sessionVersion → rb2.x23 = oLoc →
      rb2.x24 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → rb2.x26 = oRem → rb2.x27 = BitVec.ofNat 64 sd.rootKey.length → SimdCsEq rb0 rb2 → Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + if sd.rootKey.length = 0 then 0xe4#64 else 0x9c#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ClonedVecParts m.Block oRem sd.remoteIdentityPublic ∗
          ptsToUninit (spF + 40#64) 72 ∗ ptsTo (spF + 344#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗ StackInit ∗ SrcVecs123 ∗ SrcTail ∗ m.Heap pa2 sa2) FinalPost := by
    intro rb2 oLoc oRem s_sp s_29 s_19 s_25 s_22 s_23 s_24 s_26 s_27 hsimd2
    have hr2 : rb2 = { rb2 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x23 := oLoc, x24 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x26 := oRem, x27 := BitVec.ofNat 64 sd.rootKey.length } := by
      cases rb2; dsimp only at s_sp s_29 s_19 s_25 s_23 s_24 s_26 s_27 ⊢; rw [s_sp, s_29, s_19, s_25, s_23, s_24, s_26, s_27]
    by_cases hrt0 : sd.rootKey.length = 0
    · have hrt_nil : sd.rootKey = [] := List.eq_nil_of_length_eq_zero hrt0
      rw [ite_true_of hrt0, hr2]; sym_steps to 0xec; sym_bind_regs rb3
      have hp3 : pa3 = pa2 := (by simp [pa3, vecU8ClonePhysCost, hrt0]); have hs3 : sa3 = sa2 := by simp [sa3, vecU8CloneSlotsCost, hrt0]
      have hcRt_e : emp ⊢ ClonedVecParts m.Block 1#64 sd.rootKey := hrt_nil ▸ clonedVecParts_empty m.Block
      have hch := ss_clone_chains m srcBlock dq sd chainHeap rcBufPhys rcBufSlots chPhys chSlots hpl hcode hrt hm hrcAlloc hchain rb0 hsp_bound hsp_al hsp448 hsret344 hscBnd hchs104Max hchsAll hppkMax hpkbMax haliceMax hpqMax (physAvail - ssPhys sd) (slotsAvail - ssSlots sd) pa3 sa3 chPhys0 chSlots0 pa5 sa5 (henter hpa0 hsa0) (hexit hpa0 hsa0) (hch_le_p hpa0) (hch_le_s hsa0) (hpa5_cost hpa0) (hsa5_cost hsa0) (hpa5_le hpa0) (hsa5_le hsa0) cChs cA cP bChs bA bP hleChs hleA hcA63 hbndA hleP hcP63 hbndP SrcVecs123 hpackSrc oLoc oRem 1#64 (word64OfBytesLE p08 0) (word64OfBytesLE p10 0) (word64OfBytesLE p18 0) (word32OfBytesLE p20 0) (word32OfBytesLE p24 0) (word128OfBytesLE p70 0) (word128OfBytesLE p70 16) (word128OfBytesLE p90 0) (word128OfBytesLE p90 16) (word128OfBytesLE pb0 0) (word128OfBytesLE pb0 16) rb3 rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
      dsimp only at hch
      exact Reaches.mono_pre (by dsimp only [StackInit, SrcTail, spF, FinalPost]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hcRt_e]; sep_frame) hch
    · have hcRt_ne : cRt ≠ 0 := by omega
      rw [ite_false_of hrt0, hr2]; dsimp only [SrcVecs123]; simp only [hcRt_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega : 1 ≤ sd.rootKey.length) hrootMax (by dsimp only [pa2, pa1, vecU8ClonePhysCost] at hpre_p ⊢; simp only [hrt0, ↓reduceIte] at hpre_p ⊢; omega) (by dsimp only [sa2, sa1, vecU8CloneSlotsCost] at hpre_s ⊢; simp only [hrt0, ↓reduceIte] at hpre_s ⊢; omega)
      sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oRoot := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oRoot) (n := sd.rootKey.length) (by sep_frame; exact Entails.rfl) fun hoRtNe _ hoRtBnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hrootMax hoRtBnd (by omega)
        sym_call (memcpy_in_rt dq sd.rootKey hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := oRoot) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0xec; sym_bind_regs rb3
        have hp3 : pa3 = pa2 - mallocPhysCost sd.rootKey.length := (by simp [pa3, vecU8ClonePhysCost, hrt0]); have hs3 : sa3 = sa2 - mallocSlotsCost sd.rootKey.length := by simp [sa3, vecU8CloneSlotsCost, hrt0]
        have hcRt_p := clonedVecParts_nonempty (block := m.Block) (outBuf := oRoot) hrt0 (by omega) hoRtNe hoRtBnd
        have hch := ss_clone_chains m srcBlock dq sd chainHeap rcBufPhys rcBufSlots chPhys chSlots hpl hcode hrt hm hrcAlloc hchain rb0 hsp_bound hsp_al hsp448 hsret344 hscBnd hchs104Max hchsAll hppkMax hpkbMax haliceMax hpqMax (physAvail - ssPhys sd) (slotsAvail - ssSlots sd) pa3 sa3 chPhys0 chSlots0 pa5 sa5 (henter hpa0 hsa0) (hexit hpa0 hsa0) (hch_le_p hpa0) (hch_le_s hsa0) (hpa5_cost hpa0) (hsa5_cost hsa0) (hpa5_le hpa0) (hsa5_le hsa0) cChs cA cP bChs bA bP hleChs hleA hcA63 hbndA hleP hcP63 hbndP SrcVecs123 hpackSrc oLoc oRem oRoot (word64OfBytesLE p08 0) (word64OfBytesLE p10 0) (word64OfBytesLE p18 0) (word32OfBytesLE p20 0) (word32OfBytesLE p24 0) (word128OfBytesLE p70 0) (word128OfBytesLE p70 16) (word128OfBytesLE p90 0) (word128OfBytesLE p90 16) (word128OfBytesLE pb0 0) (word128OfBytesLE pb0 16) rb3 rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
        dsimp only at hch
        exact Reaches.mono_pre (by dsimp only [StackInit, SrcVecs123, SrcTail, spF, FinalPost]; simp only [hcRt_ne, ↓reduceIte]; rw [← hp3, ← hs3]; sep_rw [hcRt_p]; sep_frame) hch
  have hrem_stage : ∀ (rb1 : MachineRegs) (oLoc : BitVec 64), rb1.sp = spF → rb1.x29 = spF + 352#64 → rb1.x19 = rb0.x0 → rb1.x25 = rb0.x1 → rb1.x21 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb1.x22.truncate 32 = sd.sessionVersion →
      rb1.x23 = oLoc → rb1.x24 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → SimdCsEq rb0 rb1 → Reaches onExit (pl.atomAddr sessionStructureCloneAtom.id + if sd.remoteIdentityPublic.length = 0 then 0xd4#64 else 0x68#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF (208 + m.mallocStackNeed) ∗ ptsToUninit rb0.x0 344 ∗ ClonedVecParts m.Block oLoc sd.localIdentityPublic ∗ ptsToUninit (spF + 40#64) 72 ∗ ptsToUninit (spF + 344#64) 8 ∗
          StackInit ∗ SrcVecs123 ∗ SrcTail ∗ m.Heap pa1 sa1) FinalPost := by
    intro rb1 oLoc s_sp s_29 s_19 s_25 s_21 s_22 s_23 s_24 hsimd1
    have hr1 : rb1 = { rb1 with sp := spF, x29 := spF + 352#64, x19 := rb0.x0, x25 := rb0.x1, x21 := BitVec.ofNat 64 sd.localIdentityPublic.length, x23 := oLoc, x24 := BitVec.ofNat 64 sd.remoteIdentityPublic.length } := by
      cases rb1; dsimp only at s_sp s_29 s_19 s_25 s_21 s_23 s_24 ⊢; rw [s_sp, s_29, s_19, s_25, s_21, s_23, s_24]
    by_cases hr0 : sd.remoteIdentityPublic.length = 0
    · have hr_nil : sd.remoteIdentityPublic = [] := List.eq_nil_of_length_eq_zero hr0
      rw [ite_true_of hr0, hr1]; dsimp only [SrcVecs123]
      have hp2 : pa2 = pa1 := (by simp [pa2, vecU8ClonePhysCost, hr0]); have hs2 : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, hr0]
      have hcR_e : emp ⊢ ClonedVecParts m.Block 1#64 sd.remoteIdentityPublic := hr_nil ▸ clonedVecParts_empty m.Block
      sym_steps to 0xe0; sym_branch hbr_rt
      · have hrt0 : sd.rootKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_rt
        sym_bind_regs rb2; have hs_rt := hroot_stage rb2 oLoc 1#64 rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
        rw [ite_false_of hrt0] at hs_rt
        exact Reaches.mono_pre (by dsimp only [SrcVecs123]; rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hcR_e]; sep_frame) hs_rt
      · have hrt0 : sd.rootKey.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_rt; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_rt)
        sym_bind_regs rb2; have hs_rt := hroot_stage rb2 oLoc 1#64 rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
        rw [ite_true_of hrt0] at hs_rt
        exact Reaches.mono_pre (by dsimp only [SrcVecs123]; rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hcR_e]; sep_frame) hs_rt
    · have hcR_ne : cR ≠ 0 := by omega
      rw [ite_false_of hr0, hr1]; dsimp only [SrcVecs123]; simp only [hcR_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega : 1 ≤ sd.remoteIdentityPublic.length) hremMax (by dsimp only [pa1, vecU8ClonePhysCost] at hpre_p ⊢; simp only [hr0, ↓reduceIte] at hpre_p ⊢; omega) (by dsimp only [sa1, vecU8CloneSlotsCost] at hpre_s ⊢; simp only [hr0, ↓reduceIte] at hpre_s ⊢; omega)
      sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oRem := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oRem) (n := sd.remoteIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun hoRNe _ hoRBnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hremMax hoRBnd (by omega)
        sym_call (memcpy_in_rt dq sd.remoteIdentityPublic hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := oRem) (by sep_frame; exact Entails.rfl) ?_
        have hp2 : pa2 = pa1 - mallocPhysCost sd.remoteIdentityPublic.length := (by simp [pa2, vecU8ClonePhysCost, hr0]); have hs2 : sa2 = sa1 - mallocSlotsCost sd.remoteIdentityPublic.length := by simp [sa2, vecU8CloneSlotsCost, hr0]
        have hcR_p := clonedVecParts_nonempty (block := m.Block) (outBuf := oRem) hr0 (by omega) hoRNe hoRBnd
        sym_steps to 0x98; sym_branch hbr_rt
        · have hrt0 : sd.rootKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_rt
          sym_bind_regs rb2; have hs_rt := hroot_stage rb2 oLoc oRem rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_true_of hrt0] at hs_rt
          exact Reaches.mono_pre (by dsimp only [SrcVecs123]; simp only [hcR_ne, ↓reduceIte]; rw [← hp2, ← hs2]; sep_rw [hcR_p]; sep_frame) hs_rt
        · have hrt0 : sd.rootKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_rt
          sym_bind_regs rb2; have hs_rt := hroot_stage rb2 oLoc oRem rfl rfl rfl rfl s_22 rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_false_of hrt0] at hs_rt
          exact Reaches.mono_pre (by dsimp only [SrcVecs123]; simp only [hcR_ne, ↓reduceIte]; rw [← hp2, ← hs2]; sep_rw [hcR_p]; sep_frame) hs_rt
  by_cases hl0 : sd.localIdentityPublic.length = 0
  · have hl_nil : sd.localIdentityPublic = [] := List.eq_nil_of_length_eq_zero hl0
    have hp1 : pa1 = physAvail := (by simp [pa1, vecU8ClonePhysCost, hl0]); have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8CloneSlotsCost, hl0]
    have hcL_e : emp ⊢ ClonedVecParts m.Block 1#64 sd.localIdentityPublic := hl_nil ▸ clonedVecParts_empty m.Block
    sym_steps to 0x34; sym_branch hbr_l
    · sym_steps to 0xd0; sym_branch hbr_r
      · have hr0 : sd.remoteIdentityPublic.length ≠ 0 := fun h0 => by simp [h0] at hbr_r
        sym_bind_regs rb1; have hs_r := hrem_stage rb1 1#64 rfl rfl rfl rfl rfl (by simp [rb1]) rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_false_of hr0] at hs_r
        exact Reaches.mono_pre (by dsimp only [StackInit, SrcVecs123, SrcTail, spF]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hcL_e]; sep_frame) hs_r
      · have hr0 : sd.remoteIdentityPublic.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_r; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_r)
        sym_bind_regs rb1; have hs_r := hrem_stage rb1 1#64 rfl rfl rfl rfl rfl (by simp [rb1]) rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_true_of hr0] at hs_r
        exact Reaches.mono_pre (by dsimp only [StackInit, SrcVecs123, SrcTail, spF]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hcL_e]; sep_frame) hs_r
    · exfalso; simp [hl0] at hbr_l
  · have hcL_ne : cL ≠ 0 := by omega
    simp only [hcL_ne, ↓reduceIte]
    sym_steps to 0x34; sym_branch hbr_l
    · exfalso; exact hl0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_l)
    · sym_steps; sym_call hshim; have hs_a := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := physAvail) (sa := slotsAvail) (by omega : 1 ≤ sd.localIdentityPublic.length) hlocMax (by dsimp only [vecU8ClonePhysCost] at hpre_p; simp only [hl0, ↓reduceIte] at hpre_p; omega) (by dsimp only [vecU8CloneSlotsCost] at hpre_s; simp only [hl0, ↓reduceIte] at hpre_s; omega)
      sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oLoc := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oLoc) (n := sd.localIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun hoLNe _ hoLBnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hlocMax hoLBnd (by omega)
        sym_call (memcpy_in_rt dq sd.localIdentityPublic hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := oLoc) (by sep_frame; exact Entails.rfl) ?_
        have hp1 : pa1 = physAvail - mallocPhysCost sd.localIdentityPublic.length := (by simp [pa1, vecU8ClonePhysCost, hl0]); have hs1 : sa1 = slotsAvail - mallocSlotsCost sd.localIdentityPublic.length := by simp [sa1, vecU8CloneSlotsCost, hl0]
        have hcL_p := clonedVecParts_nonempty (block := m.Block) (outBuf := oLoc) hl0 (by omega) hoLNe hoLBnd
        sym_steps to 0x64; sym_branch hbr_r
        · have hr0 : sd.remoteIdentityPublic.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_r
          sym_bind_regs rb1; have hs_r := hrem_stage rb1 oLoc rfl rfl rfl rfl rfl (by simp [rb1]) rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_true_of hr0] at hs_r
          exact Reaches.mono_pre (by dsimp only [StackInit, SrcVecs123, SrcTail, spF]; simp only [hcL_ne, ↓reduceIte]; rw [← hp1, ← hs1]; sep_rw [hcL_p]; sep_frame) hs_r
        · have hr0 : sd.remoteIdentityPublic.length ≠ 0 := fun h0 => by simp [h0] at hbr_r
          sym_bind_regs rb1; have hs_r := hrem_stage rb1 oLoc rfl rfl rfl rfl rfl (by simp [rb1]) rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_false_of hr0] at hs_r
          exact Reaches.mono_pre (by dsimp only [StackInit, SrcVecs123, SrcTail, spF]; simp only [hcL_ne, ↓reduceIte]; rw [← hp1, ← hs1]; sep_rw [hcL_p]; sep_frame) hs_r

private theorem optChainCost_std_phys (opt : Option ProtoChainData) :
    optChainCost protoChainClonePhysCost opt = optChainClonePhysCost opt := by
  cases opt <;> rfl
private theorem optChainCost_std_slots (opt : Option ProtoChainData) :
    optChainCost protoChainCloneSlotsCost opt = optChainCloneSlotsCost opt := by
  cases opt <;> rfl
private theorem vecChainCost_std_phys (chs : List ProtoChainData) :
    vecChainCost mallocPhysCost protoChainClonePhysCost chs = vecChainClonePhysCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainClonePhysCost, chainSliceCost_std_phys, h0]
private theorem vecChainCost_std_slots (chs : List ProtoChainData) :
    vecChainCost mallocSlotsCost protoChainCloneSlotsCost chs = vecChainCloneSlotsCost chs := by
  by_cases h0 : chs.length = 0 <;> simp [vecChainCost, vecChainCloneSlotsCost, chainSliceCost_std_slots, h0]

theorem session_structure_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  let pa3 := physAvail - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic - vecU8ClonePhysCost sd.rootKey
  let sa3 := slotsAvail - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic - vecU8CloneSlotsCost sd.rootKey
  let pa5 := pa3 - optChainClonePhysCost sd.senderChain - vecChainClonePhysCost sd.receiverChains
  let sa5 := sa3 - optChainCloneSlotsCost sd.senderChain - vecChainCloneSlotsCost sd.receiverChains
  exact session_structure_clone_gen_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail
    sessionStructureClonePhysCost sessionStructureCloneSlotsCost
    m.Heap mallocPhysCost mallocSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost
    pa3 sa3 pa5 sa5 hpl hctx hrt hm
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun sret src ch pa sa => proto_chain_clone_atom_ok m srcBlock sret src dq ch pa sa hpl hctx hrt hm)
    (by dsimp only [sessionStructureClonePhysCost]; omega)
    (by dsimp only [sessionStructureCloneSlotsCost]; omega)
    (fun h => by rw [optChainCost_std_phys, vecChainCost_std_phys]; dsimp only [pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by rw [optChainCost_std_slots, vecChainCost_std_slots]; dsimp only [sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun h => by dsimp only [pa5, pa3, sessionStructureClonePhysCost] at h ⊢; omega)
    (fun h => by dsimp only [sa5, sa3, sessionStructureCloneSlotsCost] at h ⊢; omega)
    (fun _ _ => Entails.rfl)
    (fun _ _ => by rw [optChainCost_std_phys, vecChainCost_std_phys, optChainCost_std_slots, vecChainCost_std_slots]; exact Entails.rfl)

theorem session_structure_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hsym : pl.symAddr sym = pl.atomAddr sessionStructureCloneAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact session_structure_clone_atom_ok m srcBlock sretPtr srcPtr dq sd physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone
