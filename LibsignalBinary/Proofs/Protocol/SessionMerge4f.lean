/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4c
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) `PendingPreKey` Framing & Epilogues (`SessionMerge4f`)

Proves `SsWithoutPpkOwn` framing, `PendingPreKey` (`tag = 9`) error epilogues (`+0x728..+0x754`,
`+0x42c..+0x444`, `+0xa94..+0xa9c`), and `ppk_tag1_merge_at_8b4` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  ptsTo_append sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord ProstStackEntry ProstKindNonOwning
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProstPushBudgetOk prostPushPhysAfter
  prostPushSlotsAfter prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeInt32
  mergePendingPreKeyField varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostDecodeErrLe_of_err0
  prostPushBudget_of_errLe prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeSubStack
  prostDecodeErrLe_of_inner0 reaches_materialize_any reaches_forget_any)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (uninit160_8_8_1_1_38_104 ptsTo_join_wt_tail38)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom ssSubStack
  ssSubStack_bounds mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea SsMergePost
  ss_stackNeed_eq ss_uninit160_8_8_144 add_off_bound
  reaches_ss_err_from_heap reaches_ss_err_from_tier ss_err_push_le2_at_758 ss_err_push_cap4_at_758)
open LibsignalBinary.Proofs.Protocol.SessionMerge4c (wt_trunc8 mov_w_wt_trunc8
  uninit160_8_48_104 uninit160_8_8_40_104 ptsTo_join_8_40)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)
open LibsignalBinary.Generated.Protocol (cst16_off6d0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_96Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_157Atom)

attribute [local simp]
  wt_trunc8 mov_w_wt_trunc8 mov_w_trunc8 mov_w_trunc32
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30

attribute [local irreducible] chainMergeSubStack ssSubStack

/-! ## 1. `SsWithoutPpkOwn` Framing & `OptPendingPreKeyOwn` Packers -/

/-- All 12 non-`pendingPreKey` fields of `SessionStructureOwn`. -/
@[expose] def SsWithoutPpkOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_ppk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPpkOwn block ptr sd ∗
        OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey := by
  unfold SessionStructureOwn SsWithoutPpkOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem ssWithoutPpkOwn_upd (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (opt : Option ProtoPendingPreKeyData) :
    SsWithoutPpkOwn block ptr { sd with pendingPreKey := opt } = SsWithoutPpkOwn block ptr sd := rfl

/-- `Option<u32>` `pre_key_id` field of `OptPendingPreKeyOwn` at `selfPtr + 0x110`. -/
@[expose] def OptPpkIdOwn (selfPtr : BitVec 64) (optId : Option (BitVec 32)) : SepProp :=
  match optId with
  | none =>
    ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
      ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId
  | some id => ptsToU32 (selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (selfPtr + 0x114#64) .full id

theorem unpack_opt_ppk_some (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) ⊢
      ∃ₛ padEnd : List (BitVec 8),
        ⌜(selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
        RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
        ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd := by
  unfold OptPendingPreKeyOwn OptPpkIdOwn
  simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
  exact Entails.rfl

theorem pack_optPpkId_none (selfPtr : BitVec 64) (padId : List (BitVec 8)) (hpadId : padId.length = 4) :
    (ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId) ⊢
    OptPpkIdOwn selfPtr none := by
  unfold OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padId); exact pure_sepConj_intro_left hpadId Entails.rfl

theorem pack_session_with_ppk (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (SsWithoutPpkOwn block selfPtr sd ∗ RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗
     OptPpkIdOwn selfPtr ppk.preKeyId ∗ ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
     ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } := by
  have hppk48 := add_off_bound h344 (off := 0xf8) (sz := 48) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
      ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗ ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
      OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) := by
    unfold OptPendingPreKeyOwn OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padEnd)
    simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hppk48, hpadEnd⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPpkOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutPpkOwn

theorem d8_after_call {r1 rMid rbRet : MachineRegs} (rCur : MachineRegs)
    (hd8 : r1.simd.v8.truncate 64 = 1#64) (hcall : CalleeSavedPreserved rMid rbRet)
    (hm8 : rMid.simd.v8 = r1.simd.v8 := by rfl) (hc8 : rCur.simd.v8 = rbRet.simd.v8 := by rfl) :
    rCur.simd.v8.truncate 64 = 1#64 := by
  rw [hc8]; exact hcall.d8_eq.trans ((congrArg (fun x => x.truncate 64) hm8).trans hd8)

/-! ## 2. `PendingPreKey` Error Epilogues (`+0x728..+0x754`, `+0x42c`, `+0xa94`) -/

theorem ppk_err_push_at_738 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) (hx9 : r.x9 = errPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x738#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; dsimp only [SsSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x9 := errPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx9; subst hsp_r hx29_r hx9; rfl
  rw [hr_eq]; sym_steps to 0x758; sym_bind_regs rErr
  exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
    (ss_err_push_le2_at_758 (r := rErr) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_157Atom.id) 15#64
      dq sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hpa128 hsa128 hpa hsa hpl hcode hext
      (ssSavedRegs_upd rErr hs) rfl rfl rfl rfl rfl)

theorem ppk_err_from_at_72c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x72c#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ptsTo (rb.sp - 240#64 + 8#64) .full kindBytes ∗ ptsToUninit (rb.sp - 240#64 + 56#64) 104 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hfrom_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv730 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x730
  dsimp only [SsSavedArea]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; sym_steps
  have h8_bd : (rb.sp - 240#64 + 8#64).toNat + 48 ≤ 2 ^ 64 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold varintErrPhys at hpa_in hpa; unfold varintErrSlots at hsa_in hsa
  have hpure : rb.sp - 240#64 + 8#64 = rb.sp - 240#64 + 8#64 ∧ (rb.sp - 240#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧ mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, h8_bd, hkind.1, by omega, by omega⟩
  sym_call (hext.prost_err_from_ok (rb.sp - 240#64 + 8#64) .full kindBytes paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 2 rb_ret.x0 kindBytes hkind]
  sym_steps to 0x738; sym_bind_regs rRet
  refine reaches_forget_any (rb.sp - 240#64 + 8#64) kindBytes 48 hkind.1 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [uninit160_8_48_104 (rb.sp - 240#64) (by omega)]; sep_frame)
    (ppk_err_push_at_738 (r := rRet) m depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0 dq sdCur bs res
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp512 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext (ssSavedRegs_post_call rRet hs hcall_cs) rfl)

theorem ppk_err_word_at_728 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth k : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr kindWord : BitVec 64) (dq : Dfrac)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x728#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  let sp0 := rb.sp - 240#64
  rw [uninit160_8_8_40_104 sp0 (by dsimp only [sp0]; omega)]; dsimp only [SsSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x8 := kindWord, x29 := sp0 + 176#64, sp := sp0 } := by
    dsimp only [sp0] at *; cases r; dsimp at hsp_r hx29_r hx8; subst hsp_r hx29_r hx8; rfl
  rw [hr_eq]; sym_steps to 0x72c; sym_bind_regs rCur
  refine reaches_materialize_any (sp0 + 16#64) 40 (by sep_frame; exact Entails.rfl) fun tail40 htail40 => ?_
  have hcomb := ptsTo_join_8_40 (sp0 + 8#64) kindWord tail40 htail40
  rw [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega] at hcomb; dsimp only [sp0] at *
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [Entails.of_eq hcomb]; sep_frame)
    (ppk_err_from_at_72c (r := rCur) m depth selfPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kindWord ++ tail40) sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres
      (prostKindNonOwning_of_word tail40 htail40 hk11 hkw) hpa_in hsa_in hpa hsa hpl hcode hext
      (ssSavedRegs_upd rCur hs))

theorem ppk_wt_err_at_42c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x42c#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  let sp0 := rb.sp - 240#64
  rw [uninit160_8_8_1_1_38_104 sp0 (by dsimp only [sp0]; omega)]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x29 := sp0 + 176#64, sp := sp0 } := by
    dsimp only [sp0] at *; cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps to 0x72c; sym_bind_regs rErr
  refine reaches_materialize_any (sp0 + 18#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
  let kw := 0x8000000000000006#64; let tail40 := [r.x2.truncate 8, 2#8] ++ tail38
  have hcomb := ptsTo_join_wt_tail38 (sp0 + 8#64) kw (r.x2.truncate 8) 2#8 tail38 htail38
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega,
    show (sp0 + 8#64) + 9#64 = sp0 + 17#64 by bv_omega,
    show (sp0 + 8#64) + 10#64 = sp0 + 18#64 by bv_omega] at hcomb
  dsimp only [sp0] at *
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [Entails.of_eq hcomb]; sep_frame)
    (ppk_err_from_at_72c (r := rErr) m depth selfPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kw ++ tail40) sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres
      (prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl)
      hpa_in hsa_in hpa hsa hpl hcode hext (ssSavedRegs_upd rErr hs))

theorem ppk_err_field_push_at_a94 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : mallocPhysCost 128 ≤ paCur) (hsa_in : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 240#64 + 8#64)
    (hx1 : r.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_96Atom.id)
    (hx2 : r.x2 = 13#64) (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0xa94#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗ SessionStructureOwn m.Block selfPtr .full sdCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hpush_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hva94 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0xa94
  dsimp only [SsSavedArea]; have hsp_r := hs.1; have hx29_r := hs.2.1
  let msgPtr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_96Atom.id
  have hr_eq : r = { r with
      x0 := rb.sp - 240#64 + 8#64, x1 := msgPtr, x2 := 13#64, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    dsimp only [msgPtr] at *; cases r; dsimp at hsp_r hx29_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rfl
  rw [hr_eq]; sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hno⟩
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (cap := 0) (len := 0) (by decide) (fun _ => rfl) (fun h => absurd rfl h) (by simpa using hpa_in) (by simpa using hsa_in)
  let entry : ProstStackEntry := ⟨msgPtr, 13#64, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 240#64 + 8#64 = rb.sp - 240#64 + 8#64 ∧ msgPtr = entry.msgPtr ∧ 13#64 = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur := ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 240#64 + 8#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  rw [hcap4]; sym_steps to 0x758; sym_bind_regs rCur
  exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
    (ss_err_push_cap4_at_758 (r := rCur) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_157Atom.id) 15#64
      dq kindBytes [entry] sdCur bs res (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur)
      physOut slotsOut rb hsp hsp512 hd2 hres hno (Nat.le_refl 1) (by simp)
      (by simp at hpa_post; omega) (by simp at hsa_post; omega)
      hpl hcode hext (ssSavedRegs_post_call rCur hs hcall_cs) rfl rfl rfl rfl rfl)

/-! ## 3. Unified `PendingPreKey` Error Bridges & `tag = 1` (`pre_key_id`) Merge Tail at `+0x8b4` -/

theorem ppk_err_push_u_at_738 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx9 : r.x9 = errPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x738#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_tier E 0 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb (by decide) hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (ppk_err_push_at_738 (r := r) mErr depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      dq sdCur bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hCh]; exact hsp512) hd2 hres (by omega) (by omega) (by omega) (by omega) hpl hcode hext hs hx9)
  dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_rw [prostDecodeErrLe_of_err0 E.Block 2 errPtr]; sep_frame

theorem ppk_err_word_u_at_728 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth k : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr kindWord : BitVec 64) (dq : Dfrac)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : physOut + E.errP ≤ paCur) (hsa : slotsOut + E.errS ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x728#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    paCur saCur physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (ppk_err_word_at_728 (r := r) mErr depth k selfPtr bufPtrPtr slicePtr dataPtr kindWord
      dq sdCur bs res paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2 hres hk11 hkw
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext hs hx8)
  dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_frame

theorem ppk_err_field_push_u_at_a94 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 240#64 + 8#64)
    (hx1 : r.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_96Atom.id)
    (hx2 : r.x2 = 13#64) (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0xa94#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗ SessionStructureOwn E.Block selfPtr .full sdCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_tier E 0 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb (by decide) hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (ppk_err_field_push_at_a94 (r := r) mErr depth selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr fieldLen
      dq sdCur bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hCh]; exact hsp512) hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext hs hx0 hx1 hx2 hx3 hx4)
  dsimp only [SsSavedArea, ptsToU64]; rw [hSub, hBlk]; sep_frame

theorem split_le64_one (ptr : BitVec 64) :
    ptsTo ptr .full (leBytes64 1#64) = (ptsToU32 ptr .full 1#32 ∗ ptsToU32 (ptr + 4#64) .full 0#32) := by
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide]
  simpa [ptsToU32] using ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by simp [leBytes32])

theorem ppk_tag1_merge_at_8b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (curId : BitVec 32) (dq : Dfrac)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (padEnd bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.errP ≤ paCur) (hsa_f : E.errS ≤ saCur)
    (herr_none : mergePendingPreKeyField (depth - 1) ppk 1 wt bs1 = none → res = none)
    (herr_pa : mergePendingPreKeyField (depth - 1) ppk 1 wt bs1 = none → physOut ≤ paCur - E.errP)
    (herr_sa : mergePendingPreKeyField (depth - 1) ppk 1 wt bs1 = none → slotsOut ≤ saCur - E.errS)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hd8 : r.simd.v8.truncate 64 = 1#64)
    (hk_ok : ∀ (rNext : MachineRegs) (ppk' : ProtoPendingPreKeyData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergePendingPreKeyField (depth - 1) ppk 1 wt bs1 = some (ppk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = r.x19 → rNext.x20 = r.x20 → rNext.x21 = r.x21 →
      rNext.simd.v8.truncate 64 = 1#64 →
      paCur - E.ppkFieldP ppk 1 wt bs1 ≤ paNext → saCur - E.ppkFieldS ppk 1 wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x788#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingPreKey := some ppk' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x8b4#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SsWithoutPpkOwn E.Block selfPtr sd ∗
        RustVecU8Own E.Block (selfPtr + 0xf8#64) .full ppk.baseKey ∗
        ptsToU32 (selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (selfPtr + 0x114#64) .full curId ∗
        ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗ ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
        ptsTo (selfPtr + 0x124#64) .full padEnd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_int32 := (E.ssSubStack_bounds depth hd2).2.2.2.2.1
  have hv8c8 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x8c8
  have hsum := E.err_sum_eq; have hval4 := add_off_bound h344 (off := 0x114) (sz := 4) (by decide)
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x3 := bufPtrPtr, x8 := BitVec.ofNat 64 wt.toNat,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx3 hx8; subst hsp_r hx29_r hx0 hx3 hx8; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps
  sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x114#64) bufPtrPtr slicePtr dataPtr dq curId bs bs1 paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  cases hres_m : mergeInt32 wt bs1 with
  | some p =>
    rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
    rw [hx0_0]; sym_steps to 0x788; sym_bind_regs rNext
    have hpack := pack_session_with_ppk E.Block selfPtr sd { ppk with preKeyId := some val } padEnd h344 hpadEnd
    dsimp only [OptPpkIdOwn] at hpack
    exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea]; sep_frame)
      (hk_ok rNext { ppk with preKeyId := some val } bs2 paCur saCur (by simp [mergePendingPreKeyField, hres_m])
        hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl rfl
        (d8_after_call rNext hd8 hcall_cs) (Nat.sub_le _ _) (Nat.sub_le _ _))
  | none =>
    dsimp only; have hnone : mergePendingPreKeyField (depth - 1) ppk 1 wt bs1 = none := by simp [mergePendingPreKeyField, hres_m]
    have hres_n := herr_none hnone; have hpa_o := herr_pa hnone; have hsa_o := herr_sa hnone
    refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sym_steps to 0xa94; sym_bind_regs rErr
      have hpack := pack_session_with_ppk E.Block selfPtr sd { ppk with preKeyId := some curId } padEnd h344 hpadEnd
      dsimp only [OptPpkIdOwn] at hpack
      exact Reaches.mono_pre (by sep_rw [hpack]; dsimp only [SsSavedArea, ptsToU64]; sep_frame)
        (ppk_err_field_push_u_at_a94 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom.id) 10#64
          dq { sd with pendingPreKey := some { ppk with preKeyId := some curId } } bs res
          (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega)
          hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl rfl rfl rfl)

end LibsignalBinary.Proofs.Protocol.SessionMerge4f
