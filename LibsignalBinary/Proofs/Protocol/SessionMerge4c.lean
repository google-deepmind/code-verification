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
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) `PendingKyberPreKey` Errors & Inner Fields (`SessionMerge4c`)

Proves `SsWithoutPkbOwn` framing, `PendingKyberPreKey` (`tag = 14`) error epilogues
(`+0x570..+0x5a0`, `+0x3d8..+0x3f0`, `+0x9c4..+0xa04`), and inner field dispatch
(`pkb_inner_field_at_66c`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  ptsTo_append sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord ProstStackEntry ProstKindNonOwning
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingKyberData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProstPushBudgetOk prostPushPhysAfter
  prostPushSlotsAfter prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeInt32 skipUnknownAt
  mergePendingKyberField varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostDecodeErrLe_of_err0
  prostPushBudget_of_errLe prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeSubStack
  prostDecodeErrLe_of_inner0 reaches_materialize_any reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (false_of_beq32_true false_of_bne32_false
  reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (uninit160_8_8_1_1_38_104 ptsTo_join_wt_tail38)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom ssSubStack
  ssSubStack_bounds mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea SsMergePost
  ss_stackNeed_eq ss_uninit160_8_8_144 add_off_bound
  reaches_ss_err_from_heap reaches_ss_err_from_tier ss_err_push_le2_at_758 ss_err_push_cap4_at_758)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
  ProtoMergeEnv SsMergeUnifiedPost)
open LibsignalBinary.Generated.Protocol (cst16_off6d0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_63Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_129Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_161Atom)

theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
theorem ubfm_self_and :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
theorem wt_trunc8 (wt : WireType) :
    (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
theorem mov_w_wt_trunc8 (wt : WireType) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 wt.toNat))))).truncate 8 =
      BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl

attribute [local simp]
  ubfm_self ubfm_self_and wt_trunc8 mov_w_wt_trunc8 mov_w_trunc8 mov_w_trunc32
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

attribute [local irreducible] chainMergeSubStack ssSubStack

/-! ## 1. `240`-Byte `sret24` Forget, Stack Splits & `SsWithoutPkbOwn` Bundle -/

theorem uninit160_8_48_104 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 48 ∗ ptsToUninit (sp0 + 56#64) 104) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega),
      uninit_split sp0 8 48 160 (by omega) (by omega), BitVec.add_zero]

theorem uninit160_8_8_40_104 (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗
       ptsToUninit (sp0 + 16#64) 40 ∗ ptsToUninit (sp0 + 56#64) 104) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega),
      uninit_split sp0 8 8 160 (by omega) (by omega),
      uninit_split sp0 16 40 160 (by omega) (by omega), BitVec.add_zero]

theorem ptsTo_join_8_40 (p kw : BitVec 64) (tail40 : List (BitVec 8)) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 kw) ∗ ptsTo (p + 8#64) .full tail40) =
      ptsTo p .full (leBytes64 kw ++ tail40) := by
  have h := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 kw) (bs2 := tail40) (by simp [leBytes64, ht40])).symm
  rwa [show (leBytes64 kw).length = 8 by simp] at h

theorem forget_sret24_at_8_240 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P F : SepProp}
    (sp0 w0 w1 : BitVec 64) (b2 : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hsp0 : sp0.toNat + 240 ≤ 2 ^ 64) (hb2 : b2.length = 8)
    (hextract : P ⊢ ptsToUninit sp0 8 ∗ ptsToU64 (sp0 + 8#64) .full w0 ∗
      ptsToU64 (sp0 + 16#64) .full w1 ∗ ptsTo (sp0 + 24#64) .full b2 ∗
      ptsToUninit (sp0 + 32#64) 128 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit sp0 160 ∗ F) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  change Reaches onExit pc (ptsToUninit sp0 8 ∗ ptsTo (sp0 + 8#64) .full (leBytes64 w0) ∗
    ptsTo (sp0 + 16#64) .full (leBytes64 w1) ∗ ptsTo (sp0 + 24#64) .full b2 ∗
    ptsToUninit (sp0 + 32#64) 128 ∗ F) post
  refine reaches_forget_any (sp0 + 8#64) (leBytes64 w0) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 16#64) (leBytes64 w1) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 24#64) b2 8 hb2 (by sep_frame; exact Entails.rfl) ?_
  have hu160 : (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗ ptsToUninit (sp0 + 16#64) 8 ∗
      ptsToUninit (sp0 + 24#64) 8 ∗ ptsToUninit (sp0 + 32#64) 128) = ptsToUninit sp0 160 := by
    have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega), uninit_split sp0 8 8 160 (by omega) (by omega),
        uninit_split sp0 16 8 160 (by omega) (by omega), uninit_split sp0 24 8 160 (by omega) (by omega), BitVec.add_zero]
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu160]; sep_frame) hk

/-- All 12 non-`pendingKyberPreKey` fields of `SessionStructureOwn`, bundled so `sep_frame`
treats them as a single atom during `tag = 14` proofs. -/
@[expose] def SsWithoutPkbOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_pkb (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPkbOwn block ptr sd ∗
        OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey := by
  unfold SessionStructureOwn SsWithoutPkbOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_pkb (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (SsWithoutPkbOwn block selfPtr sd ∗
     RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
     ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
     ptsTo (selfPtr + 0x144#64) .full pad) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some pkb } := by
  have hpkb32 := add_off_bound h344 (off := 0x128) (sz := 32) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
      ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
      ptsTo (selfPtr + 0x144#64) .full pad) ⊢
      OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some pkb) := by
    unfold OptPendingKyberOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
               show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hpkb32, hpad4⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPkbOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

theorem ssWithoutPkbOwn_upd (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (opt : Option ProtoPendingKyberData) :
    SsWithoutPkbOwn block ptr { sd with pendingKyberPreKey := opt } =
      SsWithoutPkbOwn block ptr sd := rfl

attribute [local irreducible] SsWithoutPkbOwn

/-! ## 2. `PendingKyberPreKey` Error Epilogues (`+0x570..+0x5a0`, `+0x3d8`, `+0x9f0`) -/

theorem pkb_err_push_at_580 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x580#64)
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
      (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_161Atom.id) 21#64
      dq sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hpa128 hsa128 hpa hsa hpl hcode hext
      (ssSavedRegs_upd rErr hs) rfl rfl rfl rfl rfl)

theorem pkb_err_from_at_574 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x574#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ptsTo (rb.sp - 240#64 + 8#64) .full kindBytes ∗ ptsToUninit (rb.sp - 240#64 + 56#64) 104 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hfrom_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv578 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x578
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
  sym_steps to 0x580; sym_bind_regs rRet
  refine reaches_forget_any (rb.sp - 240#64 + 8#64) kindBytes 48 hkind.1 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [uninit160_8_48_104 (rb.sp - 240#64) (by omega)]; sep_frame)
    (pkb_err_push_at_580 (r := rRet) m depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0 dq sdCur bs res
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp512 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext (ssSavedRegs_post_call rRet hs hcall_cs) rfl)

theorem pkb_err_word_at_570 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x570#64)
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
  rw [hr_eq]; sym_steps to 0x574; sym_bind_regs rCur
  refine reaches_materialize_any (sp0 + 16#64) 40 (by sep_frame; exact Entails.rfl) fun tail40 htail40 => ?_
  have hcomb := ptsTo_join_8_40 (sp0 + 8#64) kindWord tail40 htail40
  rw [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega] at hcomb; dsimp only [sp0] at *
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [Entails.of_eq hcomb]; sep_frame)
    (pkb_err_from_at_574 (r := rCur) m depth selfPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kindWord ++ tail40) sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres
      (prostKindNonOwning_of_word tail40 htail40 hk11 hkw) hpa_in hsa_in hpa hsa hpl hcode hext
      (ssSavedRegs_upd rCur hs))

theorem pkb_wt_err_at_3d8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x3d8#64)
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
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps to 0x574; sym_bind_regs rErr
  refine reaches_materialize_any (sp0 + 18#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
  let kw := 0x8000000000000006#64; let tail40 := [r.x2.truncate 8, 2#8] ++ tail38
  have hcomb := ptsTo_join_wt_tail38 (sp0 + 8#64) kw (r.x2.truncate 8) 2#8 tail38 htail38
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega,
    show (sp0 + 8#64) + 9#64 = sp0 + 17#64 by bv_omega,
    show (sp0 + 8#64) + 10#64 = sp0 + 18#64 by bv_omega] at hcomb
  dsimp only [sp0] at *
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [Entails.of_eq hcomb]; sep_frame)
    (pkb_err_from_at_574 (r := rErr) m depth selfPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kw ++ tail40) sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres
      (prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl)
      hpa_in hsa_in hpa hsa hpl hcode hext (ssSavedRegs_upd rErr hs))

theorem pkb_err_field_push_at_9f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hpa_in : mallocPhysCost 128 ≤ paCur) (hsa_in : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r)
    (hx1 : r.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_129Atom.id) (hx3 : r.x3 = fieldPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x9f0#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗ SsWithoutPkbOwn m.Block selfPtr sd ∗
        RustVecU8Own m.Block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
        ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗ ptsTo (selfPtr + 0x144#64) .full pad ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hpush_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hv9fc := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x9fc
  sep_rw [pack_session_with_pkb m.Block selfPtr sd pkb pad h344 hpad4]; dsimp only [SsSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  let msgPtr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_129Atom.id
  have hr_eq : r = { r with
      x1 := msgPtr, x3 := fieldPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    dsimp only [msgPtr] at *; cases r; dsimp at hsp_r hx29_r hx1 hx3; subst hsp_r hx29_r hx1 hx3; rfl
  rw [hr_eq]; sym_steps to 0x9fc
  sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hno⟩
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (cap := 0) (len := 0) (by decide) (fun _ => rfl) (fun h => absurd rfl h) (by simpa using hpa_in) (by simpa using hsa_in)
  let entry : ProstStackEntry := ⟨msgPtr, 18#64, fieldPtr, 10#64⟩
  have hpure : rb.sp - 240#64 + 8#64 = rb.sp - 240#64 + 8#64 ∧ msgPtr = entry.msgPtr ∧ 18#64 = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ 10#64 = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur := ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 240#64 + 8#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  rw [hcap4]; sym_steps to 0x758; sym_bind_regs rCur
  exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
    (ss_err_push_cap4_at_758 (r := rCur) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_161Atom.id) 21#64
      dq kindBytes [entry] { sd with pendingKyberPreKey := some pkb } bs res
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur) physOut slotsOut rb
      hsp hsp512 hd2 hres hno (Nat.le_refl 1) (by simp)
      (by simp at hpa_post; omega) (by simp at hsa_post; omega)
      hpl hcode hext (ssSavedRegs_post_call rCur hs hcall_cs) rfl rfl rfl rfl rfl)

/-! ## 3. Unified `PendingKyberPreKey` Error Bridges & Field Dispatch (`pkb_inner_field_at_66c`) -/

theorem pkb_err_push_u_at_580 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x580#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗
        E.ErrHeap 0 errPIn errSIn)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_tier E 0 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb (by decide) hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (pkb_err_push_at_580 (r := r) mErr depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      dq sdCur bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hCh]; exact hsp512) hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext hs hx9)
  dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_rw [prostDecodeErrLe_of_err0 E.Block 2 errPtr]; sep_frame

theorem pkb_err_word_u_at_570 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x570#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    paCur saCur physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (pkb_err_word_at_570 (r := r) mErr depth k selfPtr bufPtrPtr slicePtr dataPtr kindWord
      dq sdCur bs res paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2 hres hk11 hkw
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
      (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext hs hx8)
  dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_frame

private theorem pkb_err_field_push_u_at_9f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hpa : physOut + E.errPushP ≤ errPIn) (hsa : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r)
    (hx1 : r.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_129Atom.id) (hx3 : r.x3 = fieldPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x9f0#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗ SsWithoutPkbOwn E.Block selfPtr sd ∗
        RustVecU8Own E.Block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
        ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗ ptsTo (selfPtr + 0x144#64) .full pad ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_ss_err_from_tier E 0 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb (by decide) hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
  refine Reaches.mono_pre ?_
    (pkb_err_field_push_at_9f0 (r := r) mErr depth selfPtr bufPtrPtr slicePtr dataPtr errPtr fieldPtr
      dq sd pkb pad bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hCh]; exact hsp512) hd2 hres h344 hpad4 (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext hs hx1 hx3)
  dsimp only [SsSavedArea, ptsToU64]; rw [hSub, hBlk]; sep_frame

private theorem pkbField_unk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {d : Nat} {pkb : ProtoPendingKyberData} {tag : Nat} {wt : WireType} {bs1 : List (BitVec 8)} (hge3 : 3 ≤ tag) :
    mergePendingKyberField d pkb tag wt bs1 = (skipUnknownAt d tag wt bs1).map (fun r => (pkb, r)) ∧
    E.pkbFieldP pkb tag wt bs1 = E.errP ∧ E.pkbFieldS pkb tag wt bs1 = E.errS := by
  match tag with
  | 0 | 1 | 2 => omega
  | _ + 3 => exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
theorem pkb_inner_field_at_66c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32) (_htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.pkbFieldP pkb tag wt bs1 ≤ paCur) (hsa_f : E.pkbFieldS pkb tag wt bs1 ≤ saCur)
    (herr_none : mergePendingKyberField (depth - 1) pkb tag wt bs1 = none → res = none)
    (herr_pa : mergePendingKyberField (depth - 1) pkb tag wt bs1 = none →
      physOut ≤ paCur - E.pkbFieldP pkb tag wt bs1)
    (herr_sa : mergePendingKyberField (depth - 1) pkb tag wt bs1 = none →
      slotsOut ≤ saCur - E.pkbFieldS pkb tag wt bs1)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = selfPtr) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx3 : r.x3 = bufPtrPtr) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hx19 : r.x19.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hk_ok : ∀ (rNext : MachineRegs) (pkb' : ProtoPendingKyberData) (bs2 : List (BitVec 8))
        (paNext saNext : Nat),
      mergePendingKyberField (depth - 1) pkb tag wt bs1 = some (pkb', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → SsSavedRegs rb rNext →
      rNext.x0 = selfPtr → rNext.x3 = bufPtrPtr → rNext.x19 = r.x19 → rNext.x21 = r.x21 →
      paCur - E.pkbFieldP pkb tag wt bs1 ≤ paNext → saCur - E.pkbFieldS pkb tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x5d4#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗
          ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x66c#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full { sd with pendingKyberPreKey := some pkb } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := E.ssSubStack_bounds depth hd2
  have hst_int32 := hst_bnds.2.2.2.2.1; have hst_bytes := hst_bnds.2.2.2.2.2.1; have hst_skip := hst_bnds.2.2.2.2.2.2.1
  have hv5c0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x5c0
  have hv690 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x690
  have hv6b0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x6b0
  have hsum := E.err_sum_eq; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x3 := bufPtrPtr,
      x8 := BitVec.ofNat 64 wt.toNat, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx3 hx8; subst hsp_r hx29_r hx0 hx1 hx3 hx8; rfl
  rw [hr_eq]
  have hunpack := unpack_session_pkb E.Block selfPtr { sd with pendingKyberPreKey := some pkb }
  rw [ssWithoutPkbOwn_upd] at hunpack; sep_rw [hunpack]; sym_open_inv as ⟨h344⟩
  dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨pad, _, hpad4⟩
  simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
             show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
  have hu160_s := ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd; dsimp only [SsSavedArea]
  by_cases ht1 : tag = 1
  · subst ht1
    simp only [mergePendingKyberField, ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    sym_steps; have hval4 := add_off_bound h344 (off := 0x140) (sz := 4) (by decide)
    sym_call (E.sub_int32_merge_ok wt (selfPtr + 0x140#64) bufPtrPtr slicePtr dataPtr dq pkb.preKeyId bs bs1 paCur saCur)
    have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
    cases hres_m : mergeInt32 wt bs1 with
    | some p =>
      rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x5d4; sym_bind_regs rNext
      have hpack := pack_session_with_pkb E.Block selfPtr sd { pkb with preKeyId := val } pad h344 hpad4
      exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hpack]; sep_frame)
        (hk_ok rNext { pkb with preKeyId := val } bs2 paCur saCur (by rw [hres_m]; rfl)
          hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
    | none =>
      dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [hu160_s]; sym_steps to 0x9f0; sym_bind_regs rErr
        exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
          (pkb_err_field_push_u_at_9f0 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom.id) dq sd pkb pad bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp512 hd2 hres_n h344 hpad4
            (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl)
      · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz
  · sym_steps; sym_branch heq1
    · exact False.elim (false_of_beq32_true ht1 htag29 (by decide) heq1)
    · by_cases ht2 : tag = 2
      · subst ht2
        simp only [mergePendingKyberField, ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
        sym_steps
        sym_call (E.sub_bytes_merge_ok wt (selfPtr + 0x128#64) bufPtrPtr slicePtr dataPtr dq pkb.ciphertext bs bs1 paCur saCur)
        have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
        cases hres_m : mergeBytes wt bs1 with
        | some p =>
          rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
          rw [hx0_0]; sym_steps to 0x5d4; sym_bind_regs rNext
          have hpack := pack_session_with_pkb E.Block selfPtr sd { pkb with ciphertext := valBs } pad h344 hpad4
          exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hpack]; sep_frame)
            (hk_ok rNext { pkb with ciphertext := valBs } bs2 (paCur - E.bytesP wt bs1) (saCur - E.bytesS wt bs1)
              (by rw [hres_m]; rfl) hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs)
              rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
        | none =>
          dsimp only; have hres_n := herr_none (by rw [hres_m]; rfl)
          have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
          refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
          sym_branch hcbz
          · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
          · rw [hu160_s]; sym_steps to 0x9f0; sym_bind_regs rErr
            exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
              (pkb_err_field_push_u_at_9f0 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_63Atom.id) dq sd pkb pad bs res
                ((paCur - E.bytesP wt bs1) + E.errPushP) ((saCur - E.bytesS wt bs1) + E.errPushS)
                physOut slotsOut rb hsp hsp512 hd2 hres_n h344 hpad4 (by omega) (by omega)
                hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl rfl)
      · obtain ⟨hunk_m, hunk_p, hunk_s⟩ := pkbField_unk_eq E (d := depth - 1) (pkb := pkb) (tag := tag) (wt := wt) (bs1 := bs1) (by omega)
        rw [hunk_p] at hpa_f herr_pa hk_ok; rw [hunk_s] at hsa_f herr_sa hk_ok
        sym_steps; sym_branch hne2
        · sym_steps; have hw3 : r.x19.truncate 32 = BitVec.ofNat 32 (depth - 1) := hx19
          have hd_lt : depth - 1 < 2 ^ 32 := by omega
          sym_call (E.sub_skip_field_ok wt tag (depth - 1) bufPtrPtr slicePtr dataPtr dq bs bs1 paCur saCur)
          have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
          have hpack := pack_session_with_pkb E.Block selfPtr sd pkb pad h344 hpad4
          cases hres_m : skipUnknownAt (depth - 1) tag wt bs1 with
          | some bs2 =>
            dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
            rw [hx0_0]; sym_steps to 0x5d4; sym_bind_regs rNext
            exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hpack]; sep_frame)
              (hk_ok rNext pkb bs2 paCur saCur (by rw [hunk_m, hres_m]; rfl)
                hbs2_le hbs2_drop (ssSavedRegs_post_call rNext hs hcall_cs) rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
          | none =>
            dsimp only; have hres_n := herr_none (by rw [hunk_m, hres_m]; rfl)
            have hpa_o := herr_pa (by rw [hunk_m, hres_m]; rfl); have hsa_o := herr_sa (by rw [hunk_m, hres_m]; rfl)
            refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
            sym_steps; sym_branch hcbnz
            · sym_bind_regs rErr
              exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hpack]; sep_frame)
                (pkb_err_push_u_at_580 (r := rErr) E depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
                  dq { sd with pendingKyberPreKey := some pkb } bs res (paCur - E.err72P) (saCur - E.err72S)
                  physOut slotsOut rb hsp hsp512 hd2 hres_n (by omega) (by omega)
                  hpl hcode (ssSavedRegs_post_call rErr hs hcall_cs) rfl)
            · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz
        · exact False.elim (false_of_bne32_false ht2 htag29 (by decide) hne2)

end LibsignalBinary.Proofs.Protocol.SessionMerge4c
