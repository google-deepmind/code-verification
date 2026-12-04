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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CoreVerify3b
import LibsignalBinary.Proofs.Protocol.CoreVerify3

/-!
# `P002` `IdentityKeyPair::try_from` Field-Merge Arms (`Protocol.CoreVerify4a`)

Proves the `+0x06c` post-merge loop continuation and the three protobuf field-merge arms
(`+0x05c` `private_key` tag 2, `+0x108` `public_key` tag 1, and `+0x11c` `skip_field`) for
`IdentityKeyPair::try_from` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  ptsTo ptsToU64 ptsToUninit regsOwn
  ptsToUninit_add pure_sepConj_intro_left
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes recursionLimit skipField)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorBoxOwn RustVecU8Own speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  bytesMergeStepPhys prostBytesMergeSubStack
  prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostDecodeErr0Own_peek_nz
  prostSkipFieldSpec_frameX16 prostSkipFieldSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  cursor_chain_ptr drop_chain mergeBytes_some_suffix prostBytesMergeStepPhys_le
  prostCost72_bounds prostDecodeErr0Own_to_box4 prostDecodeSubStack
  prostDecodeSubStack_bounds prostLoopPhys prostLoopSlots
  ptsTo_split_at_drop skipField_some_suffix
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdentityKeyPairResultOwn IdkpFieldsStackOwn IdkpPost IdkpSavedArea
  IdkpSavedRegsLoop identityKeyPairTryFromAtom
  idkpSavedRegsLoop_after_call idkpSavedRegsLoop_step idkpSavedRegsX24_step
  idkp_off_eq idkp_reaches_forget idkp_sub224_align16 idkp_sub224_bound
  idkp_uninit_split ofNat64_eq_zero_iff reaches_perm_from_2nd tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3b (
  idkp_err_at_25c idkp_push_tag1_at_344 idkp_push_tag2_at_368
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3 (idkp_loop_exit_at_2b8)

attribute [local simp]
  prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostSkipFieldSpec_frameX16 prostSkipFieldSpec_frameX30

attribute [local irreducible]
  prostDecodeSubStack prostBytesMergeSubStack bytesMergeStepPhys decodeFieldsLoop
  RustVecU8Own IdentityKeyPairResultOwn ProstDecodeErr0Own ProstDecodeErrorBoxOwn

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

theorem wt_ofNat64_trunc8 (wt : WireType) :
    (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by
  cases wt <;> decide

theorem tag_ze64_trunc32 (tag32 : BitVec 32) :
    (BitVec.zeroExtend 64 tag32).truncate 32 = tag32 := by
  bv_omega

theorem idkp_err_of_decode_none {bs : List (BitVec 8)}
    (hnone : IdentityKeyPairStructure.decode bs = none) :
    tryFromIdentityKeyPair bs = .error .invalidProtobufEncoding := by
  simp [tryFromIdentityKeyPair, hnone]

theorem idkp_loop_bm_next {physMin slotsMin curLen restLen nextLen step paCur saCur pa sa : Nat}
    (hr : restLen + 1 ≤ curLen) (hn : nextLen + 1 ≤ restLen)
    (hs : step ≤ 2 * 2200000)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur) (hsa : slotsMin + prostLoopSlots curLen ≤ saCur)
    (hpa_le : paCur - 2 * step ≤ pa) (hsa_le : saCur - 72 ≤ sa) :
    nextLen < curLen ∧
    physMin + prostLoopPhys nextLen ≤ pa ∧
    slotsMin + prostLoopSlots nextLen ≤ sa := by
  unfold prostLoopPhys prostLoopSlots at *; omega

theorem idkp_loop_bm_err {physMin slotsMin curLen step paCur saCur pa sa : Nat}
    (hs : step ≤ 2 * 2200000)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur) (hsa : slotsMin + prostLoopSlots curLen ≤ saCur)
    (hpa_le : paCur - 2 * step ≤ pa) (hsa_le : saCur - 72 ≤ sa) :
    2200000 ≤ pa ∧ 36 ≤ sa ∧ physMin ≤ pa - 2200000 ∧ slotsMin ≤ sa - 36 := by
  unfold prostLoopPhys prostLoopSlots at *; omega

theorem idkp_loop_step_next {physMin slotsMin curLen restLen nextLen paCur saCur : Nat}
    (hr : restLen + 1 ≤ curLen) (hn : nextLen ≤ restLen)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur) (hsa : slotsMin + prostLoopSlots curLen ≤ saCur) :
    nextLen < curLen ∧
    physMin + prostLoopPhys nextLen ≤ paCur ∧
    slotsMin + prostLoopSlots nextLen ≤ saCur := by
  unfold prostLoopPhys prostLoopSlots at *; omega

theorem idkp_loop_cost72_err {physMin slotsMin curLen cPhys cSlots paCur saCur : Nat}
    (hc : cPhys ≤ 2200000 ∧ cSlots ≤ 36)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur) (hsa : slotsMin + prostLoopSlots curLen ≤ saCur) :
    cPhys ≤ paCur ∧ cSlots ≤ saCur ∧
    2200000 ≤ paCur - cPhys ∧ 36 ≤ saCur - cSlots ∧
    physMin ≤ paCur - cPhys - 2200000 ∧ slotsMin ≤ saCur - cSlots - 36 ∧
    physMin ≤ paCur - cPhys ∧ slotsMin ≤ saCur - cSlots := by
  unfold prostLoopPhys prostLoopSlots at *; omega

/-! ## 1. Loop Induction Hypothesis & Post-Merge Continuation (`+0x06c..+0x078`) -/

@[expose] def IdkpLoopIH {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physMin slotsMin stackCap : Nat) (rb : MachineRegs) (curLen : Nat) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (r : MachineRegs) (st' : IdentityKeyPairStructure)
    (paNext saNext : Nat),
    nextBs.length < curLen →
    1 ≤ nextBs.length →
    nextBs.length ≤ bs.length →
    nextBs = bs.drop (bs.length - nextBs.length) →
    IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs →
    physMin + prostLoopPhys nextBs.length ≤ paNext →
    slotsMin + prostLoopSlots nextBs.length ≤ saNext →
    IdkpSavedRegsLoop rb r →
    r.x23 = (rb.sp - 224#64) + 32#64 →
    r.x22 = (rb.sp - 224#64) + 40#64 →
    r.x2 = BitVec.ofNat 64 nextBs.length →
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st' ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paNext saNext)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb)

theorem idkp_cont_at_6c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st' : IdentityKeyPairStructure) (dqSlice : Dfrac) (bs nextBs : List (BitVec 8))
    (curLen paNext saNext physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (hlt : nextBs.length < curLen) (hnext_le : nextBs.length ≤ bs.length)
    (hd_next : nextBs = bs.drop (bs.length - nextBs.length))
    (hinv : IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hpa : physMin + prostLoopPhys nextBs.length ≤ paNext)
    (hsa : slotsMin + prostLoopSlots nextBs.length ≤ saNext)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hs : IdkpSavedRegsLoop rb r)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x06c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st' ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paNext saNext)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  dsimp only [IdkpSavedArea]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
  rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
  dsimp only [ptsToU64]
  sym_steps; sym_branch hzero
  · have hlen0 : nextBs.length = 0 :=
      (ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hzero
    have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hdec_bs : IdentityKeyPairStructure.decode bs = some st' := by
      rw [hinv]; delta decodeFieldsLoop; rfl
    refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 32#64)
      (leBytes64 (slicePtr + BitVec.ofNat 64 (bs.length - 0))) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 40#64) (leBytes64 0#64) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    have hm48 : ptsToUninit (rb.sp - 224#64) 48 =
        (ptsToUninit (rb.sp - 224#64) 32 ∗
         ptsToUninit (rb.sp - 224#64 + 32#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 40#64) 8) := by
      have h0 : ptsToUninit (rb.sp - 224#64) 48 = ptsToUninit ((rb.sp - 224#64) + 0#64) (48 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        idkp_uninit_split (rb.sp - 224#64) 0 32 48 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 32 8 48 (by omega) (by omega), BitVec.add_zero]
    apply reaches_perm_from_2nd
    · exact idkp_loop_exit_at_2b8 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        st' paNext saNext hsp hsp_cap hstack_sub hsret_bd hdec_bs
        (by unfold prostLoopPhys at hpa; omega)
        (by unfold prostLoopSlots at hsa; omega)
        hpl hcore hrt hm hlog hlog_align hlog_bnd (idkpSavedRegsX24_step hs.2)
    · dsimp only [IdkpSavedArea]; rw [hm48]; sep_frame
  · have hpos : 1 ≤ nextBs.length := by
      by_contra hc; have h0 : nextBs.length = 0 := by omega
      simp [h0] at hzero
    have hcur_pack :
        (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
         ptsTo (rb.sp - 224#64 + 32#64) .full
           (leBytes64 (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length))) ∗
         ptsTo (rb.sp - 224#64 + 40#64) .full (leBytes64 (BitVec.ofNat 64 nextBs.length))) ⊢
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by
      unfold ProstBufCursorOwn
      rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨hc168, hc32, hcData⟩ Entails.rfl
    apply reaches_perm_from_2nd
    · exact hih nextBs _ st' paNext saNext hlt hpos hnext_le hd_next hinv hpa hsa
        (idkpSavedRegsLoop_step hs) rfl (by bv_omega) rfl
    · dsimp only [IdkpSavedArea]; sep_rw [hcur_pack]; sep_frame

/-! ## 2. Field-Merge Arms (`+0x05c` Tag 2, `+0x108` Tag 1, `+0x11c` Skip) -/

theorem idkp_tag2_at_5c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (wt : WireType)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ bs.length)
    (hd_rest : rest = bs.drop (bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode bs =
      match IdentityKeyPairStructure.mergeField st 2 wt rest with
      | none => none
      | some (st', nextBs) =>
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curLen ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r) (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x05c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv64 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x064
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hbm_st : 224 + prostBytesMergeSubStack m ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.1; omega
  rcases idkp_off_eq (rb.sp - 224#64) with ⟨_, _, _, hoff168, h48_24, _, _, _, _, _⟩
  obtain ⟨hstep_le, hmax_req⟩ :=
    prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hbs_cap; omega)
  have hlen62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hpa_pre : 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ paCur := by
    unfold prostLoopPhys at hpa; omega
  have hsa_pre : 72 ≤ saCur := by unfold prostLoopSlots at hsa; omega
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hrest_le hd_rest
  let restPtr := slicePtr + BitVec.ofNat 64 (bs.length - rest.length)
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x8,
      x21 := (rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hsplit]
  sym_steps
  have hpure_bm : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      (rb.sp - 224#64 + 48#64) + 24#64 = rb.sp - 224#64 + 72#64 ∧
      (rb.sp - 224#64 + 144#64) + 24#64 = rb.sp - 224#64 + 168#64 ∧
      rest.length < 2 ^ 62 ∧ Nat.max 72 (2 * rest.length) ≤ MAX_MALLOC_REQ ∧
      2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ paCur ∧ 72 ≤ saCur :=
    ⟨wt_ofNat64_trunc8 wt, h48_24, hoff168, hlen62, hmax_req, hpa_pre, hsa_pre⟩
  sym_call (hprost.bytes_merge_vec_ok wt (rb.sp - 224#64 + 72#64) (rb.sp - 224#64 + 168#64)
    (rb.sp - 224#64 + 32#64) restPtr dqSlice st.privateKey rest paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p
    dsimp only
    sym_open_inv as ⟨pa, sa, hx0_0, hpa_le, hsa_le⟩
    obtain ⟨_, hnext_lt_rest, hd_next_rest⟩ := mergeBytes_some_suffix hm_eq
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest (by omega) hd_next_rest
    have hptr_eq := cursor_chain_ptr slicePtr (nextLen := nextBs.length)
      (by unfold FILE_CAP at hbs_cap; omega) hrest_le (by omega)
    dsimp only [restPtr]
    rw [hx0_0, hptr_eq]
    sym_steps
    have hinv' : IdentityKeyPairStructure.decode bs = decodeFieldsLoop
        IdentityKeyPairStructure.mergeField nextBs.length { st with privateKey := valBs } nextBs := by
      rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl
    obtain ⟨hlt_cur, hpa_n, hsa_n⟩ := idkp_loop_bm_next hrest_lt hnext_lt_rest hstep_le hpa hsa hpa_le hsa_le
    apply reaches_perm_from_2nd
    · exact idkp_cont_at_6c m slicePtr { st with privateKey := valBs } dqSlice bs nextBs curLen
        pa sa physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hbs_cap
        hlt_cur hnext_le hd_next hinv' hpa_n hsa_n
        hpl hcore hrt hm hlog hlog_align hlog_bnd (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hsplit]; sep_frame
  | none =>
    dsimp only
    sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    obtain ⟨hpa_p, hsa_p, hpa_m, hsa_m⟩ := idkp_loop_bm_err hstep_le hpa hsa hpa_le hsa_le
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbnz
    · have hnone : IdentityKeyPairStructure.decode bs = none := by
        rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl
      rw [idkp_err_of_decode_none hnone]
      dsimp only [ptsToU64]
      refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hm48 := ptsToUninit_add (addr := rb.sp - 224#64) (m := 32) (n := 16) (by decide)
      apply reaches_perm_from_2nd
      · exact idkp_push_tag2_at_368 m slicePtr dqSlice bs physMin slotsMin stackCap rb
          _ st pa sa hsp hsp_cap hstack_sub hsret_bd hpa_p hsa_p hpa_m hsa_m
          hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48, hsplit]; sep_frame
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz

theorem idkp_tag1_at_108 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (wt : WireType)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ bs.length)
    (hd_rest : rest = bs.drop (bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode bs =
      match IdentityKeyPairStructure.mergeField st 1 wt rest with
      | none => none
      | some (st', nextBs) =>
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curLen ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r) (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x108#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv110 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x110
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hbm_st : 224 + prostBytesMergeSubStack m ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.1; omega
  have hoff168 := (idkp_off_eq (rb.sp - 224#64)).2.2.2.1
  obtain ⟨hstep_le, hmax_req⟩ :=
    prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hbs_cap; omega)
  have hlen62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hpa_pre : 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ paCur := by
    unfold prostLoopPhys at hpa; omega
  have hsa_pre : 72 ≤ saCur := by unfold prostLoopSlots at hsa; omega
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hrest_le hd_rest
  let restPtr := slicePtr + BitVec.ofNat 64 (bs.length - rest.length)
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x8,
      x21 := (rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hsplit]
  sym_steps
  have hpure_bm : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      (rb.sp - 224#64) + 48#64 = rb.sp - 224#64 + 48#64 ∧
      (rb.sp - 224#64 + 144#64) + 24#64 = rb.sp - 224#64 + 168#64 ∧
      rest.length < 2 ^ 62 ∧ Nat.max 72 (2 * rest.length) ≤ MAX_MALLOC_REQ ∧
      2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ paCur ∧ 72 ≤ saCur :=
    ⟨wt_ofNat64_trunc8 wt, rfl, hoff168, hlen62, hmax_req, hpa_pre, hsa_pre⟩
  sym_call (hprost.bytes_merge_vec_ok wt (rb.sp - 224#64 + 48#64) (rb.sp - 224#64 + 168#64)
    (rb.sp - 224#64 + 32#64) restPtr dqSlice st.publicKey rest paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p
    dsimp only
    sym_open_inv as ⟨pa, sa, hx0_0, hpa_le, hsa_le⟩
    obtain ⟨_, hnext_lt_rest, hd_next_rest⟩ := mergeBytes_some_suffix hm_eq
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest (by omega) hd_next_rest
    have hptr_eq := cursor_chain_ptr slicePtr (nextLen := nextBs.length)
      (by unfold FILE_CAP at hbs_cap; omega) hrest_le (by omega)
    dsimp only [restPtr]
    rw [hx0_0, hptr_eq]
    sym_steps
    have hinv' : IdentityKeyPairStructure.decode bs = decodeFieldsLoop
        IdentityKeyPairStructure.mergeField nextBs.length { st with publicKey := valBs } nextBs := by
      rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl
    obtain ⟨hlt_cur, hpa_n, hsa_n⟩ := idkp_loop_bm_next hrest_lt hnext_lt_rest hstep_le hpa hsa hpa_le hsa_le
    apply reaches_perm_from_2nd
    · exact idkp_cont_at_6c m slicePtr { st with publicKey := valBs } dqSlice bs nextBs curLen
        pa sa physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hbs_cap
        hlt_cur hnext_le hd_next hinv' hpa_n hsa_n
        hpl hcore hrt hm hlog hlog_align hlog_bnd (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hsplit]; sep_frame
  | none =>
    dsimp only
    sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    obtain ⟨hpa_p, hsa_p, hpa_m, hsa_m⟩ := idkp_loop_bm_err hstep_le hpa hsa hpa_le hsa_le
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_step
      have hnone : IdentityKeyPairStructure.decode bs = none := by
        rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl
      rw [idkp_err_of_decode_none hnone]
      dsimp only [ptsToU64]
      refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hm48 := ptsToUninit_add (addr := rb.sp - 224#64) (m := 32) (n := 16) (by decide)
      apply reaches_perm_from_2nd
      · exact idkp_push_tag1_at_344 m slicePtr dqSlice bs physMin slotsMin stackCap rb
          _ st pa sa hsp hsp_cap hstack_sub hsret_bd hpa_p hsa_p hpa_m hsa_m
          hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48, hsplit]; sep_frame

theorem idkp_skip_at_11c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (wt : WireType) (tag32 : BitVec 32)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ bs.length)
    (hd_rest : rest = bs.drop (bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode bs =
      match skipUnknown st tag32.toNat wt rest with
      | none => none
      | some (st', nextBs) =>
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hpa : physMin + prostLoopPhys curLen ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curLen ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hx1 : r.x1 = BitVec.zeroExtend 64 tag32)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x11c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv124 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x124
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hsk_st : 96 * (100 + 1) + 192 + m.mallocStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.1; omega
  have hoff168 := (idkp_off_eq (rb.sp - 224#64)).2.2.2.1
  have hc72 := prostCost72_bounds
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hrest_le hd_rest
  let restPtr := slicePtr + BitVec.ofNat 64 (bs.length - rest.length)
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x1 := BitVec.zeroExtend 64 tag32, x19 := rb.x8,
      x21 := (rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx1 hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx1 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hsplit]
  sym_steps
  have hpure_sk : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      (BitVec.zeroExtend 64 tag32).truncate 32 = tag32 ∧
      (rb.sp - 224#64 + 144#64) + 24#64 = rb.sp - 224#64 + 168#64 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)).truncate 32 = BitVec.ofNat 32 100 ∧
      100 < 2 ^ 32 ∧ rest.length < 2 ^ 64 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨wt_ofNat64_trunc8 wt, tag_ze64_trunc32 tag32, hoff168, rfl, by decide,
      by unfold FILE_CAP at hbs_cap; omega,
      by unfold prostLoopPhys at hpa; omega,
      by unfold prostLoopSlots at hsa; omega⟩
  sym_call (hprost.skip_field_ok wt tag32 100 (rb.sp - 224#64 + 168#64)
    (rb.sp - 224#64 + 32#64) restPtr dqSlice rest paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
  | some nextBs =>
    dsimp only
    sym_open_inv as ⟨hx0_0⟩
    obtain ⟨hnext_le_rest, hd_next_rest⟩ :=
      skipField_some_suffix (2 * rest.length + 2) 100 tag32.toNat wt rest nextBs hm_eq
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest hnext_le_rest hd_next_rest
    have hptr_eq := cursor_chain_ptr slicePtr (nextLen := nextBs.length)
      (by unfold FILE_CAP at hbs_cap; omega) hrest_le hnext_le_rest
    dsimp only [restPtr]
    rw [hx0_0, hptr_eq]
    sym_steps
    have hrl100 : recursionLimit = 100 := rfl
    have hinv' : IdentityKeyPairStructure.decode bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st nextBs := by
      rw [hinv_step]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl
    obtain ⟨hlt_cur, hpa_n, hsa_n⟩ := idkp_loop_step_next hrest_lt hnext_le_rest hpa hsa
    apply reaches_perm_from_2nd
    · exact idkp_cont_at_6c m slicePtr st dqSlice bs nextBs curLen
        paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hbs_cap
        hlt_cur hnext_le hd_next hinv' hpa_n hsa_n
        hpl hcore hrt hm hlog hlog_align hlog_bnd (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hsplit]; sep_frame
  | none =>
    dsimp only
    obtain ⟨_, _, _, _, _, _, hpa_m, hsa_m⟩ := idkp_loop_cost72_err hc72 hpa hsa
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_to_box4 m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_steps to 0x25c
      have hrl100 : recursionLimit = 100 := rfl
      have hnone : IdentityKeyPairStructure.decode bs = none := by
        rw [hinv_step]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl
      rw [idkp_err_of_decode_none hnone]
      dsimp only [ptsToU64]
      refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hm48 := ptsToUninit_add (addr := rb.sp - 224#64) (m := 32) (n := 16) (by decide)
      apply reaches_perm_from_2nd
      · exact idkp_err_at_25c m slicePtr dqSlice bs physMin slotsMin stackCap rb
          _ st (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          hsp hsp_cap hstack_sub hsret_bd hpa_m hsa_m
          hpl halloc hcore hrt hm (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48, hsplit]; sep_frame

end LibsignalBinary.Proofs.Protocol.CoreVerify4a
