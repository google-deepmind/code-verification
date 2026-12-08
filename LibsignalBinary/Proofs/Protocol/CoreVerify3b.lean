/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.DropGlue

/-!
# `P002` `IdentityKeyPair::try_from` Protobuf Error Continuations (`Protocol.CoreVerify3b`)

Proves the `prost::error::DecodeError` cleanup (`+0x25c..+0x2a0`), `DecodeError::from` preambles
(`+0x230`, `+0x23c`, `+0x248`, `+0x24c`), and `DecodeError::push` preambles (`+0x344`, `+0x368`,
`+0x388`) for `IdentityKeyPair::try_from` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify3b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  emp ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorBoxOwn ProstDecodeErrorInnerOwn ProstKindNonOwning
  ProstStackEntry RustVecU8Own speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  drop_glue_decode_error_box_atom_ok dropGlueDecodeErrorBoxSpec_frameX16
  dropGlueDecodeErrorBoxSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostCost72_bounds prostDecodeErrInner_to_box4 prostDecodeSubStack
  prostDecodeSubStack_bounds prostKindNonOwning_of_word prostPush0_facts
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdkpFieldsStackOwn IdkpPost IdkpSavedArea IdkpSavedRegsX24
  dealloc_no_refund_in_runtime_ctx identityKeyPairTryFromAtom
  idkpSavedRegsBase_step idkpSavedRegsX24_after_call idkpSavedRegsX24_step
  idkp_off_eq idkp_reaches_clear_vec_buf idkp_reaches_forget idkp_reaches_mat
  idkp_ret_at_320 idkp_spe_copy_pack idkp_sub224_align16 idkp_sub224_bound
  idkp_uninit_split ofNat64_eq_zero_iff reaches_perm_from_2nd sret72_split_err
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_141Atom
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30

attribute [local irreducible] prostDecodeSubStack ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

section ProtobufErrors

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physMin slotsMin stackCap : Nat) (rb : MachineRegs)

theorem idkp_drop_err_at_288 {r : MachineRegs} (errPtr : BitVec 64) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : IdkpSavedRegsX24 rb r) (hx20 : r.x20 = errPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x288#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv28c := hpl.no_veneers identityKeyPairTryFromAtom.id 0x28c
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hdrop_st : 32 + m.freeStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.2.1; omega
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := errPtr, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx24_r hsp_r hx29_r hx19_r
    subst hx20 hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_steps
  sym_call (drop_glue_decode_error_box_atom_ok m errPtr 4 paCur saCur hpl halloc hrt hm)
  have hcs_d : CalleeSavedPreserved _ _ := ‹_›
  have hs_d := idkpSavedRegsX24_after_call hs hcs_d
  have hsret_sp : ptsToUninit rb.x8 72 =
      (ptsToUninit rb.x8 1 ∗ ptsToUninit (rb.x8 + 1#64) 7 ∗
       ptsToUninit (rb.x8 + 8#64) 8 ∗ ptsToUninit (rb.x8 + 16#64) 8 ∗
       ptsToUninit (rb.x8 + 24#64) 32 ∗ ptsToUninit (rb.x8 + 56#64) 16) := by
    rw [sret72_split_err rb.x8 hsret_bd,
        ptsToUninit_add (addr := rb.x8 + 8#64) (m := 8) (n := 8) (by decide),
        show (rb.x8 + 8#64) + 8#64 = rb.x8 + 16#64 by bv_omega, sepConj_assoc]
  rw [hsret_sp]
  refine idkp_reaches_mat (rb.x8 + 1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine idkp_reaches_mat (rb.x8 + 16#64) 8 (by sep_frame; exact Entails.rfl) fun w2bs hw2bs => ?_
  refine idkp_reaches_mat (rb.x8 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun mid32 hmid32 => ?_
  refine idkp_reaches_mat (rb.x8 + 56#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
  sym_steps to 0x320
  have hsub7 : (speTagBaseWord + 9#64) - 7#64 = speTagBaseWord + 2#64 := rfl
  have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  have hw2_rt : w2bs = leBytes64 (word64OfBytesLE w2bs 0) := by
    simpa [List.take_of_length_le (Nat.le_of_eq hw2bs)] using
      (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega)).symm
  rw [hsub7, h1b, hw2_rt]
  have hp8_16 : (ptsTo (rb.x8 + 8#64) .full (leBytes64 (speTagBaseWord + 2#64)) ∗
      ptsTo (rb.x8 + 16#64) .full (leBytes64 (word64OfBytesLE w2bs 0))) =
      ptsTo (rb.x8 + 8#64) .full
        (leBytes64 (speTagBaseWord + 2#64) ++ leBytes64 (word64OfBytesLE w2bs 0)) := by
    have h := ptsTo_append (addr := rb.x8 + 8#64) (dq := .full)
      (bs1 := leBytes64 (speTagBaseWord + 2#64)) (bs2 := leBytes64 (word64OfBytesLE w2bs 0))
      (by simp)
    rw [AtomSep.Pure.leBytes64_length, show (rb.x8 + 8#64) + 8#64 = rb.x8 + 16#64 by bv_omega] at h
    exact h.symm
  have hpack := idkp_spe_copy_pack (block := m.Block) rb.x8 (word64OfBytesLE w2bs 0) 2
    .invalidProtobufEncoding pad7 mid32 tail16 hsret_bd hpad7 hmid32 htail16
    (by decide) (by decide) (fun _ h => h)
  apply reaches_perm_from_2nd
  · exact idkp_ret_at_320 m slicePtr dqSlice bs physMin slotsMin stackCap rb
      (.error .invalidProtobufEncoding) paCur saCur hsp hsp_cap hstack_sub hpa_min hsa_min hcore
      (idkpSavedRegsBase_step hs_d.2)
  · dsimp only [IdkpSavedArea]; sep_rw [Entails.of_eq hp8_16]; sep_rw [hpack]; sep_frame

private theorem idkp_err_free_priv_at_274 {r : MachineRegs} (errPtr privPtr : BitVec 64)
    (privCap paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hc_63 : privCap < 2 ^ 63) (hp_ne : privPtr ≠ 0#64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : IdkpSavedRegsX24 rb r)
    (hx20 : r.x20 = errPtr) (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx22 : r.x22 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x274#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
        ptsToUninit rb.x8 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv284 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x284
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hfree_st : m.freeStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.2.2.1; omega
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := errPtr, x21 := BitVec.ofNat 64 privCap, x22 := privPtr,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx21 hx22 hx24_r hsp_r hx29_r hx19_r
    subst hx20 hx21 hx22 hx24_r hsp_r hx29_r hx19_r; rfl]
  by_cases hc : privCap = 0
  · subst hc; simp only [↓reduceIte]; sym_branch hcbz
    apply reaches_perm_from_2nd
    · exact idkp_drop_err_at_288 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        errPtr paCur saCur hsp hsp_cap hstack_sub hsret_bd hpa_min hsa_min
        hpl halloc hcore hrt hm (idkpSavedRegsX24_step hs) rfl
    · dsimp only [IdkpSavedArea]; sep_frame
  · simp only [hc, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 privCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_branch hcbz; sym_steps
    sym_call (dealloc_no_refund_in_runtime_ctx m privPtr privCap paCur saCur hpl hrt hm)
    have hcs_c : CalleeSavedPreserved _ _ := ‹_›
    apply reaches_perm_from_2nd
    · exact idkp_drop_err_at_288 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        errPtr paCur saCur hsp hsp_cap hstack_sub hsret_bd hpa_min hsa_min
        hpl halloc hcore hrt hm (idkpSavedRegsX24_after_call hs hcs_c) rfl
    · dsimp only [IdkpSavedArea]; sep_frame

theorem idkp_err_at_25c {r : MachineRegs} (errPtr : BitVec 64)
    (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : IdkpSavedRegsX24 rb r) (hx20 : r.x20 = errPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv270 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x270
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hfree_st : m.freeStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.2.2.1; omega
  rcases idkp_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, h48_8, h48_16, h72_8, h72_16, _⟩
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := errPtr, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx24_r hsp_r hx29_r hx19_r
    subst hx20 hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_open_inv [RustVecU8Own] as
    ⟨pubCap, pubPtr, privCap, privPtr, _, hlePub, hcPub63, hpPubNe, hbdPub, _, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩
  dsimp only [ptsToU64]; rw [h48_8, h48_16, h72_8, h72_16]
  refine idkp_reaches_clear_vec_buf m.Block pubPtr pubCap st.publicKey hlePub hbdPub
    (by sep_frame; exact Entails.rfl) ?_
  refine idkp_reaches_clear_vec_buf m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    (by sep_frame; exact Entails.rfl) ?_
  have hmerge144 : ptsToUninit (rb.sp - 224#64) 144 =
      (ptsToUninit (rb.sp - 224#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 48#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 56#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 64#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 88#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 96#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 224#64) 144 = ptsToUninit ((rb.sp - 224#64) + 0#64) (144 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      idkp_uninit_split (rb.sp - 224#64) 0 48 144 (by omega) (by omega),
      idkp_uninit_split (rb.sp - 224#64) 48 8 144 (by omega) (by omega),
      idkp_uninit_split (rb.sp - 224#64) 56 8 144 (by omega) (by omega),
      idkp_uninit_split (rb.sp - 224#64) 64 8 144 (by omega) (by omega),
      idkp_uninit_split (rb.sp - 224#64) 72 16 144 (by omega) (by omega),
      idkp_uninit_split (rb.sp - 224#64) 88 8 144 (by omega) (by omega), BitVec.add_zero]
  have hp72 : (ptsTo (rb.sp - 224#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap)) ∗
      ptsTo (rb.sp - 224#64 + 80#64) .full (leBytes64 privPtr)) =
      ptsTo (rb.sp - 224#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privPtr) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 72#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 privCap)) (bs2 := leBytes64 privPtr)
      (by change 8 + 8 ≤ 2 ^ 64; decide)
    rw [show (leBytes64 (BitVec.ofNat 64 privCap)).length = 8 from rfl, h72_8] at h; exact h.symm
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _
    (by sep_rw [Entails.of_eq hp72]; exact Entails.rfl))) ?_
  by_cases hcPub : pubCap = 0
  · subst hcPub; simp only [↓reduceIte]; sym_steps 2; sym_branch hcbz
    refine idkp_reaches_forget (rb.sp - 224#64 + 48#64) (leBytes64 0#64) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 56#64) (leBytes64 pubPtr) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 64#64) (leBytes64 (BitVec.ofNat 64 st.publicKey.length)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 72#64) (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privPtr) 16 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 88#64) (leBytes64 (BitVec.ofNat 64 st.privateKey.length)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact idkp_err_free_priv_at_274 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        errPtr privPtr privCap paCur saCur hsp hsp_cap hstack_sub hsret_bd hcPriv63
        hpPrivNe hpa_min hsa_min hpl halloc hcore hrt hm (idkpSavedRegsX24_step hs) rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hmerge144]; sep_frame
  · simp only [hcPub, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 pubCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hcPub ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps 2; sym_branch hcbz; sym_steps
    sym_call (dealloc_no_refund_in_runtime_ctx m pubPtr pubCap paCur saCur hpl hrt hm)
    have hcs_c : CalleeSavedPreserved _ _ := ‹_›
    refine idkp_reaches_forget (rb.sp - 224#64 + 48#64) (leBytes64 (BitVec.ofNat 64 pubCap)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 56#64) (leBytes64 pubPtr) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 64#64) (leBytes64 (BitVec.ofNat 64 st.publicKey.length)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 72#64) (leBytes64 (BitVec.ofNat 64 privCap) ++ leBytes64 privPtr) 16 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 88#64) (leBytes64 (BitVec.ofNat 64 st.privateKey.length)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact idkp_err_free_priv_at_274 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        errPtr privPtr privCap paCur saCur hsp hsp_cap hstack_sub hsret_bd hcPriv63
        hpPrivNe hpa_min hsa_min hpl halloc hcore hrt hm
        (idkpSavedRegsX24_after_call hs hcs_c) rfl rfl rfl
    · dsimp only [IdkpSavedArea]; rw [hmerge144]; sep_frame

private theorem idkp_from_at_24c {r : MachineRegs} (k : Nat) (pad40 : List (BitVec 8))
    (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hk11 : k < 11) (hpad40 : pad40.length = 40)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r)
    (hx8 : r.x8 = speTagBaseWord + BitVec.ofNat 64 k) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x24c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗ ptsTo (rb.sp - 224#64 + 104#64) .full pad40 ∗
        ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗ ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv254 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x254
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hfrom_st : 32 + m.mallocStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.1; omega
  have hc72 := prostCost72_bounds; have hoff96 := (idkp_off_eq (rb.sp - 224#64)).1
  have hk_bd : (rb.sp - 224#64 + 96#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 96 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 96 < 2 ^ 64)]; omega
  let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
  have hkind_len : kindBs.length = 48 := by simp [kindBs, hpad40]
  have hkind_no : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := speTagBaseWord + BitVec.ofNat 64 k, x19 := rb.x8,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx8 hx24_r hsp_r hx29_r hx19_r; subst hx8 hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [← hoff96]; sym_steps; rw [hoff96]
  have hjoin : (ptsTo (rb.sp - 224#64 + 96#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) ∗
      ptsTo (rb.sp - 224#64 + 104#64) .full pad40) = ptsTo (rb.sp - 224#64 + 96#64) .full kindBs := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 96#64) (dq := .full)
      (bs1 := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)) (bs2 := pad40) (by simp [hpad40])
    rw [AtomSep.Pure.leBytes64_length,
        show (rb.sp - 224#64 + 96#64) + 8#64 = rb.sp - 224#64 + 104#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hjoin]
  have hpa72 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72 ≤ paCur := by omega
  have hsa72 : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72 ≤ saCur := by omega
  sym_call (hwire.prost_err_from_ok (rb.sp - 224#64 + 96#64) .full kindBs paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsX24_after_call hs hcs_c
  have hbox := prostDecodeErrInner_to_box4 m.Block (callRetRegs hcs_c).x0 (c := 0) [] hkind_no (by decide)
  sep_rw [hbox]
  sym_steps to 0x25c
  refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) kindBs 48 hkind_len
    (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd
  · exact idkp_err_at_25c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      (callRetRegs hcs_c).x0 st
      (paCur - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 72)
      (saCur - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 72)
      hsp hsp_cap hstack_sub hsret_bd (by omega) (by omega) hpl halloc hcore hrt hm
      (idkpSavedRegsX24_step hs_c) rfl
  · dsimp only [IdkpSavedArea]; sep_frame

theorem idkp_from_at_230 {r : MachineRegs} (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x230#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hoff104 := (idkp_off_eq (rb.sp - 224#64)).2.1
  have hs48 : ptsToUninit (rb.sp - 224#64 + 96#64) 48 =
      (ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 112#64) 32) := by
    rw [idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 104 8 144 (by omega) (by omega)]
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx24_r hsp_r hx29_r hx19_r; subst hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hs48, ← hoff104]
  refine idkp_reaches_mat (rb.sp - 224#64 + 112#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
  sym_steps to 0x24c; rw [hoff104]
  have hj40 : (ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 r.x20) ∗
      ptsTo (rb.sp - 224#64 + 112#64) .full pad32) =
      ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 r.x20 ++ pad32) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 104#64) (dq := .full)
      (bs1 := leBytes64 r.x20) (bs2 := pad32) (by simp [hpad32])
    rw [AtomSep.Pure.leBytes64_length,
        show (rb.sp - 224#64 + 104#64) + 8#64 = rb.sp - 224#64 + 112#64 by bv_omega] at h
    exact h.symm
  apply reaches_perm_from_2nd
  · exact idkp_from_at_24c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      4 (leBytes64 r.x20 ++ pad32) st paCur saCur hsp hsp_cap hstack_sub hsret_bd
      (by decide) (by simp [hpad32]) hpa_from hsa_from hpa_min hsa_min
      hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs) rfl
  · dsimp only [IdkpSavedArea]; sep_rw [Entails.of_eq hj40]; sep_frame

theorem idkp_from_at_23c {r : MachineRegs} (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x23c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hoff104 := (idkp_off_eq (rb.sp - 224#64)).2.1
  have hs48 : ptsToUninit (rb.sp - 224#64 + 96#64) 48 =
      (ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 112#64) 32) := by
    rw [idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 104 8 144 (by omega) (by omega)]
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx24_r hsp_r hx29_r hx19_r; subst hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hs48, ← hoff104]
  refine idkp_reaches_mat (rb.sp - 224#64 + 112#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
  sym_steps to 0x24c; rw [hoff104]
  have hj40 : (ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 r.x0) ∗
      ptsTo (rb.sp - 224#64 + 112#64) .full pad32) =
      ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 r.x0 ++ pad32) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 104#64) (dq := .full)
      (bs1 := leBytes64 r.x0) (bs2 := pad32) (by simp [hpad32])
    rw [AtomSep.Pure.leBytes64_length,
        show (rb.sp - 224#64 + 104#64) + 8#64 = rb.sp - 224#64 + 112#64 by bv_omega] at h
    exact h.symm
  apply reaches_perm_from_2nd
  · exact idkp_from_at_24c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      3 (leBytes64 r.x0 ++ pad32) st paCur saCur hsp hsp_cap hstack_sub hsret_bd
      (by decide) (by simp [hpad32]) hpa_from hsa_from hpa_min hsa_min
      hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs) rfl
  · dsimp only [IdkpSavedArea]; sep_rw [Entails.of_eq hj40]; sep_frame

theorem idkp_from_at_248 {r : MachineRegs} (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_from : 2200000 ≤ paCur) (hsa_from : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x248#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hs48 := idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega)
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx24_r hsp_r hx29_r hx19_r; subst hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hs48]
  refine idkp_reaches_mat (rb.sp - 224#64 + 104#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
  sym_steps to 0x24c
  apply reaches_perm_from_2nd
  · exact idkp_from_at_24c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      5 pad40 st paCur saCur hsp hsp_cap hstack_sub hsret_bd
      (by decide) hpad40 hpa_from hsa_from hpa_min hsa_min
      hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs) rfl
  · dsimp only [IdkpSavedArea]; sep_frame

private theorem idkp_push_at_388 {r : MachineRegs}
    (errPtr msgPtr fieldPtr fieldLen : BitVec 64) (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r)
    (hx0 : r.x0 = rb.sp - 224#64 + 96#64) (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = 24#64)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x388#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToU64 (rb.sp - 224#64 + 96#64) .full errPtr ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 40 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ProstDecodeErr0Own m.Block errPtr ∗ ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv388 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x388
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hpush_st : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.1; omega
  have hoff96 := (idkp_off_eq (rb.sp - 224#64)).1
  obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts hpa_push hsa_push
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 224#64 + 96#64, x1 := msgPtr, x2 := 24#64, x3 := fieldPtr, x4 := fieldLen,
      x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx1 hx2 hx3 hx4 hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx1 hx2 hx3 hx4 hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry := ⟨msgPtr, 24#64, fieldPtr, fieldLen⟩
  sym_call (hwire.prost_err_push_ok (rb.sp - 224#64 + 96#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsX24_after_call hs hcs_c
  have hbox := prostDecodeErrInner_to_box4 m.Block errPtr [entry] hkind
    (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)
  sep_rw [hbox]; dsimp only [ptsToU64]; rw [← hoff96]; sym_steps to 0x25c; rw [hoff96]
  refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) (leBytes64 errPtr) 8 rfl
    (by sep_frame; exact Entails.rfl) ?_
  have hm48 := idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega)
  apply reaches_perm_from_2nd
  · exact idkp_err_at_25c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      errPtr st (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur)
      hsp hsp_cap hstack_sub hsret_bd (by omega) (by omega) hpl halloc hcore hrt hm
      (idkpSavedRegsX24_step hs_c) rfl
  · dsimp only [IdkpSavedArea]; rw [hm48]; sep_frame

theorem idkp_push_tag1_at_344 {r : MachineRegs} (errPtr : BitVec 64)
    (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x344#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ProstDecodeErr0Own m.Block errPtr ∗ ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hoff96 := (idkp_off_eq (rb.sp - 224#64)).1
  have hs48 := idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega)
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := errPtr, x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hs48]; sym_steps
  apply reaches_perm_from_2nd
  · exact idkp_push_at_388 m slicePtr dqSlice bs physMin slotsMin stackCap rb
      errPtr (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_141Atom.id)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_127Atom.id) 10#64
      st paCur saCur hsp hsp_cap hstack_sub hsret_bd hpa_push hsa_push hpa_min hsa_min
      hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs) hoff96 rfl rfl rfl rfl
  · dsimp only [IdkpSavedArea, ptsToU64]; sep_frame

theorem idkp_push_tag2_at_368 {r : MachineRegs} (errPtr : BitVec 64)
    (st : IdentityKeyPairStructure) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hpa_push : 2200000 ≤ paCur) (hsa_push : 36 ≤ saCur)
    (hpa_min : physMin ≤ paCur - 2200000) (hsa_min : slotsMin ≤ saCur - 36)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m) (hs : IdkpSavedRegsX24 rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x368#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ProstDecodeErr0Own m.Block errPtr ∗ ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hoff96 := (idkp_off_eq (rb.sp - 224#64)).1
  have hs48 := idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega)
  dsimp only [IdkpSavedArea]
  have hx24_r := hs.1; have hsp_r := hs.2.1; have hx29_r := hs.2.2.1; have hx19_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := errPtr, x19 := rb.x8, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx0 hx24_r hsp_r hx29_r hx19_r
    subst hx0 hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hs48]; sym_steps
  apply reaches_perm_from_2nd
  · exact idkp_push_at_388 m slicePtr dqSlice bs physMin slotsMin stackCap rb
      errPtr (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_141Atom.id)
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_128Atom.id) 11#64
      st paCur saCur hsp hsp_cap hstack_sub hsret_bd hpa_push hsa_push hpa_min hsa_min
      hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs) hoff96 rfl rfl rfl rfl
  · dsimp only [IdkpSavedArea, ptsToU64]; sep_frame

end ProtobufErrors

end LibsignalBinary.Proofs.Protocol.CoreVerify3b
