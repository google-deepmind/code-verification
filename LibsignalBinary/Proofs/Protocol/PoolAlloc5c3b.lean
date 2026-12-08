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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CodecsProst11
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3a

/-!
# Top-Level Pooled `prostBytesMergeVecAtom` Contract (`Protocol.PoolAlloc5c3b`)

Part of [LibsignalBinary](../../../README.md).

Packages `DeserExtDeps` and proves `prost_bytes_merge_pool_atom_ok` (`P038`, `248i`) over
`DeserHeap0` / `DeserErr`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b

open Arm64 (leBytes32 leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails GName
  ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists_elim sepExists_mono
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_uninit_of_full ptsTo_append ptsToUninit_add bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngIface MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn DecodeVarintSlowPost
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq slice16_to_uninit
  reaches_pull_pure_4 reaches_perm_from_2nd reaches_replace_from_2nd reaches_bupd_from_2nd
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31 ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (
  reaches_pull_exists_from_2nd reaches_pull_pure_from_2nd
  reaches_pull_pure_head2 reaches_pull_pure_after_sb
  ptsToU64_0_split32 ptsToU64_1_split32
)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (
  cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  mergeBytes_of_wt_ne mergeBytes_of_decode_none
  wmask_ff_eq_two_iff sp_sub224_bound uninit_split_at
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea csp_of_epilogue
  bytes_merge_err_from_at_f8
)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (
  ptsTo_append_at reaches_materialize_from_2nd reaches_stack_bound reaches_cursor_bounds
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap deserHeap0_lend mkDeserPoolIface
  protocolExtWire_deser decodeVarintSlowOk_deser
  protocolProstPrimitives_deser protocolMergeExtDeps_deser
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 (
  DeserErr deserPoolHeap_to_err mallocPhysCost_72_le
  prostBytesMergeSubStack_deser_eq prostBytesMergePoolSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3a (bytes_merge_pool_after_varint_at_0e0)

attribute [local irreducible] RustVecU8Own ProstDecodeErr0Own

attribute [local simp]
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30

/-! ## 1. `DeserExtDeps` Lifting Bundle & `sret24` Cleanup Helpers -/

/-- Bundle of external `Wire` + `Spqr.Varint` + `ProtocolCodecsCoreNoTryFromCtx` dependencies liftable to any
`mkDeserPoolIface`. -/
structure DeserExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] : Prop where
  codecs_ctx : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl
  wire_mod : WireSatisfiesModule pl
  wire_ctx : ctx ⊢ WireLoadedCtx pl
  wire_base : ∃ mBase : MallocngIface onExit pl, ProtocolExtWire onExit pl ctx mBase
  code_vs : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl
  sym_vs : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id
  ven_vs : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none

theorem DeserExtDeps.extWire {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolExtWire onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hw hd.wire_mod hd.wire_ctx hpl.runtime hrt hm

theorem DeserExtDeps.varintSlowOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    DecodeVarintSlowOk onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact decodeVarintSlowOk_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hw hd.wire_mod hd.wire_ctx hpl.runtime hrt hm hd.code_vs hd.sym_vs hd.ven_vs

theorem DeserExtDeps.prostPrimitives {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolProstPrimitives onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolProstPrimitives_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hpl hd.codecs_ctx halloc hrt hm hw hd.wire_mod hd.wire_ctx hd.code_vs hd.sym_vs hd.ven_vs

theorem DeserExtDeps.mergeExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolMergeExtDeps onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolMergeExtDeps_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hpl hd.codecs_ctx halloc hrt hm hw hd.wire_mod hd.wire_ctx hd.code_vs hd.sym_vs hd.ven_vs

private def callPreRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r0

private theorem sret24_ok_at_sp8_to_uninit160 (sp0 a b : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToUninit sp0 8 ∗
      ptsToU32 (sp0 + 8#64) .full w0 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full w1 ∗
      ptsToU64 ((sp0 + 8#64) + 8#64) .full a ∗ ptsToU64 ((sp0 + 8#64) + 16#64) .full b ∗
      ptsToUninit (sp0 + 32#64) 128) ⊢ AtomSep.bupd (ptsToUninit sp0 160) := by
  have h04 : (ptsToU32 (sp0 + 8#64) .full w0 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full w1) =
      ptsTo (sp0 + 8#64) .full (leBytes32 w0 ++ leBytes32 w1) := by
    have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full)
      (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])
    rw [show (leBytes32 w0).length = 4 by simp [leBytes32]] at h; exact h.symm
  have h824 : (ptsToU64 ((sp0 + 8#64) + 8#64) .full a ∗ ptsToU64 ((sp0 + 8#64) + 16#64) .full b) =
      ptsTo ((sp0 + 8#64) + 8#64) .full (leBytes64 a ++ leBytes64 b) := by
    rw [ptsToU64_pair_eq ((sp0 + 8#64) + 8#64) a b,
      show ((sp0 + 8#64) + 8#64) + 8#64 = (sp0 + 8#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
  have h024 : (ptsTo (sp0 + 8#64) .full (leBytes32 w0 ++ leBytes32 w1) ∗
      ptsTo ((sp0 + 8#64) + 8#64) .full (leBytes64 a ++ leBytes64 b)) =
      ptsTo (sp0 + 8#64) .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)) := by
    have hl8 : (leBytes32 w0 ++ leBytes32 w1).length = 8 := by simp [leBytes32]
    have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full)
      (bs1 := leBytes32 w0 ++ leBytes32 w1) (bs2 := leBytes64 a ++ leBytes64 b)
      (by simp [leBytes32, leBytes64])
    rw [hl8] at h; exact h.symm
  have hl24 : ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)).length = 24 := by
    simp [leBytes32, leBytes64]
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 24 ∗ ptsToUninit (sp0 + 32#64) 128) := by
    rw [ptsToUninit_add (addr := sp0) (m := 8) (n := 152) (by decide),
      ptsToUninit_add (addr := sp0 + 8#64) (m := 24) (n := 128) (by decide),
      show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢
      ptsTo (sp0 + 8#64) .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ leBytes64 b)) ∗
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 32#64) 128) by
    rw [← h024, ← h04, ← h824]; sep_perm) ?_
  rw [hu160, ← hl24]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (sp0 + 8#64) _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

private theorem sret24_err_at_sp8_to_uninit160 (sp0 boxPtr : BitVec 64) (pad8 : List (BitVec 8))
    (hpad8 : pad8.length = 8) (hbd : (sp0 + 8#64).toNat + 8 ≤ 2 ^ 64) :
    (ptsToUninit sp0 8 ∗
      ptsToU32 (sp0 + 8#64) .full 1#32 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full 0#32 ∗
      ptsToU64 ((sp0 + 8#64) + 8#64) .full boxPtr ∗ ptsTo ((sp0 + 8#64) + 16#64) .full pad8 ∗
      ptsToUninit (sp0 + 32#64) 128) ⊢ AtomSep.bupd (ptsToUninit sp0 160) := by
  have h1 : (ptsToU32 (sp0 + 8#64) .full 1#32 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full 0#32) =
      ptsToU64 (sp0 + 8#64) .full 1#64 := (ptsToU64_1_split32 (sp0 + 8#64) hbd).symm
  have h2 : (ptsToU64 (sp0 + 8#64) .full 1#64 ∗ ptsToU64 ((sp0 + 8#64) + 8#64) .full boxPtr) =
      ptsTo (sp0 + 8#64) .full (leBytes64 1#64 ++ leBytes64 boxPtr) :=
    (ptsToU64_pair_eq (sp0 + 8#64) 1#64 boxPtr).symm
  have h3 : (ptsTo (sp0 + 8#64) .full (leBytes64 1#64 ++ leBytes64 boxPtr) ∗
      ptsTo ((sp0 + 8#64) + 16#64) .full pad8) =
      ptsTo (sp0 + 8#64) .full ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8) := by
    have hl16 : (leBytes64 1#64 ++ leBytes64 boxPtr).length = 16 := by simp [leBytes64]
    have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full)
      (bs1 := leBytes64 1#64 ++ leBytes64 boxPtr) (bs2 := pad8)
      (by rw [hl16, hpad8]; decide)
    rw [hl16] at h; exact h.symm
  have hl24 : ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8).length = 24 := by
    simp [leBytes64, hpad8]
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 24 ∗ ptsToUninit (sp0 + 32#64) 128) := by
    rw [ptsToUninit_add (addr := sp0) (m := 8) (n := 152) (by decide),
      ptsToUninit_add (addr := sp0 + 8#64) (m := 24) (n := 128) (by decide),
      show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢
      ptsTo (sp0 + 8#64) .full ((leBytes64 1#64 ++ leBytes64 boxPtr) ++ pad8) ∗
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 32#64) 128) by
    rw [← h3, ← h2, ← h1]; sep_perm) ?_
  rw [hu160, ← hl24]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (sp0 + 8#64) _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

/-! ## 2. `decode_varint_slice` Sub-Path (`+0x08c`) & Top-Level `prost_bytes_merge_pool_atom_ok` -/

private theorem bytes_merge_pool_slice_at_08c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + 5136 ≤ rb.sp.toNat)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa_in : PoolAlloc5a.bytesMergePoolPhys .lengthDelimited bs ≤ remPhys)
    (hsa_in : 100 * PoolAlloc5a.bytesMergePoolSlots64 .lengthDelimited bs ≤ remSlots6400)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx1 : rCur.x1 = dataPtr) (hx8 : rCur.x8 = BitVec.ofNat 64 bs.length)
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = slicePtr) (hx21 : rCur.x21 = bufPtrPtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x08c#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb 5136 ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full dataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo dataPtr dq bs ∗
        DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 1200000 36)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (224 + 5136) ∗
          (prostBytesMergePoolSpec γ pl .lengthDelimited vecPtr bufPtrPtr slicePtr dataPtr dq
            oldBs bs gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).post rb rb') := by
  have hv94 := hpl.no_veneers prostBytesMergeVecAtom.id 0x094
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  let mErr := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
  have hwErr := hd.extWire hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 hpl hrt hm
  obtain ⟨hm72_phys, hm72_slots⟩ := mallocPhysCost_72_le
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hsp8_24 : (rb.sp - 224#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]; omega
  have hu160 : ptsToUninit (rb.sp - 224#64) 160 =
      (ptsToUninit (rb.sp - 224#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 8#64) 24 ∗
       ptsToUninit (rb.sp - 224#64 + 32#64) 128) := by
    rw [ptsToUninit_add (addr := rb.sp - 224#64) (m := 8) (n := 152) (by decide),
      ptsToUninit_add (addr := rb.sp - 224#64 + 8#64) (m := 24) (n := 128) (by decide),
      show (rb.sp - 224#64 + 8#64) + 24#64 = rb.sp - 224#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu160]
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x1 := dataPtr, x8 := BitVec.ofNat 64 bs.length,
      x19 := vecPtr, x20 := slicePtr, x21 := bufPtrPtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hx1 hx8 hx19 hx20 hx21 hsp_r hx29_r
    subst hx1 hx8 hx19 hx20 hx21 hsp_r hx29_r; rfl]
  sym_steps
  have hsl_lt64 : bs.length < 2 ^ 64 := by omega
  have hst112 : 112 + mErr.mallocStackNeed ≤ 5136 := by dsimp [mErr]; decide
  have hdvs := decode_varint_slice_atom_ok mErr (rb.sp - 224#64 + 8#64) dataPtr dq bs
    1200000 36 hpl hd.codecs_ctx hwErr
  rw [show DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 1200000 36 =
      mErr.Heap 1200000 36 from rfl]
  sym_call hdvs
  have hcs_sl : CalleeSavedPreserved _ _ := ‹_›
  have hs_sl := bmSavedRegs_after_call hs hcs_sl
  cases hdec_res : decodeVarint bs with
  | none =>
    dsimp only [prostBytesMergePoolSpec]
    rw [mergeBytes_of_decode_none hdec_res]
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (rb.sp - 224#64 + 8#64) (by omega)]
    have hsp16 : (rb.sp - 224#64) + 16#64 = (rb.sp - 224#64 + 8#64) + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    sym_steps
    refine reaches_bupd_from_2nd
      (sret24_err_at_sp8_to_uninit160 (rb.sp - 224#64) boxPtr pad8 hpad8 (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd
      (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length))
      (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free
    sym_bind_regs rEnd
    refine AtomSep.Reaches.ret (Q := fun rb' =>
      StackBelow rb.sp (224 + 5136) ∗
      (RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
        DeserErr γ pl gid0 ma0 m0 paFloor saFloor 1200000 36))
      rfl (csp_of_epilogue (rEnd := rEnd) hs_sl) ?_
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have herr := deserPoolHeap_to_err γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
      (maxBP := 1200000) (maxBS := 36) (remPhys := remPhys) (remSlots6400 := remSlots6400)
      (pa := 1200000 - mallocPhysCost 72) (sa := 36 - mallocSlotsCost 72)
      (Nat.le_refl _) (Nat.le_refl _)
    dsimp only [mErr]; simp only [PoolAlloc5c1.mkDeserPoolIface_block,
      PoolAlloc5c1.mkDeserPoolIface_heap]
    sep_rw [herr]; sep_frame
  | some p =>
    obtain ⟨len, rest⟩ := p
    dsimp only
    obtain ⟨_, hnlt, hsub_bv⟩ := decodeVarint_some_adv hdec_res (by omega)
    rw [ptsToU64_0_split32 (rb.sp - 224#64 + 8#64) (by omega)]
    refine reaches_replace_from_2nd
      (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 bs.length)).symm)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps to 0x0e0
      rw [hsub_bv, ptsToU64_pair_eq slicePtr]
      refine reaches_bupd_from_2nd
        (sret24_ok_at_sp8_to_uninit160 (rb.sp - 224#64) len
          (BitVec.ofNat 64 (bs.length - rest.length)) 0#32 0#32)
        (by sep_frame; exact Entails.rfl) ?_
      obtain ⟨_, hwBase⟩ := hd.wire_base
      apply reaches_perm_from_2nd
      · exact bytes_merge_pool_after_varint_at_0e0 hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ vecPtr bufPtrPtr slicePtr dataPtr len dq oldBs bs rest
          gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          rb hsp hsp224 hbpp_bd hsl_bd hbs_cap hdata_bd hpa_in hsa_in hdec_res
          hpl hcode halloc hrt hm hwBase hd.wire_mod hd.wire_ctx
          (bmSavedRegs_step hs_sl) rfl rfl rfl
      · dsimp only [BytesMergeSavedArea, mErr]
        simp only [PoolAlloc5c1.mkDeserPoolIface_heap]
        sep_perm

/-- Top-level `.gib2` pooled `AbiCallOk` contract for `prostBytesMergeVecAtom` (`P038`, `248i`). -/
theorem prost_bytes_merge_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergePoolSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl :=
    Entails.trans hd.codecs_ctx (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hvfc := hpl.no_veneers prostBytesMergeVecAtom.id 0x0fc
  have hv39c := hpl.no_veneers prostBytesMergeVecAtom.id 0x39c
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  let mErr := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
  have hwErr := hd.extWire hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 hpl hrt hm
  have hslowErr := hd.varintSlowOk hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 hpl hrt hm
  obtain ⟨hm72_phys, hm72_slots⟩ := mallocPhysCost_72_le
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostBytesMergePoolSpec]
  refine reaches_pull_pure_4 fun ⟨hx0_wt, hx1, hx2, hbs_cap, hpa_in, hsa_in⟩ => ?_
  subst hx1 hx2
  have hlend := deserHeap0_lend γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
    (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
    (remPhys := remPhys) (remSlots6400 := remSlots6400) (by decide) (by decide)
  refine reaches_replace_from_2nd hlend (by sep_frame; exact Entails.rfl) ?_
  refine reaches_stack_bound (by sep_frame; exact Entails.rfl) fun hsp224 => ?_
  refine reaches_cursor_bounds (bufPtrPtr := rb.x2) (slicePtr := slicePtr) (dataPtr := dataPtr)
    (bs := bs) (by sep_frame; exact Entails.rfl) fun ⟨hbpp_bd, hsl_bd, hdata_bd⟩ => ?_
  sym_stack_alloc 224
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hu0 : ptsToUninit (rb.sp - 224#64) 224 =
      ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by rw [BitVec.add_zero]
  rw [hu0,
    uninit_split_at (rb.sp - 224#64) 0 160 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 160 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 176 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 192 16 224 (by omega) hsp0_bd]
  have hadd0 : (rb.sp - 224#64) + 0#64 = rb.sp - 224#64 := BitVec.add_zero _
  rw [hadd0, show BitVec.ofNat 64 (192 + 16) = 208#64 from rfl]
  have hs0 : BytesMergeSavedRegs rb
      { rb with x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } :=
    ⟨rfl, rfl, CalleeSavedPreserved.refl _⟩
  sym_steps; sym_branch hbne_wt
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro heq
      have h2 := (wmask_ff_eq_two_iff hx0_wt).mpr heq
      simp only [bne_iff_ne, ne_eq] at hbne_wt
      exact hbne_wt h2
    rw [mergeBytes_of_wt_ne bs hwt_ne]
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    have hu160 : ptsToUninit (rb.sp - 224#64) 160 =
        ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [hu160,
      uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 16 1 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 17 1 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 18 38 160 (by omega) (by omega),
      hadd0, show BitVec.ofNat 64 (18 + 38) = 56#64 from rfl]
    sym_steps to 0x0f8
    sym_bind_regs rErr
    refine reaches_materialize_from_2nd (rb.sp - 224#64 + 18#64) 38
      (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    have hcomb1 := ptsTo_append_at (rb.sp - 224#64 + 17#64)
      [BitVec.truncate 8 2#64] pad38 (by simp [hpad38])
    have h17_1 : (rb.sp - 224#64 + 17#64) + BitVec.ofNat 64 [BitVec.truncate 8 2#64].length =
        rb.sp - 224#64 + 18#64 := by
      change (rb.sp - 224#64 + 17#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h17_1] at hcomb1
    have hcomb2 := ptsTo_append_at (rb.sp - 224#64 + 16#64)
      [BitVec.truncate 8 rb.x0] ([BitVec.truncate 8 2#64] ++ pad38) (by simp [hpad38])
    have h16_1 : (rb.sp - 224#64 + 16#64) + BitVec.ofNat 64 [BitVec.truncate 8 rb.x0].length =
        rb.sp - 224#64 + 17#64 := by
      change (rb.sp - 224#64 + 16#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h16_1] at hcomb2
    have hcomb3 := ptsTo_append_at (rb.sp - 224#64 + 8#64)
      (leBytes64 0x8000000000000006#64)
      ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38))
      (by simp [leBytes64, hpad38])
    have h8_8 : (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000006#64).length =
        rb.sp - 224#64 + 16#64 := by
      have hl : (leBytes64 0x8000000000000006#64).length = 8 := by simp [leBytes64]
      rw [hl]; change (rb.sp - 224#64 + 8#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h8_8] at hcomb3
    have herr_base := bytes_merge_err_from_at_f8 mErr rb.x1 rb.x2 slicePtr dataPtr
      dataPtr (BitVec.ofNat 64 bs.length) dq oldBs bs
      (leBytes64 0x8000000000000006#64 ++
        ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38)))
      1200000 36 0 0 rb hsp (by simpa [mErr] using hsp224) hcode hvfc hwErr
      (by simp [leBytes64, hpad38])
      (prostKindNonOwning_of_word _ (by simp [hpad38]) (k := 6) (by decide) rfl)
      hm72_phys hm72_slots (Nat.zero_le _) (Nat.zero_le _) (bmSavedRegs_step (rNext := rErr) hs0)
    apply reaches_perm_from_2nd
    · refine Reaches.conseq Entails.rfl (fun _ => ?_) herr_base
      dsimp only [mErr]; simp only [prostBytesMergeSubStack_deser_eq]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
        pure_sepConj_elim_left fun _ => ?_
      have herr := deserPoolHeap_to_err γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
        (maxBP := 1200000) (maxBS := 36) (remPhys := remPhys) (remSlots6400 := remSlots6400)
        (pa := paOut) (sa := saOut) (Nat.le_refl _) (Nat.le_refl _)
      simp only [PoolAlloc5c1.mkDeserPoolIface_block, PoolAlloc5c1.mkDeserPoolIface_heap]
      sep_rw [herr]; sep_perm
    · dsimp only [BytesMergeSavedArea, mErr]
      simp only [prostBytesMergeSubStack_deser_eq, PoolAlloc5c1.mkDeserPoolIface_block,
        PoolAlloc5c1.mkDeserPoolIface_heap]
      refine Entails.trans (show _ ⊢
        (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000006#64) ∗
          (ptsTo (rb.sp - 224#64 + 16#64) .full [BitVec.truncate 8 rb.x0] ∗
            (ptsTo (rb.sp - 224#64 + 17#64) .full [BitVec.truncate 8 2#64] ∗
              ptsTo (rb.sp - 224#64 + 18#64) .full pad38))) ∗ _ by sep_frame; exact Entails.rfl) ?_
      rw [hcomb1, hcomb2, hcomb3]; sep_perm
  · have hwt_eq : wt = .lengthDelimited := by
      simp only [bne_eq_false_iff_eq] at hbne_wt
      exact (wmask_ff_eq_two_iff hx0_wt).mp hbne_wt
    subst hwt_eq
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hcbz_empty
    · have hbs_nil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b rest =>
          exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_empty)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (b :: rest).length < 2 ^ 64)] at ht
          simp at ht
      subst hbs_nil
      rw [mergeBytes_of_decode_none (rfl : decodeVarint [] = none)]
      have hu160 : ptsToUninit (rb.sp - 224#64) 160 =
          ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
      rw [hu160,
        uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
        uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
        uninit_split_at (rb.sp - 224#64) 16 40 160 (by omega) (by omega),
        hadd0, show BitVec.ofNat 64 (16 + 40) = 56#64 from rfl]
      sym_steps to 0x0f8
      sym_bind_regs rErr
      refine reaches_materialize_from_2nd (rb.sp - 224#64 + 16#64) 40
        (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
      have hcomb := ptsTo_append_at (rb.sp - 224#64 + 8#64)
        (leBytes64 0x8000000000000001#64) pad40 (by simp [leBytes64, hpad40])
      have h8_8 : (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000001#64).length =
          rb.sp - 224#64 + 16#64 := by
        have hl : (leBytes64 0x8000000000000001#64).length = 8 := by simp [leBytes64]
        rw [hl]; change (rb.sp - 224#64 + 8#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
      rw [h8_8] at hcomb
      have herr_base := bytes_merge_err_from_at_f8 mErr rb.x1 rb.x2 slicePtr dataPtr
        dataPtr 0#64 dq oldBs []
        (leBytes64 0x8000000000000001#64 ++ pad40)
        1200000 36 0 0 rb hsp (by simpa [mErr] using hsp224) hcode hvfc hwErr
        (by simp [leBytes64, hpad40])
        (prostKindNonOwning_of_word pad40 hpad40 (k := 1) (by decide) rfl)
        hm72_phys hm72_slots (Nat.zero_le _) (Nat.zero_le _) (bmSavedRegs_step (rNext := rErr) hs0)
      apply reaches_perm_from_2nd
      · refine Reaches.conseq Entails.rfl (fun _ => ?_) herr_base
        dsimp only [mErr]; simp only [prostBytesMergeSubStack_deser_eq]
        refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine sepExists_elim fun paOut => sepExists_elim fun saOut =>
          pure_sepConj_elim_left fun _ => ?_
        have herr := deserPoolHeap_to_err γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
          (maxBP := 1200000) (maxBS := 36) (remPhys := remPhys) (remSlots6400 := remSlots6400)
          (pa := paOut) (sa := saOut) (Nat.le_refl _) (Nat.le_refl _)
        simp only [PoolAlloc5c1.mkDeserPoolIface_block, PoolAlloc5c1.mkDeserPoolIface_heap]
        sep_rw [herr]; sep_perm
      · dsimp only [BytesMergeSavedArea, mErr]
        simp only [prostBytesMergeSubStack_deser_eq, PoolAlloc5c1.mkDeserPoolIface_block,
          PoolAlloc5c1.mkDeserPoolIface_heap]
        refine Entails.trans (show _ ⊢
          (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000001#64) ∗
            ptsTo (rb.sp - 224#64 + 16#64) .full pad40) ∗ _ by sep_frame; exact Entails.rfl) ?_
        rw [hcomb]; sep_perm
    · cases bs with
      | nil => exfalso; simp at hcbz_empty
      | cons b0 rest0 =>
        have hne : b0 :: rest0 ≠ [] := by simp
        have hbs_lt : (b0 :: rest0).length < 2 ^ 64 := by omega
        have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hdata_bd ⊢; omega)
        have hp0 : ptsTo dataPtr dq (b0 :: rest0) =
            (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
          simpa [BitVec.add_zero] using hp0_raw
        conv => arg 3; rw [hp0]
        sym_steps; sym_branch hb0_br
        · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hhi10
          · have hge11 : 11 ≤ (b0 :: rest0).length := by
              have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
              simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
            apply reaches_perm_from_2nd
            · exact bytes_merge_pool_slice_at_08c hd hplM muslDeps auxvPtr pairs randPtr rand16
                secureByte γ rb.x1 rb.x2 slicePtr dataPtr dq oldBs (b0 :: rest0)
                gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
                rb hsp hsp224 hbpp_bd hsl_bd hbs_cap hdata_bd hpa_in hsa_in
                ⟨hne, .inl hge11⟩ hpl hcode halloc hrt hm
                (bmSavedRegs_step hs0) rfl rfl rfl rfl rfl
            · dsimp only [BytesMergeSavedArea]; sep_perm
          · obtain ⟨pLast, hpLast, hsplit⟩ :=
              ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
            simp only [List.length_cons] at hpLast
            sym_steps to 0x084
            conv => arg 3; arg 2; arg 1; simp only [hpLast]
            refine reaches_replace_from_2nd (Entails.of_eq hsplit)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps; sym_branch hlast_br
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              sym_steps
              have herr_pre :
                  DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 1200000 36
                    remPhys remSlots6400 1200000 36 ⊢
                  ⌜mallocPhysCost 72 ≤ 1200000 ∧ mallocSlotsCost 72 ≤ 36⌝ ∗
                    mErr.Heap 1200000 36 :=
                pure_sepConj_intro_left ⟨hm72_phys, hm72_slots⟩ Entails.rfl
              refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
              have hsref : (ptsToU64 slicePtr .full dataPtr ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                  SliceRefOwn slicePtr dataPtr (rest0.length + 1) := rfl
              refine reaches_replace_from_2nd (Entails.of_eq hsref)
                (by sep_frame; exact Entails.rfl) ?_
              sym_call (hslowErr rb.x2 slicePtr dataPtr .full dq (b0 :: rest0) 1200000 36)
              have hcs_slow : CalleeSavedPreserved _ _ := ‹_›
              have hs_pre : BytesMergeSavedRegs rb (callPreRegs hcs_slow) := bmSavedRegs_step hs0
              have hs_slow := bmSavedRegs_after_call hs_pre hcs_slow
              dsimp only [DecodeVarintSlowPost]
              cases hvs : varintSlow (b0 :: rest0) with
              | some vk =>
                obtain ⟨len, k⟩ := vk
                obtain ⟨_, _, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) len k).mp hvs
                dsimp only [SliceRefOwn]
                refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
                refine reaches_pull_pure_from_2nd
                  (P := mallocPhysCost 72 ≤ 1200000 ∧ mallocSlotsCost 72 ≤ 36)
                  (by sep_frame; exact Entails.rfl) fun _ => ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
                sym_steps to 0x0e0
                set rest := (b0 :: rest0).drop k with hrest_def
                have hdlen : rest.length = (b0 :: rest0).length - k := by
                  rw [hrest_def]; exact List.length_drop
                have hk_diff : (b0 :: rest0).length - rest.length = k := by rw [hdlen]; omega
                rw [← hdlen, ← hk_diff]
                obtain ⟨_, hwBase⟩ := hd.wire_base
                apply reaches_perm_from_2nd
                · exact bytes_merge_pool_after_varint_at_0e0 hplM muslDeps auxvPtr pairs randPtr
                    rand16 secureByte γ rb.x1 rb.x2 slicePtr dataPtr len
                    dq oldBs (b0 :: rest0) rest
                    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
                    rb hsp hsp224 hbpp_bd hsl_bd hbs_cap hdata_bd hpa_in hsa_in hdec_ok
                    hpl hcode halloc hrt hm hwBase hd.wire_mod hd.wire_ctx
                    (bmSavedRegs_step hs_slow) rfl rfl rfl
                · dsimp only [BytesMergeSavedArea, mErr]
                  simp only [PoolAlloc5c1.mkDeserPoolIface_heap]
                  sep_perm
              | none =>
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                rw [mergeBytes_of_decode_none hdec_none]
                dsimp only [SliceRefOwn]
                refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
                refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
                refine reaches_replace_from_2nd
                  (prostDecodeErr0Own_of_inner mErr.Block _ _
                    (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _)
                  (by sep_frame; exact Entails.rfl) ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0]
                sym_steps
                sym_stack_free
                sym_bind_regs rEnd
                refine AtomSep.Reaches.ret (Q := fun rb' =>
                  StackBelow rb.sp (224 + 5136) ∗
                  (RustVecU8Own (MallocngBlock γ) rb.x1 .full oldBs ∗
                    ptsToU64 rb.x2 .full slicePtr ∗
                    ptsToUninit slicePtr 16 ∗
                    ptsTo dataPtr dq (b0 :: rest0) ∗
                    ProstDecodeErr0Own (MallocngBlock γ) rb'.x0 ∗
                    DeserErr γ pl gid0 ma0 m0 paFloor saFloor 1200000 36))
                  rfl (csp_of_epilogue (rEnd := rEnd) hs_slow) ?_
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                have herr := deserPoolHeap_to_err γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
                  (paFloor := paFloor) (saFloor := saFloor) (bPhys := 1200000) (bSlots := 36)
                  (maxBP := 1200000) (maxBS := 36) (remPhys := remPhys) (remSlots6400 := remSlots6400)
                  (pa := 1200000 - mallocPhysCost 72) (sa := 36 - mallocSlotsCost 72)
                  (Nat.le_refl _) (Nat.le_refl _)
                dsimp only [mErr]; simp only [PoolAlloc5c1.mkDeserPoolIface_block,
                  PoolAlloc5c1.mkDeserPoolIface_heap]
                sep_rw [herr]; sep_frame
            · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
                simpa [signExtend32_ze64_bit31] using hlast_br
              refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              apply reaches_perm_from_2nd
              · exact bytes_merge_pool_slice_at_08c hd hplM muslDeps auxvPtr pairs randPtr rand16
                  secureByte γ rb.x1 rb.x2 slicePtr dataPtr dq oldBs (b0 :: rest0)
                  gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
                  rb hsp hsp224 hbpp_bd hsl_bd hbs_cap hdata_bd hpa_in hsa_in
                  ⟨hne, .inr hlast_f⟩ hpl hcode halloc hrt hm
                  (bmSavedRegs_step hs0) rfl rfl rfl rfl rfl
              · dsimp only [BytesMergeSavedArea]; sep_perm
        · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
          have hdec1 := decodeVarint_1byte_ok rest0 hb0
          obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
          simp only [List.length_cons] at hsub1
          refine reaches_replace_from_2nd
            (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x0e0
          refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          rw [hsub1, ptsToU64_pair_eq slicePtr,
            show dataPtr + 1#64 = dataPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by
              rw [hk1]]
          obtain ⟨_, hwBase⟩ := hd.wire_base
          apply reaches_perm_from_2nd
          · exact bytes_merge_pool_after_varint_at_0e0 hplM muslDeps auxvPtr pairs randPtr rand16
              secureByte γ rb.x1 rb.x2 slicePtr dataPtr (b0.signExtend 64)
              dq oldBs (b0 :: rest0) rest0
              gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              rb hsp hsp224 hbpp_bd hsl_bd hbs_cap hdata_bd hpa_in hsa_in hdec1
              hpl hcode halloc hrt hm hwBase hd.wire_mod hd.wire_ctx
              (bmSavedRegs_step hs0) rfl rfl rfl
          · dsimp only [BytesMergeSavedArea]; sep_perm

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b
